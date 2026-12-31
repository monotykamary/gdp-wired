#include <cstdio>
#include <cstdint>
#include <string_view>

struct GdpConflictsCert {
    bool conflict_free;
    long long entry_count;
    long long conflict_count;
    bool proven;
    bool checked;
    std::string_view sha256;
};

constexpr GdpConflictsCert loaded_c = __load("compatible_rules.gdpconflicts");
static_assert(loaded_c.conflict_free && loaded_c.entry_count == 2 && loaded_c.conflict_count == 0);
static_assert(loaded_c.proven && loaded_c.checked && loaded_c.sha256.size() == 64);

__import("compatible_rules.gdpconflicts");
static_assert(wallet_policy_CONFLICTS_CERT.conflict_free);
static_assert(wallet_policy_CONFLICTS_CERT.entry_count == 2);
static_assert(wallet_policy_CONFLICTS_CERT.conflict_count == 0);
static_assert(wallet_policy_CONFLICTS_CERT.proven && wallet_policy_CONFLICTS_CERT.checked);
static_assert(spend_rule_CERT.proven && refund_rule_CERT.proven);

[[gdp::shield("ok")]]
static bool do_spend(const spend_rule_params_t& p, spend_rule_state_t& st, uint64_t amt) noexcept {
    spend_rule_input_t in{amt};
    spend_rule_step_result_t r = spend_rule_step(&p, &st, &in);
    if (!r.ok || !r.flags.ok) return false;
    st = r.state;
    return true;
}

[[gdp::shield("can_refund")]]
static bool do_refund(const refund_rule_params_t& p, refund_rule_state_t& st, uint64_t amt) noexcept {
    refund_rule_input_t in{amt};
    refund_rule_step_result_t r = refund_rule_step(&p, &st, &in);
    if (!r.ok || !r.flags.can_refund) return false;
    st = r.state;
    return true;
}

int main() {
    spend_rule_params_t sp{100ULL};
    spend_rule_state_t st{};
    if (!spend_rule_init(&sp, &st)) return 1;
    if (!do_spend(sp, st, 70ULL) || st.used != 70ULL) return 2;
    if (do_spend(sp, st, 40ULL) || st.used != 70ULL) return 3;

    refund_rule_params_t rp{100ULL};
    refund_rule_state_t rst{st.used};
    if (!do_refund(rp, rst, 25ULL) || rst.used != 45ULL) return 4;
    if (do_refund(rp, rst, 90ULL) || rst.used != 45ULL) return 5;
    st.used = rst.used;
    if (!do_spend(sp, st, 50ULL) || st.used != 95ULL) return 6;

    std::printf("test_conflicts_pass PASS: entries=%u final_used=%llu\n",
                wallet_policy_CONFLICTS_CERT.entry_count,
                static_cast<unsigned long long>(st.used));
    return 0;
}

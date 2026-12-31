#include <cstdio>
#include <cstdint>
#include <string_view>

struct GdpCert {
    bool proven;
    bool checked;
    long long goal_count;
    std::string_view kind;
    std::string_view version;
    std::string_view sha256;
};

constexpr GdpCert spec_cert = __load("budget.gdpspec");
static_assert(spec_cert.proven && spec_cert.checked && spec_cert.goal_count == 1);
static_assert(spec_cert.sha256.size() == 64);

__import("budget.gdpspec");
static_assert(budget_spec_CERT.proven && budget_spec_CERT.checked && budget_spec_CERT.goal_count == 1);

[[gdp::verified]]
static bool check_spec_state(const budget_spec_params_t& p, const budget_spec_state_t& s) noexcept {
    return budget_spec_check_laws(&p, &s);
}

[[gdp::shield("ok")]]
static bool spend_spec(budget_spec_shield_t& sh, uint64_t amt) noexcept {
    budget_spec_input_t in{amt};
    budget_spec_step_result_t r = budget_spec_step(&sh.params, &sh.state, &in);
    if (!r.ok || !r.flags.ok) return false;
    sh.state = r.state;
    sh.steps++;
    return true;
}

int main() {
    budget_spec_params_t p{100ULL};
    budget_spec_shield_t sh{};
    if (!budget_spec_shield_init(&sh, &p)) return 1;
    if (!spend_spec(sh, 65ULL) || sh.state.used != 65ULL) return 2;
    if (spend_spec(sh, 40ULL) || sh.state.used != 65ULL) return 3;
    if (!check_spec_state(sh.params, sh.state)) return 4;
    std::printf("test_direct_prove PASS: sha256=%.*s used=%llu\n",
                static_cast<int>(spec_cert.sha256.size()), spec_cert.sha256.data(),
                static_cast<unsigned long long>(sh.state.used));
    return 0;
}

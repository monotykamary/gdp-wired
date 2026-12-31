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

constexpr GdpCert cert = __load("valid_cert.gdp.json");
static_assert(cert.proven && cert.checked && cert.goal_count == 1);
static_assert(cert.sha256.size() == 64);

__import("budget.gdp");
static_assert(budget_CERT.proven && budget_CERT.checked && budget_CERT.goal_count == 1);

[[gdp::verified("sha256:84f0145b52f44e908936254e7e18b6eea7beea07121ca05cbde6e27c7e6d2c79")]]
static bool check_state(const budget_params_t& p, const budget_state_t& s) noexcept {
    return budget_check_laws(&p, &s);
}

[[gdp::shield("ok")]]
static bool spend(budget_shield_t& sh, uint64_t amt) noexcept {
    budget_input_t in{amt};
    budget_step_result_t r = budget_step(&sh.params, &sh.state, &in);
    if (!r.ok || !r.flags.ok) return false;
    sh.state = r.state;
    sh.steps++;
    return true;
}

int main() {
    budget_params_t p{100ULL};
    budget_shield_t sh{};
    if (!budget_shield_init(&sh, &p)) return 1;
    if (!spend(sh, 40ULL) || sh.state.used != 40ULL) return 2;
    if (spend(sh, 70ULL) || sh.state.used != 40ULL) return 3;
    if (!check_state(sh.params, sh.state)) return 4;
    std::printf("test_cxx23 PASS: kind=%.*s used=%llu\n",
                static_cast<int>(cert.kind.size()), cert.kind.data(),
                static_cast<unsigned long long>(sh.state.used));
    return 0;
}

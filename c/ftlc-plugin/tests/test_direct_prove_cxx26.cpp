#include <cstdio>
#include <cstdint>

__import("budget.gdpspec26");
static_assert(budget_spec26_CERT.proven && budget_spec26_CERT.checked);

[[gdp::shield("ok")]]
static bool spend_spec26(budget_spec26_shield_t& sh, uint64_t amt)
    pre(sh.ready)
    post(r: !r || sh.state.used <= sh.params.cap)
{
    budget_spec26_input_t in{amt};
    budget_spec26_step_result_t r = budget_spec26_step(&sh.params, &sh.state, &in);
    if (!r.ok || !r.flags.ok) return false;
    sh.state = r.state;
    sh.steps++;
    return true;
}

int main() {
    budget_spec26_params_t p{80ULL};
    budget_spec26_shield_t sh{};
    if (!budget_spec26_shield_init(&sh, &p)) return 1;
    if (!spend_spec26(sh, 50ULL) || sh.state.used != 50ULL) return 2;
    if (spend_spec26(sh, 50ULL) || sh.state.used != 50ULL) return 3;
    std::printf("test_direct_prove_cxx26 PASS: used=%llu\n",
                static_cast<unsigned long long>(sh.state.used));
    return 0;
}

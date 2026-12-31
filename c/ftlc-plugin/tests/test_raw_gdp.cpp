#include <cstdio>
#include <cstdint>

// Proof-less .gdp file (Interchange pair-array machine syntax without "proof"):
// - Fails closed when neither GDP_PROVER_LIB nor GDP_PROVER_CLI is configured.
// - Auto-proves + kernel-verifies when GDP_PROVER_LIB or GDP_PROVER_CLI is set.
__import("budget_raw.gdp");
static_assert(budget_raw_CERT.proven && budget_raw_CERT.checked && budget_raw_CERT.goal_count == 1);

int main() {
    budget_raw_params_t p{40ULL};
    budget_raw_shield_t sh{};
    if (!budget_raw_shield_init(&sh, &p)) return 1;
    budget_raw_input_t in{25ULL};
    budget_raw_step_result_t r = budget_raw_step(&sh.params, &sh.state, &in);
    if (!r.ok || !r.flags.ok || r.state.used != 25ULL) return 2;
    std::printf("test_raw_gdp PASS: used=%llu\n", static_cast<unsigned long long>(r.state.used));
    return 0;
}

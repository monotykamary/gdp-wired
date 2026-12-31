#include <cstdint>

// MUST FAIL COMPILATION: refuted_budget.gdpspec has an unguarded flag 'ok' that violates
// law 'never_over' (used <= cap). Compiler MUST report failing law name, minimal
// counterexample trace, and synthesized guard repair suggestion!
__import("refuted_budget.gdpspec");

int main() { return 0; }

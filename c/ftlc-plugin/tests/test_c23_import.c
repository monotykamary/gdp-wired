#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>

/*
 * Strict ISO C23 (-std=c23) native __import test (unlocked by ftlc-0.5.9-c23-import.patch):
 *   1. __import("budget.gdp")     — pre-proved Interchange certificate -> pure C23 code
 *   2. __import("budget.gdpspec") — raw spec auto-proved + locally kernel-verified -> pure C23 code
 *   3. [[gdp::verified]] & [[gdp::shield("ok")]] whole-program enforcement + gdp_trust_report.json
 */

__import("budget.gdp");
__import("budget.gdpspec");

[[gdp::verified("sha256:84f0145b52f44e908936254e7e18b6eea7beea07121ca05cbde6e27c7e6d2c79")]]
static bool check_c23_budget(const budget_params_t *p, const budget_state_t *s) {
    return budget_check_laws(p, s);
}

[[gdp::shield("ok")]]
static bool spend_preproved_c23(budget_shield_t *sh, uint64_t amt) {
    budget_input_t in = { .amt = amt };
    budget_step_result_t r = budget_step(&sh->params, &sh->state, &in);
    if (!r.ok || !r.flags.ok) return false;
    sh->state = r.state;
    sh->steps++;
    return true;
}

[[gdp::shield("ok")]]
static bool spend_direct_c23(budget_spec_shield_t *sh, uint64_t amt) {
    budget_spec_input_t in = { .amt = amt };
    budget_spec_step_result_t r = budget_spec_step(&sh->params, &sh->state, &in);
    if (!r.ok || !r.flags.ok) return false;
    sh->state = r.state;
    sh->steps++;
    return true;
}

int main(void) {
    if (!budget_CERT.proven || !budget_CERT.checked || budget_CERT.goal_count != 1) return 1;
    if (!budget_spec_CERT.proven || !budget_spec_CERT.checked || budget_spec_CERT.goal_count != 1) return 2;

    budget_params_t p1 = { .cap = 100ULL };
    budget_shield_t sh1 = {0};
    if (!budget_shield_init(&sh1, &p1)) return 3;
    if (!spend_preproved_c23(&sh1, 45ULL) || sh1.state.used != 45ULL) return 4;
    if (spend_preproved_c23(&sh1, 60ULL) || sh1.state.used != 45ULL) return 5;
    if (!check_c23_budget(&sh1.params, &sh1.state)) return 6;

    budget_spec_params_t p2 = { .cap = 75ULL };
    budget_spec_shield_t sh2 = {0};
    if (!budget_spec_shield_init(&sh2, &p2)) return 7;
    if (!spend_direct_c23(&sh2, 50ULL) || sh2.state.used != 50ULL) return 8;
    if (spend_direct_c23(&sh2, 30ULL) || sh2.state.used != 50ULL) return 9;
    if (!budget_spec_check_laws(&sh2.params, &sh2.state)) return 10;

    printf("test_c23_import PASS: preproved_used=%llu direct_used=%llu\n",
           (unsigned long long)sh1.state.used, (unsigned long long)sh2.state.used);
    return 0;
}

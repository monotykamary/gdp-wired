/*
 * test_sdk_workflows.c — Comprehensive Zero-Mock End-to-End C23 SDK Coverage Suite.
 *
 * Exercises EVERY stateful-rule lifecycle workflow natively from ISO C23 against real
 * `libgdp_wired_ffi.{so,dylib}` with mandatory Zero-Solver-Trust & Zero-Transport-Trust
 * local re-verification in `gdp_wired_kernel.c`:
 *   1. Multi-rule conflicts (compatible rules, Owicki-Gries interference via bindings,
 *      and contradictory invariants / decision disagreements)
 *   2. Proving + Refutation + Counterexample Search + Guard Synthesis closed loop
 *   3. Rule hygiene auditing (healthy vs dead flag + vacuous step law)
 *   4. Semantic diff (tightened guard witness + equivalent) & live-state migration (valid vs broken)
 *   5. Invariant inference (`gdp_bridge_infer_laws` & `allow_infer=true`)
 *   6. Step laws (`gdp_rb_add_step_law`, `gdp_e_next`, proven + refuted)
 *   7. k-Induction (2-phase toggle proven with k>=2 + refuted)
 *   8. Liveness (countdown proven + stuck refuted)
 *   9. Extremal linear bounds (`gdp_bridge_bounds_of` tight upper bound)
 *  10. 64-bit Bitvector RUP safety (`gdp_bridge_prove_bv` proven overflow-free, bitwise identity,
 *      and refuted 64-bit overflow trap)
 *
 * Usage:
 *   ./test_sdk_workflows <path-to-libgdp_wired_ffi.so>
 */

#include "gdp_wired.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int g_pass = 0;
static int g_fail = 0;

#define CHECK(cond, msg)                                                     \
    do {                                                                     \
        if (cond) {                                                          \
            g_pass++;                                                        \
        } else {                                                             \
            fprintf(stderr, "FAIL [%s:%d]: %s\n", __FILE__, __LINE__, msg);  \
            g_fail++;                                                        \
        }                                                                    \
    } while (0)

/* Helper: build a standard proven budget rule (used + amt <= cap) */
static void build_budget_rule(gdp_arena_t *a, gdp_rule_builder_t *rb, const char *name) {
    gdp_rb_init(rb, a, name);
    gdp_rb_add_param(rb, "cap");
    gdp_rb_add_input(rb, "amt");
    const gdp_e_t *used = gdp_e_var(a, "used");
    const gdp_e_t *amt  = gdp_e_var(a, "amt");
    const gdp_e_t *cap  = gdp_e_var(a, "cap");
    gdp_rb_add_flag(rb, "ok", gdp_c_le(a, gdp_e_add(a, used, amt), cap));
    gdp_rb_add_state(rb, "used", gdp_e_const(a, 0),
                     gdp_e_if(a, gdp_c_flag(a, "ok"), gdp_e_add(a, used, amt), used));
    gdp_rb_add_law(rb, "never_exceeds_cap", gdp_c_le(a, used, cap));
}

/* =========================================================================
 * 1. Multi-Rule Conflicts (Positive + Negative)
 * ========================================================================= */
static void test_multi_rule_conflicts(gdp_bridge_t *bridge) {
    gdp_arena_t a;
    gdp_arena_init_heap(&a, 8u * 1024u * 1024u);
    char err[512];

    /* 1A. Positive: two compatible rules (global budget + per-window rate limit) */
    gdp_rule_builder_t global_budget, rate_limit;
    build_budget_rule(&a, &global_budget, "global_budget");

    gdp_rb_init(&rate_limit, &a, "rate_limit");
    gdp_rb_add_param(&rate_limit, "max_reqs");
    gdp_rb_add_input(&rate_limit, "burst");
    const gdp_e_t *reqs = gdp_e_var(&a, "reqs");
    const gdp_e_t *burst = gdp_e_var(&a, "burst");
    const gdp_e_t *max_reqs = gdp_e_var(&a, "max_reqs");
    gdp_rb_add_flag(&rate_limit, "allow_req",
                    gdp_c_le(&a, gdp_e_add(&a, reqs, burst), max_reqs));
    gdp_rb_add_state(&rate_limit, "reqs", gdp_e_const(&a, 0),
                     gdp_e_if(&a, gdp_c_flag(&a, "allow_req"),
                              gdp_e_add(&a, reqs, burst), reqs));
    gdp_rb_add_law(&rate_limit, "within_rate_limit", gdp_c_le(&a, reqs, max_reqs));

    gdp_rule_entry_t compat_entries[2] = {
        {"global_budget", &global_budget, NULL, 0},
        {"rate_limit", &rate_limit, NULL, 0},
    };
    gdp_conflict_report_t compat_rep;
    bool ok = gdp_bridge_check_conflicts(bridge, &a, compat_entries, 2, NULL, 0,
                                         &compat_rep, err, sizeof(err));
    CHECK(ok && compat_rep.ok, "conflicts(compatible): RPC succeeded");
    CHECK(compat_rep.conflict_free, "conflicts(compatible): conflict_free == true");
    CHECK(compat_rep.n_conflicts == 0, "conflicts(compatible): n_conflicts == 0");
    CHECK(compat_rep.raw_json != NULL, "conflicts(compatible): raw_json populated");

    /* 1B. Negative (Owicki-Gries interference via bindings!):
     *     safe_budget protects `used <= cap`, while rogue_spender writes shared `used`
     *     (aliased from `local_used`) without enforcing `cap`. */
    gdp_rule_builder_t rogue;
    gdp_rb_init(&rogue, &a, "rogue_spender");
    gdp_rb_add_param(&rogue, "cap");
    gdp_rb_add_input(&rogue, "bonus");
    const gdp_e_t *lu = gdp_e_var(&a, "local_used");
    const gdp_e_t *bonus = gdp_e_var(&a, "bonus");
    gdp_rb_add_state(&rogue, "local_used", gdp_e_const(&a, 0),
                     gdp_e_add(&a, lu, bonus));
    gdp_rb_add_law(&rogue, "triv", gdp_c_le(&a, gdp_e_const(&a, 0), lu));

    gdp_rb_binding_t rogue_binds[1] = {{"local_used", "used"}};
    gdp_rule_entry_t interf_entries[2] = {
        {"global_budget", &global_budget, NULL, 0},
        {"rogue_spender", &rogue, rogue_binds, 1},
    };
    gdp_conflict_report_t interf_rep;
    ok = gdp_bridge_check_conflicts(bridge, &a, interf_entries, 2, NULL, 0,
                                    &interf_rep, err, sizeof(err));
    CHECK(ok && interf_rep.ok, "conflicts(interference): RPC succeeded");
    CHECK(!interf_rep.conflict_free, "conflicts(interference): conflict_free == false");
    CHECK(interf_rep.n_conflicts >= 1, "conflicts(interference): n_conflicts >= 1");
    bool saw_interf = false;
    for (size_t i = 0; i < interf_rep.n_conflicts; i++) {
        const gdp_conflict_item_t *it = &interf_rep.conflicts[i];
        CHECK(it->kind != NULL && it->kind[0] != '\0', "conflicts(interference): non-empty kind");
        CHECK(it->rule_a != NULL && it->rule_a[0] != '\0', "conflicts(interference): non-empty rule_a");
        CHECK(it->rule_b != NULL && it->rule_b[0] != '\0', "conflicts(interference): non-empty rule_b");
        CHECK(it->summary != NULL && it->summary[0] != '\0', "conflicts(interference): non-empty summary");
        if (it->kind && strcmp(it->kind, "interference") == 0) saw_interf = true;
    }
    CHECK(saw_interf, "conflicts(interference): detected Owicki-Gries interference conflict");

    /* 1C. Negative (contradictory invariants + flag disagreement on shared flag `allow`) */
    gdp_rule_builder_t r_lo, r_hi;
    const gdp_e_t *x = gdp_e_var(&a, "x");
    gdp_rb_init(&r_lo, &a, "policy_lo");
    gdp_rb_add_state(&r_lo, "x", gdp_e_const(&a, 0), x);
    gdp_rb_add_flag(&r_lo, "allow", gdp_c_le(&a, x, gdp_e_const(&a, 5)));
    gdp_rb_add_law(&r_lo, "x_le_5", gdp_c_le(&a, x, gdp_e_const(&a, 5)));

    gdp_rb_init(&r_hi, &a, "policy_hi");
    gdp_rb_add_state(&r_hi, "x", gdp_e_const(&a, 10), x);
    gdp_rb_add_flag(&r_hi, "allow", gdp_c_le(&a, gdp_e_const(&a, 10), x));
    gdp_rb_add_law(&r_hi, "x_ge_10", gdp_c_le(&a, gdp_e_const(&a, 10), x));

    gdp_rule_entry_t contra_entries[2] = {
        {"policy_lo", &r_lo, NULL, 0},
        {"policy_hi", &r_hi, NULL, 0},
    };
    const char *cmp_flags[1] = {"allow"};
    gdp_conflict_report_t contra_rep;
    ok = gdp_bridge_check_conflicts(bridge, &a, contra_entries, 2, cmp_flags, 1,
                                    &contra_rep, err, sizeof(err));
    CHECK(ok && contra_rep.ok, "conflicts(contradiction): RPC succeeded");
    CHECK(!contra_rep.conflict_free, "conflicts(contradiction): conflict_free == false");
    CHECK(contra_rep.n_conflicts >= 1, "conflicts(contradiction): n_conflicts >= 1");
    CHECK(contra_rep.conflicts[0].rule_a != NULL && contra_rep.conflicts[0].rule_b != NULL &&
          contra_rep.conflicts[0].summary != NULL,
          "conflicts(contradiction): populated rule_a, rule_b, summary");

    printf("[1] multi_rule_conflicts: compat=%zu, interf=%zu, contra=%zu\n",
           compat_rep.n_conflicts, interf_rep.n_conflicts, contra_rep.n_conflicts);
    gdp_arena_destroy(&a);
}

/* =========================================================================
 * 2. Proving + Refutation + Counterexample + Guard Synthesis Closed Loop
 * ========================================================================= */
static void test_prove_refute_synth_closed_loop(gdp_bridge_t *bridge) {
    gdp_arena_t a;
    gdp_arena_init_heap(&a, 8u * 1024u * 1024u);
    char err[512];

    /* Build buggy budget rule with unguarded `ok = true` flag */
    gdp_rule_builder_t buggy;
    gdp_rb_init(&buggy, &a, "buggy_budget");
    gdp_rb_add_param(&buggy, "cap");
    gdp_rb_add_input(&buggy, "amt");
    const gdp_e_t *used = gdp_e_var(&a, "used");
    const gdp_e_t *amt  = gdp_e_var(&a, "amt");
    const gdp_e_t *cap  = gdp_e_var(&a, "cap");
    gdp_rb_add_flag(&buggy, "ok", gdp_c_true(&a));
    gdp_rb_add_state(&buggy, "used", gdp_e_const(&a, 0),
                     gdp_e_if(&a, gdp_c_flag(&a, "ok"), gdp_e_add(&a, used, amt), used));
    gdp_rb_add_law(&buggy, "never_exceeds_cap", gdp_c_le(&a, used, cap));

    /* Step A: prove_rule_detailed detects REFUTED + attaches minimal counterexample trace */
    gdp_prove_result_t ref_res;
    bool ok = gdp_bridge_prove_rule_detailed(bridge, &a, &buggy, false, 0, &ref_res, err, sizeof(err));
    CHECK(ok, "closed_loop: prove_rule_detailed(buggy) RPC succeeded");
    CHECK(ref_res.verdict == GDP_VERDICT_REFUTED, "closed_loop: buggy rule is GDP_VERDICT_REFUTED");
    CHECK(!gdp_proof_is_valid(&ref_res.proof), "closed_loop: refuted proof token is NOT valid");
    CHECK(ref_res.failing_goal != NULL && ref_res.failing_goal[0] != '\0',
          "closed_loop: failing_goal populated");
    CHECK(ref_res.counterexample_json != NULL && strstr(ref_res.counterexample_json, "trace") != NULL,
          "closed_loop: counterexample_json has minimal trace");

    /* Step B: explicit search_counterexample finds minimized run */
    bool cex_found = false;
    const char *cex_json = NULL;
    ok = gdp_bridge_search_counterexample(bridge, &a, &buggy, 0, 8, 200, true,
                                          &cex_found, &cex_json, err, sizeof(err));
    CHECK(ok && cex_found && cex_json != NULL, "closed_loop: explicit search_counterexample found trace");

    /* Step C: synthesize_guard synthesizes weakest linear guard for `ok` */
    const char *reads[3] = {"used", "amt", "cap"};
    gdp_synth_guard_result_t synth;
    ok = gdp_bridge_synthesize_guard(bridge, &a, &buggy, "ok", reads, 3, true, 0,
                                     &synth, err, sizeof(err));
    CHECK(ok, "closed_loop: synthesize_guard RPC succeeded");
    CHECK(synth.proven && synth.checked && synth.weakest,
          "closed_loop: synthesized guard is proven, checked, and weakest");
    CHECK(synth.guard_source != NULL && synth.guard_source[0] != '\0',
          "closed_loop: guard_source non-empty");
    CHECK(synth.guard_json != NULL && synth.repaired_machine_json != NULL,
          "closed_loop: guard_json and repaired_machine_json populated");

    /* Step D: parse synthesized guard JSON back into C23 IR & rebuild repaired rule! */
    const gdp_c_t *guard_c = gdp_c_from_json(&a, synth.guard_json, strlen(synth.guard_json),
                                             err, sizeof(err));
    CHECK(guard_c != NULL, "closed_loop: gdp_c_from_json decoded synthesized guard");

    gdp_rule_builder_t repaired;
    gdp_rb_init(&repaired, &a, "repaired_budget");
    gdp_rb_add_param(&repaired, "cap");
    gdp_rb_add_input(&repaired, "amt");
    gdp_rb_add_flag(&repaired, "ok", guard_c);
    gdp_rb_add_state(&repaired, "used", gdp_e_const(&a, 0),
                     gdp_e_if(&a, gdp_c_flag(&a, "ok"), gdp_e_add(&a, used, amt), used));
    gdp_rb_add_law(&repaired, "never_exceeds_cap", gdp_c_le(&a, used, cap));

    /* Step E: prove repaired rule & verify locally sealed C23 kernel proof token! */
    gdp_prove_result_t prov_res;
    ok = gdp_bridge_prove_rule_detailed(bridge, &a, &repaired, false, 0, &prov_res, err, sizeof(err));
    CHECK(ok, "closed_loop: prove_rule_detailed(repaired) RPC succeeded");
    CHECK(prov_res.verdict == GDP_VERDICT_PROVEN, "closed_loop: repaired rule GDP_VERDICT_PROVEN");
    CHECK(gdp_proof_is_valid(&prov_res.proof) && gdp_gate_ready(&prov_res.proof),
          "closed_loop: repaired rule proof locally re-verified & sealed by C23 kernel");

    /* Step F: search_counterexample on repaired rule finds NONE */
    bool cex_rep_found = true;
    const char *cex_rep_json = NULL;
    ok = gdp_bridge_search_counterexample(bridge, &a, &repaired, 0, 8, 200, true,
                                          &cex_rep_found, &cex_rep_json, err, sizeof(err));
    CHECK(ok && !cex_rep_found && cex_rep_json == NULL,
          "closed_loop: repaired rule has zero counterexamples");

    printf("[2] closed_loop: refuted -> synthesized '%s' (weakest=%d) -> PROVEN & sealed (sha256=%.16s...)\n",
           synth.guard_source ? synth.guard_source : "(null)", synth.weakest ? 1 : 0,
           prov_res.proof.sha256);
    gdp_arena_destroy(&a);
}

/* =========================================================================
 * 3. Rule Hygiene Auditing (Healthy vs Dead Flag + Vacuous Step Law)
 * ========================================================================= */
static void test_audit_rule(gdp_bridge_t *bridge) {
    gdp_arena_t a;
    gdp_arena_init_heap(&a, 8u * 1024u * 1024u);
    char err[512];

    /* 3A. Healthy budget rule */
    gdp_rule_builder_t healthy;
    build_budget_rule(&a, &healthy, "healthy_budget");
    gdp_rb_add_step_law(&healthy, "monotonic",
                        gdp_c_le(&a, gdp_e_var(&a, "used"),
                                 gdp_e_next(&a, gdp_e_var(&a, "used"))));

    gdp_audit_report_t h_rep;
    bool ok = gdp_bridge_audit_rule(bridge, &a, &healthy, 0, &h_rep, err, sizeof(err));
    CHECK(ok, "audit(healthy): RPC succeeded");
    CHECK(h_rep.clean, "audit(healthy): clean == true");
    CHECK(h_rep.n_dead_flags == 0 && h_rep.n_vacuous_step_laws == 0 &&
          h_rep.n_always_true_flags == 0 && h_rep.n_shadowed_arms == 0,
          "audit(healthy): zero issues reported");

    /* 3B. Unhealthy rule: dead flag `impossible_over` (cap < used contradicts law used <= cap)
     *     + vacuous step law triggered by that dead flag */
    gdp_rule_builder_t unhealthy;
    build_budget_rule(&a, &unhealthy, "unhealthy_budget");
    const gdp_e_t *used = gdp_e_var(&a, "used");
    const gdp_e_t *cap = gdp_e_var(&a, "cap");
    gdp_rb_add_flag(&unhealthy, "impossible_over", gdp_c_lt(&a, cap, used));
    gdp_rb_add_step_law_when(&unhealthy, "vacuous_trigger",
                             gdp_c_flag(&a, "impossible_over"),
                             gdp_c_eq(&a, gdp_e_next(&a, used), used), 1u);

    gdp_audit_report_t u_rep;
    ok = gdp_bridge_audit_rule(bridge, &a, &unhealthy, 0, &u_rep, err, sizeof(err));
    CHECK(ok, "audit(unhealthy): RPC succeeded");
    CHECK(!u_rep.clean, "audit(unhealthy): clean == false");
    CHECK(u_rep.n_dead_flags == 1 && strcmp(u_rep.dead_flags[0], "impossible_over") == 0,
          "audit(unhealthy): flagged dead flag 'impossible_over'");
    CHECK(u_rep.n_vacuous_step_laws == 1 && strcmp(u_rep.vacuous_step_laws[0], "vacuous_trigger") == 0,
          "audit(unhealthy): flagged vacuous step law 'vacuous_trigger'");
    CHECK(u_rep.summary != NULL && u_rep.raw_json != NULL,
          "audit(unhealthy): summary & raw_json populated");

    printf("[3] audit_rule: healthy=%s | unhealthy=%s\n", h_rep.summary, u_rep.summary);
    gdp_arena_destroy(&a);
}

/* =========================================================================
 * 4. Semantic Diff & Live-State Migration Proving
 * ========================================================================= */
static void test_diff_and_migration(gdp_bridge_t *bridge) {
    gdp_arena_t a;
    gdp_arena_init_heap(&a, 8u * 1024u * 1024u);
    char err[512];

    const gdp_e_t *s = gdp_e_var(&a, "s");
    const gdp_e_t *b = gdp_e_var(&a, "b");
    const gdp_e_t *rem = gdp_e_var(&a, "rem");

    /* Old gate: ok = (s <= b); New gate: ok = (s < b) (strictly tighter!) */
    gdp_rule_builder_t old_g, new_g;
    gdp_rb_init(&old_g, &a, "gate_v1");
    gdp_rb_add_param(&old_g, "b");
    gdp_rb_add_flag(&old_g, "ok", gdp_c_le(&a, s, b));
    gdp_rb_add_state(&old_g, "s", gdp_e_const(&a, 0),
                     gdp_e_if(&a, gdp_c_flag(&a, "ok"), gdp_e_add(&a, s, gdp_e_const(&a, 1)), s));

    gdp_rb_init(&new_g, &a, "gate_v2");
    gdp_rb_add_param(&new_g, "b");
    gdp_rb_add_flag(&new_g, "ok", gdp_c_lt(&a, s, b));
    gdp_rb_add_state(&new_g, "s", gdp_e_const(&a, 0),
                     gdp_e_if(&a, gdp_c_flag(&a, "ok"), gdp_e_add(&a, s, gdp_e_const(&a, 1)), s));
    gdp_rb_add_law(&new_g, "s_le_b", gdp_c_le(&a, s, b));

    gdp_rb_kv_e_t smap[1] = {{"s", s}};
    gdp_diff_result_t diff;
    bool ok = gdp_bridge_diff_rules(bridge, &a, &old_g, &new_g, "ok", "ok",
                                    smap, 1, 0, &diff, err, sizeof(err));
    CHECK(ok, "diff(tighter): RPC succeeded");
    CHECK(diff.classification == GDP_DIFF_STRICTLY_TIGHTER,
          "diff(tighter): classified as GDP_DIFF_STRICTLY_TIGHTER");
    CHECK(diff.newly_allowed.proven && diff.newly_allowed.checked && !diff.newly_allowed.possible,
          "diff(tighter): newly_allowed proven impossible");
    CHECK(diff.newly_denied.possible && diff.newly_denied.witness_json != NULL,
          "diff(tighter): newly_denied has concrete witness");

    gdp_diff_result_t eq_diff;
    ok = gdp_bridge_diff_rules(bridge, &a, &old_g, &old_g, "ok", "ok",
                               smap, 1, 0, &eq_diff, err, sizeof(err));
    CHECK(ok && eq_diff.classification == GDP_DIFF_EQUIVALENT,
          "diff(self): classified as GDP_DIFF_EQUIVALENT");

    /* Live-state migration: v1 tracks `s` (0..b) -> v2 tracks `rem = b - s` (0..b) */
    gdp_rule_builder_t v2_rem;
    gdp_rb_init(&v2_rem, &a, "rem_v2");
    gdp_rb_add_param(&v2_rem, "b");
    gdp_rb_add_state(&v2_rem, "rem", b,
                     gdp_e_if(&a, gdp_c_lt(&a, gdp_e_const(&a, 0), rem),
                              gdp_e_sub(&a, rem, gdp_e_const(&a, 1)), rem));
    gdp_rb_add_law(&v2_rem, "rem_le_b", gdp_c_le(&a, rem, b));

    gdp_rb_kv_e_t good_mig[1] = {{"rem", gdp_e_sub(&a, b, s)}};
    const gdp_c_t *preserves = gdp_c_eq(&a, gdp_e_add(&a, s, rem), b);
    gdp_migration_result_t mig_ok;
    ok = gdp_bridge_prove_migration(bridge, &a, &new_g, &v2_rem, good_mig, 1,
                                    preserves, 0, &mig_ok, err, sizeof(err));
    CHECK(ok, "migration(valid): RPC succeeded");
    CHECK(mig_ok.proven && mig_ok.checked && mig_ok.v1_ok &&
          mig_ok.transfer_ok && mig_ok.v2_from_any_ok,
          "migration(valid): proven & checked across v1, transfer, and v2");

    /* Broken migration: rem = b + s violates rem <= b whenever s > 0! */
    gdp_rb_kv_e_t bad_mig[1] = {{"rem", gdp_e_add(&a, b, s)}};
    gdp_migration_result_t mig_bad;
    ok = gdp_bridge_prove_migration(bridge, &a, &new_g, &v2_rem, bad_mig, 1,
                                    NULL, 0, &mig_bad, err, sizeof(err));
    CHECK(ok, "migration(broken): RPC succeeded");
    CHECK(!mig_bad.proven, "migration(broken): rejected invalid migration");

    printf("[4] diff_and_migration: diff=%s (witness=%s) | mig_ok=%d mig_bad=%d\n",
           diff.classification_str,
           diff.newly_denied.witness_json ? diff.newly_denied.witness_json : "(none)",
           mig_ok.proven ? 1 : 0, mig_bad.proven ? 1 : 0);
    gdp_arena_destroy(&a);
}

/* =========================================================================
 * 5. Invariant Inference (`infer_laws` & `allow_infer=true`)
 * ========================================================================= */
static void test_infer_laws(gdp_bridge_t *bridge) {
    gdp_arena_t a;
    gdp_arena_init_heap(&a, 8u * 1024u * 1024u);
    char err[512];

    /* Paired counters: a and b increment together while b < cap; proving a <= cap needs a == b */
    gdp_rule_builder_t paired;
    gdp_rb_init(&paired, &a, "paired_counters");
    gdp_rb_add_param(&paired, "cap");
    const gdp_e_t *va = gdp_e_var(&a, "a");
    const gdp_e_t *vb = gdp_e_var(&a, "b");
    const gdp_e_t *cap = gdp_e_var(&a, "cap");
    const gdp_c_t *guard = gdp_c_lt(&a, vb, cap);
    gdp_rb_add_state(&paired, "a", gdp_e_const(&a, 0),
                     gdp_e_if(&a, guard, gdp_e_add(&a, va, gdp_e_const(&a, 1)), va));
    gdp_rb_add_state(&paired, "b", gdp_e_const(&a, 0),
                     gdp_e_if(&a, guard, gdp_e_add(&a, vb, gdp_e_const(&a, 1)), vb));
    gdp_rb_add_law(&paired, "a_le_cap", gdp_c_le(&a, va, cap));

    /* Without inference, 1-step induction fails */
    gdp_prove_result_t no_inf;
    bool ok = gdp_bridge_prove_rule_detailed(bridge, &a, &paired, false, 0, &no_inf, err, sizeof(err));
    CHECK(ok && no_inf.verdict == GDP_VERDICT_REFUTED && !gdp_proof_is_valid(&no_inf.proof),
          "infer_laws: direct 1-step proof fails without helper invariant");

    /* Explicit infer_laws discovers helper(s) & seals locally verified C23 kernel proof */
    gdp_prove_result_t inf_res;
    const char **texts = NULL;
    size_t n_inf = 0;
    ok = gdp_bridge_infer_laws(bridge, &a, &paired, 0, &inf_res, &texts, &n_inf, err, sizeof(err));
    CHECK(ok, "infer_laws: RPC succeeded");
    CHECK(inf_res.verdict == GDP_VERDICT_PROVEN, "infer_laws: verdict == GDP_VERDICT_PROVEN");
    CHECK(n_inf >= 1 && texts != NULL && texts[0] != NULL, "infer_laws: returned inferred law text");
    CHECK(gdp_proof_is_valid(&inf_res.proof),
          "infer_laws: combined certificate locally re-verified & sealed by C23 kernel");

    /* prove_rule_detailed(..., allow_infer=true) also succeeds end-to-end */
    gdp_prove_result_t auto_res;
    ok = gdp_bridge_prove_rule_detailed(bridge, &a, &paired, true, 0, &auto_res, err, sizeof(err));
    CHECK(ok && auto_res.verdict == GDP_VERDICT_PROVEN && auto_res.n_inferred_laws >= 1 &&
          gdp_proof_is_valid(&auto_res.proof),
          "prove_rule_detailed(allow_infer=true): PROVEN & locally sealed");

    printf("[5] infer_laws: inferred %zu helper(s), first='%s', sealed sha256=%.16s...\n",
           n_inf, (n_inf > 0 && texts[0]) ? texts[0] : "(none)", inf_res.proof.sha256);
    gdp_arena_destroy(&a);
}

/* =========================================================================
 * 6. Step Laws (Proven + Refuted)
 * ========================================================================= */
static void test_step_laws(gdp_bridge_t *bridge) {
    gdp_arena_t a;
    gdp_arena_init_heap(&a, 8u * 1024u * 1024u);
    char err[512];

    gdp_rule_builder_t rb;
    build_budget_rule(&a, &rb, "step_budget");
    const gdp_e_t *used = gdp_e_var(&a, "used");
    gdp_rb_add_step_law(&rb, "monotonic_spend", gdp_c_le(&a, used, gdp_e_next(&a, used)));

    gdp_prove_result_t good_res;
    bool ok = gdp_bridge_prove_step_laws(bridge, &a, &rb, 0, &good_res, err, sizeof(err));
    CHECK(ok, "step_laws(proven): RPC succeeded");
    CHECK(good_res.verdict == GDP_VERDICT_PROVEN, "step_laws(proven): GDP_VERDICT_PROVEN");
    CHECK(gdp_proof_is_valid(&good_res.proof),
          "step_laws(proven): lowered goals locally re-verified & sealed by C23 kernel");

    /* Verify gdp_bridge_verify_document also handles higher-level stepLaws cert & rejects tampering */
    gdp_json_t *sres_j = NULL;
    char jerr[256];
    CHECK(good_res.raw_json != NULL &&
          gdp_json_parse(good_res.raw_json, strlen(good_res.raw_json), &a, &sres_j, jerr, sizeof(jerr)),
          "step_laws: raw_json parses cleanly");
    const char *cert_marker = good_res.raw_json ? strstr(good_res.raw_json, "\"certificate\":") : NULL;
    CHECK(cert_marker != NULL, "step_laws: raw_json contains certificate");
    /* Verify tampered stepLaws certificate is rejected fail-closed */
    const char *tampered_sl =
        "{\"format\":\"gdp-wired-interchange\",\"version\":\"1.1\",\"kind\":\"stepLaws\","
        "\"machine\":{\"name\":\"m\",\"params\":[],\"inputs\":[],\"state\":[[\"x\",{\"op\":\"const\",\"value\":0}]],"
        "\"step\":{\"state\":[[\"x\",{\"op\":\"var\",\"name\":\"x\"}]]}},"
        "\"laws\":[],\"stepLaws\":[{\"name\":\"bad\",\"then\":{\"op\":\"<\",\"a\":{\"op\":\"var\",\"name\":\"x'\"},\"b\":{\"op\":\"const\",\"value\":0}}}],"
        "\"proof\":{\"laws\":{\"instances\":[],\"trees\":[]},\"instances\":[],\"trees\":[[\"bad\",{\"leaf\":[[\"input\",0]]}]]}}";
    gdp_proof_t tampered_sl_proof;
    CHECK(!gdp_bridge_verify_document(bridge, tampered_sl, strlen(tampered_sl),
                                      &tampered_sl_proof, err, sizeof(err)) &&
          !gdp_proof_is_valid(&tampered_sl_proof),
          "step_laws(tampered): zero-transport-trust rejects tampered stepLaws certificate");

    /* Refuted step law: used' < used (impossible since used only increases) */
    gdp_rule_builder_t bad_rb;
    build_budget_rule(&a, &bad_rb, "bad_step_budget");
    gdp_rb_add_step_law(&bad_rb, "strict_decrease", gdp_c_lt(&a, gdp_e_next(&a, used), used));

    gdp_prove_result_t bad_res;
    ok = gdp_bridge_prove_step_laws(bridge, &a, &bad_rb, 0, &bad_res, err, sizeof(err));
    CHECK(ok, "step_laws(refuted): RPC succeeded");
    CHECK(bad_res.verdict == GDP_VERDICT_REFUTED && !gdp_proof_is_valid(&bad_res.proof),
          "step_laws(refuted): GDP_VERDICT_REFUTED with unsealed proof");

    printf("[6] step_laws: monotonic PROVEN & sealed (goals=%u), false step law REFUTED\n",
           good_res.proof.goal_count);
    gdp_arena_destroy(&a);
}

/* =========================================================================
 * 7. k-Induction (Proven with k>=2 + Refuted)
 * ========================================================================= */
static void test_k_induction(gdp_bridge_t *bridge) {
    gdp_arena_t a;
    gdp_arena_init_heap(&a, 8u * 1024u * 1024u);
    char err[512];

    /* 2-phase toggle: x' = (x == 0 ? 1 : 0), y' = x; target y <= 1 requires k=2 */
    gdp_rule_builder_t tog;
    gdp_rb_init(&tog, &a, "toggle2");
    const gdp_e_t *x = gdp_e_var(&a, "x");
    const gdp_e_t *y = gdp_e_var(&a, "y");
    gdp_rb_add_state(&tog, "x", gdp_e_const(&a, 0),
                     gdp_e_if(&a, gdp_c_eq(&a, x, gdp_e_const(&a, 0)),
                              gdp_e_const(&a, 1), gdp_e_const(&a, 0)));
    gdp_rb_add_state(&tog, "y", gdp_e_const(&a, 0), x);
    gdp_rb_add_law(&tog, "y_le_1", gdp_c_le(&a, y, gdp_e_const(&a, 1)));

    size_t used_k = 0;
    gdp_prove_result_t good_res;
    bool ok = gdp_bridge_prove_k_induction(bridge, &a, &tog, 0, 4, &used_k, 0,
                                           &good_res, err, sizeof(err));
    CHECK(ok, "k_induction(proven): RPC succeeded");
    CHECK(good_res.verdict == GDP_VERDICT_PROVEN, "k_induction(proven): GDP_VERDICT_PROVEN");
    CHECK(used_k >= 2u, "k_induction(proven): used_k >= 2");
    CHECK(gdp_proof_is_valid(&good_res.proof),
          "k_induction(proven): lowered goals locally re-verified & sealed by C23 kernel");

    /* Refuted target: y == 0 fails at step 2 */
    gdp_rule_builder_t bad_tog;
    gdp_rb_init(&bad_tog, &a, "toggle2_bad");
    gdp_rb_add_state(&bad_tog, "x", gdp_e_const(&a, 0),
                     gdp_e_if(&a, gdp_c_eq(&a, x, gdp_e_const(&a, 0)),
                              gdp_e_const(&a, 1), gdp_e_const(&a, 0)));
    gdp_rb_add_state(&bad_tog, "y", gdp_e_const(&a, 0), x);
    gdp_rb_add_law(&bad_tog, "y_always_0", gdp_c_eq(&a, y, gdp_e_const(&a, 0)));

    size_t bad_k = 0;
    gdp_prove_result_t bad_res;
    ok = gdp_bridge_prove_k_induction(bridge, &a, &bad_tog, 0, 4, &bad_k, 0,
                                      &bad_res, err, sizeof(err));
    CHECK(ok, "k_induction(refuted): RPC succeeded");
    CHECK(bad_res.verdict != GDP_VERDICT_PROVEN && !gdp_proof_is_valid(&bad_res.proof),
          "k_induction(refuted): false target rejected");

    printf("[7] k_induction: toggle2 PROVEN at k=%zu & sealed (goals=%u), false target rejected\n",
           used_k, good_res.proof.goal_count);
    gdp_arena_destroy(&a);
}

/* =========================================================================
 * 8. Liveness (Countdown Proven + Stuck Refuted)
 * ========================================================================= */
static void test_liveness(gdp_bridge_t *bridge) {
    gdp_arena_t a;
    gdp_arena_init_heap(&a, 8u * 1024u * 1024u);
    char err[512];

    const gdp_e_t *p = gdp_e_var(&a, "p");
    const gdp_e_t *d = gdp_e_var(&a, "d");
    const gdp_e_t *cnt = gdp_e_var(&a, "cnt");

    gdp_rule_builder_t cd;
    gdp_rb_init(&cd, &a, "countdown");
    gdp_rb_add_param(&cd, "p");
    gdp_rb_add_input(&cd, "d");
    gdp_rb_add_state(&cd, "cnt", p,
                     gdp_e_if(&a, gdp_c_lt(&a, gdp_e_const(&a, 0), d),
                              gdp_e_sub(&a, cnt, gdp_e_const(&a, 1)), cnt));

    const gdp_e_t *rank_e[1] = {cnt};
    gdp_rb_kv_e_t req[1] = {{"d", gdp_e_const(&a, 1)}};
    gdp_liveness_spec_t live;
    memset(&live, 0, sizeof(live));
    live.name = "reaches_zero";
    live.from = gdp_c_le(&a, gdp_e_const(&a, 0), cnt);
    live.to = gdp_c_eq(&a, cnt, gdp_e_const(&a, 0));
    live.rank = rank_e;
    live.n_rank = 1;
    live.request = req;
    live.n_request = 1;

    gdp_prove_result_t good_res;
    bool ok = gdp_bridge_prove_liveness(bridge, &a, &cd, &live, 0, &good_res, err, sizeof(err));
    CHECK(ok, "liveness(proven): RPC succeeded");
    CHECK(good_res.verdict == GDP_VERDICT_PROVEN, "liveness(proven): GDP_VERDICT_PROVEN");
    CHECK(gdp_proof_is_valid(&good_res.proof),
          "liveness(proven): lowered goals locally re-verified & sealed by C23 kernel");

    /* Stuck machine: cnt never decrements -> liveness refuted */
    gdp_rule_builder_t stuck;
    gdp_rb_init(&stuck, &a, "stuck_countdown");
    gdp_rb_add_param(&stuck, "p");
    gdp_rb_add_input(&stuck, "d");
    gdp_rb_add_state(&stuck, "cnt", p, cnt);

    gdp_prove_result_t bad_res;
    ok = gdp_bridge_prove_liveness(bridge, &a, &stuck, &live, 0, &bad_res, err, sizeof(err));
    CHECK(ok, "liveness(refuted): RPC succeeded");
    CHECK(bad_res.verdict == GDP_VERDICT_REFUTED && !gdp_proof_is_valid(&bad_res.proof),
          "liveness(refuted): stuck machine rejected");

    printf("[8] liveness: countdown PROVEN & sealed (goals=%u), stuck machine REFUTED\n",
           good_res.proof.goal_count);
    gdp_arena_destroy(&a);
}

/* =========================================================================
 * 9. Extremal Linear Bounds (`gdp_bridge_bounds_of`)
 * ========================================================================= */
static void test_bounds_of(gdp_bridge_t *bridge) {
    gdp_arena_t a;
    gdp_arena_init_heap(&a, 8u * 1024u * 1024u);
    char err[512];

    /* Classic budget: s' = if s < b then s + min(c, m) else s; tight upper bound s <= b + m */
    gdp_rule_builder_t rb;
    gdp_rb_init(&rb, &a, "budget_bounds");
    gdp_rb_add_param(&rb, "b");
    gdp_rb_add_param(&rb, "m");
    gdp_rb_add_input(&rb, "c");
    const gdp_e_t *b = gdp_e_var(&a, "b");
    const gdp_e_t *m = gdp_e_var(&a, "m");
    const gdp_e_t *c = gdp_e_var(&a, "c");
    const gdp_e_t *s = gdp_e_var(&a, "s");
    gdp_rb_add_state(&rb, "s", gdp_e_const(&a, 0),
                     gdp_e_if(&a, gdp_c_lt(&a, s, b),
                              gdp_e_add(&a, s, gdp_e_min(&a, c, m)), s));
    gdp_rb_add_law(&rb, "bounded", gdp_c_le(&a, s, gdp_e_add(&a, b, m)));

    const char *basis[2] = {"b", "m"};
    gdp_bounds_report_t rep;
    bool ok = gdp_bridge_bounds_of(bridge, &a, &rb, s, basis, 2, GDP_BOUND_UPPER, 0,
                                   &rep, err, sizeof(err));
    CHECK(ok, "bounds_of: RPC succeeded");
    CHECK(rep.upper.present && rep.upper.proven && rep.upper.checked && rep.upper.tight,
          "bounds_of: upper bound is present, proven, checked, and tight");
    CHECK(rep.upper.text != NULL && rep.upper.text[0] != '\0', "bounds_of: upper.text non-empty");
    CHECK(rep.upper.n_coefs >= 1u, "bounds_of: upper.coefs populated");
    CHECK(rep.raw_json != NULL, "bounds_of: raw_json populated");

    printf("[9] bounds_of: tight upper bound '%s' (proven=%d tight=%d)\n",
           rep.upper.text ? rep.upper.text : "(null)",
           rep.upper.proven ? 1 : 0, rep.upper.tight ? 1 : 0);
    gdp_arena_destroy(&a);
}

/* =========================================================================
 * 10. 64-Bit Bitvector RUP Safety (`gdp_bridge_prove_bv`)
 * ========================================================================= */
static void test_prove_bv(gdp_bridge_t *bridge) {
    gdp_arena_t a;
    gdp_arena_init_heap(&a, 8u * 1024u * 1024u);
    char err[512];

    /* 10A. Proven 64-bit overflow-free checked addition up to UINT64_MAX - 1:
     *      a < 18446744073709551615 => NoOverflow(CheckedAdd(a, 1)) */
    const char *safe_add_u64 =
        "{\"Implies\":["
        "{\"ULt\":[{\"Var\":{\"name\":\"a\",\"width\":64}},{\"Const\":{\"value\":18446744073709551615,\"width\":64}}]},"
        "{\"NoOverflow\":{\"CheckedAdd\":[{\"Var\":{\"name\":\"a\",\"width\":64}},{\"Const\":{\"value\":1,\"width\":64}}]}}"
        "]}";
    gdp_bv_result_t r_safe;
    bool ok = gdp_bridge_prove_bv(bridge, &a, "u64_checked_add_safe", safe_add_u64,
                                  true, 0, &r_safe, err, sizeof(err));
    CHECK(ok, "prove_bv(u64_safe): RPC succeeded");
    CHECK(r_safe.verdict == GDP_VERDICT_PROVEN && r_safe.proven && r_safe.checked,
          "prove_bv(u64_safe): proven & RUP-checked");
    CHECK(r_safe.clauses > 0 && r_safe.rup_steps > 0,
          "prove_bv(u64_safe): non-zero clauses & RUP steps");

    /* 10B. Proven 64-bit bitwise identity: (x & y) + (x | y) == x + y */
    const char *bitwise_u64 =
        "{\"Eq\":["
        "{\"Add\":["
        "{\"BitAnd\":[{\"Var\":{\"name\":\"x\",\"width\":64}},{\"Var\":{\"name\":\"y\",\"width\":64}}]},"
        "{\"BitOr\":[{\"Var\":{\"name\":\"x\",\"width\":64}},{\"Var\":{\"name\":\"y\",\"width\":64}}]}"
        "]},"
        "{\"Add\":[{\"Var\":{\"name\":\"x\",\"width\":64}},{\"Var\":{\"name\":\"y\",\"width\":64}}]}"
        "]}";
    gdp_bv_result_t r_bit;
    ok = gdp_bridge_prove_bv(bridge, &a, "u64_bitwise_identity", bitwise_u64,
                             true, 0, &r_bit, err, sizeof(err));
    CHECK(ok && r_bit.verdict == GDP_VERDICT_PROVEN && r_bit.proven && r_bit.checked,
          "prove_bv(u64_bitwise): proven & RUP-checked");

    /* 10C. Refuted NoOverflow claim on unconstrained CheckedAdd(a:u64, 1) -> exact UINT64_MAX cex */
    const char *unsafe_no_ovf =
        "{\"NoOverflow\":{\"CheckedAdd\":["
        "{\"Var\":{\"name\":\"a\",\"width\":64}},"
        "{\"Const\":{\"value\":1,\"width\":64}}"
        "]}}";
    gdp_bv_result_t r_no_ovf;
    ok = gdp_bridge_prove_bv(bridge, &a, "u64_no_overflow_refuted", unsafe_no_ovf,
                             true, 0, &r_no_ovf, err, sizeof(err));
    CHECK(ok, "prove_bv(u64_no_ovf): RPC succeeded");
    CHECK(r_no_ovf.verdict == GDP_VERDICT_REFUTED && !r_no_ovf.proven,
          "prove_bv(u64_no_ovf): refuted");
    CHECK(r_no_ovf.counterexample_json != NULL &&
          strstr(r_no_ovf.counterexample_json, "18446744073709551615") != NULL,
          "prove_bv(u64_no_ovf): exact UINT64_MAX preserved in counterexample JSON");

    /* 10D. Refuted trapping comparison: UGe(CheckedAdd(a:u64, 1), a:u64) traps at UINT64_MAX! */
    const char *trapping_cmp =
        "{\"UGe\":["
        "{\"CheckedAdd\":[{\"Var\":{\"name\":\"a\",\"width\":64}},{\"Const\":{\"value\":1,\"width\":64}}]},"
        "{\"Var\":{\"name\":\"a\",\"width\":64}}"
        "]}";
    gdp_bv_result_t r_trap;
    ok = gdp_bridge_prove_bv(bridge, &a, "u64_checked_add_trap", trapping_cmp,
                             true, 0, &r_trap, err, sizeof(err));
    CHECK(ok, "prove_bv(u64_trap): RPC succeeded");
    CHECK(r_trap.verdict == GDP_VERDICT_REFUTED && !r_trap.proven && r_trap.trapped,
          "prove_bv(u64_trap): refuted with trapped == true");
    CHECK(r_trap.counterexample_json != NULL &&
          strstr(r_trap.counterexample_json, "18446744073709551615") != NULL &&
          r_trap.reason != NULL,
          "prove_bv(u64_trap): concrete UINT64_MAX counterexample & reason populated");

    printf("[10] prove_bv(64-bit): safe_add PROVEN (%zu clauses, %zu RUP steps), "
           "bitwise PROVEN, no_ovf REFUTED, trap REFUTED (trapped=%d, cex=%s)\n",
           r_safe.clauses, r_safe.rup_steps, r_trap.trapped ? 1 : 0,
           r_trap.counterexample_json ? r_trap.counterexample_json : "(none)");
    gdp_arena_destroy(&a);
}

/* =========================================================================
 * 11. Stateless Decision Proving (`gdp_fun_builder_t` + choice + div/mod + Option)
 * ========================================================================= */
static void test_prove_decision_fun_and_choices(gdp_bridge_t *bridge) {
    gdp_arena_t a;
    gdp_arena_init_heap(&a, 8u * 1024u * 1024u);
    char err[512];

    /* 11A. Pure function with DirectFn div/mod + GdpChoice-style domain */
    gdp_fun_builder_t fb;
    gdp_fb_init(&fb, &a, "bucket_router");
    CHECK(gdp_fb_add_param(&fb, "x"), "fb: add param x");
    CHECK(gdp_fb_add_choice_param(&fb, "tier", 3u), "fb: add choice param tier (3 variants)");
    const gdp_e_t *x = gdp_e_var(&a, "x");
    const gdp_e_t *q = gdp_fb_div(&fb, x, 4u);
    const gdp_e_t *r = gdp_fb_mod(&fb, x, 4u);
    CHECK(q != NULL && r != NULL, "fb: div/mod DirectFn terms constructed");
    CHECK(gdp_fb_add_return(&fb, "q", q), "fb: add return q");
    CHECK(gdp_fb_add_return(&fb, "r", r), "fb: add return r");
    const gdp_e_t *bonus = gdp_e_if(&a, gdp_c_is_choice(&a, "tier", 2u),
                                    gdp_e_const(&a, 10u), gdp_e_const(&a, 0u));
    CHECK(gdp_fb_add_return(&fb, "bonus", bonus), "fb: add return bonus");

    CHECK(gdp_fb_add_law(&fb, "reconstruct",
                         gdp_c_eq(&a, gdp_e_add(&a, gdp_e_mul(&a, 4u, gdp_e_var(&a, "q")),
                                                gdp_e_var(&a, "r")), x)),
          "fb: add law reconstruct");
    CHECK(gdp_fb_add_law(&fb, "rem_bounded",
                         gdp_c_in_range(&a, gdp_e_var(&a, "r"), 0u, 3u)),
          "fb: add law rem_bounded");
    CHECK(gdp_fb_add_law(&fb, "tier2_gets_bonus",
                         gdp_c_iff(&a, gdp_c_is_choice(&a, "tier", 2u),
                                   gdp_c_eq(&a, gdp_e_var(&a, "bonus"), gdp_e_const(&a, 10u)))),
          "fb: add law tier2_gets_bonus");

    gdp_prove_result_t res;
    bool ok = gdp_bridge_prove_decision(bridge, &a, &fb, 0, &res, err, sizeof(err));
    CHECK(ok, "prove_decision(divmod+choice): RPC + local kernel verify succeeded");
    CHECK(res.verdict == GDP_VERDICT_PROVEN && gdp_proof_is_valid(&res.proof),
          "prove_decision(divmod+choice): PROVEN and sealed by pure-C23 kernel");

    /* 11B. Stateless flag/input decision with Choice + Bool + Option<Nat> */
    gdp_fun_builder_t gate;
    gdp_fb_init(&gate, &a, "policy_gate");
    CHECK(gdp_fb_add_choice_input(&gate, "role", 3u), "gate: add choice input role");
    CHECK(gdp_fb_add_bool_input(&gate, "mfa"), "gate: add bool input mfa");
    CHECK(gdp_fb_add_option_input(&gate, "override_id"), "gate: add option input override_id");
    const gdp_c_t *allow_terms[2] = {
        gdp_c_is_choice(&a, "role", 2u),
        gdp_c_eq(&a, gdp_e_var(&a, "mfa"), gdp_e_const(&a, 1u))
    };
    CHECK(gdp_fb_add_flag(&gate, "allow", gdp_c_and(&a, allow_terms, 2u)), "gate: add flag allow");
    CHECK(gdp_fb_add_flag(&gate, "has_override", gdp_c_is_some(&a, "override_id")), "gate: add flag has_override");
    CHECK(gdp_fb_add_law(&gate, "allow_requires_admin",
                         gdp_c_implies(&a, gdp_c_flag(&a, "allow"), gdp_c_is_choice(&a, "role", 2u))),
          "gate: add law allow_requires_admin");
    CHECK(gdp_fb_add_law(&gate, "override_exclusive",
                         gdp_c_iff(&a, gdp_c_flag(&a, "has_override"),
                                   gdp_c_not(&a, gdp_c_is_none(&a, "override_id")))),
          "gate: add law override_exclusive");

    gdp_prove_result_t gate_res;
    ok = gdp_bridge_prove_decision(bridge, &a, &gate, 0, &gate_res, err, sizeof(err));
    CHECK(ok && gate_res.verdict == GDP_VERDICT_PROVEN && gdp_proof_is_valid(&gate_res.proof),
          "prove_decision(choice+bool+option flags): PROVEN & kernel-sealed");

    /* 11C. Refuted decision MUST return REFUTED with unsealed proof & witness */
    gdp_fun_builder_t bad;
    gdp_fb_init(&bad, &a, "bad_mod");
    gdp_fb_add_param(&bad, "x");
    gdp_fb_add_return(&bad, "r", gdp_fb_mod(&bad, x, 4u));
    gdp_fb_add_law(&bad, "impossible_rem_lt_3",
                   gdp_c_lt(&a, gdp_e_var(&a, "r"), gdp_e_const(&a, 3u)));
    gdp_prove_result_t bad_res;
    ok = gdp_bridge_prove_decision(bridge, &a, &bad, 0, &bad_res, err, sizeof(err));
    CHECK(ok && bad_res.verdict == GDP_VERDICT_REFUTED && !gdp_proof_is_valid(&bad_res.proof),
          "prove_decision(refuted): REFUTED and proof remains unsealed");
    CHECK(bad_res.witness_json != NULL, "prove_decision(refuted): witness populated");

    printf("[11] prove_decision: div/mod+choice PROVEN (goals=%u), flags+option PROVEN (goals=%u), refuted OK\n",
           res.proof.goal_count, gate_res.proof.goal_count);
    gdp_arena_destroy(&a);
}

/* =========================================================================
 * 12. Stateful Maps, Sums & Div/Mod (`gdp_rb_add_map`, `gdp_rb_add_map_sum`, `gdp_rb_div`)
 * ========================================================================= */
static void test_maps_sums_and_divmod_stateful(gdp_bridge_t *bridge) {
    gdp_arena_t a;
    gdp_arena_init_heap(&a, 8u * 1024u * 1024u);
    char err[512];

    /* 12A. Stateful map + map sum bounded by cap */
    gdp_rule_builder_t ledger;
    gdp_rb_init(&ledger, &a, "map_ledger");
    CHECK(gdp_rb_add_param(&ledger, "cap"), "ledger: add param cap");
    CHECK(gdp_rb_add_input(&ledger, "acct"), "ledger: add input acct");
    CHECK(gdp_rb_add_input(&ledger, "amt"), "ledger: add input amt");
    CHECK(gdp_rb_add_map(&ledger, "bal", 0u), "ledger: add map bal");
    CHECK(gdp_rb_add_map_sum(&ledger, "total", "bal"), "ledger: add map sum total");

    const gdp_e_t *cap = gdp_e_var(&a, "cap");
    const gdp_e_t *acct = gdp_e_var(&a, "acct");
    const gdp_e_t *amt = gdp_e_var(&a, "amt");
    const gdp_e_t *total = gdp_e_var(&a, "total");
    const gdp_e_t *cur = gdp_e_get(&a, "bal", acct);

    CHECK(gdp_rb_add_flag(&ledger, "ok", gdp_c_le(&a, gdp_e_add(&a, total, amt), cap)),
          "ledger: add flag ok");
    CHECK(gdp_rb_set_map_step_point(&ledger, "bal", acct,
                                    gdp_e_if(&a, gdp_c_flag(&a, "ok"),
                                             gdp_e_add(&a, cur, amt), cur)),
          "ledger: set map step point");
    CHECK(gdp_rb_add_law(&ledger, "total_under_cap", gdp_c_le(&a, total, cap)),
          "ledger: add law total_under_cap");

    gdp_prove_result_t lres;
    bool ok = gdp_bridge_prove_rule_detailed(bridge, &a, &ledger, false, 0, &lres, err, sizeof(err));
    CHECK(ok && lres.verdict == GDP_VERDICT_PROVEN && gdp_proof_is_valid(&lres.proof),
          "stateful map+sum: PROVEN and kernel-sealed");

    /* 12B. Stateful rule with DirectFn mod via prove_and_verify_rule (direct JSON builder) */
    gdp_rule_builder_t ring;
    gdp_rb_init(&ring, &a, "ring_cursor");
    gdp_rb_add_state(&ring, "pos", gdp_e_const(&a, 0u),
                     gdp_rb_mod(&ring, gdp_e_add(&a, gdp_e_var(&a, "pos"), gdp_e_const(&a, 1u)), 8u));
    gdp_rb_add_law(&ring, "pos_in_ring", gdp_c_lt(&a, gdp_e_var(&a, "pos"), gdp_e_const(&a, 8u)));

    gdp_proof_t ring_proof;
    ok = gdp_bridge_prove_and_verify_rule(bridge, &ring, &ring_proof, err, sizeof(err));
    CHECK(ok && gdp_proof_is_valid(&ring_proof),
          "stateful ring_cursor with mod 8: PROVEN and kernel-sealed");

    printf("[12] stateful maps+sums PROVEN (goals=%u), stateful mod-8 ring PROVEN (goals=%u)\n",
           lres.proof.goal_count, ring_proof.goal_count);
    gdp_arena_destroy(&a);
}

/* =========================================================================
 * 13. Loop Termination/Invariant Proving & Structural Fold Proving
 * ========================================================================= */
static void test_prove_loop_and_fold(gdp_bridge_t *bridge) {
    gdp_arena_t a;
    gdp_arena_init_heap(&a, 8u * 1024u * 1024u);
    char err[512];

    /* 13A. Loop: i = n, acc = 0; while (i > 0) { i = i - 1; acc = acc + 1; } => i + acc == n */
    const char *lp_params[1] = { "n" };
    gdp_rb_kv_e_t lp_init[2] = {
        { "i", gdp_e_var(&a, "n") },
        { "acc", gdp_e_const(&a, 0u) }
    };
    gdp_rb_kv_e_t lp_body[2] = {
        { "i", gdp_e_sub(&a, gdp_e_var(&a, "i"), gdp_e_const(&a, 1u)) },
        { "acc", gdp_e_add(&a, gdp_e_var(&a, "acc"), gdp_e_const(&a, 1u)) }
    };
    gdp_rb_kv_c_t lp_laws[1] = {
        { "conserved", gdp_c_eq(&a, gdp_e_add(&a, gdp_e_var(&a, "i"), gdp_e_var(&a, "acc")),
                                gdp_e_var(&a, "n")) }
    };
    gdp_loop_spec_t lp = {
        .name = "countdown_acc",
        .params = lp_params,
        .n_params = 1u,
        .inputs = NULL,
        .n_inputs = 0u,
        .init_state = lp_init,
        .n_init_state = 2u,
        .while_cond = gdp_c_gt(&a, gdp_e_var(&a, "i"), gdp_e_const(&a, 0u)),
        .body = lp_body,
        .n_body = 2u,
        .pre = NULL,
        .assume = NULL,
        .laws = lp_laws,
        .n_laws = 1u,
        .rank = NULL, /* auto-synthesize ranking function */
        .n_rank = 0u
    };

    gdp_prove_result_t lp_res;
    bool ok = gdp_bridge_prove_loop(bridge, &a, &lp, 0, &lp_res, err, sizeof(err));
    CHECK(ok && lp_res.verdict == GDP_VERDICT_PROVEN && gdp_proof_is_valid(&lp_res.proof),
          "prove_loop(countdown_acc): PROVEN and kernel-sealed");

    /* 13B. Fold: tree size >= 1 */
    gdp_rb_kv_e_t f_leaf[1] = { { "s", gdp_e_const(&a, 1u) } };
    gdp_rb_kv_e_t f_node[1] = {
        { "s", gdp_e_add(&a, gdp_e_add(&a, gdp_e_var(&a, "l_s"), gdp_e_var(&a, "r_s")),
                         gdp_e_const(&a, 1u)) }
    };
    gdp_rb_kv_c_t f_laws[1] = {
        { "pos", gdp_c_ge(&a, gdp_e_var(&a, "s"), gdp_e_const(&a, 1u)) }
    };
    gdp_fold_spec_t fs = {
        .name = "tree_size",
        .params = NULL,
        .n_params = 0u,
        .inputs = NULL,
        .n_inputs = 0u,
        .leaf = f_leaf,
        .n_leaf = 1u,
        .node = f_node,
        .n_node = 1u,
        .pre = NULL,
        .assume = NULL,
        .laws = f_laws,
        .n_laws = 1u
    };

    gdp_prove_result_t f_res;
    ok = gdp_bridge_prove_fold(bridge, &a, &fs, 0, &f_res, err, sizeof(err));
    CHECK(ok && f_res.verdict == GDP_VERDICT_PROVEN && gdp_proof_is_valid(&f_res.proof),
          "prove_fold(tree_size): PROVEN and kernel-sealed");

    printf("[13] prove_loop PROVEN (goals=%u), prove_fold PROVEN (goals=%u)\n",
           lp_res.proof.goal_count, f_res.proof.goal_count);
    gdp_arena_destroy(&a);
}

/* =========================================================================
 * 14. Standalone C23 Emission (`emit_c`) + Tuple/Projection & Condition Helpers
 * ========================================================================= */
static void test_emit_c_and_tuples(gdp_bridge_t *bridge) {
    gdp_arena_t a;
    gdp_arena_init_heap(&a, 8u * 1024u * 1024u);
    char err[512];

    gdp_rule_builder_t rb;
    gdp_rb_init(&rb, &a, "emit_budget");
    gdp_rb_add_upto_param(&rb, "cap", 1000u);
    gdp_rb_add_input(&rb, "amt");
    const gdp_e_t *used = gdp_e_var(&a, "used");
    const gdp_e_t *amt = gdp_e_var(&a, "amt");
    const gdp_e_t *cap = gdp_e_var(&a, "cap");
    gdp_rb_add_flag(&rb, "ok", gdp_c_le(&a, gdp_e_add(&a, used, amt), cap));
    gdp_rb_add_state(&rb, "used", gdp_e_const(&a, 0u),
                     gdp_e_if(&a, gdp_c_flag(&a, "ok"), gdp_e_add(&a, used, amt), used));
    gdp_rb_add_law(&rb, "under_cap", gdp_c_le(&a, used, cap));

    /* Emit proven C23 code */
    gdp_emit_c_opts_t opts = {
        .prefix = "c_sdk_budget",
        .map_capacity = 32u,
        .all_proven = true,
        .allow_unproven = false,
        ._pad = {0}
    };
    gdp_emit_c_result_t eres;
    bool ok = gdp_bridge_emit_c(bridge, &a, &rb, &opts, &eres, err, sizeof(err));
    CHECK(ok && eres.all_proven && eres.source != NULL && eres.digest != NULL,
          "emit_c(proven): generated C23 source + digest");
    CHECK(eres.source != NULL && strstr(eres.source, "c_sdk_budget_step") != NULL,
          "emit_c(proven): source contains prefixed step function");

    /* Unproven emit_c MUST be refused when allow_unproven == false */
    gdp_emit_c_opts_t bad_opts = {
        .prefix = "c_sdk_unproven",
        .map_capacity = 0u,
        .all_proven = false,
        .allow_unproven = false,
        ._pad = {0}
    };
    gdp_emit_c_result_t bad_eres;
    bool bad_ok = gdp_bridge_emit_c(bridge, &a, &rb, &bad_opts, &bad_eres, err, sizeof(err));
    CHECK(!bad_ok, "emit_c(unproven): refused fail-closed");

    /* Tuple / projection AST construction + helper sanity */
    const gdp_e_t *pair = gdp_e_tup(&a, gdp_e_var(&a, "x"), gdp_e_const(&a, 7u));
    const gdp_e_t *p0 = gdp_e_proj(&a, 0u, pair);
    const gdp_e_t *p1 = gdp_e_proj(&a, 1u, pair);
    CHECK(pair != NULL && pair->op == GDP_E_TUP &&
          p0 != NULL && p0->op == GDP_E_PROJ && p0->val == 0u &&
          p1 != NULL && p1->op == GDP_E_PROJ && p1->val == 1u &&
          gdp_e_proj(&a, 2u, pair) == NULL,
          "gdp_e_tup/gdp_e_proj: AST construction and bounds check");
    CHECK(gdp_c_ne(&a, gdp_e_var(&a, "x"), gdp_e_const(&a, 0u)) != NULL,
          "gdp_c_ne: constructed cleanly");

    printf("[14] emit_c: generated %zu bytes (prefix=%s, digest=%.16s...), unproven refused OK\n",
           eres.source ? strlen(eres.source) : 0u,
           eres.prefix ? eres.prefix : "(null)",
           eres.digest ? eres.digest : "(null)");

    /* 15. Lean 4.37.1 proof-replay emission + statement-pinned handoff emission from C23! */
    gdp_proof_t lean_proof;
    gdp_emit_lean_result_t lean_res;
    ok = gdp_bridge_prove_and_emit_lean(bridge, &a, &rb, "CSdkBudgetLean", 0,
                                        &lean_proof, &lean_res, err, sizeof(err));
    CHECK(ok && gdp_proof_is_valid(&lean_proof) && lean_res.all_proven && lean_res.goal_count >= 2u,
          "prove_and_emit_lean: kernel-sealed proof + Lean 4 replay source emitted");
    CHECK(lean_res.source != NULL &&
          strstr(lean_res.source, "import Kernel") != NULL &&
          strstr(lean_res.source, "by decide +kernel") != NULL &&
          strstr(lean_res.source, "namespace CSdkBudgetLean") != NULL,
          "prove_and_emit_lean: Lean 4 source contains Kernel import + decide +kernel");

    const char *handoff_machine =
        "{\"name\":\"fee_m\",\"params\":[],\"inputs\":[],\"state\":{},\"step\":{},"
        "\"fns\":{\"fee\":{\"js\":\"(x) => Math.floor(x / 10)\",\"lean\":\"fun x => x / 10\",\"arity\":1}},"
        "\"facts\":[{\"name\":\"fee_le_x\",\"forall\":\"x\",\"holds\":{\"op\":\"<=\","
        "\"a\":{\"op\":\"get\",\"map\":\"fee\",\"key\":{\"op\":\"var\",\"name\":\"x\"}},"
        "\"b\":{\"op\":\"var\",\"name\":\"x\"}}}]}";
    gdp_lean_handoff_result_t hres;
    ok = gdp_bridge_emit_lean_handoff(bridge, &a, handoff_machine, strlen(handoff_machine),
                                      "c_fee_handoff", NULL, &hres, err, sizeof(err));
    CHECK(ok && hres.schema != NULL && strcmp(hres.schema, "gdp-wired/lean-handoff/v1") == 0,
          "emit_lean_handoff: generated statement-pinned Lean 4 handoff bundle");
    CHECK(hres.spec_lean != NULL && strstr(hres.spec_lean, "GdpHandoffSpec") != NULL &&
          hres.verifier_lean != NULL && strstr(hres.verifier_lean, "#print axioms") != NULL &&
          hres.comparator_json != NULL && strstr(hres.comparator_json, "\"challenge_module\"") != NULL,
          "emit_lean_handoff: Spec.lean, Verifier.lean, and comparator.json populated");

    printf("[15] emit_lean: generated %zu bytes (%zu goals, digest=%.16s...); handoff Spec.lean=%zu bytes\n",
           lean_res.source ? strlen(lean_res.source) : 0u,
           lean_res.goal_count,
           lean_res.digest ? lean_res.digest : "(null)",
           hres.spec_lean ? strlen(hres.spec_lean) : 0u);
    gdp_arena_destroy(&a);
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "usage: %s <path-to-libgdp_wired_ffi.so>\n", argv[0]);
        return 2;
    }

    char err[512];
    gdp_bridge_t *bridge = gdp_bridge_open_dlopen(argv[1], err, sizeof(err));
    if (!bridge) {
        fprintf(stderr, "FAIL: gdp_bridge_open_dlopen(%s) failed: %s\n", argv[1], err);
        return 1;
    }

    test_multi_rule_conflicts(bridge);
    test_prove_refute_synth_closed_loop(bridge);
    test_audit_rule(bridge);
    test_diff_and_migration(bridge);
    test_infer_laws(bridge);
    test_step_laws(bridge);
    test_k_induction(bridge);
    test_liveness(bridge);
    test_bounds_of(bridge);
    test_prove_bv(bridge);
    test_prove_decision_fun_and_choices(bridge);
    test_maps_sums_and_divmod_stateful(bridge);
    test_prove_loop_and_fold(bridge);
    test_emit_c_and_tuples(bridge);

    gdp_bridge_close(bridge);
    printf("test_sdk_workflows: %d passed, %d failed\n", g_pass, g_fail);
    return g_fail == 0 ? 0 : 1;
}

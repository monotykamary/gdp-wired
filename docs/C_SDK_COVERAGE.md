# Native ISO C23 Stateful-Rule Workflow SDK Coverage

`gdp-wired` exposes the full stateful-rule verification lifecycle natively from ISO C23 via [`c/include/gdp_wired.h`](../c/include/gdp_wired.h) and [`c/src/gdp_wired_ffi_bridge.c`](../c/src/gdp_wired_ffi_bridge.c), backed by the zero-dependency C23 trusted kernel [`c/src/gdp_wired_kernel.c`](../c/src/gdp_wired_kernel.c) and the 3-symbol Rust C-ABI (`gdp_wired_alloc` / `gdp_wired_free` / `gdp_wired_call` in `libgdp_wired_ffi.{so,dylib}`) or a pure-static POSIX CLI fallback (`-DGDP_WIRED_NO_DLOPEN`).

Every struct is ordered largest-alignment-first so the entire SDK compiles with **zero warnings** under `-Wall -Wextra -Werror` (including FTLC's `-Wpadding`) across **FTLC (`0.5.9+`, `-std=c23`)**, **Clang (`-std=c23`)**, **GCC (`-std=c23` / `-std=c2x`)**, and **C++23** (`extern "C"`).

---

## Trust Model: Zero-Solver-Trust & Zero-Transport-Trust

```mermaid
flowchart LR
    C23["C23 Application<br/>gdp_rule_builder_t"] -->|"JSON RPC over 3-symbol C-ABI<br/>or mkstemp + fork/execvp CLI"| FFI["Untrusted Engine<br/>libgdp_wired_ffi.so / CLI"]
    FFI -->|"Interchange cert (laws/goals/dagGoals/qgoals)<br/>or lowered goals (stepLaws/kInduction/liveness)"| K["Pure ISO C23 Trusted Kernel<br/>gdp_wired_kernel.c"]
    K -->|"Rejects tampered / missing /<br/>mismatched certs (fail-closed)"| ERR["GDP_VERDICT_ERROR<br/>unsealed proof (invalid)"]
    K -->|"gdp_seal_interchange_proof()"| SEAL["Sealed gdp_proof_t<br/>(anti-forgery _seal + SHA-256)"]
    SEAL --> SH["gdp_policy_shield_t"]
```

1. **Direct C23 kernel verification (`laws`, `goals`, `dagGoals`, `qgoals`):** `gdp_bridge_prove_and_verify_rule`, `gdp_bridge_prove_rule_detailed`, `gdp_bridge_infer_laws`, and `gdp_bridge_verify_document` never trust `"proven": true` or `"accepted": true` from the bridge. Returned `laws` certificates are checked for machine-name and law-list match and re-verified directly inside `gdp_wired_kernel.c` (`gdp_seal_interchange_proof`) before setting `GDP_VERDICT_PROVEN` and sealing `gdp_proof_t`.
2. **Higher-level Interchange certificates (`stepLaws`, `kInduction`, `liveness`):** `gdp_bridge_prove_step_laws`, `gdp_bridge_prove_k_induction`, `gdp_bridge_prove_liveness`, and `gdp_bridge_verify_document` lower higher-level certificates via `goals_of`, check that the lowered `goals`/`qgoals` document is non-empty and covers the expected claim name, and locally re-verify every extracted goal and proof tree inside `gdp_wired_kernel.c` before sealing `gdp_proof_t`. Tampered certificates fail closed (`!gdp_proof_is_valid(&proof)`).
3. **64-bit Bitvector RUP safety (`gdp_bridge_prove_bv`):** Validates `bv_cond_json` strictly while forwarding raw bytes verbatim and extracting raw JSON result/counterexample slices so full 64-bit unsigned constants up to `UINT64_MAX` (`18446744073709551615`) never lose precision through `double` conversion. Verifies structural RUP completion (`steps` non-empty, culminating in empty clause `Add([])`) and never forges a `gdp_proof_t`.
4. **Collision-safe, shell-free CLI fallback (`-DGDP_WIRED_NO_DLOPEN`):** `gdp_bridge_open_cli` + `gdp_bridge_raw_call` allocate unique `0600` temp files atomically via POSIX `mkstemp()`, wire `STDIN_FILENO`/`STDOUT_FILENO` directly via `fork()` + `dup2()` + `execvp()` (zero `/bin/sh` shell invocation), reject shell metacharacters defensively, and `unlink()` both temporary files on every exit path.

---

## Complete C23 Workflow API Reference

### Additive Rule Builder & AST Helpers

| Function | Purpose |
|---|---|
| `gdp_rb_add_step_law(rb, name, then_cond)` | Adds an unconditional 1-step transition law (`StepLaw`) to `gdp_rule_builder_t`. |
| `gdp_rb_add_step_law_when(rb, name, when_cond, then_cond, steps)` | Adds a guarded 1-step or k-step `StepLaw` with optional trigger `when_cond`. |
| `gdp_rb_conjoin_pre(rb, cond)` / `gdp_rb_conjoin_assume(rb, cond)` | Composes additional precondition / step-assumption conjuncts cleanly. |
| `gdp_rb_add_{upto,bool,choice,option}_{param,input}` | Typed/bounded domain builders matching Rust `UpTo<N>`, `Bool`, `GdpChoice`, `Option<Nat>`. |
| `gdp_rb_div(rb, expr, d)` / `gdp_rb_mod(rb, expr, d)` / `gdp_rb_const_fn(...)` | Registers deduplicated `DirectFn` integer division, modulo, and constant functions in `machine.fns`. |
| `gdp_rb_add_map` / `gdp_rb_set_map_step_{point,each}` / `gdp_rb_add_input_map` | Keyed state maps, point/universal map updates, and input maps. |
| `gdp_rb_add_sum` / `gdp_rb_add_map_sum` / `gdp_rb_add_count` | Aggregates (`sums` and `counts`) over keyed state maps. |
| `gdp_fb_init` / `gdp_fb_add_{param,input,return,flag,law}` / `gdp_fb_{div,mod}` | Stateless function & decision builder (`gdp_fun_builder_t`, C23 parity with Rust `gdp_fun!`). |
| `gdp_e_tup(a, lhs, rhs)` / `gdp_e_proj(a, k, expr)` / `gdp_e_next(a, expr)` | Tuple pairing/projection and primed post-step expressions (`used` -> `used'`). |
| `gdp_c_{gt,ge,ne,implies,iff,in_range,is_choice,is_some,is_none,true,false}` | Rich condition constructors for comparisons, implications, ranges, choices, and `Option<Nat>`. |
| `gdp_c_from_json(arena, json, len, err, cap)` | Parses IR condition JSON (e.g. `guard_json` from `gdp_bridge_synthesize_guard`) back into a `const gdp_c_t *`. |

### Workflow Bridge Functions

| Workflow | Function | Key Output Fields |
|---|---|---|
| **Multi-rule conflicts** | `gdp_bridge_check_conflicts(bridge, arena, entries, n_entries, compare_flags, n_compare_flags, &report, err, cap)` | `ok`, `conflict_free`, `proven_conflict_free`, `checked`, `conflicts[i]` (`kind`, `rule_a`, `rule_b`, `summary`, `witness_json`), `raw_json` |
| **Detailed proving & refutation** | `gdp_bridge_prove_rule_detailed(bridge, arena, rb, allow_infer, budget, &res, err, cap)` | `verdict` (`PROVEN`/`REFUTED`/`UNKNOWN`/`ERROR`), kernel-sealed `proof`, `failing_goal`, `why`, `witness_json`, minimized `counterexample_json`, `n_inferred_laws`, `raw_json` |
| **Counterexample search** | `gdp_bridge_search_counterexample(bridge, arena, rb, law_index, max_steps, max_runs, minimize, &found, &cex_json, err, cap)` | `found`, minimized concrete run `cex_json` (`params`, `trace`, `final_state`) |
| **Invariant inference** | `gdp_bridge_infer_laws(bridge, arena, rb, budget, &res, &inferred_texts, &n_inferred, err, cap)` | Kernel-sealed `res.proof`, `inferred_texts[]`, `n_inferred` |
| **Guard synthesis** | `gdp_bridge_synthesize_guard(bridge, arena, rb, flag_name, reads, n_reads, check_weakest, budget, &res, err, cap)` | `proven`, `checked`, `weakest`, `guard_source`, `guard_json`, `repaired_machine_json`, `tight_witness_json`, `why`, `raw_json` |
| **Rule hygiene audit** | `gdp_bridge_audit_rule(bridge, arena, rb, budget, &report, err, cap)` | `clean`, `pre_unsatisfiable`, `assume_unsatisfiable`, `dead_flags[]`, `always_true_flags[]`, `vacuous_step_laws[]`, `shadowed_arms[]`, `summary`, `raw_json` |
| **Semantic diff** | `gdp_bridge_diff_rules(bridge, arena, old_rb, new_rb, flag_old, flag_new, state_map, n_state_map, budget, &res, err, cap)` | `classification` (`EQUIVALENT`, `STRICTLY_TIGHTER`, `STRICTLY_LOOSER`, `INCOMPARABLE`, `UNKNOWN`), `newly_allowed`, `newly_denied` (with concrete `witness_json`), `raw_json` |
| **Migration proving** | `gdp_bridge_prove_migration(bridge, arena, v1_rb, v2_rb, migrate_map, n_migrate, preserves_cond, budget, &res, err, cap)` | `proven`, `checked`, `v1_ok`, `transfer_ok`, `v2_from_any_ok`, `why`, `witness_json`, `raw_json` |
| **Step laws** | `gdp_bridge_prove_step_laws(bridge, arena, rb, budget, &res, err, cap)` | `verdict`, kernel-sealed `proof` (lowered & locally re-verified), `failing_goal`, `witness_json`, `raw_json` |
| **k-Induction** | `gdp_bridge_prove_k_induction(bridge, arena, rb, target_law_index, max_k, &used_k, budget, &res, err, cap)` | `verdict`, `used_k`, kernel-sealed `proof` (lowered & locally re-verified), `raw_json` |
| **Liveness** | `gdp_bridge_prove_liveness(bridge, arena, rb, &live_spec, budget, &res, err, cap)` | `verdict`, kernel-sealed `proof` (lowered & locally re-verified), `raw_json` |
| **Extremal linear bounds** | `gdp_bridge_bounds_of(bridge, arena, rb, target, basis_params, n_basis, dir, budget, &report, err, cap)` | `upper` / `lower` (`present`, `text`, `coefs[]`, `constant`, `proven`, `checked`, `tight`, `tight_witness_json`), `raw_json` |
| **64-bit BV RUP safety** | `gdp_bridge_prove_bv(bridge, arena, name, bv_cond_json, check_traps, budget, &res, err, cap)` | `verdict`, `proven`, `checked`, `trapped`, `clauses`, `rup_steps`, `reason`, exact-`u64` `counterexample_json`, `raw_json` |
| **Stateless decision proving** | `gdp_bridge_prove_decision(bridge, arena, &fb, budget, &res, err, cap)` | `verdict`, kernel-sealed `proof` (`goals` direct or `laws`/`stepLaws` lowered & locally re-verified), `witness_json`, `raw_json` |
| **Loop termination & invariants** | `gdp_bridge_prove_loop(bridge, arena, &loop_spec, budget, &res, err, cap)` | `verdict`, kernel-sealed `proof` (with optional auto-synthesized rank, lowered & locally re-verified), `raw_json` |
| **Structural fold proving** | `gdp_bridge_prove_fold(bridge, arena, &fold_spec, budget, &res, err, cap)` | `verdict`, kernel-sealed `proof` (lowered & locally re-verified), `raw_json` |
| **Standalone C23 emission** | `gdp_bridge_emit_c(bridge, arena, &rb, &opts, &res, err, cap)` | `source`, `digest`, `prefix`, `macro_prefix`, `all_proven`, `raw_json` (refuses unproven unless `allow_unproven`) |
| **Lean 4 proof-replay emission** | `gdp_bridge_emit_lean` / `gdp_bridge_prove_and_emit_lean` | Kernel-sealed `proof`, standalone Lean 4 `source` (`decide +kernel`), `module_name`, `goal_count`, `digest` |
| **Lean 4 statement-pinned handoff** | `gdp_bridge_emit_lean_handoff` | `spec_lean`, `proof_stub_lean`, `verifier_lean`, `challenge_lean`, `comparator_json`, SHA-256 digests |

---

## Usage Examples

### 1. Closed Loop: Refute -> Counterexample -> Synthesize Guard -> Prove & Seal

```c
#include "gdp_wired.h"
#include <stdio.h>
#include <string.h>

void budget_repair_loop(gdp_bridge_t *bridge) {
    gdp_arena_t a;
    gdp_arena_init_heap(&a, 8u * 1024u * 1024u);
    char err[512];

    const gdp_e_t *used = gdp_e_var(&a, "used");
    const gdp_e_t *amt  = gdp_e_var(&a, "amt");
    const gdp_e_t *cap  = gdp_e_var(&a, "cap");

    /* 1. Draft buggy rule with unguarded `ok = true` */
    gdp_rule_builder_t buggy;
    gdp_rb_init(&buggy, &a, "budget");
    gdp_rb_add_param(&buggy, "cap");
    gdp_rb_add_input(&buggy, "amt");
    gdp_rb_add_flag(&buggy, "ok", gdp_c_true(&a));
    gdp_rb_add_state(&buggy, "used", gdp_e_const(&a, 0),
                     gdp_e_if(&a, gdp_c_flag(&a, "ok"), gdp_e_add(&a, used, amt), used));
    gdp_rb_add_law(&buggy, "never_exceeds_cap", gdp_c_le(&a, used, cap));

    /* 2. Prove -> GDP_VERDICT_REFUTED with minimized counterexample trace */
    gdp_prove_result_t ref_res;
    gdp_bridge_prove_rule_detailed(bridge, &a, &buggy, false, 0, &ref_res, err, sizeof(err));
    printf("Refuted goal=%s cex=%s\n", ref_res.failing_goal, ref_res.counterexample_json);

    /* 3. Synthesize weakest sufficient guard over {used, amt, cap} */
    const char *reads[] = {"used", "amt", "cap"};
    gdp_synth_guard_result_t synth;
    gdp_bridge_synthesize_guard(bridge, &a, &buggy, "ok", reads, 3, true, 0, &synth, err, sizeof(err));
    printf("Synthesized guard: %s (weakest=%d)\n", synth.guard_source, synth.weakest);

    /* 4. Rebuild rule from synthesized guard JSON & prove with C23 kernel verification */
    const gdp_c_t *guard_c = gdp_c_from_json(&a, synth.guard_json, strlen(synth.guard_json), err, sizeof(err));
    gdp_rule_builder_t repaired;
    gdp_rb_init(&repaired, &a, "budget_repaired");
    gdp_rb_add_param(&repaired, "cap");
    gdp_rb_add_input(&repaired, "amt");
    gdp_rb_add_flag(&repaired, "ok", guard_c);
    gdp_rb_add_state(&repaired, "used", gdp_e_const(&a, 0),
                     gdp_e_if(&a, gdp_c_flag(&a, "ok"), gdp_e_add(&a, used, amt), used));
    gdp_rb_add_law(&repaired, "never_exceeds_cap", gdp_c_le(&a, used, cap));

    gdp_prove_result_t prov_res;
    gdp_bridge_prove_rule_detailed(bridge, &a, &repaired, false, 0, &prov_res, err, sizeof(err));
    /* prov_res.verdict == GDP_VERDICT_PROVEN && gdp_proof_is_valid(&prov_res.proof) */
    gdp_arena_destroy(&a);
}
```

### 2. Multi-Rule Conflict Detection with Shared-State Bindings

```c
gdp_rb_binding_t rogue_binds[] = {{"local_used", "used"}};
gdp_rule_entry_t entries[] = {
    {"global_budget", &budget_rb, NULL, 0},
    {"rogue_spender", &rogue_rb, rogue_binds, 1},
};
gdp_conflict_report_t report;
if (gdp_bridge_check_conflicts(bridge, &a, entries, 2, NULL, 0, &report, err, sizeof(err))) {
    if (!report.conflict_free) {
        for (size_t i = 0; i < report.n_conflicts; i++) {
            printf("[%s] %s vs %s: %s\n",
                   report.conflicts[i].kind,
                   report.conflicts[i].rule_a,
                   report.conflicts[i].rule_b,
                   report.conflicts[i].summary);
        }
    }
}
```

### 3. Step Laws, k-Induction, Liveness, Bounds & 64-Bit BV Safety

```c
/* Step law: monotonic spend (used <= used') */
gdp_rb_add_step_law(&budget_rb, "monotonic", gdp_c_le(&a, used, gdp_e_next(&a, used)));
gdp_bridge_prove_step_laws(bridge, &a, &budget_rb, 0, &step_res, err, sizeof(err));

/* k-Induction: target law at index 0 up to k = 4 */
size_t used_k = 0;
gdp_bridge_prove_k_induction(bridge, &a, &toggle_rb, 0, 4, &used_k, 0, &k_res, err, sizeof(err));

/* Liveness: countdown reaches 0 under helpful input d = 1 */
const gdp_e_t *ranks[] = {cnt};
gdp_rb_kv_e_t req[] = {{"d", gdp_e_const(&a, 1)}};
gdp_liveness_spec_t live = {
    .name = "reaches_zero",
    .from = gdp_c_le(&a, gdp_e_const(&a, 0), cnt),
    .to   = gdp_c_eq(&a, cnt, gdp_e_const(&a, 0)),
    .rank = ranks, .n_rank = 1,
    .request = req, .n_request = 1,
};
gdp_bridge_prove_liveness(bridge, &a, &cd_rb, &live, 0, &live_res, err, sizeof(err));

/* Extremal linear upper bound over basis params {b, m} */
const char *basis[] = {"b", "m"};
gdp_bounds_report_t bounds;
gdp_bridge_bounds_of(bridge, &a, &budget_rb, s, basis, 2, GDP_BOUND_UPPER, 0, &bounds, err, sizeof(err));

/* 64-bit Bitvector RUP overflow safety */
const char *claim =
    "{\"Implies\":["
    "{\"ULt\":[{\"Var\":{\"name\":\"a\",\"width\":64}},{\"Const\":{\"value\":18446744073709551615,\"width\":64}}]},"
    "{\"NoOverflow\":{\"CheckedAdd\":[{\"Var\":{\"name\":\"a\",\"width\":64}},{\"Const\":{\"value\":1,\"width\":64}}]}}"
    "]}";
gdp_bv_result_t bv;
gdp_bridge_prove_bv(bridge, &a, "u64_safe_inc", claim, true, 0, &bv, err, sizeof(err));
```

---

## Build & Verification Matrix

Build the Rust FFI shared library once (outside git tree or in `rust/target/release`):

```sh
cargo build --release -p gdp-wired-ffi --manifest-path rust/Cargo.toml
SO=rust/target/release/libgdp_wired_ffi.so
```

Compile and run the full C23 SDK test suite under **all three compilers** with `-Wall -Wextra -Werror`:

```sh
# 1. FTLC 0.5.9+ (strict -std=c23 + -Wpadding via -Wextra + -fdlopen)
ftlc -std=c23 -O3 -fdlopen -Wall -Wextra -Werror -Ic/include \
  c/tests/test_sdk_workflows.c c/src/gdp_wired_ffi_bridge.c c/src/gdp_wired_kernel.c -o /tmp/test_sdk_ftlc
/tmp/test_sdk_ftlc "$SO"

# 2. Clang 18+ (-std=c23)
clang -std=c23 -O3 -Wall -Wextra -Werror -Ic/include \
  c/tests/test_sdk_workflows.c c/src/gdp_wired_ffi_bridge.c c/src/gdp_wired_kernel.c -ldl -lm -o /tmp/test_sdk_clang
/tmp/test_sdk_clang "$SO"

# 3. GCC 13 (-std=c2x) / GCC 14+ (-std=c23)
gcc -std=c2x -O3 -Wall -Wextra -Werror -Ic/include \
  c/tests/test_sdk_workflows.c c/src/gdp_wired_ffi_bridge.c c/src/gdp_wired_kernel.c -ldl -lm -o /tmp/test_sdk_gcc
/tmp/test_sdk_gcc "$SO"

# 4. Pure-static production build check (-DGDP_WIRED_NO_DLOPEN, zero <dlfcn.h>)
ftlc -std=c23 -O3 -DGDP_WIRED_NO_DLOPEN -Wall -Wextra -Werror -Ic/include \
  c/tests/test_ffi_bridge.c c/src/gdp_wired_ffi_bridge.c c/src/gdp_wired_kernel.c -o /tmp/test_ffi_static
/tmp/test_ffi_static --static-only
```

### Verified GCP x86-64 Linux Results

Verified end-to-end on GCP Ubuntu 24.04 x86-64 against `libgdp_wired_ffi.so` (Rust `1.101.0`, `--release`):

| Compiler & Mode | `test_kernel` | `test_ffi_bridge` (`--static-only`) | `test_ffi_bridge` (`dlopen`) | `test_sdk_workflows` | Warnings |
|---|---|---|---|---|---|
| **FTLC 0.5.9** (`-std=c23 -O3`, `-fsanitize=undefined`, `-fhardened`, `-fdlopen`, `-DGDP_WIRED_NO_DLOPEN`) | 51/51 PASS | PASS (+ CLI `mkstemp`/`fork`/`execvp` hygiene) | ALL PASSED | **88/88 PASS** | **0** |
| **Clang 18.1.3** (`-std=c23 -O3`, `-DGDP_WIRED_NO_DLOPEN`, + `clang++ -std=c++23` header check) | 51/51 PASS | PASS (+ CLI hygiene) | ALL PASSED | **88/88 PASS** | **0** |
| **GCC 13.3.0** (`-std=c2x -O3`, `-DGDP_WIRED_NO_DLOPEN`, + `g++ -std=c++23` header check) | 51/51 PASS | PASS (+ CLI hygiene) | ALL PASSED | **88/88 PASS** | **0** |

Temp-file hygiene check after all compiler runs: **0 leaked `/tmp/gdp_bridge_*` files**.

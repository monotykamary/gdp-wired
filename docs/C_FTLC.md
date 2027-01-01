# Native ISO C23 SDK & FTLC Integration Guide

`gdp-wired` ships a **source-first, zero-dependency ISO C23 trusted kernel, standalone CLI checker, allocation-free C23 code generator, zero-transport-trust FFI bridge, native [FTLC](https://github.com/rysana-os/ftlc) compiler plugin (with direct compile-time proving, counterexample & guard-repair diagnostics, multi-rule conflict gating, and native C23 `__import`), whole-program `ftlc --facts` effect auditor, and opt-in fast FTLC C-frontend replay**.

Every C23 source file compiles cleanly with `-Wall -Wextra -Werror` across **FTLC (`0.5.9+`)**, **Clang (`-std=c23`)**, and **GCC (`-std=c23` / GCC 13 `-std=c2x`)**, passes FTLC `-fsanitize=undefined`, `-fhardened`, and `--diff-opt` (`-O0` vs `-O3`), and maintains **100% 1:1 certificate parity** with TypeScript, Rust, Python, and Lean 4 across Interchange v1.0, v1.1, and v1.2 (`DagCert`, `QGoal`, `SosLeaf`, `RUP/DRAT`, and `laws`).

---

## Architecture Overview

| Pillar | Artifacts | Role |
|---|---|---|
| **1. Pure ISO C23 Kernel & CLI** | [`c/include/gdp_wired.h`](../c/include/gdp_wired.h), [`c/src/gdp_wired_kernel.c`](../c/src/gdp_wired_kernel.c), [`c/src/gdp_wired_check.c`](../c/src/gdp_wired_check.c), [`c/tests/test_kernel.c`](../c/tests/test_kernel.c) | Zero-dep, thread-safe, arena-bounded trusted checker (linear/cutting-plane, split-tree, v1.2 `DagCert`, rational `QGoal`, BigInt `SosLeaf`, 2-WL `RUP/DRAT`, canonical `same_json` guard), sealed `gdp_proof_t`, `gdp_policy_shield_t`, `_Generic` gates, `gdp_rule_builder_t`, and standalone static `gdp-wired-check`. |
| **2. C23 Emitter & FFI Bridge** | [`core/emit-c.ts`](../core/emit-c.ts), [`core/emit-c.test.ts`](../core/emit-c.test.ts), [`rust/crates/gdp-wired-workflows/src/emit_c.rs`](../rust/crates/gdp-wired-workflows/src/emit_c.rs), [`c/src/gdp_wired_ffi_bridge.c`](../c/src/gdp_wired_ffi_bridge.c), [`c/tests/test_ffi_bridge.c`](../c/tests/test_ffi_bridge.c) | Allocation-free, UB-free ISO C23 codegen for proven `Machine` rules (TS + Rust 1:1 twins with SHA-256 provenance) + optional `-fdlopen` / pure-static CLI fallback FFI bridge that **always re-verifies** solver output in `gdp_wired_kernel.c`. |
| **3. FTLC Native Compiler Plugin** | [`c/ftlc-plugin/gdp_plugin.cpp`](../c/ftlc-plugin/gdp_plugin.cpp), [`c/ftlc-plugin/build.sh`](../c/ftlc-plugin/build.sh), [`c/ftlc-plugin/patch_ftlc.py`](../c/ftlc-plugin/patch_ftlc.py), [`c/ftlc-plugin/test.sh`](../c/ftlc-plugin/test.sh), [`c/ftlc-plugin/patches/`](../c/ftlc-plugin/patches/) | In-compiler kernel verification (`__load`), **direct compile-time proving** of raw `.gdpspec` / `.gdpspec26` / proof-less `.gdp` specs with content-addressed disk caching (zero cache trust), **refutation counterexamples + weakest guard repair hints**, **multi-rule `.gdpconflicts` / `.gdpcompose` Owicki–Gries gating**, **native strict C23 `__import`**, C++26 P2900 contract generation, and real whole-program `[[gdp::verified]]` / `[[gdp::shield]]` enforcement emitting `<out>.out/gdp_trust_report.json`. |
| **4. `--facts` Auditor & Fast C Replay** | [`core/ftlc-facts.ts`](../core/ftlc-facts.ts), [`core/ftlc-facts.test.ts`](../core/ftlc-facts.test.ts), [`rust/crates/gdp-wired-workflows/src/effect_ftlc.rs`](../rust/crates/gdp-wired-workflows/src/effect_ftlc.rs), [`core/extract-c.ts`](../core/extract-c.ts), [`core/c/safety.ts`](../core/c/safety.ts) | Whole-program transitive C/C++ effect inference (`Alloc`, `Syscall`, `MayThrow`, `UnknownCall`) with shortest call-chain witnesses and policy budgets (`no-alloc`, `no-syscall`, `no-throw`, `pure`), plus opt-in fast FTLC `checkC` replay while strictly keeping Clang ASan fail-closed for `safety: true`. |

---

## Threat Model: Zero-Solver-Trust, Zero-Transport-Trust & Zero-Cache-Trust

```mermaid
flowchart LR
    S["Untrusted Provers<br/>(GDP_PROVER_LIB / GDP_PROVER_CLI / CI)"] -->|"Interchange JSON<br/>(v1.0 / v1.1 / v1.2)"| K["Pure ISO C23 Trusted Kernel<br/>gdp_wired_kernel.c"]
    C["Disk Cache<br/>(GDP_PROOF_CACHE / .gdp-cache)"] -->|"ALWAYS re-verified +<br/>spec-bound!"| K
    B["c/ftlc-plugin<br/>(__load / __import)"] -->|"Compile-time call"| K
    F["FFI Bridge (-fdlopen)<br/>or Static CLI Fallback"] -->|"Re-verifies every cert"| K
    K -->|"Rejects tampered / malformed /<br/>substituted spec"| X["Fail-Closed Build / Runtime Error"]
    K -->|"Seals gdp_proof_t /<br/>constexpr GdpCert +<br/>Verified Registry"| SH["gdp_policy_shield_t,<br/>Emitted C23/C++26 Guards &<br/>[[gdp::verified]] / [[gdp::shield]]"]
```

1. **Zero-solver-trust:** Untrusted solvers, FFI bridges (`libgdp_wired_ffi.so`), external CLIs, and compiler plugins never bypass `c/src/gdp_wired_kernel.c`. Every Interchange certificate is parsed strictly, re-encoded canonically, validated with `gdp_same_json` (rejecting silent field drops or mutations), and kernel-checked before sealing a `gdp_proof_t` or emitting compile-time constants. When `gdp_plugin.cpp` auto-proves a raw `.gdpspec`, it also checks **spec-binding** (ensuring the kernel-verified certificate actually proves the exact requested `machine` and `laws`, preventing rule substitution).
2. **Zero-cache-trust:** Cached certificates in `GDP_PROOF_CACHE` (default `.gdp-cache/`, keyed by the SHA-256 of the raw spec bytes) are **never trusted on disk** — every cache hit is re-verified byte-for-byte inside `gdp_wired_kernel.c` plus spec-binding check. Tampered cache files fail closed when no prover is configured and are transparently discarded & re-proved when a prover is available.
3. **Zero-transport-trust:** Both `gdp_wired_ffi_bridge.c` and `gdp_plugin.cpp`'s self-contained prover client use ONLY the 3 scalar/pointer C-ABI symbols (`gdp_wired_alloc` / `gdp_wired_free` / `gdp_wired_call`) with strict dual-heap separation (or safe argv `fork`/`execvp` + `pipe` without shell invocation for `GDP_PROVER_CLI`), and always re-verify returned certificates inside `gdp_wired_kernel.c`.
4. **No annotation theater:** In `check_program`:
   - `[[gdp::verified("sha256:<hex>")]]` requires a valid 64-hex SHA-256 digest **and** checks that `<hex>` was genuinely kernel-verified via `__load` / `__import` in the current build (rejecting fabricated digests like `0000...0000`).
   - `[[gdp::shield("flag")]]` inspects FTLC's whole-program `Decl::calls` call graph and fails compilation unless the function actually invokes a verified gate/step/shield/check function (`*_step`, `*_shield_enforce`, `*_shield_check`, `*_check_laws`, `gdp_shield_enforce`, `gdp_shield_check`, `gdp_proof_is_valid`, or a `[[gdp::verified]]` / `[[gdp::shield]]` callee).
5. **Anti-forgery proof seals & fail-closed memory safety:** `gdp_proof_t` carries a kernel-computed `_seal`; zero-initialized or forged structs fail closed in `gdp_proof_is_valid()` and `gdp_shield_init()`. FTLC does not ship AddressSanitizer (ASan), so `extractC(..., {safety: true, compiler: 'ftlc'})` refuses fail-closed and `safety: true` always uses Clang ASan/UBSan.

---

## Real GCP x86-64 Linux Benchmarks

Measured on **GCP x86-64 Linux** (`8 vCPU Intel Xeon @ 2.20 GHz`, Ubuntu 24.04) with:
- **FTLC `0.5.9 (x64-linux)`**
- **Ubuntu Clang `18.1.3`** (`-std=c23`)
- **GCC `13.3.0`** (`-std=c2x`, GCC 13's C23 flag)
- **Rust `1.101.0`** (`--release`), **Bun `1.5.0`**, **Python `3.12.3`**

### 1. Compilation Speed & Binary Size (`gdp-wired-check`, ~6,500 LoC pure C23)

| Toolchain & Flags | Compile Median (3 runs) | Relative Speed | Output Binary Size | Linkage |
|---|---:|---:|---:|---|
| **`ftlc -O0`** | **41.6 ms** | **151.8x faster than GCC** | **216 KB** (215,616 B) | Static ELF |
| **`ftlc -O3`** | **104.8 ms** | **42.8x faster than Clang / 60.3x vs GCC** | **226 KB** (226,048 B) | Static ELF |
| **`ftlc -O3 -fhardened`** | **122.4 ms** | **36.7x faster than Clang** | **245 KB** (245,248 B) | Static ELF |
| `clang -std=c23 -O3` | 4,490.4 ms | 1.0x | 193 KB (192,664 B) | Dynamic (glibc) |
| `gcc -std=c2x -O3` | 6,316.4 ms | 0.71x | 197 KB (197,136 B) | Dynamic (glibc) |
| `gcc -std=c2x -O3 -static` | 6,385.1 ms | 0.70x | 1,008 KB (1,007,952 B) | Static (4.5x FTLC) |
| `cargo build --release` (`gdp-wired-check`) | — | — | 2,892 KB (2,891,664 B) | Dynamic (12.8x FTLC) |

### 2. Interchange v1.2 `DagCert` Verification (`dag_goals_pebbling_18.json`)

| Checker Implementation | CLI Wall Median (5 runs) | In-Process Avg (50 iters) | Speedup vs Python |
|---|---:|---:|---:|
| **C23 `gdp-wired-check` (`ftlc -O3`)** | **311.0 ms** | **298.7 ms** | **19.8x** |
| C23 `gdp-wired-check` (`gcc -O3`) | 488.2 ms | 488.7 ms | 12.6x |
| TypeScript CLI (`bun interchange/cli.ts`) | 509.6 ms | — | 12.1x |
| C23 `gdp-wired-check` (`clang -O3`) | 542.4 ms | 546.6 ms | 11.3x |
| Rust `--release` CLI (`gdp-wired-check`) | 904.4 ms | — | 6.8x |
| Python 3.12 (`interchange/py/check.py`) | 6,148.3 ms | — | 1.0x |

> Every valid fixture (`goals_column.json`, `dag_goals_column.json`, `dag_goals_pebbling_18.json`, `qgoals.json`, `laws_cap.json`) is accepted and every tampered twin (`*_tampered.json`) is rejected with exit code `1` identically across FTLC, Clang, and GCC.

### 3. Direct FTLC Plugin Workflows (5-Run Medians, `ftlc-plugins -O3` on GCP)

| Compile-Time Workflow | Median (5 runs) | Notes |
|---|---:|---|
| **Strict ISO C23 `__import` (`.gdp` + `.gdpspec`, warm cache + kernel re-verify)** | **10.8 ms** | **3,136-byte** output binary |
| **Pre-proved C++23 (`__load` + `__import .gdp` + verified attrs + trust report)** | **17.1 ms** | Zero runtime verification cost |
| **Direct prove `.gdpspec` (warm cache hit + C23 kernel re-verify + spec-bind)** | **17.0 ms** | Matches pre-proved speed |
| **Direct prove `.gdpspec` (cold: `dlopen` prove + `audit_machine` + C23 kernel verify)** | **21.1 ms** | Full prove + audit + verify + ELF link |
| **Direct prove `.gdpspec26` (`-std=c++26` P2900 contracts, cold)** | **23.0 ms** | Emits verified `pre(...)`/`post(...)` |
| **Multi-rule `.gdpconflicts` (2 rules, Owicki–Gries check + prove + verify, cold)** | **28.8 ms** | Emits both verified shields + bundle cert |
| **Refuted `.gdpspec` fail-fast (prove + minimal CEX + weakest guard synthesis)** | **7.7 ms** | Prints failing law + trace + guard fix |
| **Conflicting `.gdpconflicts` fail-fast (Owicki–Gries interference + witness)** | **9.0 ms** | Prints conflicting pair + counterexample |

### 4. Other Developer Workflow Speedups

| Benchmark | FTLC 0.5.9 | Baseline | Speedup |
|---|---:|---:|---:|
| `extractC` `checkC` harness compile (`meter.c`) | **22 ms** | 170 ms (Clang) | **7.7x faster** |
| `ftlc -O0 --facts` audit on full C23 kernel + CLI (422 functions) | **46.1 ms** | — | Whole-program in <50 ms |
| Compile-time verified C23 binary (`test_c23.c` via `ftlc-plugins`) | **2,688 bytes** | — | Zero runtime verification cost |

---

## Quickstart

### Pillar 1: Build & Run Pure C23 Kernel + `gdp-wired-check`

```sh
# FTLC (single command line, zero external link deps, static binary)
ftlc -O3 -Wall -Wextra -Werror -Ic/include c/src/gdp_wired_check.c c/src/gdp_wired_kernel.c -o gdp-wired-check
./gdp-wired-check --json --sha256 rust/crates/gdp-wired-interchange/tests/fixtures/dag_goals_pebbling_18.json
./gdp-wired-check --bench 50 rust/crates/gdp-wired-interchange/tests/fixtures/dag_goals_pebbling_18.json

# Run kernel unit suite under UBSan, -fhardened, and --diff-opt
ftlc -fsanitize=undefined -Ic/include c/tests/test_kernel.c c/src/gdp_wired_kernel.c -o test_kernel && ./test_kernel
ftlc -fhardened -Ic/include c/tests/test_kernel.c c/src/gdp_wired_kernel.c -o test_kernel && ./test_kernel
ftlc --diff-opt -Ic/include c/tests/test_kernel.c c/src/gdp_wired_kernel.c

# Clang & GCC (use -std=c2x on GCC 13, -std=c23 on Clang 18+ / GCC 14+)
clang -std=c23 -O3 -Wall -Wextra -Werror -Ic/include c/src/gdp_wired_check.c c/src/gdp_wired_kernel.c -lm -o gdp-wired-check
gcc   -std=c2x -O3 -Wall -Wextra -Werror -Ic/include c/src/gdp_wired_check.c c/src/gdp_wired_kernel.c -lm -o gdp-wired-check
```

### Pillar 2: Emit Allocation-Free ISO C23 & Run Zero-Transport-Trust FFI Bridge

```ts
import {nat, rule, when} from 'gdp-wired'
import {emitC} from 'gdp-wired/emit-c'

const budget = rule('budget')
  .params({cap: nat})
  .inputs({amt: nat})
  .state({used: () => 0})
  .flags(({used, amt, cap}) => ({ok: used.plus(amt).atMost(cap)}))
  .step(({used, amt, ok}) => ({used: when(ok, used.plus(amt), used)}))

const law = budget.law('never past cap', ({used, cap}) => used.atMost(cap))
const {source, digest, allProven} = emitC(budget, {laws: [law]})
```

In Rust (`gdp-wired-workflows`):
```rust
use gdp_wired_workflows::{EmitCOptions, emit_c_with_laws};
let res = emit_c_with_laws(&machine, &laws, &EmitCOptions::new().provenance_law("under_cap", true, true))?;
```

Optional `-fdlopen` bridge vs pure-static zero-`dlopen` production build:
```sh
# Build Rust shared library (3-symbol C-ABI: gdp_wired_alloc / gdp_wired_free / gdp_wired_call)
cargo build --release -p gdp-wired-ffi --manifest-path rust/Cargo.toml

# Dev/test mode with FTLC -fdlopen (always re-verifies returned certs in gdp_wired_kernel.c!)
ftlc -fdlopen -O3 -Wall -Wextra -Werror -Ic/include \
  c/tests/test_ffi_bridge.c c/src/gdp_wired_ffi_bridge.c c/src/gdp_wired_kernel.c -o test_ffi
./test_ffi rust/target/release/libgdp_wired_ffi.so

# Pure-static production mode (zero dlopen, full RELRO/static ELF, CLI fallback only)
ftlc -O3 -DGDP_WIRED_NO_DLOPEN -Wall -Wextra -Werror -Ic/include \
  c/tests/test_ffi_bridge.c c/src/gdp_wired_ffi_bridge.c c/src/gdp_wired_kernel.c -o test_ffi_static
./test_ffi_static --static-only
```

### Pillar 3: Build & Use the Native FTLC Compiler Plugin

```sh
# 1. Build libgdp_wired_ffi.so (only needed for direct compile-time proving of raw .gdpspec/.gdpconflicts)
cargo build --release -p gdp-wired-ffi --manifest-path rust/Cargo.toml

# 2. Fetch upstream rysana-os/ftlc matching the installed host `ftlc` version (0.5.9+, tested on 0.6.1)
#    and build ftlc-plugins outside the repo:
#    - Uses version-agnostic semantic feature probing (`patch_ftlc.py`) for compound-loader + C23 __import
#      with graceful fallback to stock FTLC if upstream internals change (pass --require-patches to fail
#      closed, --no-patch for unmodified stock FTLC, --ftlc-ref <tag> to pick a specific release,
#      --static for a pure-static CLI-only compiler, or --rtmemo to enable runtime memo training)
sh c/ftlc-plugin/build.sh --out /tmp/ftlc-plugins

# 3. Run all 19 positive & negative compile/runtime tests (C23, C++23, C++26, direct proving,
#    disk cache & Zero-Cache-Trust, refutation + guard repair, multi-rule conflicts, CLI fallback,
#    annotation theater & forged-digest rejection)
sh c/ftlc-plugin/test.sh /tmp/ftlc-plugins rust/target/release/libgdp_wired_ffi.so
```

#### Direct Compile-Time Proving (`.gdpspec`, `.gdpspec26`, Proof-Less `.gdp`)

Point `GDP_PROVER_LIB` at `libgdp_wired_ffi.so` (or `GDP_PROVER_CLI` at a stdin/stdout JSON RPC prover; optionally set `GDP_PROOF_CACHE=/path/to/cache` or `GDP_PROOF_CACHE=off`):

```cpp
// Raw unproved spec — proven at compile time, kernel-verified by gdp_wired_kernel.c, and cached!
constexpr GdpCert cert = __load("budget.gdpspec");
static_assert(cert.proven && cert.checked && cert.goal_count == 1);

__import("budget.gdpspec");    // or __import("budget.gdpspec26") under -std=c++26 for P2900 contracts!
static_assert(budget_spec_CERT.proven && budget_spec_CERT.checked);

[[gdp::shield("ok")]]
static bool spend(budget_spec_shield_t& sh, uint64_t amt) noexcept {
    budget_spec_input_t in{amt};
    budget_spec_step_result_t r = budget_spec_step(&sh.params, &sh.state, &in);
    if (!r.ok || !r.flags.ok) return false;
    sh.state = r.state;
    sh.steps++;
    return true;
}
```

```sh
GDP_PROVER_LIB=rust/target/release/libgdp_wired_ffi.so \
  /tmp/ftlc-plugins -std=c++23 -O3 app.cpp -o app
```

When a `.gdpspec` law is **violated**, compilation fails immediately (~7.7 ms) with the exact failing law, minimal counterexample trace, and synthesized weakest repairing guard:

```text
refuted_budget.gdpspec:1:1: error: gdp-wired proof REFUTED for machine 'broken_budget', law 'never_over' (never_over @step) [stuck: sat]: counterexample found
  | minimal counterexample violating law 'never_over': params={cap=0}; trace=[step#1 inputs={amt=1}]; final_state={used=1}
  | suggested guard for flag 'ok' (weakest): amt + used <= cap
```

#### Direct Compile-Time Multi-Rule Conflict Gating (`.gdpconflicts` / `.gdpcompose`)

Catch cross-rule Owicki–Gries step interference, contradictory invariants, schema collisions, flag disagreements, and deadlocking guards at compile time:

```cpp
constexpr GdpConflictsCert c = __load("compatible_rules.gdpconflicts");
static_assert(c.conflict_free && c.entry_count == 2 && c.conflict_count == 0 && c.proven);

__import("compatible_rules.gdpconflicts");
static_assert(wallet_policy_CONFLICTS_CERT.conflict_free);
// Emits verified spend_rule_* AND refund_rule_* state machines + shields!
```

When two rules interfere (e.g., `rogue_burst` mutates shared `used` without checking `safe_spend`'s `cap`), compilation fails (~9.0 ms) with the exact rule pair, broken law, and counterexample witness:

```text
conflicting_rules.gdpconflicts:1:1: error: gdp-wired conflict [interference] rogue_burst vs safe_spend (breaks law 'under_cap') on shared [used] witness={amt=1, cap=0, used=0}: rogue_burst's step can break safe_spend's law "under_cap" via shared used
```

#### Native Strict ISO C23 `__import` (`-std=c23`)

With `ftlc-0.5.9-c23-import.patch` applied by `build.sh`, strict `-std=c23` `.c` translation units can directly `__import` both pre-proved `.gdp` certificates and raw `.gdpspec` / `.gdpconflicts` files:

```c
#include <stdbool.h>
#include <stdint.h>

__import("budget.gdp");
__import("budget.gdpspec");

static bool spend_c23(budget_spec_shield_t *sh, uint64_t amt) {
    budget_spec_input_t in = { .amt = amt };
    budget_spec_step_result_t r = budget_spec_step(&sh->params, &sh->state, &in);
    if (!r.ok || !r.flags.ok) return false;
    sh->state = r.state;
    sh->steps++;
    return true;
}
```

```sh
GDP_PROVER_LIB=rust/target/release/libgdp_wired_ffi.so \
  /tmp/ftlc-plugins -std=c23 -O3 app.c -o app
```

#### Whole-Program Trust Report & Attribute Gates

Compiling with `/tmp/ftlc-plugins` automatically writes `<out>.out/gdp_trust_report.json` recording `"zero_solver_trust": true`, every verified artifact (`path`, `hook`, `mode`, `sha256`, `spec_sha256`, `kernel_verified`, `cache_hit`, `prover_backend`, `conflict_free`, `entry_count`), verified declarations (`[[gdp::verified]]`), and shielded handlers with their call graphs (`[[gdp::shield]]`). Forged digests (`[[gdp::verified("sha256:0000...0000")]]`) and unguarded `[[gdp::shield("ok")]]` functions ("annotation theater") abort compilation immediately.

### Pillar 4: Whole-Program Effect Auditing (`ftlc --facts`) & Opt-In Fast C Replay

```ts
import {analyzeCEffectsWithFtlc} from 'gdp-wired/ftlc-facts'
import {extractC} from 'gdp-wired/extract-c'

const report = analyzeCEffectsWithFtlc(cSource, {
  policy: {forbid: ['alloc', 'syscall', 'may_throw']},
  targetFunctions: ['step_handler'],
})
if (!report.allClean) console.error(report.violations)

// Opt-in fast FTLC replay for behavioral checkC (7.7x faster harness compile)
const extracted = extractC('src/meter.c', {entry: 'meter', compiler: 'ftlc', hardened: true})

// Safety mode remains fail-closed on Clang ASan (refuses compiler: 'ftlc')
const safe = extractC('src/meter.c', {entry: 'meter', safety: true})
```

---

## Stock FTLC (`0.5.9+` / `0.6.1`) vs Version-Agnostic Semantic Patches Matrix

`c/ftlc-plugin/build.sh` runs [`c/ftlc-plugin/patch_ftlc.py`](../c/ftlc-plugin/patch_ftlc.py) to probe whether upstream FTLC already supports each capability and applies line-number-independent semantic anchors when needed (skip both with `--no-patch`, or fail closed on drift with `--require-patches`). Reference unified diffs remain in `c/ftlc-plugin/patches/`.

| Capability | Stock FTLC (`--no-patch`) | Patched FTLC (default `build.sh`) |
|---|---|---|
| `__load("*.gdpcert")` / `__load("*.gdpspec")` / `__load("*.gdpconflicts")` (C23 & C++23/26) | Works | Works |
| `__load("*.gdp.json")` compound suffix coexisting with `json.cpp` | Routes to `json.cpp` (`rfind('.')`) | **Works** (`patch_ftlc.py` `compound-loader`) |
| `__import("*.gdp" / "*.gdpspec" / "*.gdp26" / "*.gdpspec26" / "*.gdpconflicts")` in **C++23 / C++26** | Works | Works |
| `__import("*.gdp" / "*.gdpspec" / "*.gdpconflicts")` in **strict ISO C23 (`-std=c23`)** | Blocked (`'__import' is C++ only`) | **Works** (`patch_ftlc.py` `c23-import`, setting `FileIn.cxx = unit_cxx`) |
| `gdp_trust_report.json` artifact provenance in strict C23 (`__import`) | — | **Works** (`artifacts` emitted) |
| Whole-program `[[gdp::verified]]` / `[[gdp::shield]]` attribute enforcement (`check_program`) | Works in C++23/26 TUs | Works in C++23/26 TUs (FTLC's lexer currently populates `lx.plugin_attrs` for C++ TUs) |
| Direct proving via `GDP_PROVER_LIB` (`dlopen`) vs `GDP_PROVER_CLI` | Both work (default build uses `-fdlopen`; `--static` uses `GDP_PROVER_CLI`) | Both work (default build uses `-fdlopen`; `--static` uses `GDP_PROVER_CLI`) |

---

## FTLC 0.5.9 Caveats & Compatibility Notes

| Area | FTLC 0.5.9 Behavior | How `gdp-wired` Handles It |
|---|---|---|
| **Link-time archives** | No `.o`/`.a`/`.so` linking in standard builds; all sources compile on one command line. | Entire C23 SDK is **source-first** (`c/include/gdp_wired.h` + `c/src/*.c`) with zero external link deps. |
| **Experimental `-fdlopen`** | Disables `-pie`/RELRO on Linux, requires glibc (unavailable on musl/WASI), and keeps separate libc heaps across `.so` boundaries. | Both `gdp_wired_ffi_bridge.c` and `gdp_plugin.cpp` use `rust/crates/gdp-wired-ffi`'s 3-symbol C-ABI (`alloc`/`free`/`call`), free memory on the allocating side, use zero callbacks / structs-by-value, always re-verify certs in C23, and support pure-static `--static` / `-DGDP_WIRED_NO_DLOPEN` + `GDP_PROVER_CLI` fallback. |
| **Sanitizers (No ASan)** | Supports `-fsanitize=undefined`, `-fhardened`, and `--diff-opt`, but **not** `-fsanitize=address`, `-fsanitize-trap=undefined`, `-fno-sanitize=vptr,function`, or `-fstrict-flex-arrays=3`. | `extract-c.ts` adapts flags for opt-in FTLC behavioral `checkC` replay, **refuses** `compiler: 'ftlc'` fail-closed when `safety: true`, preserves Clang ASan/UBSan in `replaySafety`, and labels `ftlcDiffOptCheck` as `ub-diff-opt-only`. |
| **C++26 P2900 Contracts** | Under `-std=c++26`, FTLC enforces P2900's rule that any parameter named in a `post(...)` contract must be top-level `const`. | `gdp_plugin.cpp` emits `const T* const p` / `T* const out_st` parameters on generated `init` and `step` functions when targeting `.gdp26`, `.gdpspec26`, or `"contracts": true`. |
| **No preprocessor in plugin `out.code()`** | Tokens emitted by `.provide` bypass the C preprocessor (`#if` is invalid inside `out.code()`). | `gdp_plugin.cpp` branches in C++ on `in.cxx`, `.gdp26`/`.gdpspec26`, and JSON `contracts` flags instead of emitting preprocessor directives. |
| **`--facts` `-O0` vs `-O3` & uncaught `throw`** | `-O3` inlines/DCE-folds functions; uncaught C++ `throw` lowers to `__ftl_alloc_exc` + `__ftl_uncaught` with `may_throw: null`; indirect calls lower to `__ftl_fnptr_call<Sig>` dispatchers. | Both `core/ftlc-facts.ts` and `effect_ftlc.rs` default to `-O0`, treat `__ftl_alloc_exc`/`__ftl_uncaught`/`__ftl_throw`/`__ftl_rethrow`/`__cxa_throw` as `MayThrow`, propagate effects through all indirect targets, and flag indirect dispatch as `UnknownCall` by default. |
| **`-Wpadding` in `-Wextra`** | FTLC includes `-Wpadding` in `-Wextra` and errors on suboptimal struct field order under `-Werror`. | `gdp_report_t`, `gdp_proof_t`, emitted C23 cert structs, and `emit_c`'s `<prefix>_step_result_t` are ordered largest-alignment-first and compile cleanly under `-Wall -Wextra -Werror`. |
| **Platform & compiler portability** | FTLC tier-1 is x86-64 Linux; GCC 13 uses `-std=c2x` (GCC 14+/Clang 18+ accept `-std=c23`); strict `-std=c23` hides POSIX `strnlen`. | `gdp_wired.h` guards `__int128` via `__SIZEOF_INT128__` with portable 64-bit fallback, uses pure ISO C23 `gdp_strnlen`, and gates `dlopen` cleanly behind `_WIN32` / `__wasi__` / `GDP_WIRED_NO_DLOPEN`. |

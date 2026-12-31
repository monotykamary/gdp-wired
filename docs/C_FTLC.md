# Native ISO C23 SDK & FTLC Integration Guide

`gdp-wired` ships a **source-first, zero-dependency ISO C23 trusted kernel, standalone CLI checker, allocation-free C23 code generator, zero-transport-trust FFI bridge, native [FTLC](https://github.com/rysana-os/ftlc) compiler plugin, whole-program `ftlc --facts` effect auditor, and opt-in fast FTLC C-frontend replay**.

Every C23 source file compiles cleanly with `-Wall -Wextra -Werror` across **FTLC (`0.5.9+`)**, **Clang (`-std=c23`)**, and **GCC (`-std=c23` / GCC 13 `-std=c2x`)**, passes FTLC `-fsanitize=undefined`, `-fhardened`, and `--diff-opt` (`-O0` vs `-O3`), and maintains **100% 1:1 certificate parity** with TypeScript, Rust, Python, and Lean 4 across Interchange v1.0, v1.1, and v1.2 (`DagCert`, `QGoal`, `SosLeaf`, `RUP/DRAT`, and `laws`).

---

## Architecture Overview

| Pillar | Artifacts | Role |
|---|---|---|
| **1. Pure ISO C23 Kernel & CLI** | [`c/include/gdp_wired.h`](../c/include/gdp_wired.h), [`c/src/gdp_wired_kernel.c`](../c/src/gdp_wired_kernel.c), [`c/src/gdp_wired_check.c`](../c/src/gdp_wired_check.c), [`c/tests/test_kernel.c`](../c/tests/test_kernel.c) | Zero-dep, thread-safe, arena-bounded trusted checker (linear/cutting-plane, split-tree, v1.2 `DagCert`, rational `QGoal`, BigInt `SosLeaf`, 2-WL `RUP/DRAT`, canonical `same_json` guard), sealed `gdp_proof_t`, `gdp_policy_shield_t`, `_Generic` gates, `gdp_rule_builder_t`, and standalone static `gdp-wired-check`. |
| **2. C23 Emitter & FFI Bridge** | [`core/emit-c.ts`](../core/emit-c.ts), [`core/emit-c.test.ts`](../core/emit-c.test.ts), [`rust/crates/gdp-wired-workflows/src/emit_c.rs`](../rust/crates/gdp-wired-workflows/src/emit_c.rs), [`c/src/gdp_wired_ffi_bridge.c`](../c/src/gdp_wired_ffi_bridge.c), [`c/tests/test_ffi_bridge.c`](../c/tests/test_ffi_bridge.c) | Allocation-free, UB-free ISO C23 codegen for proven `Machine` rules (TS + Rust 1:1 twins with SHA-256 provenance) + optional `-fdlopen` / pure-static CLI fallback FFI bridge that **always re-verifies** solver output in `gdp_wired_kernel.c`. |
| **3. FTLC Native Compiler Plugin** | [`c/ftlc-plugin/gdp_plugin.cpp`](../c/ftlc-plugin/gdp_plugin.cpp), [`c/ftlc-plugin/build.sh`](../c/ftlc-plugin/build.sh), [`c/ftlc-plugin/test.sh`](../c/ftlc-plugin/test.sh), [`c/ftlc-plugin/patches/ftlc-0.5.9-compound-loader.patch`](../c/ftlc-plugin/patches/ftlc-0.5.9-compound-loader.patch) | In-compiler kernel verification via `__load("*.gdp.json")` / `__load("*.gdpcert")` (zero runtime cost), compile-time rule/shield + C++26 P2900 contract generation via `__import("*.gdp")` / `__import("*.gdp26")`, and whole-program `[[gdp::verified]]` / `[[gdp::shield]]` auditing emitting `<out>.out/gdp_trust_report.json`. |
| **4. `--facts` Auditor & Fast C Replay** | [`core/ftlc-facts.ts`](../core/ftlc-facts.ts), [`core/ftlc-facts.test.ts`](../core/ftlc-facts.test.ts), [`rust/crates/gdp-wired-workflows/src/effect_ftlc.rs`](../rust/crates/gdp-wired-workflows/src/effect_ftlc.rs), [`core/extract-c.ts`](../core/extract-c.ts), [`core/c/safety.ts`](../core/c/safety.ts) | Whole-program transitive C/C++ effect inference (`Alloc`, `Syscall`, `MayThrow`, `UnknownCall`) with shortest call-chain witnesses and policy budgets (`no-alloc`, `no-syscall`, `no-throw`, `pure`), plus opt-in fast FTLC `checkC` replay while strictly keeping Clang ASan fail-closed for `safety: true`. |

---

## Threat Model: Zero-Solver-Trust & Zero-Transport-Trust

```mermaid
flowchart LR
    S["Untrusted Provers<br/>(TS / Rust FFI / CLI / CI)"] -->|"Interchange JSON<br/>(v1.0 / v1.1 / v1.2)"| K["Pure ISO C23 Trusted Kernel<br/>gdp_wired_kernel.c"]
    B["c/ftlc-plugin<br/>(__load / __import)"] -->|"Compile-time call"| K
    F["FFI Bridge (-fdlopen)<br/>or Static CLI Fallback"] -->|"Re-verifies every cert"| K
    K -->|"Rejects tampered / malformed<br/>(same_json + proof check)"| X["Fail-Closed Build / Runtime Error"]
    K -->|"Seals gdp_proof_t /<br/>constexpr GdpCert"| SH["gdp_policy_shield_t<br/>& Emitted C23 Guards"]
```

1. **Zero-solver-trust:** Untrusted solvers, FFI bridges (`libgdp_wired_ffi.so`), external CLIs, and compiler plugins never bypass `c/src/gdp_wired_kernel.c`. Every Interchange certificate is parsed strictly, re-encoded canonically, validated with `gdp_same_json` (rejecting silent field drops or mutations), and kernel-checked before sealing a `gdp_proof_t` or emitting compile-time `constexpr` constants.
2. **Zero-transport-trust:** In `gdp_wired_ffi_bridge.c`, even if `libgdp_wired_ffi.so` is compromised or returns a subtly tampered certificate across the `dlopen` boundary, the C23 kernel re-verifies every byte before `gdp_bridge_prove_and_verify()` returns `true` or seals `out_proof`.
3. **Anti-forgery proof seals:** `gdp_proof_t` carries a kernel-computed `_seal` over `(proven, checked, goal_count, kind, sha256)`. Zero-initialized or manually constructed `gdp_proof_t` structs fail closed in `gdp_proof_is_valid()` and `gdp_shield_init()`.
4. **Fail-closed memory safety (`Clang ASan` preserved):** FTLC does not ship AddressSanitizer (ASan). `extractC(..., {safety: true, compiler: 'ftlc'})` refuses fail-closed; `safety: true` always uses Clang ASan/UBSan. FTLC's `--diff-opt` (`ftlcDiffOptCheck`) is explicitly scoped as an additive UB/miscompilation check (`scope: 'ub-diff-opt-only'`).

---

## Real GCP x86-64 Linux Benchmarks

Measured on **GCP x86-64 Linux** (`8 vCPU Intel Xeon @ 2.20 GHz`, Ubuntu 24.04, kernel 7.0.0-gcp) with:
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

### 3. Developer Workflow Speedups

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

### Pillar 3: Build & Test the Native FTLC Compiler Plugin

```sh
# Clones upstream rysana-os/ftlc into /tmp/ftlc-src (outside git repo) and builds ftlc-plugins
sh c/ftlc-plugin/build.sh --ftlc-src /tmp/ftlc-src --out /tmp/ftlc-plugins

# Run all 6 positive & negative compile/runtime tests (C23, C++23, C++26 contracts, tampered certs, bad attrs)
sh c/ftlc-plugin/test.sh /tmp/ftlc-plugins
```

Example C++23 / C++26 usage:
```cpp
constexpr GdpCert cert = __load("valid_cert.gdp.json");
static_assert(cert.proven && cert.checked && cert.goal_count == 1);

__import("budget.gdp26"); // emits pre(...) / post(...) C++26 contracts under -std=c++26

[[gdp::verified]]
static bool check_state(const budget26_params_t& p, const budget26_state_t& s) noexcept {
    return budget26_check_laws(&p, &s);
}

[[gdp::shield("ok")]]
static bool spend(budget26_shield_t& sh, uint64_t amt) noexcept { /* ... */ }
```

Compiling with `/tmp/ftlc-plugins -std=c++23 -O3 app.cpp -o app` automatically writes `app.out/gdp_trust_report.json`, and any tampered certificate or invalid `[[gdp::verified("<sha256>")]]` digest aborts compilation with exact file/line diagnostics.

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

## FTLC 0.5.9 Caveats & Compatibility Matrix

| Area | FTLC 0.5.9 Behavior | How `gdp-wired` Handles It |
|---|---|---|
| **Link-time archives** | No `.o`/`.a`/`.so` linking in standard builds; all sources compile on one command line. | Entire C23 SDK is **source-first** (`c/include/gdp_wired.h` + `c/src/*.c`) with zero external link deps. |
| **Experimental `-fdlopen`** | Disables `-pie`/RELRO on Linux, requires glibc (unavailable on musl/WASI), and keeps separate libc heaps across `.so` boundaries. | `gdp_wired_ffi_bridge.c` uses `rust/crates/gdp-wired-ffi`'s 3-symbol C-ABI (`alloc`/`free`/`call`), frees memory on the allocating side, uses zero callbacks and zero structs-by-value, re-verifies all certs in C23, and defaults cleanly to `-DGDP_WIRED_NO_DLOPEN` static builds. |
| **Sanitizers (No ASan)** | Supports `-fsanitize=undefined`, `-fhardened`, and `--diff-opt`, but **not** `-fsanitize=address`, `-fsanitize-trap=undefined`, `-fno-sanitize=vptr,function`, or `-fstrict-flex-arrays=3`. | `extract-c.ts` adapts flags for opt-in FTLC behavioral `checkC` replay, **refuses** `compiler: 'ftlc'` fail-closed when `safety: true`, preserves Clang ASan/UBSan in `replaySafety`, and labels `ftlcDiffOptCheck` as `ub-diff-opt-only`. |
| **Plugin C23 vs C++23/26** | In FTLC 0.5.9, `__load` works in both strict C23 (`.c`) and C++23/26 (`.cpp`), while `__import` (`'__import' is C++ only`) and whole-program attribute `.check`/`.emit` hooks run in C++ TUs. | `test_c23.c` tests strict C23 `__load` (`.gdp.json` & `.gdpcert`); C23 projects pair `__load` with `emit_c`-generated headers. `test_cxx23.cpp` & `test_cxx26.cpp` exercise full `__load` + `__import` + attributes + `gdp_trust_report.json`. |
| **Compound `__load` extensions** | Stock FTLC 0.5.9's `format_of` (`src/plugin/load.cpp`) uses `path.rfind('.')` (last dot only), routing `*.gdp.json` to `json.cpp` instead of a `.gdp.json` loader. | `gdp_plugin.cpp` registers **both** `.gdp.json` and `.gdpcert`. `build.sh` applies our 15-line longest-suffix patch ([`ftlc-0.5.9-compound-loader.patch`](../c/ftlc-plugin/patches/ftlc-0.5.9-compound-loader.patch)) so `.gdp.json` coexists with `json.cpp`; pass `--no-patch` to use unmodified FTLC 0.5.9 with `.gdpcert`. |
| **C++26 P2900 Contracts** | Under `-std=c++26`, FTLC enforces P2900's rule that any parameter named in a `post(...)` contract must be top-level `const`. | `gdp_plugin.cpp` emits `const T* const p` / `T* const out_st` parameters on generated `init` and `step` functions when targeting `.gdp26` or `"contracts": true`. |
| **No preprocessor in plugin `out.code()`** | Tokens emitted by `.provide` bypass the C preprocessor (`#if` is invalid inside `out.code()`). | `gdp_plugin.cpp` branches in C++ on `in.cxx`, `.gdp26`, and JSON `meta.contracts` instead of emitting preprocessor directives. |
| **`--facts` `-O0` vs `-O3` & uncaught `throw`** | `-O3` inlines/DCE-folds functions; uncaught C++ `throw` lowers to `__ftl_alloc_exc` + `__ftl_uncaught` with `may_throw: null`; indirect calls lower to `__ftl_fnptr_call<Sig>` dispatchers. | Both `core/ftlc-facts.ts` and `effect_ftlc.rs` default to `-O0`, treat `__ftl_alloc_exc`/`__ftl_uncaught`/`__ftl_throw`/`__ftl_rethrow`/`__cxa_throw` as `MayThrow`, propagate effects through all indirect targets, and flag indirect dispatch as `UnknownCall` by default. |
| **`-Wpadding` in `-Wextra`** | FTLC includes `-Wpadding` in `-Wextra` and errors on suboptimal struct field order under `-Werror`. | `gdp_report_t`, `gdp_proof_t`, and `emit_c`'s `<prefix>_step_result_t` are ordered largest-alignment-first (saving 8 bytes each and compiling cleanly under `-Wall -Wextra -Werror`). |
| **Platform & compiler portability** | FTLC tier-1 is x86-64 Linux; GCC 13 uses `-std=c2x` (GCC 14+/Clang 18+ accept `-std=c23`); strict `-std=c23` hides POSIX `strnlen`. | `gdp_wired.h` guards `__int128` via `__SIZEOF_INT128__` with portable 64-bit fallback, uses pure ISO C23 `gdp_strnlen`, and gates `dlopen` cleanly behind `_WIN32` / `__wasi__` / `GDP_WIRED_NO_DLOPEN`. |

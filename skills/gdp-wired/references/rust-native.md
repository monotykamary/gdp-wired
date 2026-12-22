# Rust Native SDK (`gdp-wired`)

Use the Rust workspace (`rust/Cargo.toml`) to author, prove, audit, compose, and ship stateful rules, zero-cost GDP proofs, and runtime shields directly in Rust—backed by `gdp-wired-kernel` with zero solver trust.

For the full per-crate Trusted Computing Base (TCB), statement-faithfulness boundaries, and non-goals, read [`rust/THREAT_MODEL.md`](../../../rust/THREAT_MODEL.md). For Beyond-Cedar hierarchies, proof-carrying `unsafe` / Stage-1 safety, BV SAT+RUP, RustHornBelt `(now, fin)` prophecy borrows, `TrustReport`, and the TS FFI/WASM bridge, load [`frontier-rust-and-bridge.md`](frontier-rust-and-bridge.md).

---

## 1. Crate map & `Cargo.toml` prod vs dev split

The Rust workspace contains 10 crates:

| Crate | Role | TCB? |
|---|---|---|
| `gdp-wired-ir` | Exact `BigInt`/`BigRat`, `Lin`/`BigLin`, AST (`E`, `C`, `Machine`, `Law`, `StepLaw`, `Goal`, `Tree`), `RuleBuilder`, reference evaluator (`eval_e`, `eval_c`, `step_state`, `eval_law`), `search`. | **TCB** |
| `gdp-wired-kernel` | Zero-solver-trust proof checkers (`check`, `check_laws`, `check_step_laws`, `check_k_induction`, `check_big`, `check_q_tree`, `check_cyclic`/`refuse_cyclic`, `counts_ghost`, `word_division`, `check_rup`/`check_sat_model`). | **TCB** |
| `gdp-wired-interchange` | v1.0/v1.1 JSON certificate codec (`to_interchange`, `from_interchange`, `check_document`, `goals_of`) + standalone `gdp-wired-check` CLI binary. | Frontend / Codec |
| `gdp-wired-gdp` | Zero-cost lifetime-branded `Named<'id, T>`, `Brand<'id>`, `GhostToken<'id>` / `GhostCell<'id, T>`, `Proof<Tag, Names>` (0 bytes), `define_proof!`, fail-closed `Guard<Tag>` / `Gate<Tag>`. | Runtime / Type Boundary |
| `gdp-wired-macros` | Proc-macro DSLs: `gdp_rule!`, `gdp_fun!`, `gdp_chart!`, `#[derive(GdpChoice)]`. | Frontend Boundary |
| `gdp-wired-solver` | Untrusted Simplex, Fourier–Motzkin, CDCL(T), EPR, split-tree prover, and bit-vector Tseitin + RUP CDCL SAT (`bv`). | Untrusted |
| `gdp-wired-discover` | Untrusted Houdini `infer_laws`, `prove_k_induction`, BMC (`find_bounded_run`), cyclic proofs (`machine_to_cyclic`, `prove_cyclic`), `find_rank`, `find_never_ends`, `minimize_run`. | Untrusted |
| `gdp-wired-workflows` | `synthesize_guard`, `repair_rule`, `audit_rule`, `bounds_of`, `diff_rules`, `prove_migration`, `contracts`, `check_conflicts`, `keyed_live`, `quorum`, `tables`, `PolicyShield`, `conform_trace`, `emit_rust`, `authz`, `unsafe_safety`, `fast_primitives`, `unsafe_bv`, `unsafe_loops_and_structs`, `unsafe_mir`, `unsafe_concurrency`, `prophecy`, `TrustReport`. | Untrusted search / Runtime audit |
| `gdp-wired` | Batteries-included top-level facade (`use gdp_wired::prelude::*;`) wiring default solver+kernel helpers (`prove_rule`, `prove_steps`, `guard`, `gate`, `shield`, `prove_bv`). | Thin facade |
| `gdp-wired-ffi` | Untrusted C-ABI (`cdylib`) / `wasm32` 3-symbol JSON RPC bridge (`gdp_wired_alloc`, `gdp_wired_free`, `gdp_wired_call`). | Untrusted transport |

**Recommended `Cargo.toml` split:**

- **Production binaries that emit standalone code** (`emit_rust`): keep `gdp-wired` strictly in `[dev-dependencies]` (or a build/test crate), commit the zero-dependency emitted `.rs` module (supports `#![no_std]`), and prove/audit in `cargo test`.
- **Production binaries using `gdp_rule!` / `gdp-wired-gdp` at runtime**: depend on `gdp-wired-ir` + `gdp-wired-macros` + `gdp-wired-gdp` (or `gdp-wired` if proving at startup via `guard`/`gate`/`shield`), and keep heavy verification tests in `#[cfg(test)]` / `[dev-dependencies]`.
- **Note on `crate = ::gdp_wired::ir;`:** `gdp_rule!`, `gdp_fun!`, and `gdp_chart!` default their generated IR path to `::gdp_wired_ir`. If your crate only lists `gdp-wired` in `Cargo.toml` (not `gdp-wired-ir` directly), put `crate = ::gdp_wired::ir;` as the first line inside the macro invocation.

---

## 2. Authoring rules: proc-macro DSLs & `RuleBuilder`

### `#[derive(GdpChoice)]`

Derives finite 0-based choice encodings on non-generic C-like unit enums (implicit or contiguous explicit `= 0, 1, ...` discriminants). Generates `COUNT`, `NAMES`, `as_u64`, `try_from_u64`, `From<Self> for u64`, and `TryFrom<u64> for Self`.

```rust
use gdp_wired::prelude::*;

#[derive(Debug, Clone, Copy, PartialEq, Eq, GdpChoice)]
pub enum TokenAction { Issue = 0, Redeem = 1, Revoke = 2 }
```

### `gdp_rule!`

Compiles both zero-overhead native Rust execution (`<Name>::new`, `.flags(&inp)`, `.step(inp)`, `.state()`, `.params()`, `<Name>Params::to_env()`, `<Name>Input::to_request()`) AND symbolic IR (`<Name>::machine()`, `<Name>::laws()`, `<Name>::step_laws()`). Enforces scope rules at compile time (e.g., rejects input variables or flags inside state `law`s, `after.` in `when`, and `div_by(0)`).

```rust
gdp_rule! {
    crate = ::gdp_wired::ir;
    pub rule OneTimeTokens {
        params { max_issued: Nat }
        inputs { action: TokenAction, token: Nat }
        state  { issued_count: Nat = 0, redeemed_count: Nat = 0 }
        maps   { status: Map<Nat, Nat> = 0, uses: Map<Nat, Nat> = 0 }
        pre    { max_issued <= 100 }
        flags  {
            can_issue  = action == TokenAction::Issue  && status[token] == 0 && issued_count < max_issued;
            can_redeem = action == TokenAction::Redeem && status[token] == 1;
            can_revoke = action == TokenAction::Revoke && status[token] == 1;
        }
        step {
            issued_count   = if can_issue  { issued_count + 1 } else { issued_count };
            redeemed_count = if can_redeem { redeemed_count + 1 } else { redeemed_count };
            status[token]  = if can_issue { 1 } else if can_redeem { 2 } else if can_revoke { 3 } else { status[token] };
            uses[token]    = if can_redeem { uses[token] + 1 } else { uses[token] };
        }
        law issued_bounded("issued never exceeds max_issued") { issued_count <= max_issued }
        law single_use("every token is redeemed at most once") forall t { uses[t] <= 1 }
        law status_range("status stays in 0..=3") { forall |t| status[t] <= 3 }
        law redeemed_implies_used("redeemed matches uses") forall t { (status[t] == 2) => (uses[t] == 1) }
        law unredeemed_unused("only redeemed used") forall t { (status[t] != 2) => (uses[t] == 0) }
        step_law redeem_advances("can_redeem records one use") {
            when { flag::can_redeem }
            then { after.status[token] == 2 && after.uses[token] == before.uses[token] + 1 }
        }
        step_law issued_mono("issued_count is monotonic") {
            then { next.issued_count >= issued_count }
        }
    }
}
```

### `gdp_fun!` (stateless decisions)

Generates `<Name>Input`, `<Name>Output`, compiled `<Name>::run(&inp)`, and symbolic `<Name>::machine()` / `<Name>::laws()`. Reference outputs in laws via `out.<field>`.

```rust
gdp_fun! {
    crate = ::gdp_wired::ir;
    pub fn DocumentAccess {
        inputs { role: Role, clearance: Nat, level: Nat }
        assume { clearance <= 3; level <= 3; }
        returns {
            permit: bool = (role == Role::Guest && level == 0)
                || (role == Role::Staff && level <= clearance)
                || (role == Role::Admin && level <= clearance)
        }
        law guest_only_public("guests only read public") {
            (role == Role::Guest && out.permit) => (level == 0)
        }
    }
}
let v = prove_decision(&DocumentAccess::machine(), &DocumentAccess::laws());
```

### `gdp_chart!` (flat & hierarchical statecharts)

Generates `<Name>Phase`, `<Name>::new`, `.phase()`, `.step(inp)`, `.state()`, and `<Name>::machine()` / `<Name>::laws()`.

```rust
gdp_chart! {
    crate = ::gdp_wired::ir;
    pub chart OrderFlow {
        states { Draft, Submitted, Approved, Cancelled }
        initial Draft;
        inputs { amount: Nat }
        params { limit: Nat }
        state  { total: Nat = 0 }
        transitions {
            Draft -> Submitted when amount <= limit { total = amount; }
            Submitted -> Approved { }
            Draft -> Cancelled { }
        }
        law bounded("total <= limit") { total <= limit }
    }
}
```

### `RuleBuilder` (no-macro builder API)

Use `RuleBuilder` when constructing machines dynamically (e.g., policy compilers, generated rules, or without proc macros):

```rust
let mut r = RuleBuilder::new("quota");
let cap = r.param("cap");
let cost = r.input("cost");
let used = r.state("used", 0);
r.pre(cap.at_least(1));
r.assume(cost.at_least(1));
let allow = r.flag("allow", (used.clone() + cost.clone()).at_most(&cap));
r.set_state(&used, when(allow.clone(), used.clone() + cost.clone(), used.clone()));
let law = r.law("used <= cap", used.at_most(&cap));
let step_law = r.step_law("allow implies positive cost", Some(allow), cost.at_least(1));
let m = r.build();
```

Maps use `r.map("Used", 0)` / `r.input_map("enter")`, `m_ref.at(&k)`, `m_ref.set(&k, val)`, `m_ref.bump(&k, cond)`, `r.set_map(...)`, and `r.forall_law("...", "k", cond)`.

---

## 3. Proving, discovery & falsification

All convenience functions live in `gdp_wired::prelude::*` and require `v.proven && v.checked` (verified by `gdp-wired-kernel`):

| Function | Purpose |
|---|---|
| `prove_rule(&m, &laws) -> Verdict` | 1-inductive invariant proof via `gdp-wired-solver` + `gdp-wired-kernel`. |
| `prove_rule_auto(&m, &laws) -> Verdict` | Tries 1-induction first; automatically falls back to Houdini `infer_laws` (`prove_with_inference`) if stuck. |
| `prove_steps(&m, &laws, &step_laws) -> Verdict` | Proves inductive `laws` together with 1-step / k-step `step_laws`. |
| `prove_decision(&m, &laws) -> Verdict` | Proves stateless decision laws (`gdp_fun!` or stateless flag/input machines). |
| `prove_liveness(&m, &laws, &liveness) -> Verdict` | Proves weak- or strong-fairness `Liveness` (`from`, `to`, `rank`, `helpful: Some(vec![Helpful { when, request }])`, `fairness: Some(Fairness::Weak \| Strong)`). |
| `prove_k_induction(&m, &laws, &target, max_k, &mut opts)` | Proves `target` by k-induction up to `max_k` (or fixed `prove_k_induction_with_k`). |
| `infer_laws(&m, &laws, &InferOptions::default()) -> Inferred` | Houdini helper-invariant discovery returning `Inferred { laws, proven, checked, verdict }`. |
| `machine_to_cyclic(&m, &laws, &mut opts)` / `refuse_cyclic` / `prove_cyclic` | Translates a machine proof to a cyclic proof graph and verifies global trace descent in `gdp-wired-kernel`. |
| `find_rank(&loop_def, &laws, &mut opts)` / `find_never_ends(&loop_def, &mut opts)` | Loop termination rank synthesis or recurrent nontermination witness (`kernel::check_recur`). |
| `search(&m, &law, max_steps, max_runs) -> Option<Counterexample>` | Concrete counterexample search from initial state. |
| `find_bounded_run(&m, &law, &BmcOptions { max_depth, .. }) -> Option<BoundedRun>` | Symbolic bounded model checking (BMC) counterexample search. |
| `minimize_run(&m, &law, &cex) -> Counterexample` | Shrinks a failing run to a minimal counterexample (replayable via `step_state` or compiled `.step`). |

---

## 4. Workflows, runtime shields, codegen & CLI

- **Guard synthesis & repair:**
  - `synthesize_guard(&draft, "admit", &laws, &SynthesizeGuardOptions { reads, check_weakest: true, prove_opts })` (and `synthesize_guard_with_steps`) returns `SynthesizeGuardResult { proven, checked, weakest, guard, guard_source, repaired, tight_witness, .. }`.
  - `repair_rule(&draft, "admit", &laws, &opts) -> Option<Machine>` patches the flag directly via `replace_flag`.
- **Hygiene audit & extremal bounds:**
  - `audit_rule(&m, &laws, &step_laws, &mut opts) -> AuditReport` (`clean`, `pre_unsatisfiable`, `assume_unsatisfiable`, `dead_flags`, `always_true_flags`, `vacuous_step_laws`, `shadowed_arms`).
  - `bounds_of(&m, &laws, &E::var("s"), &["b".into(), "m".into()], BoundDirection::Upper, &mut opts) -> BoundsReport` (discovers tight symbolic bounds like `b + m` with `tight_witness`).
- **Rule evolution & migrations:**
  - `diff_rules(&old_m, &new_m, &DiffOptions { compare_flag_old, compare_flag_new, old_laws, state_map, prove_opts }) -> DiffRulesResult` classifying `DiffKind::{Equivalent, StrictlyTighter, StrictlyLooser, Incomparable, Unknown}` with `newly_allowed` / `newly_denied` witnesses.
  - `prove_migration(&v1, &v2, &MigrationOptions { v1_laws, v2_laws, migrate, preserves, prove_opts }) -> MigrationResult` (`proven`, `checked`, `v1_ok`, `transfer_ok`, `v2_from_any_ok`).
- **Multi-rule conflicts & modular contracts:**
  - `check_conflicts(&entries, &CheckConflictsOptions::default()) -> ConflictReport` checks schema/init mismatches, unsatisfiability, Owicki–Gries interference across shared state (`MachineEntry { name, machine, laws, step_laws, bindings }`), decision diffs, and cross-rule dead flags.
  - `prove_contract(&m, &contract, &extra_laws, &mut opts) -> ContractCertificate` and `prove_with_contracts(&consumer, &[contract], &laws, &mut opts) -> Verdict` for assume-guarantee `Contract { name, shared_state, shared_maps, rely, guarantee }`.
- **Per-key liveness:**
  - `prove_leads_to_for_all(&m, &laws, &KeyedLivenessSpec { name, key_var, from, to, rank, helpful, fairness }, &mut opts)`.
- **Runtime `PolicyShield` & trace conformance:**
  - `shield(m, params, laws, step_laws) -> Result<PolicyShield, ShieldInitError>` proves first and refuses unproven rules (`ShieldInitError::Unproven`).
  - `s.enforce("admit", &req, || Ok::<_, E>(action())) -> Result<T, ShieldError<E>>` runs the closure only when the proven flag admits the step; returns `Err(ShieldError::Denied(ShieldDenied { .. }))` otherwise.
  - `s.snapshot()` / `ShieldSnapshot::{to_json, from_json}` / `s.restore(snap)` for persistence; `s.to_trace_jsonl()` + `conform_trace(&m, &params, &jsonl, &laws)` + `format_trace_report(&rep)` for offline audit verification; `red_team(&m, &laws, max_steps, max_runs) -> RedTeamReport`.
- **Standalone Rust emission (`emit_rust`):**
  - `emit_rust(&m, &EmitRsOptions::new().module_name("BudgetStandalone").no_std(true).provenance_law(name, proven, checked))` outputs a self-contained zero-dependency `.rs` file with FIPS 180-4 `sha256:` canonical machine digest and exact `SAFE_MAX` (`2^53 - 1`) checks.
- **Interchange certificates & `gdp-wired-check` CLI:**
  - `to_interchange(&Certificate::Laws { machine, laws, proof }, None)` / `from_interchange(&doc)` / `check_document(&doc)`.
  - Standalone zero-solver binary (`gdp-wired-interchange`):
    ```sh
    cargo run --release --manifest-path rust/Cargo.toml -p gdp-wired-interchange --bin gdp-wired-check -- [--json] [--goals <out.json>] <cert.json>
    ```
    Exits `0` if every claim is accepted, `1` if refused/malformed, `2` on usage or `--goals` error.

---

## 5. Zero-cost Rust GDP (`gdp-wired-gdp`)

`gdp-wired-gdp` combines compile-time **invariant lifetime branding** (`Named<'id, T>`, `Brand<'id>`) with zero-sized (`size_of == 0`, `align_of == 1`, `Send + Sync`) proof tokens minted solely by kernel-checked `Guard<Tag>` and `Gate<Tag>` constructors:

```rust
mod doc_authority {
    use gdp_wired::prelude::*;

    define_proof!(
        /// Sealed proof tag; `CanRead::prover()` is private to `doc_authority`.
        pub struct CanRead;
        // Multi-tag const syntax also supported: `pub struct CanAdmin => CAN_ADMIN;`
    );

    pub fn build_guard(m: Machine, laws: Vec<Law>) -> Result<Guard<CanRead>, Unproven> {
        // Facade `guard(...)` runs `prove_decision` + kernel check and fails closed on any error.
        guard(CanRead::prover(), m, "permit", Env::new(), laws)
    }
}

// Sensitive sink: callers CANNOT swap `user` and `doc` or forge `Proof<CanRead, _>` at compile time!
fn read_secret<'a, 'b, 'u, 'd>(
    user: &'a Named<'u, String>,
    doc: &'b Named<'d, u64>,
    _proof: Proof<doc_authority::CanRead, (&'a Named<'u, String>, &'b Named<'d, u64>)>,
) -> String {
    format!("{}:doc#{}", user.value(), doc.value())
}

// Mint under fresh invariant lifetimes via `name`, `name2`, or `name3`:
name2("bob".to_string(), 99u64, |u, d| {
    // Also accepts copyable 0-byte `(u.brand(), d.brand())` tokens!
    if let Some(proof) = access_guard.mint(&req, (&u, &d)) {
        let _ = read_secret(&u, &d, proof);
    }
});
```

- **Stateful `Gate<Tag>`:** construct with `gate(Redeemed::prover(), OneTimeTokens::machine(), "can_redeem", params, laws, step_laws, initial_state)`. Call `token_gate.request(&req, &tok)` to advance state and mint `Option<Proof<Redeemed, &Named<'t, u64>>>`; disallowed requests (failed `assume` or `> SAFE_MAX`) return `None` and leave state untouched. Persist state with `.state()` / `.restore_state(st)` / `initial_state`.
- **Fail-closed guarantees:** `Guard::new` and `Gate::new` (as well as `from_verified` / `with_verifier`) refuse empty laws, missing flags, missing params, failing `pre`, `verdict.proven == false`, `verdict.checked == false`, and (`Guard`) non-empty `verdict.assumes`.
- **Zero-cost `GhostToken<'id>` / `GhostCell<'id, T>` (`gdp_wired_gdp::ghost_cell`):** invariant-lifetime interior mutability (`size_of::<GhostToken>() == 0`, `#[repr(transparent)]`, `as_slice_of_cells`) enabling cyclic and graph structures without `RefCell` panics or raw-pointer aliasing UB.
- **Zero runtime cost:** `size_of::<Proof<Tag, Names>>() == 0`, `size_of::<Brand<'_>>() == 0`, `size_of::<Prover<Tag>>() == 0`, `size_of::<GhostToken<'_>>() == 0`, and `size_of::<Named<'_, T>>() == size_of::<T>()`.

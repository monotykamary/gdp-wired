//! End-to-end 10-pillar showcase test suite for the `gdp-wired` top-level Rust facade.
//!
//! Every test imports `use gdp_wired::prelude::*;` and exercises the full stack:
//! 1. `gdp_rule!` `Budget` + `prove_rule` + interchange round-trip & `UncappedBudget` refutation/minimization
//! 2. `gdp_rule!` `OneTimeTokens` (maps, flags, `GdpChoice`, `forall`, `step_law`) + zero-cost `gate`
//! 3. `gdp_fun!` `DocumentAccess` + `prove_decision` + zero-cost `guard` + `name2` 0-byte `Proof`
//! 4. `gdp_chart!` `OrderFlow` (compiled execution + `prove_rule`)
//! 5. `shield` + `enforce` allow/deny + `snapshot`/`restore` + `to_trace_jsonl` -> `conform_trace` + `red_team`
//! 6. `synthesize_guard` + `audit_rule` + `bounds_of` + `diff_rules` + `prove_migration` + `check_conflicts`
//! 7. Beyond-Cedar `TreeHierarchy` + `EntityDag` + `MutableHierarchyBuilder` (grant/revoke/spend) + `PolicySpec`
//! 8. Proof-carrying `unsafe` `RingBuffer<T>` + `CheckedSlice` + `InitSlot` + Stage-1 `check_rust_safety`
//! 9. BV SAT RUP `prove_bv` (`average(u32, u32)`) + unified `TrustReport` (`is_clean`, `render_text`, `to_json`)
//! 10. `emit_rust` standalone `.rs` codegen + `infer_laws` / `prove_rule_auto` + `prove_k_induction` + `machine_to_cyclic`

use gdp_wired::prelude::*;
use indexmap::IndexMap;
use serde::{Deserialize, Serialize};
use std::cell::Cell;
use std::collections::BTreeMap;
use std::mem::{size_of, size_of_val};
use std::rc::Rc;

// =================================================================================================
// Shared DSL definitions used across multiple showcase pillars
// =================================================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize, GdpChoice)]
pub enum TokenAction {
    Issue = 0,
    Redeem = 1,
    Revoke = 2,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize, GdpChoice)]
pub enum Role {
    Guest = 0,
    Staff = 1,
    Admin = 2,
}

gdp_rule! {
    /// Bounded spending budget rule.
    pub rule Budget {
        params { b: Nat, m: Nat }
        inputs { c: Nat }
        state  { s: Nat = 0 }
        pre    { b <= 1000 }
        assume { c <= 500 }
        flags  { admit = s < b; }
        step {
            s = if flag::admit { s + min(c, m) } else { s };
        }
        law bounded("spend stays within b + m") {
            s <= b + m
        }
        step_law mono("s never decreases") {
            when { s < b }
            then { after.s >= before.s }
        }
        step_law bounded_inc("each step increases s by at most m") {
            then { s_next <= s + m }
        }
    }
}

gdp_rule! {
    /// Intentionally buggy budget rule missing the per-step `min(c, m)` cap.
    pub rule UncappedBudget {
        params { b: Nat, m: Nat }
        inputs { c: Nat }
        state  { s: Nat = 0 }
        flags  { admit = s < b; }
        step   { s = if flag::admit { s + c } else { s }; }
        law bounded("spend stays within b + m") { s <= b + m }
    }
}

gdp_rule! {
    /// Stateful one-time token issuer/redeemer exercising maps, flags, `GdpChoice`, `forall`, and `step_law`.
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
            status[token]  = if can_issue {
                1
            } else if can_redeem {
                2
            } else if can_revoke {
                3
            } else {
                status[token]
            };
            uses[token]    = if can_redeem { uses[token] + 1 } else { uses[token] };
        }
        law issued_bounded("issued never exceeds max_issued") {
            issued_count <= max_issued
        }
        law single_use("every token is redeemed at most once") forall t {
            uses[t] <= 1
        }
        law status_range("every token status stays in 0..=3") {
            forall |t| status[t] <= 3
        }
        law redeemed_implies_used("redeemed status matches uses") forall t {
            (status[t] == 2) => (uses[t] == 1)
        }
        law unredeemed_unused("only redeemed tokens have been used") forall t {
            (status[t] != 2) => (uses[t] == 0)
        }
        step_law no_double_redeem("a redeemed token stays redeemed") forall t {
            then {
                (before.status[t] == 2) => (after.status[t] == 2 && after.uses[t] == before.uses[t])
            }
        }
        step_law redeem_advances("can_redeem records exactly one use") {
            when { flag::can_redeem }
            then { after.status[token] == 2 && after.uses[token] == before.uses[token] + 1 }
        }
        step_law issued_mono("issued_count is monotonic") {
            then { next.issued_count >= issued_count }
        }
    }
}

gdp_fun! {
    /// Stateless document access policy.
    crate = ::gdp_wired::ir;
    pub fn DocumentAccess {
        inputs { role: Role, clearance: Nat, level: Nat }
        assume { clearance <= 3; level <= 3; }
        returns {
            permit: bool = (role == Role::Guest && level == 0)
                || (role == Role::Staff && level <= clearance)
                || (role == Role::Admin && level <= clearance)
        }
        law guest_only_public("guests may only read public documents") {
            (role == Role::Guest && out.permit) => (level == 0)
        }
        law non_public_requires_clearance("above public requires clearance >= level") {
            (out.permit && level > 0) => (level <= clearance)
        }
        law admin_cleared_allowed("cleared admin is always permitted") {
            (role == Role::Admin && level <= clearance) => out.permit
        }
    }
}

gdp_chart! {
    /// Order lifecycle statechart.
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

// =================================================================================================
// Pillar 1: `gdp_rule!` Budget + `prove_rule` + interchange round-trip & UncappedBudget refutation
// =================================================================================================

#[test]
fn pillar_01_budget_compiled_proven_interchange_and_uncapped_refutation() {
    // 1. Compiled zero-overhead Rust execution on `Budget`
    let mut b = Budget::new(BudgetParams { b: 100, m: 30 }).unwrap();
    assert_eq!(b.state().s, 0);
    assert!(b.flags(&BudgetInput { c: 50 }).admit);
    b.step(BudgetInput { c: 50 }).unwrap();
    assert_eq!(b.state().s, 30);
    b.step(BudgetInput { c: 100 }).unwrap();
    assert_eq!(b.state().s, 60);
    b.step(BudgetInput { c: 100 }).unwrap();
    assert_eq!(b.state().s, 90);
    b.step(BudgetInput { c: 100 }).unwrap();
    assert_eq!(b.state().s, 120); // <= b + m = 130, now >= b = 100
    assert!(!b.flags(&BudgetInput { c: 10 }).admit);
    b.step(BudgetInput { c: 10 }).unwrap();
    assert_eq!(b.state().s, 120);

    // 2. Automatic kernel-checked proof via `prove_rule` and `prove_steps`
    let m = Budget::machine();
    let laws = Budget::laws();
    let step_laws = Budget::step_laws();

    let v = prove_rule(&m, &laws);
    assert!(v.proven && v.checked, "Budget laws must prove & check: {v:?}");
    let vs = prove_steps(&m, &laws, &step_laws);
    assert!(
        vs.proven && vs.checked,
        "Budget step_laws must prove & check: {vs:?}"
    );

    // 3. Interchange export, lossless round-trip decode, and standalone kernel check
    let cert = Certificate::Laws {
        machine: m.clone(),
        laws: laws.clone(),
        proof: v.proof.clone().expect("LawsProof attached to Verdict"),
    };
    let doc = to_interchange(&cert, None).expect("interchange encode");
    let (decoded, version, _meta) = from_interchange(&doc).expect("interchange decode");
    assert_eq!(decoded, cert);
    assert!(gdp_wired::interchange::VERSIONS.contains(&version.as_str()));
    let report = check_document(&doc);
    assert!(report.accepted, "interchange check_document failed: {report:?}");
    assert_eq!(report.kind.as_deref(), Some("laws"));

    // 4. `UncappedBudget`: refuted by prover + counterexample found & minimized + replayed natively
    let bad_m = UncappedBudget::machine();
    let bad_laws = UncappedBudget::laws();
    let bad_v = prove_rule(&bad_m, &bad_laws);
    assert!(!bad_v.proven, "UncappedBudget must NOT be proven");

    let cex = search(&bad_m, &bad_laws[0], 4, 200).expect("must find counterexample");
    let shrunk = minimize_run(&bad_m, &bad_laws[0], &cex);
    assert!(!shrunk.trace.is_empty());
    assert!(shrunk.trace.len() <= cex.trace.len());
    assert!(
        !eval_law(&bad_laws[0], &shrunk.params, &shrunk.final_state, &bad_m).unwrap(),
        "minimized counterexample must still break the law"
    );

    let mut native_bad = UncappedBudget::new(UncappedBudgetParams {
        b: shrunk.params["b"],
        m: shrunk.params["m"],
    })
    .unwrap();
    for req in &shrunk.trace {
        native_bad
            .step(UncappedBudgetInput {
                c: req.scalars["c"],
            })
            .unwrap();
    }
    assert_eq!(native_bad.state().s, shrunk.final_state.scalars["s"]);
    assert!(native_bad.state().s > native_bad.params().b + native_bad.params().m);
}

// =================================================================================================
// Pillar 2: `gdp_rule!` OneTimeTokens + zero-cost `gate(Redeemed::prover(), ...)`
// =================================================================================================

mod token_authority {
    use super::*;

    define_proof!(
        /// Zero-sized proof that a one-time token was validly redeemed exactly once.
        pub struct Redeemed;
    );

    #[allow(clippy::result_large_err)]
    pub fn build_token_gate(max_issued: u64) -> Result<Gate<Redeemed>, Unproven> {
        gate(
            Redeemed::prover(),
            OneTimeTokens::machine(),
            "can_redeem",
            OneTimeTokensParams { max_issued }.to_env(),
            OneTimeTokens::laws(),
            OneTimeTokens::step_laws(),
            None,
        )
    }
}

#[test]
fn pillar_02_one_time_tokens_and_zero_cost_gate() {
    use token_authority::{build_token_gate, Redeemed};

    // Proof token is strictly zero-sized (0 bytes at runtime).
    assert_eq!(size_of::<Proof<Redeemed, &Named<'_, u64>>>(), 0);

    // Consumer requiring a branded `Proof<Redeemed, _>` bound to the exact token.
    fn perform_password_reset<'a, 't>(
        token: &'a Named<'t, u64>,
        proof: Proof<Redeemed, &'a Named<'t, u64>>,
    ) -> (&'static str, u64) {
        assert_eq!(size_of_val(&proof), 0);
        (proof.kind(), *token.value())
    }

    // `gate(...)` automatically proves all 4 invariant laws + 2 step laws via the kernel!
    let mut token_gate = build_token_gate(5).expect("OneTimeTokens gate must prove & build");
    assert!(token_gate.verdict().proven && token_gate.verdict().checked);

    let mut native = OneTimeTokens::new(OneTimeTokensParams { max_issued: 5 }).unwrap();

    name(42u64, |tok| {
        let redeem_inp = OneTimeTokensInput {
            action: TokenAction::Redeem,
            token: *tok.value(),
        };
        let issue_inp = OneTimeTokensInput {
            action: TokenAction::Issue,
            token: *tok.value(),
        };

        // Redeem before issue -> None
        assert!(token_gate.request(&redeem_inp.to_request(), &tok).is_none());
        native.step(redeem_inp.clone()).unwrap();
        assert_eq!(native.state().redeemed_count, 0);

        // Issue token 42 -> transitions state, flag `can_redeem` is false -> None
        assert!(token_gate.request(&issue_inp.to_request(), &tok).is_none());
        native.step(issue_inp.clone()).unwrap();
        assert_eq!(native.state().issued_count, 1);

        // First redeem succeeds and mints a 0-byte `Proof<Redeemed, &Named<'t, u64>>`!
        let proof = token_gate
            .request(&redeem_inp.to_request(), &tok)
            .expect("first redeem after issue must mint Proof<Redeemed>");
        assert_eq!(perform_password_reset(&tok, proof), ("Redeemed", 42));
        native.step(redeem_inp.clone()).unwrap();
        assert_eq!(native.state().redeemed_count, 1);
        assert_eq!(native.state().uses.get(&42), Some(&1));

        // Second redeem is denied forever!
        assert!(token_gate.request(&redeem_inp.to_request(), &tok).is_none());
        // Attempting to re-issue and re-redeem is also denied!
        assert!(token_gate.request(&issue_inp.to_request(), &tok).is_none());
        assert!(token_gate.request(&redeem_inp.to_request(), &tok).is_none());
    });
}

// =================================================================================================
// Pillar 3: `gdp_fun!` DocumentAccess + zero-cost `guard(CanRead::prover(), ...)` + `name2`
// =================================================================================================

mod doc_authority {
    use super::*;

    define_proof!(
        /// Zero-sized proof that a branded user is authorized to read a branded document.
        pub struct CanRead;
    );

    #[allow(clippy::result_large_err)]
    pub fn build_access_guard() -> Result<Guard<CanRead>, Unproven> {
        let mut r = RuleBuilder::new("DocumentAccessGuard");
        let role = r.input("role");
        let clearance = r.input("clearance");
        let level = r.input("level");
        r.assume(all([role.at_most(2), clearance.at_most(3), level.at_most(3)]));

        let guest_ok = role.eq_to(Role::Guest.as_u64()).and(level.eq_to(0));
        let staff_ok = role
            .eq_to(Role::Staff.as_u64())
            .and(level.at_most(&clearance));
        let admin_ok = role
            .eq_to(Role::Admin.as_u64())
            .and(level.at_most(&clearance));
        let permit = r.flag("permit", any([guest_ok, staff_ok, admin_ok]));

        let laws = vec![
            r.law(
                "guests may only read public documents",
                role.eq_to(Role::Guest.as_u64())
                    .and(permit.clone())
                    .implies(level.eq_to(0)),
            ),
            r.law(
                "above public requires clearance >= level",
                permit.clone().and(level.gt(0)).implies(level.at_most(&clearance)),
            ),
            r.law(
                "cleared admin is always permitted",
                role.eq_to(Role::Admin.as_u64())
                    .and(level.at_most(&clearance))
                    .implies(permit),
            ),
        ];
        guard(CanRead::prover(), r.build(), "permit", Env::new(), laws)
    }
}

#[test]
fn pillar_03_document_access_fun_and_zero_cost_guard_with_name2() {
    use doc_authority::{build_access_guard, CanRead};

    // 1. Prove `gdp_fun!` `DocumentAccess` via `prove_decision`
    let fun_v = prove_decision(&DocumentAccess::machine(), &DocumentAccess::laws());
    assert!(
        fun_v.proven && fun_v.checked,
        "DocumentAccess laws must be kernel-proven: {fun_v:?}"
    );

    // 2. Construct zero-cost `Guard<CanRead>` automatically verified by the solver+kernel
    let access_guard = build_access_guard().expect("DocumentAccessGuard must prove & build");
    assert!(access_guard.verdict().proven && access_guard.verdict().checked);
    assert_eq!(
        size_of::<Proof<CanRead, (&Named<'_, String>, &Named<'_, u64>)>>(),
        0
    );

    fn read_secret<'a, 'b, 'u, 'd>(
        user: &'a Named<'u, String>,
        doc: &'b Named<'d, u64>,
        proof: Proof<CanRead, (&'a Named<'u, String>, &'b Named<'d, u64>)>,
    ) -> String {
        assert_eq!(size_of_val(&proof), 0);
        format!("{}:{}:doc#{}", proof.kind(), user.value(), doc.value())
    }

    // 3. Exhaustively verify compiled `DocumentAccess::run` matches `access_guard.mint`
    //    and mint 0-byte proofs under `name2(&user, &doc, ...)`!
    let user_name = "alice".to_string();
    let doc_id = 77u64;
    name2(&user_name, &doc_id, |u, d| {
        for role in [Role::Guest, Role::Staff, Role::Admin] {
            for clearance in 0..=3 {
                for level in 0..=3 {
                    let inp = DocumentAccessInput {
                        role,
                        clearance,
                        level,
                    };
                    let fun_out = DocumentAccess::run(&inp);
                    let req = Request::from_scalars([
                        ("role", role.as_u64()),
                        ("clearance", clearance),
                        ("level", level),
                    ]);
                    let minted = access_guard.mint(&req, (&u, &d));
                    assert_eq!(minted.is_some(), fun_out.permit);
                    if let Some(proof) = minted {
                        assert_eq!(size_of_val(&proof), 0);
                    }
                }
            }
        }

        // Fail-closed check: out-of-range level=4 violates `assume` -> None
        let bad_req = Request::from_scalars([
            ("role", Role::Admin.as_u64()),
            ("clearance", 4),
            ("level", 4),
        ]);
        assert!(access_guard.mint(&bad_req, (&u, &d)).is_none());
    });

    name2("bob".to_string(), 99u64, |u, d| {
        let ok_req = Request::from_scalars([
            ("role", Role::Admin.as_u64()),
            ("clearance", 3),
            ("level", 2),
        ]);
        let proof = access_guard
            .mint(&ok_req, (&u, &d))
            .expect("cleared admin must mint Proof<CanRead>");
        assert_eq!(read_secret(&u, &d, proof), "CanRead:bob:doc#99");
    });
}

// =================================================================================================
// Pillar 4: `gdp_chart!` OrderFlow (compiled execution + `prove_rule`)
// =================================================================================================

#[test]
fn pillar_04_order_flow_chart_compiled_and_proven() {
    let mut flow = OrderFlow::new(OrderFlowParams { limit: 250 }).unwrap();
    assert_eq!(flow.phase(), OrderFlowPhase::Draft);
    flow.step(OrderFlowInput { amount: 180 }).unwrap();
    assert_eq!(flow.phase(), OrderFlowPhase::Submitted);
    assert_eq!(flow.state().total, 180);
    flow.step(OrderFlowInput { amount: 999 }).unwrap();
    assert_eq!(flow.phase(), OrderFlowPhase::Approved);
    assert_eq!(flow.state().total, 180);

    let mut cancelled = OrderFlow::new(OrderFlowParams { limit: 250 }).unwrap();
    cancelled.step(OrderFlowInput { amount: 300 }).unwrap();
    assert_eq!(cancelled.phase(), OrderFlowPhase::Cancelled);
    assert_eq!(cancelled.state().total, 0);

    let v = prove_rule(&OrderFlow::machine(), &OrderFlow::laws());
    assert!(
        v.proven && v.checked,
        "OrderFlow chart invariant must be kernel-proven: {v:?}"
    );
}

// =================================================================================================
// Pillar 5: `shield` + `enforce` + `snapshot`/`restore` + `to_trace_jsonl` -> `conform_trace`
// =================================================================================================

#[test]
fn pillar_05_policy_shield_enforce_snapshot_restore_trace_and_red_team() {
    let params = BudgetParams { b: 100, m: 40 }.to_env();
    let mut s = shield(
        Budget::machine(),
        params.clone(),
        Budget::laws(),
        Budget::step_laws(),
    )
    .expect("Budget shield must prove & initialize");

    // 1. `enforce` allows within budget and executes action closure
    let mut executed = 0usize;
    let r1 = s.enforce("admit", &BudgetInput { c: 50 }.to_request(), || {
        executed += 1;
        Ok::<_, &str>("step1")
    });
    assert_eq!(r1.unwrap(), "step1");
    assert_eq!(s.state().scalars["s"], 40);

    // 2. Capture JSON-serializable snapshot
    let snap = s.snapshot();
    let snap_json = snap.to_json().expect("snapshot JSON serialize");
    let snap_rt = ShieldSnapshot::from_json(&snap_json).expect("snapshot JSON deserialize");
    assert_eq!(snap_rt, snap);

    // 3. Drain remaining budget: 40 -> 80 -> 120 (>= b = 100)
    assert!(s
        .enforce("admit", &BudgetInput { c: 40 }.to_request(), || {
            executed += 1;
            Ok::<_, &str>(())
        })
        .is_ok());
    assert!(s
        .enforce("admit", &BudgetInput { c: 40 }.to_request(), || {
            executed += 1;
            Ok::<_, &str>(())
        })
        .is_ok());
    assert_eq!(s.state().scalars["s"], 120);

    // 4. Subsequent request is DENIED and action closure never runs!
    let denied = s.enforce("admit", &BudgetInput { c: 10 }.to_request(), || {
        executed += 1;
        Ok::<_, &str>(())
    });
    assert!(denied.unwrap_err().is_denied());
    assert_eq!(executed, 3);

    // 5. Export JSONL audit trail and confirm conformance against the machine + laws!
    let jsonl = s.to_trace_jsonl();
    let trace_rep = conform_trace(&Budget::machine(), &params, &jsonl, &Budget::laws());
    assert!(
        trace_rep.ok,
        "shield trace must conform to Budget machine & laws: {}",
        format_trace_report(&trace_rep)
    );
    assert_eq!(trace_rep.steps, 4);

    // 6. Restore snapshot and verify state rewound to s = 40 and admits again
    s.restore(snap_rt);
    assert_eq!(s.state().scalars["s"], 40);
    assert!(s
        .enforce("admit", &BudgetInput { c: 25 }.to_request(), || {
            Ok::<_, &str>("admitted after restore")
        })
        .is_ok());
    assert_eq!(s.state().scalars["s"], 65);

    // 7. `shield` refuses unproven rules fail-closed, and `red_team` finds concrete attack
    let bad_shield = shield(
        UncappedBudget::machine(),
        UncappedBudgetParams { b: 100, m: 40 }.to_env(),
        UncappedBudget::laws(),
        Vec::new(),
    );
    assert!(matches!(bad_shield, Err(ShieldInitError::Unproven { .. })));

    let rt = red_team(&UncappedBudget::machine(), &UncappedBudget::laws(), 4, 200);
    assert!(!rt.safe);
    assert!(!rt.attacks.is_empty());
}

// =================================================================================================
// Pillar 6: `synthesize_guard`, `audit_rule`, `bounds_of`, `diff_rules`, `prove_migration`,
//           `check_conflicts` (Owicki–Gries interference + conflict-free proof)
// =================================================================================================

#[test]
fn pillar_06_synthesis_audit_bounds_diff_migration_and_owicki_gries_conflicts() {
    let mut opts = ProveOptions::default();

    // 1. `synthesize_guard` + `repair_rule`: draft unguarded budget -> weakest guard `s <= b`
    let mut rb = RuleBuilder::new("draft-budget");
    let b = rb.param("b");
    let m = rb.param("m");
    let c = rb.input("c");
    let s = rb.state("s", 0);
    let admit = rb.flag("admit", Cond::yes());
    rb.set_state(&s, when(admit, s.clone() + min(c, m.clone()), s.clone()));
    let bounded = rb.law("spend stays within b + m", s.at_most(b + m));
    let draft = rb.build();

    let synth_opts = SynthesizeGuardOptions {
        reads: vec!["s".into(), "b".into(), "m".into()],
        check_weakest: true,
        prove_opts: ProveOptions::default(),
    };
    let synth = synthesize_guard(&draft, "admit", std::slice::from_ref(&bounded), &synth_opts);
    assert!(synth.proven && synth.checked && synth.weakest);
    assert_eq!(synth.guard_source.as_deref(), Some("s <= b"));
    let repaired = repair_rule(&draft, "admit", std::slice::from_ref(&bounded), &synth_opts)
        .expect("repair_rule must succeed");
    assert!(prove_rule(&repaired, std::slice::from_ref(&bounded)).proven);

    // 2. `audit_rule`: clean rule passes; dirty rule with dead flag fails hygiene
    let clean_audit = audit_rule(&Budget::machine(), &Budget::laws(), &Budget::step_laws(), &mut opts);
    assert!(clean_audit.clean, "Budget should audit clean: {clean_audit:?}");

    let mut rb_dirty = RuleBuilder::new("dirty");
    let x = rb_dirty.input("x");
    let st = rb_dirty.state("st", 0);
    let _dead = rb_dirty.flag("impossible", x.eq_to(0).and(x.eq_to(1)));
    rb_dirty.set_state(&st, st.clone());
    let dirty_audit = audit_rule(&rb_dirty.build(), &[], &[], &mut opts);
    assert!(!dirty_audit.clean);
    assert_eq!(dirty_audit.dead_flags, vec!["impossible".to_string()]);

    // 3. `bounds_of`: discovers exact tight upper bound `b + m` on Budget
    let brep = bounds_of(
        &Budget::machine(),
        &[],
        &E::var("s"),
        &["b".into(), "m".into()],
        BoundDirection::Upper,
        &mut opts,
    );
    let upper = brep.upper.expect("upper bound");
    assert!(upper.proven && upper.checked && upper.tight);
    assert_eq!(upper.text, "b + m");

    // 4. `diff_rules` & `prove_migration`: quota v1 (`used`) -> v2 (`remaining = cap - used`)
    let mut rb_v1 = RuleBuilder::new("quota-v1");
    let cap1 = rb_v1.param("cap");
    let cost1 = rb_v1.input("cost");
    let used1 = rb_v1.state("used", 0);
    let allow1 = rb_v1.flag("allow", (used1.clone() + cost1.clone()).at_most(&cap1));
    rb_v1.set_state(&used1, when(allow1, used1.clone() + cost1, used1.clone()));
    let v1_law = rb_v1.law("used <= cap", used1.at_most(cap1));
    let v1 = rb_v1.build();

    let mut rb_v1_tight = RuleBuilder::new("quota-v1-tight");
    let cap_t = rb_v1_tight.param("cap");
    let cost_t = rb_v1_tight.input("cost");
    let used_t = rb_v1_tight.state("used", 0);
    let allow_t = rb_v1_tight.flag(
        "allow",
        (used_t.clone() + cost_t.clone())
            .at_most(&cap_t)
            .and(cost_t.at_most(10)),
    );
    rb_v1_tight.set_state(&used_t, when(allow_t, used_t.clone() + cost_t, used_t.clone()));
    let v1_tight = rb_v1_tight.build();

    let mut id_map = IndexMap::new();
    id_map.insert("used".to_string(), E::var("used"));
    let diff = diff_rules(
        &v1,
        &v1_tight,
        &DiffOptions {
            compare_flag_old: "allow".into(),
            compare_flag_new: "allow".into(),
            old_laws: vec![v1_law.clone()],
            state_map: id_map,
            prove_opts: ProveOptions::default(),
        },
    );
    assert_eq!(diff.classification, DiffKind::StrictlyTighter);
    assert!(diff.newly_allowed.proven && diff.newly_allowed.checked);
    assert!(!diff.newly_allowed.possible);
    assert!(diff.newly_denied.possible);

    let mut rb_v2 = RuleBuilder::new("quota-v2");
    let cap2 = rb_v2.param("cap");
    let cost2 = rb_v2.input("cost");
    let rem2 = rb_v2.state("remaining", &cap2);
    let allow2 = rb_v2.flag("allow", cost2.at_most(&rem2));
    rb_v2.set_state(&rem2, when(allow2, rem2.clone() - cost2, rem2.clone()));
    let v2_law = rb_v2.law("remaining <= cap", rem2.at_most(cap2));
    let v2 = rb_v2.build();

    let mut migrate = IndexMap::new();
    migrate.insert(
        "remaining".to_string(),
        E::sub(E::var("cap"), E::var("used")),
    );
    let mig = prove_migration(
        &v1,
        &v2,
        &MigrationOptions {
            v1_laws: vec![v1_law],
            v2_laws: vec![v2_law],
            migrate,
            preserves: Some(C::eq(
                E::add(E::var("remaining"), E::var("used")),
                E::var("cap"),
            )),
            prove_opts: ProveOptions::default(),
        },
    );
    assert!(
        mig.proven && mig.checked && mig.v1_ok && mig.transfer_ok && mig.v2_from_any_ok,
        "live migration must prove cleanly: {mig:?}"
    );

    // 5. `check_conflicts`: Owicki–Gries interference detection + conflict-free proof
    let mut rb_a = RuleBuilder::new("bounded-counter");
    let cap_a = rb_a.param("cap");
    let inc_a = rb_a.input("inc");
    let cnt_a = rb_a.state("cnt", 0);
    rb_a.set_state(
        &cnt_a,
        when(
            (cnt_a.clone() + inc_a.clone()).at_most(&cap_a),
            cnt_a.clone() + inc_a,
            cnt_a.clone(),
        ),
    );
    let cnt_law = rb_a.law("cnt <= cap", cnt_a.at_most(cap_a));
    let rule_a = rb_a.build();

    let mut rb_bad = RuleBuilder::new("unguarded-writer");
    let bump = rb_bad.input("bump");
    let counter_bad = rb_bad.state("counter", 0);
    rb_bad.set_state(&counter_bad, counter_bad.clone() + bump);
    let rule_b_bad = rb_bad.build();

    let mut bindings = IndexMap::new();
    bindings.insert("counter".to_string(), "cnt".to_string());

    let bad_conflicts = check_conflicts(
        &[
            MachineEntry {
                name: "bounded-counter".into(),
                machine: rule_a.clone(),
                laws: vec![cnt_law.clone()],
                step_laws: Vec::new(),
                bindings: IndexMap::new(),
            },
            MachineEntry {
                name: "unguarded-writer".into(),
                machine: rule_b_bad,
                laws: Vec::new(),
                step_laws: Vec::new(),
                bindings: bindings.clone(),
            },
        ],
        &CheckConflictsOptions::default(),
    );
    assert!(!bad_conflicts.conflict_free);
    assert_eq!(bad_conflicts.interference_conflicts.len(), 1);
    assert_eq!(bad_conflicts.interference_conflicts[0].writer, "unguarded-writer");
    assert_eq!(bad_conflicts.interference_conflicts[0].target, "bounded-counter");

    let mut rb_safe = RuleBuilder::new("safe-writer");
    let cap_s = rb_safe.param("cap");
    let delta_s = rb_safe.input("delta");
    let counter_s = rb_safe.state("counter", 0);
    rb_safe.set_state(&counter_s, counter_s.clone() - delta_s);
    let safe_law = rb_safe.law("counter <= cap", counter_s.at_most(cap_s));
    let rule_b_safe = rb_safe.build();

    let ok_conflicts = check_conflicts(
        &[
            MachineEntry {
                name: "bounded-counter".into(),
                machine: rule_a,
                laws: vec![cnt_law],
                step_laws: Vec::new(),
                bindings: IndexMap::new(),
            },
            MachineEntry {
                name: "safe-writer".into(),
                machine: rule_b_safe,
                laws: vec![safe_law],
                step_laws: Vec::new(),
                bindings,
            },
        ],
        &CheckConflictsOptions::default(),
    );
    assert!(
        ok_conflicts.conflict_free && ok_conflicts.proven_conflict_free && ok_conflicts.checked,
        "safe mutual writers must be kernel-proven conflict-free: {ok_conflicts:?}"
    );
}

// =================================================================================================
// Pillar 7: Beyond-Cedar TreeHierarchy + EntityDag + MutableHierarchyBuilder + PolicySpec
// =================================================================================================

#[test]
fn pillar_07_beyond_cedar_hierarchies_stateful_revocation_and_policy_spec() {
    // 1. `TreeHierarchy` Euler-tour intervals: 0-quantifier reflexivity & transitivity proofs
    let edges = vec![(2, 1), (3, 1), (4, 2), (5, 4)]; // Org(1) <- Dept(2) <- Team(4) <- Proj(5)
    let index = TreeIndex::from_edges(&edges).expect("valid tree");
    let tree = TreeHierarchy::default();
    assert!(index.is_descendant(5, 1));
    assert!(!index.is_descendant(5, 3));
    assert!(prove_qf_goal(&tree.reflexivity_goal()).proven);
    assert!(prove_qf_goal(&tree.transitivity_goal()).proven);

    // 2. `EntityDag` + `EntitySchema`: diamond reachability (`alice -> team_a & team_b -> org`)
    let schema = EntitySchema::new(["User", "Team", "Org"])
        .allow_parent("User", "Team")
        .allow_parent("Team", "Org");
    let dag = EntityDag::default()
        .with_antisymmetry(true)
        .with_schema("entity_type", schema.clone());
    let mut dag_rb = RuleBuilder::new("diamond_dag");
    dag.register_maps(&mut dag_rb);
    let dag_m = dag_rb.build();
    let mut dag_st = State::default();
    dag.populate_dag_state(&mut dag_st, &[1, 2, 3, 4], &[(1, 2), (1, 3), (2, 4), (3, 4)]);
    dag_st.maps.insert(
        "entity_type".into(),
        BTreeMap::from([
            (1, schema.type_id("User").unwrap()),
            (2, schema.type_id("Team").unwrap()),
            (3, schema.type_id("Team").unwrap()),
            (4, schema.type_id("Org").unwrap()),
        ]),
    );
    dag_st
        .defaults
        .insert("entity_type".into(), schema.type_id("Org").unwrap());
    assert!(eval_c(&dag.in_dag(Term::konst(1), Term::konst(4)).0, &Env::new(), &dag_st, &dag_m).unwrap());
    assert!(!eval_c(&dag.in_dag(Term::konst(4), Term::konst(1)).0, &Env::new(), &dag_st, &dag_m).unwrap());
    assert!(eval_law(&dag.transitivity_law(), &Env::new(), &dag_st, &dag_m).unwrap());

    // 3. Stateful `MutableHierarchyBuilder`: grant -> spend quota -> revoke -> spend denied
    let spec = MutableHierarchyBuilder::layered("org_layered", ["User", "Team", "Dept", "Org"])
        .with_quota("budget", "cost")
        .build();
    let params = Env::from([("budget".to_string(), 100)]);
    let mut st = init_state(&spec.machine, &params).unwrap();
    let (user, team, dept, org) = (10u64, 20u64, 30u64, 40u64);

    // Grant user -> team -> dept -> org
    for req in [
        MutableHierarchySpec::grant_layer_request(0, user, team),
        MutableHierarchySpec::grant_layer_request(1, team, dept),
        MutableHierarchySpec::grant_layer_request(2, dept, org),
    ] {
        let (next, fl) = step_state(&spec.machine, &params, &st, &req).unwrap();
        assert_eq!(fl.get("?grant_edge"), Some(&1));
        st = next;
    }

    // Spend 40 succeeds while active
    let spend_40 = spec.spend_layered_request(user, org, &[team, dept], 40);
    let (st_spent, fl_spent) = step_state(&spec.machine, &params, &st, &spend_40).unwrap();
    assert_eq!(fl_spent.get("?spend_ok"), Some(&1));
    assert_eq!(st_spent.scalars["spent"], 40);
    st = st_spent;

    // Revoke user -> team: subsequent spend is immediately denied!
    let revoke = MutableHierarchySpec::revoke_layer_request(0, user, team);
    let (st_rev, fl_rev) = step_state(&spec.machine, &params, &st, &revoke).unwrap();
    assert_eq!(fl_rev.get("?revoke_edge"), Some(&1));
    let (st_denied, fl_denied) = step_state(&spec.machine, &params, &st_rev, &spend_40).unwrap();
    assert_eq!(fl_denied.get("?spend_ok"), Some(&0));
    assert_eq!(st_denied.scalars["spent"], 40);

    // Kernel-prove quota invariant + revocation enforcement step laws!
    let quota_law = spec
        .laws
        .iter()
        .find(|l| l.name == "quota_never_exceeded")
        .cloned()
        .unwrap();
    let hier_v = prove_steps(&spec.machine, &[quota_law], &spec.step_laws);
    assert!(
        hier_v.proven && hier_v.checked,
        "mutable hierarchy quota & revocation step laws must prove: {hier_v:?}"
    );

    // 4. Cedar `PolicySpec`: Subsumption (over TreeHierarchy), Equivalence, & Two-Request Noninterference
    let mut p_proj = PolicySpec::new("proj_policy");
    p_proj.with_tree_hierarchy(&tree);
    let res1 = p_proj.input("res");
    let proj = p_proj.param("proj");
    let org_p = p_proj.param("org");
    p_proj.assume(tree.in_tree(&proj, &org_p));
    p_proj.permit("in_proj", tree.in_tree(&res1, &proj));

    let mut p_org = PolicySpec::new("org_policy");
    p_org.with_tree_hierarchy(&tree);
    let res2 = p_org.input("res");
    let org_p2 = p_org.param("org");
    p_org.permit("in_org", tree.in_tree(&res2, &org_p2));

    let sub_v = verify_policy_obligation(&subsumption_obligation(&p_proj, &p_org), prove_machine_laws);
    assert!(sub_v.proven && sub_v.checked, "project policy must be subsumed by org policy");

    let mut p_eq1 = PolicySpec::new("eq_v1");
    let r1 = p_eq1.input("role");
    let lk1 = p_eq1.input("locked");
    p_eq1.assume(r1.at_most(2).and(lk1.at_most(1)));
    p_eq1.permit("non_guest", r1.at_least(1));
    p_eq1.forbid("locked", lk1.eq_to(1));

    let mut p_eq2 = PolicySpec::new("eq_v2");
    let r2 = p_eq2.input("role");
    let lk2 = p_eq2.input("locked");
    p_eq2.assume(r2.at_most(2).and(lk2.at_most(1)));
    p_eq2.permit("staff", r2.eq_to(1).and(lk2.eq_to(0)));
    p_eq2.permit("admin", r2.eq_to(2).and(lk2.eq_to(0)));

    let eq_v = verify_policy_obligation(&equivalence_obligation(&p_eq1, &p_eq2), prove_machine_laws);
    assert!(eq_v.proven && eq_v.checked, "refactored policies must be equivalent");

    // Two-request noninterference: leaky policy rejected, masked policy kernel-proven!
    let mut p_leaky = PolicySpec::new("leaky");
    let rl = p_leaky.input("role");
    let sl = p_leaky.input("secret");
    p_leaky.assume(rl.at_most(2).and(sl.at_most(1)));
    p_leaky.permit("leak", rl.eq_to(1).and(sl.eq_to(1)));
    let ni_bad = verify_policy_obligation(
        &two_request_noninterference_obligation(&p_leaky, &["role"]),
        prove_machine_laws,
    );
    assert!(!ni_bad.proven);

    let mut p_masked = PolicySpec::new("masked");
    let rm = p_masked.input("role");
    let sm = p_masked.input("secret");
    p_masked.assume(rm.at_most(2).and(sm.at_most(1)));
    p_masked.permit("admin", rm.eq_to(2));
    p_masked.permit("secret_staff", rm.eq_to(1).and(sm.eq_to(1)));
    p_masked.forbid("no_staff", rm.eq_to(1));
    let ni_ok = verify_policy_obligation(
        &two_request_noninterference_obligation(&p_masked, &["role"]),
        prove_machine_laws,
    );
    assert!(ni_ok.proven && ni_ok.checked, "masked policy must be proven noninterfering");
}

// =================================================================================================
// Pillar 8: Proof-carrying `unsafe` RingBuffer<T> + CheckedSlice + InitSlot + Stage-1 check_rust_safety
// =================================================================================================

struct DropTracker(Rc<Cell<usize>>);
impl Drop for DropTracker {
    fn drop(&mut self) {
        self.0.set(self.0.get() + 1);
    }
}

#[test]
fn pillar_08_proof_carrying_unsafe_primitives_and_stage1_safety_extractor() {
    // 1. Zero-sized proof tokens & kernel-proven backing machines
    assert_eq!(size_of::<Proof<InBounds, (Brand<'_>, Brand<'_>)>>(), 0);
    assert_eq!(size_of::<Proof<HasSpace, Brand<'_>>>(), 0);
    assert_eq!(size_of::<Proof<NonEmpty, Brand<'_>>>(), 0);
    assert_eq!(size_of::<Proof<SliceInBounds, (Brand<'_>, Brand<'_>)>>(), 0);
    assert_eq!(size_of::<Proof<SlotInitialized, Brand<'_>>>(), 0);

    let (rb_m, rb_laws) = ring_buffer_machine();
    assert!(prove_rule(&rb_m, &rb_laws).proven);
    let (sl_m, sl_laws, sl_steps) = slice_bounds_machine();
    assert!(prove_steps(&sl_m, &sl_laws, &sl_steps).proven);
    let (is_m, is_laws, is_steps) = init_slot_machine();
    assert!(prove_steps(&is_m, &is_laws, &is_steps).proven);

    // 2. `RingBuffer<T>`: wraparound FIFO + full rejection + exact Drop counting
    let mut ring = RingBuffer::new(3);
    assert_eq!(ring.push(10), Ok(()));
    assert_eq!(ring.push(20), Ok(()));
    assert_eq!(ring.push(30), Ok(()));
    assert_eq!(ring.push(40), Err(40)); // full
    assert_eq!(ring.pop(), Some(10));
    assert_eq!(ring.push(40), Ok(())); // wraps around cleanly
    assert_eq!(ring.pop(), Some(20));
    assert_eq!(ring.pop(), Some(30));
    assert_eq!(ring.pop(), Some(40));
    assert_eq!(ring.pop(), None);

    // 3. `CheckedSlice<'a, T>`: in-bounds read & out-of-bounds refusal
    let data = [100u32, 200, 300, 400];
    let checked = CheckedSlice::new(&data);
    assert_eq!(checked.get(2), Some(&300));
    assert_eq!(checked.get(4), None);

    // 4. `InitSlot<T>`: Uninit -> Init -> with_proof(0-byte Proof) -> Dropped, zero double-drops!
    let drops = Rc::new(Cell::new(0));
    {
        let mut slot = InitSlot::new();
        assert_eq!(slot.phase(), SlotPhase::Uninit);
        assert!(slot.get().is_none());
        assert!(slot.init(DropTracker(Rc::clone(&drops))).is_ok());
        assert_eq!(slot.phase(), SlotPhase::Init);
        let saw_zero_sized = slot.with_proof(|_, p| size_of_val(&p) == 0);
        assert_eq!(saw_zero_sized, Some(true));
        assert!(slot.drop_in_place());
        assert_eq!(slot.phase(), SlotPhase::Dropped);
        assert!(!slot.drop_in_place()); // no double-drop
        assert_eq!(drops.get(), 1);
    }
    assert_eq!(drops.get(), 1);

    // 5. Stage-1 `check_rust_safety`: guarded proven, unguarded broken, raw pointer refused!
    let guarded_src = r#"
        pub fn guarded_read(arr: &[u32], i: usize) -> u32 {
            if i < arr.len() {
                unsafe { *arr.get_unchecked(i) }
            } else {
                0
            }
        }
    "#;
    let safe_rep = check_rust_safety(guarded_src);
    assert!(safe_rep.all_proven && safe_rep.refusals.is_empty());
    assert_eq!(safe_rep.results[0].site.kind, SafetySiteKind::SliceGetUnchecked);
    assert_eq!(safe_rep.results[0].status, SiteStatus::Proven);

    let unguarded_src = r#"
        pub fn unguarded_read(arr: &[u32], i: usize) -> u32 {
            unsafe { *arr.get_unchecked(i) }
        }
    "#;
    let broken_rep = check_rust_safety(unguarded_src);
    assert!(!broken_rep.all_proven);
    assert_eq!(broken_rep.results[0].status, SiteStatus::Broken);
    assert!(broken_rep.results[0].miri_plan.is_some());

    let raw_ptr_src = r#"
        pub unsafe fn deref_raw(p: *const u32) -> u32 {
            unsafe { *p }
        }
    "#;
    let refused_rep = check_rust_safety(raw_ptr_src);
    assert!(!refused_rep.all_proven);
    assert!(
        refused_rep.refusals.iter().any(|r| r.contains("raw pointer")),
        "raw pointer deref must be refused fail-closed: {refused_rep:?}"
    );
}

// =================================================================================================
// Pillar 9: CleverLang-style BV SAT RUP `prove_bv` + unified `TrustReport`
// =================================================================================================

#[test]
fn pillar_09_bv_sat_rup_average_u32_and_unified_trust_report() {
    // 1. Safe average(u32, u32) = a + (b - a) / 2 under a <= b: PROVEN & RUP-checked!
    let a = BvExpr::u32_var("a");
    let b = BvExpr::u32_var("b");
    let safe_avg = BvExpr::checked_add(
        a.clone(),
        BvExpr::udiv(
            BvExpr::checked_sub(b.clone(), a.clone()),
            BvExpr::konst(2, 32),
        ),
    );
    let safe_claim = BvCond::implies(
        BvCond::ule(a.clone(), b.clone()),
        BvCond::and(
            BvCond::ule(a.clone(), safe_avg.clone()),
            BvCond::ule(safe_avg, b.clone()),
        ),
    );
    let safe_bv = prove_bv("safe_average_u32", &safe_claim, true);
    match &safe_bv {
        BvVerdict::Proven {
            checked,
            clauses,
            rup_steps,
            ..
        } => {
            assert!(*checked);
            assert!(*clauses > 0 && *rup_steps > 0);
        }
        other => panic!("expected RUP-proven safe average(u32, u32), got {other:?}"),
    }

    // 2. Broken average(u32, u32) = (a + b) / 2 under a <= b: caught with `trapped: true`!
    let broken_avg = BvExpr::udiv(
        BvExpr::checked_add(a.clone(), b.clone()),
        BvExpr::konst(2, 32),
    );
    let broken_claim = BvCond::implies(
        BvCond::ule(a.clone(), b.clone()),
        BvCond::and(
            BvCond::ule(a, broken_avg.clone()),
            BvCond::ule(broken_avg, b),
        ),
    );
    let broken_bv = prove_bv("broken_average_u32", &broken_claim, true);
    match &broken_bv {
        BvVerdict::Counterexample {
            inputs, trapped, ..
        } => {
            assert!(*trapped, "overflowing (a + b) / 2 must set trapped = true");
            assert!(inputs["a"] <= inputs["b"]);
            assert!(inputs["a"] + inputs["b"] > u32::MAX as u64);
        }
        other => panic!("expected Counterexample(trapped=true), got {other:?}"),
    }

    // 3. Unified `TrustReport` combining verdicts across all pillars
    let mut opts = ProveOptions::default();
    let budget_v = prove_rule(&Budget::machine(), &Budget::laws());
    let tokens_v = prove_steps(
        &OneTimeTokens::machine(),
        &OneTimeTokens::laws(),
        &OneTimeTokens::step_laws(),
    );
    let audit_rep = audit_rule(&Budget::machine(), &Budget::laws(), &Budget::step_laws(), &mut opts);
    let safety_rep = check_rust_safety(
        r#"pub fn ok(arr: &[u32], i: usize) -> u32 { if i < arr.len() { unsafe { *arr.get_unchecked(i) } } else { 0 } }"#,
    );
    let params = BudgetParams { b: 50, m: 20 }.to_env();
    let mut live_shield = shield(
        Budget::machine(),
        params.clone(),
        Budget::laws(),
        Budget::step_laws(),
    )
    .unwrap();
    let _ = live_shield.enforce("admit", &BudgetInput { c: 15 }.to_request(), || {
        Ok::<_, &str>(())
    });
    let trace_rep = conform_trace(
        &Budget::machine(),
        &params,
        &live_shield.to_trace_jsonl(),
        &Budget::laws(),
    );

    let mut report = TrustReport::new();
    report
        .record_verdict("Budget", "kernel:check_laws", &budget_v)
        .record_verdict("OneTimeTokens", "kernel:check_step_laws", &tokens_v)
        .record_bv_verdict("safe_average_u32", &safe_bv)
        .record_audit(&audit_rep)
        .record_safety(&safety_rep)
        .record_policy_shield(&live_shield, "Runtime fail-closed budget enforcement")
        .record_trace_conformance("budget_shield_trace", &trace_rep);

    assert!(report.is_clean(), "combined clean build report must be clean");
    assert_eq!(report.proved.len(), 5);
    assert_eq!(report.runtime_checked.len(), 1);
    assert_eq!(report.tested_only.len(), 1);
    assert!(report.unproved.is_empty());

    let text = report.render_text();
    assert!(text.contains("[CLEAN]"));
    assert!(text.contains("safe_average_u32"));
    assert!(text.contains("kernel:rup"));
    assert!(text.contains("kernel:unsafe_safety"));

    let json = report.to_json();
    assert_eq!(json["clean"], true);
    assert_eq!(json["summary"]["proved"], 5);
    assert_eq!(json["summary"]["unproved"], 0);

    // Recording a failed verdict/counterexample immediately marks the report unclean
    let mut dirty = report.clone();
    dirty.record_bv_verdict("broken_average_u32", &broken_bv);
    assert!(!dirty.is_clean());
    assert_eq!(dirty.unproved.len(), 1);
    assert!(dirty.render_text().contains("[UNCLEAN]"));
}

// =================================================================================================
// Pillar 10: `emit_rust` standalone `.rs` codegen + `infer_laws` + `prove_k_induction` + `machine_to_cyclic`
// =================================================================================================

#[test]
fn pillar_10_emit_rust_infer_laws_k_induction_and_machine_to_cyclic() {
    // 1. Standalone `.rs` codegen with provenance header & SHA-256 digest
    let budget_v = prove_rule(&Budget::machine(), &Budget::laws());
    let emit_opts = EmitRsOptions::new()
        .module_name("BudgetStandalone")
        .provenance_law(Budget::LAW_BOUNDED, budget_v.proven, budget_v.checked);
    let emitted = emit_rust(&Budget::machine(), &emit_opts).expect("emit_rust must succeed");
    assert!(emitted.all_proven);
    assert_eq!(emitted.struct_name, "BudgetStandalone");
    assert!(emitted.digest.starts_with("sha256:"));
    assert_eq!(emitted.digest.len(), 71);
    assert!(emitted.source.contains("pub struct BudgetStandalone"));
    assert!(emitted.source.contains(&emitted.digest));

    // 2. `infer_laws` + `prove_rule_auto`: delayed copy (`c' = a`, `a <= b`) is NOT 1-inductive
    //    alone, so `infer_laws` synthesizes helper `a <= b` and verifies `target + helper`!
    let mut r = RuleBuilder::new("delayed_copy");
    let b = r.param("b");
    let d = r.input("d");
    let a = r.state("a", 0);
    let c = r.state("c", 0);
    r.set_state(
        &a,
        when((a.clone() + d.clone()).at_most(&b), a.clone() + d, a.clone()),
    );
    r.set_state(&c, a);
    let target = r.law("c_le_b", c.at_most(b));
    let delayed = r.build();

    assert!(!prove_rule(&delayed, std::slice::from_ref(&target)).proven);
    let inf = infer_laws(&delayed, std::slice::from_ref(&target), &InferOptions::default());
    assert!(inf.proven && inf.checked && !inf.laws.is_empty());
    let auto_v = prove_rule_auto(&delayed, std::slice::from_ref(&target));
    assert!(auto_v.proven && auto_v.checked);

    // 3. `prove_k_induction`: 2-step pipeline (`x' = if x==0 {1} else {2}`, `y' = x`) is
    //    NOT 1-inductive for `y <= 2`, but IS 2-inductive!
    let mut rk = RuleBuilder::new("two_step_pipe");
    let x = rk.state("x", 0);
    let y = rk.state("y", 0);
    rk.set_state(&x, when(x.eq_to(0), 1, 2));
    rk.set_state(&y, x);
    let pipe_law = rk.law("y_le_2", y.at_most(2));
    let pipe = rk.build();

    assert!(!prove_rule(&pipe, std::slice::from_ref(&pipe_law)).proven);
    let mut opts = ProveOptions::default();
    let kv = prove_k_induction(&pipe, &[], &pipe_law, 4, &mut opts);
    assert!(
        kv.proven && kv.checked,
        "2-step pipeline must be proven by k-induction: {kv:?}"
    );

    // 4. `machine_to_cyclic`: translates proven Budget into a kernel-checked cyclic proof graph
    let cyclic = machine_to_cyclic(&Budget::machine(), &Budget::laws(), &mut opts)
        .expect("Budget must translate to a valid cyclic proof");
    assert!(
        refuse_cyclic(&cyclic).is_none(),
        "cyclic proof must pass gdp_wired_kernel::refuse_cyclic"
    );
    let cv = prove_cyclic(&cyclic);
    assert!(cv.proven && cv.checked);
}

// =================================================================================================
// Bonus verification: liveness, keyed liveness, contracts, BMC, rank, nontermination, & refusals
// =================================================================================================

#[test]
fn facade_liveness_contracts_bmc_loops_and_fail_closed_refusals() {
    let mut opts = ProveOptions::default();

    // 1. `prove_liveness`: countdown drains to 0 under weak fairness
    let mut rl = RuleBuilder::new("countdown");
    let op = rl.input("op");
    let n = rl.state("n", 0);
    rl.set_state(
        &n,
        when(
            op.eq_to(0).and(n.gt(0)),
            n.clone() - 1,
            when(op.eq_to(1).and(n.eq_to(0)), 3, n.clone()),
        ),
    );
    let cd = rl.build();
    let liv = Liveness {
        name: "drains_to_zero".into(),
        from: C::lt(E::konst(0), E::var("n")),
        to: C::eq(E::var("n"), E::konst(0)),
        rank: vec![E::var("n")],
        request: None,
        helpful: Some(vec![Helpful {
            when: None,
            request: IndexMap::from([("op".to_string(), E::konst(0))]),
        }]),
        fairness: Some(Fairness::Weak),
        levels: None,
    };
    let lv = prove_liveness(&cd, &[], &liv);
    assert!(lv.proven && lv.checked, "countdown liveness must prove: {lv:?}");

    // 2. `prove_leads_to_for_all`: per-key ticket drainer
    let mut rkl = RuleBuilder::new("per_key_drainer");
    let kop = rkl.input("op");
    let key = rkl.input("key");
    let pending = rkl.map("pending", 0);
    let cur = pending.at(&key);
    rkl.set_map(pending.set(
        &key,
        when(
            kop.eq_to(0).and(cur.gt(0)),
            cur.clone() - 1,
            when(kop.eq_to(1).and(cur.eq_to(0)), 2, cur),
        ),
    ));
    let kl_spec = KeyedLivenessSpec {
        name: "every key drains".into(),
        key_var: "k".into(),
        from: C::lt(E::konst(0), E::get("pending", E::var("k"))),
        to: C::eq(E::get("pending", E::var("k")), E::konst(0)),
        rank: vec![E::get("pending", E::var("k"))],
        helpful: vec![Helpful {
            when: None,
            request: IndexMap::from([
                ("op".to_string(), E::konst(0)),
                ("key".to_string(), E::var("k")),
            ]),
        }],
        fairness: Fairness::Weak,
    };
    let klv = prove_leads_to_for_all(&rkl.build(), &[], &kl_spec, &mut opts);
    assert!(klv.proven && klv.checked, "keyed liveness must prove: {klv:?}");

    // 3. `prove_contract` + `prove_with_contracts`: modular assume-guarantee composition
    let mut rb_alloc = RuleBuilder::new("allocator");
    let max_b = rb_alloc.param("max_budget");
    let delta = rb_alloc.input("delta");
    let limit = rb_alloc.state("limit", 0);
    rb_alloc.set_state(
        &limit,
        when(
            (limit.clone() + delta.clone()).at_most(&max_b),
            limit.clone() + delta,
            limit.clone(),
        ),
    );
    let limit_law = rb_alloc.law("limit <= max_budget", limit.at_most(max_b));
    let alloc_contract = Contract {
        name: "alloc-contract".into(),
        shared_state: vec!["limit".into()],
        shared_maps: Vec::new(),
        rely: Vec::new(),
        guarantee: vec![limit_law],
    };
    let cert = prove_contract(&rb_alloc.build(), &alloc_contract, &[], &mut opts);
    assert!(cert.proven && cert.checked);

    let mut rb_spend = RuleBuilder::new("spender");
    let sp_max = rb_spend.param("max_budget");
    let sp_amt = rb_spend.input("amt");
    let sp_limit = rb_spend.state("limit", 0);
    let spent = rb_spend.state("spent", 0);
    rb_spend.set_state(
        &spent,
        when(
            (spent.clone() + sp_amt.clone()).at_most(&sp_limit),
            spent.clone() + sp_amt,
            spent.clone(),
        ),
    );
    let spent_law = rb_spend.law("spent <= max_budget", spent.at_most(sp_max));
    let sp_v = prove_with_contracts(
        &rb_spend.build(),
        std::slice::from_ref(&alloc_contract),
        &[spent_law],
        &mut opts,
    );
    assert!(sp_v.proven && sp_v.checked);

    // 4. `find_bounded_run` (BMC), `find_rank` (termination), and `find_never_ends` (nontermination)
    let bmc = find_bounded_run(
        &UncappedBudget::machine(),
        &UncappedBudget::laws()[0],
        &BmcOptions {
            max_depth: 4,
            ..Default::default()
        },
    )
    .expect("BMC must find counterexample for UncappedBudget");
    assert!(!bmc.trace.is_empty());

    let lp_up = Loop {
        name: "count_up".into(),
        params: vec!["b".into()],
        inputs: vec![],
        state: IndexMap::from([("s".into(), E::konst(0))]),
        cond: C::lt(E::var("s"), E::var("b")),
        body: IndexMap::from([("s".into(), E::add(E::var("s"), E::konst(1)))]),
        pre: None,
        assume: None,
    };
    let rank = find_rank(&lp_up, &[], &mut opts).expect("must find termination rank");
    assert!(!rank.is_empty());

    let lp_inf = Loop {
        name: "toggle_forever".into(),
        params: vec![],
        inputs: vec![],
        state: IndexMap::from([("x".into(), E::konst(0))]),
        cond: C::le(E::var("x"), E::konst(1)),
        body: IndexMap::from([("x".into(), E::sub(E::konst(1), E::var("x")))]),
        pre: None,
        assume: None,
    };
    let recur = find_never_ends(&lp_inf, &mut opts).expect("must find recurrent nontermination set");
    assert!(gdp_wired::kernel::check_recur(&lp_inf, &recur));

    // 5. Fail-closed refusal checks on `guard` and `gate` for unproven machines
    mod fail_closed {
        use super::*;
        define_proof!(
            pub struct BadGuard;
            pub struct BadGate;
        );

        #[allow(clippy::result_large_err)]
        pub fn try_bad_guard() -> Result<Guard<BadGuard>, Unproven> {
            let mut r = RuleBuilder::new("broken_guard");
            let role = r.input("role");
            let permit = r.flag("permit", Cond::yes());
            let broken_law = r.law("permit implies role == 2", permit.implies(role.eq_to(2)));
            guard(BadGuard::prover(), r.build(), "permit", Env::new(), vec![broken_law])
        }

        #[allow(clippy::result_large_err)]
        pub fn try_bad_gate() -> Result<Gate<BadGate>, Unproven> {
            gate(
                BadGate::prover(),
                UncappedBudget::machine(),
                "admit",
                UncappedBudgetParams { b: 10, m: 5 }.to_env(),
                UncappedBudget::laws(),
                Vec::new(),
                None,
            )
        }
    }
    assert!(fail_closed::try_bad_guard().is_err());
    assert!(fail_closed::try_bad_gate().is_err());
}

// =================================================================================================
// Pillar 11: Full-Stack Rust `unsafe` Verification (`GhostCell`, Fast Primitives, BV+RUP, Loops,
// Struct/Unwind, Stage-2 MIR Single-Alloc Pointers, Concurrent Protocols & Unified `TrustReport`)
// =================================================================================================

#[test]
fn pillar_11_full_rust_unsafe_verification_stack_and_trust_report() {
    // 1. Zero-cost GhostToken / GhostCell cyclic-safe interior mutability
    let sum = GhostToken::new(|mut tok| {
        let a = GhostCell::new(10u64);
        let b = GhostCell::new(32u64);
        *a.borrow_mut(&mut tok) += 5;
        *a.borrow(&tok) + *b.borrow(&tok)
    });
    assert_eq!(sum, 47);

    // 2. Zero-runtime-overhead Tier-1 primitives
    let mut frb = FastRingBuffer::new(4);
    assert!(frb.push(10u32).is_ok());
    assert!(frb.push(20u32).is_ok());
    assert_eq!(frb.pop(), Some(10));

    let mut pow2 = PowerOfTwoRingBuffer::new(4);
    assert!(pow2.push(99u32).is_ok());
    assert_eq!(pow2.pop(), Some(99));

    let mut sv: VerifiedSmallVec<u32, 4> = VerifiedSmallVec::new();
    assert!(sv.push(7).is_ok());
    assert_eq!(sv.as_slice(), &[7]);

    let mut slab = VerifiedSlab::new(4);
    let slot = slab.insert(123u32).unwrap();
    assert_eq!(slab.get(slot), Some(&123));

    // 3. Exact 64-bit BV+RUP safety
    let bv_rep = check_rust_bv_safety(
        r#"
        pub fn mask_read(arr: &[u32], i: usize) -> u32 {
            if arr.len().is_power_of_two() {
                unsafe { *arr.get_unchecked(i & (arr.len() - 1)) }
            } else {
                0
            }
        }
        pub fn ascii_char(b: u32) -> char {
            unsafe { char::from_u32_unchecked(b & 0x7F) }
        }
        "#,
    );
    assert!(bv_rep.all_proven, "BV safety report must prove cleanly: {bv_rep:?}");

    // 4. Inductive loop safety
    let loop_rep = check_rust_loop_safety(
        r#"
        pub fn scan_sum(arr: &[u32]) -> u32 {
            let mut i = 0usize;
            let mut acc = 0u32;
            while i < arr.len() {
                acc = acc.wrapping_add(unsafe { *arr.get_unchecked(i) });
                i += 1;
            }
            acc
        }
        "#,
    );
    assert!(loop_rep.all_proven, "Loop safety report must prove cleanly: {loop_rep:?}");

    // 5. Struct representation invariant + MaybeUninit init-bitmap + unwind safety
    let struct_rep = verify_unsafe_struct_rust(
        r#"
        /// invariant: self.len <= self.cap
        /// invariant: forall i: i < self.len => self.init[i] == 1
        pub struct MiniBuf<T> {
            buf: [std::mem::MaybeUninit<T>; 16],
            len: usize,
            cap: usize,
        }
        impl<T: Clone> MiniBuf<T> {
            pub fn new() -> Self {
                Self { buf: [const { std::mem::MaybeUninit::uninit() }; 16], len: 0, cap: 16 }
            }
            pub fn push_cloned(&mut self, val: &T) {
                if self.len < self.cap {
                    let c = val.clone();
                    unsafe { self.buf.get_unchecked_mut(self.len).write(c); }
                    self.len += 1;
                }
            }
        }
        "#,
    );
    assert!(struct_rep.all_proven, "Struct/unwind report must prove cleanly: {struct_rep:?}");

    // 6. Stage-2 stable `rustc --emit=mir` single-allocation pointer verification
    let mir_rep = check_rust_mir_safety(
        r#"
        pub fn copy_disjoint(src: &[u8], dst: &mut [u8], n: usize) {
            if n <= src.len() && n <= dst.len() {
                unsafe {
                    core::ptr::copy_nonoverlapping(src.as_ptr(), dst.as_mut_ptr(), n);
                }
            }
        }
        "#,
    );
    assert!(mir_rep.all_proven, "Stage-2 MIR report must prove cleanly: {mir_rep:?}");

    // 7. Concurrent `unsafe` protocol verification (SPSC + RwLock)
    let spsc_rep = verify_concurrent_protocol(&spsc_ring_protocol());
    let rw_rep = verify_concurrent_protocol(&rwlock_protocol());
    assert!(spsc_rep.all_proven && rw_rep.all_proven);

    // 8. Unified TrustReport aggregates every layer and stays CLEAN!
    let mut report = TrustReport::new();
    report
        .record_bv_safety(&bv_rep)
        .record_loop_safety(&loop_rep)
        .record_unsafe_struct(&struct_rep)
        .record_mir_safety(&mir_rep)
        .record_concurrent_protocol(&spsc_rep)
        .record_concurrent_protocol(&rw_rep);

    assert!(
        report.is_clean(),
        "Unified TrustReport across all unsafe layers must be clean:\n{}",
        report.render_text()
    );
    let text = report.render_text();
    assert!(text.contains("kernel:rup:unsafe_bv"));
    assert!(text.contains("kernel:unsafe_loop"));
    assert!(text.contains("kernel:unsafe_struct"));
    assert!(text.contains("kernel:unsafe_mir"));
    assert!(text.contains("kernel:unsafe_concurrency"));
}

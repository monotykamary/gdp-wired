//! Comprehensive integration tests for `gdp-wired-discover`.
//! Every proven verdict is verified against the trusted `gdp_wired_kernel`, and every
//! counterexample / bounded / accelerated / minimized run is replayed on `gdp_wired_ir::eval`.

use gdp_wired_discover::accel::{find_accelerated_refutation, replay_accelerated};
use gdp_wired_discover::bmc::{BmcOptions, find_bounded_run};
use gdp_wired_discover::compose::{ghost, interleave, product, refinement, steps_machine};
use gdp_wired_discover::cycles::find_rank;
use gdp_wired_discover::cyclic::{loop_to_cyclic, machine_to_cyclic, prove_cyclic};
use gdp_wired_discover::exists::prove_some;
use gdp_wired_discover::infer::{InferOptions, infer_laws, prove_with_inference};
use gdp_wired_discover::interp::{extract_interpolant, imc_prove};
use gdp_wired_discover::kind::{prove_k_induction, prove_k_induction_with_k};
use gdp_wired_discover::live::find_leads_to;
use gdp_wired_discover::minimize::minimize_run;
use gdp_wired_discover::nonterm::find_never_ends;
use gdp_wired_discover::relational::{agreement, isolation, noninterference, prove_two_runs};
use gdp_wired_discover::system::{EnvSpec, IsolationLevel, in_env};
use gdp_wired_ir::{
    C, Counterexample, DirectFn, E, Env, Fairness, FnDef, GhostDef, Goal, Helpful, KInduction, Law,
    Loop, Machine, Request, RuleBuilder, SomeWitness, WorkBudget, allowed, eval_law, init_state,
    min, step_state, when,
};
use gdp_wired_kernel::{
    Path, check_k_induction, check_laws, check_recur, refuse_cyclic,
};
use gdp_wired_solver::cdcl::{CdclOptions, CdclOutcome, grow_cdcl_with_dag};
use gdp_wired_solver::{ProveOptions, ProveOutcome, grow, prove_laws, prove_liveness, prove_loop};
use indexmap::IndexMap;
use std::collections::BTreeSet;

fn budget_machine() -> (Machine, Law) {
    let mut r = RuleBuilder::new("budget");
    let b = r.param("b");
    let m = r.param("m");
    let c = r.input("c");
    let s = r.state("s", 0);
    let ok = r.flag("ok", s.lt(&b));
    r.set_state(&s, when(ok, s.clone() + min(c, m.clone()), s.clone()));
    let law = r.law("bounded", s.at_most(b + m));
    (r.build(), law)
}

// =================================================================================================
// 1. Invariant Inference (`infer_laws`, `prove_with_inference`)
// =================================================================================================

#[test]
fn infer_discovers_helper_invariant_and_kernel_checks() {
    // Machine where `c` copies `a` and `a` is capped at `b`:
    //   init: a = 0, c = 0
    //   step: a' = if a + d <= b then a + d else a
    //         c' = a
    // Target: `c <= b`. Direct 1-induction fails because `c' = a <= b` needs helper `a <= b`!
    let mut r = RuleBuilder::new("delayed_copy");
    let b = r.param("b");
    let d = r.input("d");
    let a = r.state("a", 0);
    let c = r.state("c", 0);
    r.set_state(&a, when((a.clone() + d.clone()).at_most(&b), a.clone() + d, a.clone()));
    r.set_state(&c, a.clone());
    let target = r.law("c_le_b", c.at_most(&b));
    let mach = r.build();

    // Direct 1-induction must fail
    let mut opts = ProveOptions::default();
    let direct = prove_laws(&mach, std::slice::from_ref(&target), &mut opts);
    assert!(!direct.proven, "c <= b alone must NOT be 1-inductive");

    // `infer_laws` discovers `a <= b` and verifies `target + helpers` in the trusted kernel
    let inf_opts = InferOptions::default();
    let inf = infer_laws(&mach, std::slice::from_ref(&target), &inf_opts);
    assert!(inf.proven && inf.checked, "infer_laws must prove c <= b: {inf:?}");
    assert!(!inf.laws.is_empty(), "must synthesize at least one helper invariant");
    let proof = inf.verdict.proof.as_ref().expect("must return LawsProof");
    let mut combined = vec![target.clone()];
    combined.extend(inf.laws.iter().cloned());
    assert!(
        check_laws(&mach, &combined, proof),
        "combined target + inferred helpers must pass gdp_wired_kernel::check_laws"
    );

    // `prove_with_inference` proves it end-to-end
    let v = prove_with_inference(&mach, std::slice::from_ref(&target), &inf_opts);
    assert!(v.proven && v.checked);
}

#[test]
fn infer_guarded_map_and_remainder_invariants() {
    // 1. Guarded invariant: when `locked == 0`, `x == 0`; target `locked == 0 => y == 0` where `y' = x` when `locked == 0`.
    let mut r = RuleBuilder::new("guarded_copy");
    let op = r.input("op");
    let locked = r.state("locked", 0);
    let x = r.state("x", 0);
    let y = r.state("y", 0);
    r.assume(op.at_most(1));
    r.set_state(&locked, when(op.eq_to(1), 1, 0));
    r.set_state(&x, when(op.eq_to(1), x.clone() + 1, 0));
    r.set_state(&y, when(op.eq_to(1), x.clone(), 0));
    let m_guard = r.build();
    let inf_guard = infer_laws(&m_guard, &[], &InferOptions::default());
    assert!(inf_guard.proven && inf_guard.checked);
    assert!(!inf_guard.laws.is_empty());

    // 2. Map forall invariant: M[k] <= cap needed to prove N[k] <= cap where N[k]' = M[k]
    let mut rm = RuleBuilder::new("map_copy");
    let cap = rm.param("cap");
    let k = rm.input("k");
    let m1 = rm.map("m1", 0);
    let m2 = rm.map("m2", 0);
    rm.set_map(m1.set(
        k.clone(),
        when(m1.at(k.clone()).lt(&cap), m1.at(k.clone()) + 1, m1.at(k.clone())),
    ));
    rm.set_map(m2.set(k.clone(), m1.at(k)));
    let target_map = rm.forall_law("m2_le_cap", "idx", m2.at(gdp_wired_ir::Term::var("idx")).at_most(&cap));
    let mach_map = rm.build();
    let v_map = prove_with_inference(&mach_map, std::slice::from_ref(&target_map), &InferOptions::default());
    assert!(v_map.proven && v_map.checked, "map forall helper must be inferred: {v_map:?}");

    // 3. Remainder invariant: `x` starts at 0 and increments by 2; `mod$2` declared with division fact
    let mut rr = RuleBuilder::new("even_counter");
    let x = rr.state("x", 0);
    rr.set_state(&x, x.clone() + 2);
    let mut mach_rem = rr.build();
    let mut fns = IndexMap::new();
    fns.insert(
        "div$2".to_string(),
        FnDef {
            js: "(x) => Math.floor(x / 2)".into(),
            lean: None,
            recur: None,
            arity: Some(1),
            call: None,
            direct: Some(Box::new(DirectFn::Div { divisor: 2 })),
        },
    );
    fns.insert(
        "mod$2".to_string(),
        FnDef {
            js: "(x) => x % 2".into(),
            lean: None,
            recur: None,
            arity: Some(1),
            call: None,
            direct: Some(Box::new(DirectFn::Mod { divisor: 2 })),
        },
    );
    mach_rem.fns = Some(fns);
    mach_rem.facts = Some(vec![Law::forall(
        "divmod2",
        "v",
        C::and(vec![
            C::eq(
                E::var("v"),
                E::add(
                    E::mul(2, E::get("div$2", E::var("v"))),
                    E::get("mod$2", E::var("v")),
                ),
            ),
            C::lt(E::get("mod$2", E::var("v")), E::konst(2)),
        ]),
    )]);
    let inf_rem = infer_laws(&mach_rem, &[], &InferOptions::default());
    assert!(inf_rem.proven && inf_rem.checked);
    assert!(
        inf_rem
            .laws
            .iter()
            .any(|l| l.holds == C::eq(E::get("mod$2", E::var("x")), E::konst(0))),
        "expected x mod 2 == 0 among inferred laws: {:?}",
        inf_rem.detailed()
    );
}

// =================================================================================================
// 2. k-Induction (`prove_k_induction`)
// =================================================================================================

#[test]
fn k_induction_proves_2_inductive_rule_and_verifies_in_kernel() {
    // 2-step shift register / pipeline:
    //   init: a = 0, b = 0
    //   step: a' = if a == 0 then 1 else 0
    //         b' = a
    // Target: `a + b <= 1`? Wait: if a=1, b=0 -> a'=0, b'=1 -> a''=1, b''=0!
    // Check 1-induction on `a <= 1 && b <= 1` vs `a + b <= 1`:
    //   At a = 0, b = 0 -> a' = 1, b' = 0 (a'+b' = 1).
    //   At a = 1, b = 0 -> a' = 0, b' = 1 (a'+b' = 1).
    //   At a = 0, b = 1 -> a' = 1, b' = 0 (a'+b' = 1).
    // Wait: is `a + b <= 1` 1-inductive? At (0,1), a'=1, b'=0 (ok). At (1,0), a'=0, b'=1 (ok). That's 1-inductive!
    //
    // True 2-inductive (NOT 1-inductive!) example:
    //   init: x = 0, y = 0
    //   step: x' = if x == 0 then 1 else 2
    //         y' = x
    //   target: `y <= 2` (NOT 1-inductive because x could be 5 in an arbitrary state where y <= 2,
    //            making y' = 5! With k = 2: after step 1, x_1 in {1, 2}, so after step 2, y_2 = x_1 <= 2!)
    let mut r = RuleBuilder::new("two_step_pipe");
    let x = r.state("x", 0);
    let y = r.state("y", 0);
    r.set_state(&x, when(x.eq_to(0), 1, 2));
    r.set_state(&y, x.clone());
    let target = r.law("y_le_2", y.at_most(2));
    let mach = r.build();

    let mut opts = ProveOptions::default();
    // Fails 1-induction!
    let v1 = prove_laws(&mach, std::slice::from_ref(&target), &mut opts);
    assert!(!v1.proven, "y <= 2 must NOT be 1-inductive");

    // Succeeds with k = 2!
    let (vk, k_found) = prove_k_induction_with_k(&mach, &[], &target, 5, &mut opts);
    assert!(vk.proven && vk.checked, "k-induction must prove y <= 2: {vk:?}");
    assert_eq!(k_found, Some(2), "must succeed at exactly k = 2");

    let sp = vk.step_proof.as_ref().expect("must return StepProof");
    let kl = KInduction {
        law: target.clone(),
        k: 2,
    };
    assert!(
        check_k_induction(&mach, &[], &kl, sp),
        "must pass gdp_wired_kernel::check_k_induction directly"
    );

    // Also verify the main `prove_k_induction` entry point
    let v_main = prove_k_induction(&mach, &[], &target, 5, &mut opts);
    assert!(v_main.proven && v_main.checked);

    // False target must be rejected with SAT
    let bad = Law::new("y_le_1", C::le(E::var("y"), E::konst(1)));
    let v_bad = prove_k_induction(&mach, &[], &bad, 5, &mut opts);
    assert!(!v_bad.proven);
    assert_eq!(v_bad.stuck.as_deref(), Some("sat"));
}

// =================================================================================================
// 3. Bounded Model Checking (`find_bounded_run`)
// =================================================================================================

#[test]
fn bmc_finds_exact_depth_3_counterexample_and_confirms_replay() {
    // Delayed overflow bug:
    //   init: stage = 0, total = 0
    //   assume: delta <= 2
    //   step: stage' = stage + 1
    //         total' = if stage >= 2 then total + delta + 10 else total + delta
    //   law: `total <= 10`
    // Steps 0..2: max total after 1 step = 2, after 2 steps = 4;
    // Step 3 (stage == 2): total becomes >= 10 + delta, breaking `total <= 10` at exact depth 3!
    let mut r = RuleBuilder::new("delayed_overflow");
    let delta = r.input("delta");
    let stage = r.state("stage", 0);
    let total = r.state("total", 0);
    r.assume(delta.at_most(2));
    r.set_state(&stage, stage.clone() + 1);
    r.set_state(
        &total,
        when(
            stage.at_least(2),
            total.clone() + delta.clone() + 10,
            total.clone() + delta,
        ),
    );
    let law = r.law("total_le_10", total.at_most(10));
    let mach = r.build();

    let bmc_opts = BmcOptions {
        max_depth: 6,
        budget: WorkBudget::new(10_000_000),
    };
    let run = find_bounded_run(&mach, &law, &bmc_opts).expect("BMC must find depth-3 bug");
    assert_eq!(run.depth, 3, "exact violation depth must be 3");
    assert_eq!(run.trace.len(), 3);

    // Independent concrete replay confirmation
    let mut st = init_state(&mach, &run.params).unwrap();
    assert!(eval_law(&law, &run.params, &st, &mach).unwrap());
    for (i, req) in run.trace.iter().enumerate() {
        assert!(allowed(&mach, &run.params, &st, req).unwrap());
        (st, _) = step_state(&mach, &run.params, &st, req).unwrap();
        if i + 1 < run.depth {
            assert!(eval_law(&law, &run.params, &st, &mach).unwrap());
        } else {
            assert!(!eval_law(&law, &run.params, &st, &mach).unwrap());
        }
    }
    assert_eq!(st, run.final_state);

    // Safe machine must return None
    let (safe_m, safe_law) = budget_machine();
    assert!(
        find_bounded_run(&safe_m, &safe_law, &BmcOptions { max_depth: 4, ..BmcOptions::default() })
            .is_none()
    );
}

// =================================================================================================
// 4. Craig Interpolation & IMC (`extract_interpolant`, `imc_prove`)
// =================================================================================================

#[test]
fn craig_interpolant_from_cdcl_dag_and_imc_prove() {
    // Direct Craig interpolation test on a CDCL refutation DAG:
    //   A: hyp 0: x <= 5, hyp 1: y == x + 1   (A-local: x, shared: y)
    //   B: hyp 2: 10 <= z, hyp 3: z <= y       (B-local: z, shared: y)
    // A ∧ B is UNSAT; interpolant I(y) must only mention `y`, satisfy A => I and I ∧ B UNSAT!
    let goal = Goal::new(
        "interp_ab",
        vec![
            C::le(E::var("x"), E::konst(5)),
            C::eq(E::var("y"), E::add(E::var("x"), E::konst(1))),
            C::le(E::konst(10), E::var("z")),
            C::le(E::var("z"), E::var("y")),
        ],
    );
    let mut budget = WorkBudget::new(1_000_000);
    let cdcl_opts = CdclOptions {
        model_only: true,
        record_dag: true,
        ..CdclOptions::default()
    };
    let dag = match grow_cdcl_with_dag(&goal, &Path::new(), &mut budget, &cdcl_opts) {
        CdclOutcome::Refuted { dag: Some(d), .. } | CdclOutcome::Proved { dag: d, .. } => d,
        other => panic!("expected Refuted with DAG, got {other:?}"),
    };
    let shared: BTreeSet<String> = ["y".to_string()].into_iter().collect();
    let itp = extract_interpolant(&dag, &[0, 1], &shared).expect("must extract Craig interpolant");

    // Verify Craig interpolation properties via kernel-checked `grow`:
    // (1) A => I (i.e. A ∧ !I is UNSAT)
    let mut prove_opts = ProveOptions::default();
    let g_ai = Goal::new(
        "A_implies_I",
        vec![goal.hyps[0].clone(), goal.hyps[1].clone(), C::not(itp.clone())],
    );
    assert!(
        matches!(grow(&g_ai, &mut prove_opts), ProveOutcome::Proved { .. }),
        "A must imply interpolant I: {itp:?}"
    );
    // (2) I ∧ B is UNSAT
    let g_ib = Goal::new(
        "I_and_B_unsat",
        vec![itp.clone(), goal.hyps[2].clone(), goal.hyps[3].clone()],
    );
    assert!(
        matches!(grow(&g_ib, &mut prove_opts), ProveOutcome::Proved { .. }),
        "I ∧ B must be unsatisfiable: {itp:?}"
    );

    // End-to-end `imc_prove` on a 2-step pipeline that fails 1-induction:
    //   init: a = 0, b = 0
    //   step: a' = if a == 0 then 1 else 2
    //         b' = a
    //   target: b <= 2
    let mut r = RuleBuilder::new("imc_pipe");
    let a = r.state("a", 0);
    let b = r.state("b", 0);
    r.set_state(&a, when(a.eq_to(0), 1, 2));
    r.set_state(&b, a.clone());
    let target = r.law("b_le_2", b.at_most(2));
    let mach = r.build();

    assert!(!prove_laws(&mach, std::slice::from_ref(&target), &mut prove_opts).proven);
    let v_imc = imc_prove(&mach, &target, 6, &mut prove_opts);
    assert!(
        v_imc.proven && v_imc.checked,
        "imc_prove must prove non-1-inductive pipeline and kernel-check it: {v_imc:?}"
    );
}

// =================================================================================================
// 5. Cyclic Proofs (`machine_to_cyclic`, `loop_to_cyclic`, `prove_cyclic`)
// =================================================================================================

#[test]
fn cyclic_translates_budget_and_loop_and_passes_refuse_cyclic() {
    let (mach, law) = budget_machine();
    let mut opts = ProveOptions::default();

    let cyc = machine_to_cyclic(&mach, std::slice::from_ref(&law), &mut opts)
        .expect("machine_to_cyclic must translate budget proof");
    assert_eq!(
        refuse_cyclic(&cyc),
        None,
        "translated Budget cyclic proof must pass refuse_cyclic == None"
    );
    let v = prove_cyclic(&cyc);
    assert!(v.proven && v.checked);

    // Also test `loop_to_cyclic` on a simple countdown loop
    let lp = Loop {
        name: "countdown".into(),
        params: vec!["n".into()],
        inputs: vec![],
        state: IndexMap::from([("c".into(), E::var("n"))]),
        cond: C::lt(E::konst(0), E::var("c")),
        body: IndexMap::from([("c".into(), E::sub(E::var("c"), E::konst(1)))]),
        pre: None,
        assume: None,
    };
    let rank = vec![E::var("c")];
    let lcyc = loop_to_cyclic(&lp, &[], &rank, &mut opts)
        .expect("loop_to_cyclic must translate countdown loop");
    assert_eq!(refuse_cyclic(&lcyc), None);
    assert!(prove_cyclic(&lcyc).proven);
}

// =================================================================================================
// 6. Termination Rank, Liveness Synthesis, and Nontermination (`find_rank`, `find_leads_to`, `find_never_ends`)
// =================================================================================================

#[test]
fn find_rank_proves_countdown_difference_and_lexicographic_loops() {
    let mut opts = ProveOptions::default();

    // 1. Upward counter to param bound: while s < b { s = s + 1 } -> rank `b - s`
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
    let rank_up = find_rank(&lp_up, &[], &mut opts).expect("must synthesize rank for count_up");
    let v_up = prove_loop(&lp_up, &[], &rank_up, &mut opts);
    assert!(v_up.proven && v_up.checked);

    // 2. 2-variable nested lexicographic loop:
    //    while x > 0 || y > 0:
    //      if y > 0 then (x' = x, y' = y - 1)
    //      else (x' = x - 1, y' = k)
    let lp_lex = Loop {
        name: "nested_lex".into(),
        params: vec!["n".into(), "k".into()],
        inputs: vec![],
        state: IndexMap::from([("x".into(), E::var("n")), ("y".into(), E::var("k"))]),
        cond: C::or(vec![
            C::lt(E::konst(0), E::var("x")),
            C::lt(E::konst(0), E::var("y")),
        ]),
        body: IndexMap::from([
            (
                "x".into(),
                E::ite(
                    C::lt(E::konst(0), E::var("y")),
                    E::var("x"),
                    E::sub(E::var("x"), E::konst(1)),
                ),
            ),
            (
                "y".into(),
                E::ite(
                    C::lt(E::konst(0), E::var("y")),
                    E::sub(E::var("y"), E::konst(1)),
                    E::var("k"),
                ),
            ),
        ]),
        pre: None,
        assume: None,
    };
    let rank_lex = find_rank(&lp_lex, &[], &mut opts).expect("must synthesize lexicographic rank");
    assert_eq!(rank_lex.len(), 2, "expected 2-component lex rank, got {rank_lex:?}");
    let v_lex = prove_loop(&lp_lex, &[], &rank_lex, &mut opts);
    assert!(v_lex.proven && v_lex.checked);
}

#[test]
fn find_leads_to_synthesizes_rank_and_verifies_liveness() {
    // Queue drainer machine:
    //   state: pending (init 0), mode (0 = idle, 1 = draining)
    //   input: op (0 = noop, 1 = drain one item)
    //   step: if mode == 1 && op == 1 && pending > 0 then pending' = pending - 1 else pending' = pending
    //         mode' = if mode == 1 && pending == 0 then 0 else mode
    // Liveness: (mode == 1) ~> (pending == 0) under weak fairness of helpful request { op: 1 }!
    let mut r = RuleBuilder::new("drainer");
    let op = r.input("op");
    let pending = r.state("pending", 0);
    let mode = r.state("mode", 0);
    r.assume(op.at_most(1));
    r.set_state(
        &pending,
        when(
            mode.eq_to(1).and(op.eq_to(1)).and(pending.gt(0)),
            pending.clone() - 1,
            pending.clone(),
        ),
    );
    r.set_state(
        &mode,
        when(mode.eq_to(1).and(pending.eq_to(0)), 0, mode.clone()),
    );
    let mach = r.build();

    let from = C::eq(E::var("mode"), E::konst(1));
    let to = C::eq(E::var("pending"), E::konst(0));
    let helpful = vec![Helpful {
        when: None,
        request: IndexMap::from([("op".into(), E::konst(1))]),
    }];

    let mut opts = ProveOptions::default();
    let (v, rank_opt) = find_leads_to(
        &mach,
        &[],
        &from,
        &to,
        helpful.clone(),
        Fairness::Weak,
        &mut opts,
    );
    assert!(v.proven && v.checked, "find_leads_to must prove liveness: {v:?}");
    let rank = rank_opt.expect("must return synthesized rank");

    // Re-verify directly via `prove_liveness`
    let lv = gdp_wired_ir::Liveness {
        name: "drains".into(),
        from,
        to,
        rank,
        request: None,
        helpful: Some(helpful),
        fairness: Some(Fairness::Weak),
        levels: None,
    };
    let check_v = prove_liveness(&mach, &[], &lv, &mut opts);
    assert!(check_v.proven && check_v.checked);
}

#[test]
fn find_never_ends_proves_lasso_and_diverging_nontermination_in_kernel() {
    let mut opts = ProveOptions::default();

    // 1. Cycling (lasso) infinite loop: while x <= 1 { x = 1 - x }
    let lp_lasso = Loop {
        name: "toggle_forever".into(),
        params: vec![],
        inputs: vec![],
        state: IndexMap::from([("x".into(), E::konst(0))]),
        cond: C::le(E::var("x"), E::konst(1)),
        body: IndexMap::from([("x".into(), E::sub(E::konst(1), E::var("x")))]),
        pre: None,
        assume: None,
    };
    let recur_lasso =
        find_never_ends(&lp_lasso, &mut opts).expect("must find lasso recurrent set");
    assert!(
        check_recur(&lp_lasso, &recur_lasso),
        "lasso Recur must pass gdp_wired_kernel::check_recur"
    );

    // 2. Diverging (never-repeating) infinite loop: while x >= 1 { x = x + 1 }
    let lp_div = Loop {
        name: "grow_forever".into(),
        params: vec!["n".into()],
        inputs: vec![],
        state: IndexMap::from([("x".into(), E::add(E::var("n"), E::konst(1)))]),
        cond: C::le(E::konst(1), E::var("x")),
        body: IndexMap::from([("x".into(), E::add(E::var("x"), E::konst(1)))]),
        pre: None,
        assume: None,
    };
    let recur_div =
        find_never_ends(&lp_div, &mut opts).expect("must find diverging recurrent set");
    assert!(
        check_recur(&lp_div, &recur_div),
        "diverging Recur must pass gdp_wired_kernel::check_recur"
    );
}

// =================================================================================================
// 7. Existential Witnessing (`prove_some`)
// =================================================================================================

#[test]
fn prove_some_explicit_witness_auto_witness_and_ghost() {
    // Machine: budget where `s <= cap` always holds, so `exists rem: s + rem == cap`!
    let mut r = RuleBuilder::new("capped_spend");
    let cap = r.param("cap");
    let amt = r.input("amt");
    let s = r.state("s", 0);
    r.set_state(
        &s,
        when((s.clone() + amt.clone()).at_most(&cap), s.clone() + amt, s.clone()),
    );
    let mach = r.build();
    let mut opts = ProveOptions::default();

    // 1. Explicit witness term `rem := cap - s`
    let mut law_explicit = Law::new(
        "has_remainder_explicit",
        C::eq(E::add(E::var("s"), E::var("rem")), E::var("cap")),
    );
    law_explicit.some = Some(vec!["rem".into()]);
    law_explicit.witness = Some(SomeWitness {
        terms: Some(IndexMap::from([(
            "rem".into(),
            E::sub(E::var("cap"), E::var("s")),
        )])),
        ghost: None,
    });
    let v1 = prove_some(&mach, &law_explicit, &mut opts);
    assert!(v1.proven && v1.checked, "explicit witness must verify: {v1:?}");

    // 2. Automatic witness search (no witness provided on `law`)
    let mut law_auto = Law::new(
        "has_remainder_auto",
        C::eq(E::add(E::var("s"), E::var("rem")), E::var("cap")),
    );
    law_auto.some = Some(vec!["rem".into()]);
    let v2 = prove_some(&mach, &law_auto, &mut opts);
    assert!(v2.proven && v2.checked, "auto-synthesized witness must verify: {v2:?}");

    // 3. Explicit ghost witness: counter `x` steps by `x + 2`, `exists k: x == 2 * k` via ghost `k' = k + 1`
    let mut r2 = RuleBuilder::new("step_two");
    let x = r2.state("x", 0);
    r2.set_state(&x, x.clone() + 2);
    let mach2 = r2.build();
    let mut law_ghost = Law::new(
        "is_even_ghost",
        C::eq(E::var("x"), E::mul(2, E::var("q"))),
    );
    law_ghost.some = Some(vec!["q".into()]);
    law_ghost.witness = Some(SomeWitness {
        terms: None,
        ghost: Some(IndexMap::from([(
            "q".into(),
            GhostDef {
                start: E::konst(0),
                step: E::add(E::var("q"), E::konst(1)),
            },
        )])),
    });
    let v3 = prove_some(&mach2, &law_ghost, &mut opts);
    assert!(v3.proven && v3.checked, "ghost witness must verify: {v3:?}");
}

// =================================================================================================
// 8. Acceleration (`find_accelerated_refutation`) & Minimization (`minimize_run`)
// =================================================================================================

#[test]
fn accel_finds_high_threshold_repeating_counterexample() {
    // Counter that increments by at most 2 per step, law claims `s <= 250`
    let mut r = RuleBuilder::new("slow_overflow");
    let d = r.input("d");
    let s = r.state("s", 0);
    r.assume(d.at_most(2));
    r.set_state(&s, s.clone() + d);
    let law = r.law("s_le_250", s.at_most(250));
    let mach = r.build();

    let acc = find_accelerated_refutation(&mach, &law, 1000)
        .expect("acceleration must refute slow_overflow");
    assert!(!acc.segments.is_empty());
    let total_steps: u64 = acc.segments.iter().map(|seg| seg.repeat_count).sum();
    assert!(total_steps >= 126, "must need at least 126 steps to exceed 250 by <= 2/step");
    let final_st = replay_accelerated(&mach, &law, &acc)
        .expect("accelerated run must strictly replay and break law");
    assert!(final_st.scalars["s"] > 250);
}

#[test]
fn minimize_run_shrinks_bloated_6_step_large_number_counterexample() {
    // Uncapped budget: s starts at 0, if s < b then s' = s + c else s' = s; law: s <= b + 5.
    // A single step with b = 1, c = 7 breaks it (s becomes 7 > 1 + 5 = 6)!
    let mut r = RuleBuilder::new("uncapped_min");
    let b = r.param("b");
    let c = r.input("c");
    let s = r.state("s", 0);
    r.set_state(&s, when(s.lt(&b), s.clone() + c, s.clone()));
    let law = r.law("bounded_plus_5", s.at_most(b + 5));
    let mach = r.build();

    // Construct a bloated 6-step counterexample with huge parameter & input values
    let mut params = Env::new();
    params.insert("b".into(), 10_000);
    let trace = vec![
        Request::from_scalars([("c", 0)]),     // redundant no-op
        Request::from_scalars([("c", 500)]),   // redundant small step
        Request::from_scalars([("c", 0)]),     // redundant no-op
        Request::from_scalars([("c", 1000)]),  // redundant step
        Request::from_scalars([("c", 50000)]), // huge overflow!
        Request::from_scalars([("c", 999)]),   // trailing step after violation
    ];
    let mut st = init_state(&mach, &params).unwrap();
    for req in &trace {
        (st, _) = step_state(&mach, &params, &st, req).unwrap();
    }
    assert!(!eval_law(&law, &params, &st, &mach).unwrap());
    let bloated = Counterexample {
        params,
        trace,
        final_state: st,
    };

    let shrunk = minimize_run(&mach, &law, &bloated);
    assert_eq!(shrunk.trace.len(), 1, "6-step bloated trace must shrink to 1 step");
    assert_eq!(shrunk.params["b"], 1, "param b=10000 must shrink to 1");
    assert_eq!(shrunk.trace[0].scalars["c"], 7, "input c=50000 must shrink to 7");
    assert!(
        !eval_law(&law, &shrunk.params, &shrunk.final_state, &mach).unwrap(),
        "minimized counterexample must still break law"
    );
}

// =================================================================================================
// 9. Composition (`product`, `interleave`, `refinement`, `ghost`, `steps_machine`)
// =================================================================================================

#[test]
fn compose_product_interleave_refinement_ghost_and_steps_machine() {
    let mut opts = ProveOptions::default();

    // Two capped counters
    let make_counter = |name: &str| {
        let mut r = RuleBuilder::new(name);
        let cap = r.param("cap");
        let inc = r.input("inc");
        let x = r.state("x", 0);
        r.set_state(
            &x,
            when((x.clone() + inc.clone()).at_most(&cap), x.clone() + inc, x.clone()),
        );
        r.build()
    };
    let c1 = make_counter("c1");
    let c2 = make_counter("c2");

    // 1. `product`: lockstep product with namespaced state & inputs
    let prod = product(&c1, &c2);
    assert!(prod.state.contains_key("a_x") && prod.state.contains_key("b_x"));
    assert!(prod.inputs.contains(&"a_inc".to_string()) && prod.inputs.contains(&"b_inc".to_string()));
    let prod_law = Law::new(
        "both_le_cap",
        C::and(vec![
            C::le(E::var("a_x"), E::var("cap")),
            C::le(E::var("b_x"), E::var("cap")),
        ]),
    );
    let vp = prove_laws(&prod, std::slice::from_ref(&prod_law), &mut opts);
    assert!(vp.proven && vp.checked, "product law must prove: {vp:?}");

    // 2. `interleave`: shared counter `x` incremented by two interleaved processes via `$which`
    let inter = interleave(&c1, &c2, &["x"]);
    assert!(inter.inputs.contains(&"$which".to_string()));
    assert!(inter.state.contains_key("x"));
    let inter_law = Law::new("shared_x_le_cap", C::le(E::var("x"), E::var("cap")));
    let vi = prove_laws(&inter, std::slice::from_ref(&inter_law), &mut opts);
    assert!(vi.proven && vi.checked, "interleave shared-state law must prove: {vi:?}");

    // 3. `refinement`: split-bucket (lo, hi) implementation refines single `total` spec
    let mut r_impl = RuleBuilder::new("split_impl");
    let d = r_impl.input("d");
    let lo = r_impl.state("lo", 0);
    let hi = r_impl.state("hi", 0);
    r_impl.set_state(&lo, when(d.at_most(5), lo.clone() + d.clone(), lo.clone()));
    r_impl.set_state(&hi, when(d.at_most(5), hi.clone(), hi.clone() + d));
    let impl_m = r_impl.build();

    let mut r_spec = RuleBuilder::new("total_spec");
    let d2 = r_spec.input("d");
    let total = r_spec.state("total", 0);
    r_spec.set_state(&total, total.clone() + d2);
    let spec_m = r_spec.build();

    let state_map = IndexMap::from([("total".to_string(), E::add(E::var("lo"), E::var("hi")))]);
    let (sim_m, sim_laws) = refinement(&impl_m, &spec_m, &state_map);
    let vr = prove_laws(&sim_m, &sim_laws, &mut opts);
    assert!(vr.proven && vr.checked, "refinement simulation must prove: {vr:?}");

    // 4. `ghost`: add a ghost step counter `steps` that bounds `x` when `inc <= 1`
    let mut r_g = RuleBuilder::new("unit_inc");
    let inc = r_g.input("inc");
    let x = r_g.state("x", 0);
    r_g.assume(inc.at_most(1));
    r_g.set_state(&x, x.clone() + inc);
    let base_g = r_g.build();
    let ghosted = ghost(
        &base_g,
        "steps",
        E::konst(0),
        E::add(E::var("steps"), E::konst(1)),
    );
    let g_law = Law::new("x_le_steps", C::le(E::var("x"), E::var("steps")));
    let vg = prove_laws(&ghosted, std::slice::from_ref(&g_law), &mut opts);
    assert!(vg.proven && vg.checked, "ghost law must prove: {vg:?}");

    // 5. `steps_machine`: 2-step self-composition matches 2 sequential steps and preserves budget law
    let (bm, blaw) = budget_machine();
    let bm2 = steps_machine(&bm, 2);
    let vb2 = prove_laws(&bm2, std::slice::from_ref(&blaw), &mut opts);
    assert!(vb2.proven && vb2.checked, "2-step composed budget must preserve law: {vb2:?}");
    let ps = Env::from([("b".into(), 10), ("m".into(), 3)]);
    let st0 = init_state(&bm, &ps).unwrap();
    let (st1, _) = step_state(&bm, &ps, &st0, &Request::from_scalars([("c", 2)])).unwrap();
    let (st2, _) = step_state(&bm, &ps, &st1, &Request::from_scalars([("c", 5)])).unwrap();
    let st0_2 = init_state(&bm2, &ps).unwrap();
    let (st_composed, _) = step_state(
        &bm2,
        &ps,
        &st0_2,
        &Request::from_scalars([("c@s1", 2), ("c@s2", 5)]),
    )
    .unwrap();
    assert_eq!(st2.scalars["s"], st_composed.scalars["s"]);
}

// =================================================================================================
// 10. Relational Two-Run Properties (`noninterference`, `isolation`, `agreement`, `prove_two_runs`)
// =================================================================================================

#[test]
fn relational_noninterference_isolation_and_agreement() {
    let mut opts = ProveOptions::default();

    // 1. Noninterference (safe): secret input only affects `sec_buf`, never `pub_out`
    let mut r_ni = RuleBuilder::new("ni_safe");
    let pub_in = r_ni.input("pub_in");
    let sec_in = r_ni.input("sec_in");
    let pub_out = r_ni.state("pub_out", 0);
    let sec_buf = r_ni.state("sec_buf", 0);
    r_ni.set_state(&pub_out, pub_out.clone() + pub_in);
    r_ni.set_state(&sec_buf, sec_buf.clone() + sec_in);
    let m_ni = r_ni.build();

    let (ni_m, ni_laws) = noninterference(&m_ni, &["pub_in"], &[E::var("pub_out")]);
    let v_ni = prove_two_runs(&ni_m, &ni_laws, &mut opts);
    assert!(v_ni.proven && v_ni.checked, "safe noninterference must prove: {v_ni:?}");

    // Noninterference (leaky): secret input leaks into `pub_out` -> must fail!
    let mut r_leak = RuleBuilder::new("ni_leak");
    let pub_in2 = r_leak.input("pub_in");
    let sec_in2 = r_leak.input("sec_in");
    let pub_out2 = r_leak.state("pub_out", 0);
    r_leak.set_state(&pub_out2, pub_out2.clone() + pub_in2 + sec_in2);
    let m_leak = r_leak.build();
    let (leak_m, leak_laws) = noninterference(&m_leak, &["pub_in"], &[E::var("pub_out")]);
    let v_leak = prove_two_runs(&leak_m, &leak_laws, &mut opts);
    assert!(!v_leak.proven, "leaky machine must NOT satisfy noninterference");

    // 2. Tenant isolation: each request writes only `bal[owner]`, so other tenants never affect `bal[tenant]`
    let mut r_iso = RuleBuilder::new("tenant_bal");
    let owner = r_iso.input("owner");
    let amt = r_iso.input("amt");
    let bal = r_iso.map("bal", 0);
    r_iso.set_map(bal.set(owner.clone(), bal.at(owner) + amt));
    let m_iso = r_iso.build();
    let (iso_m, iso_laws) = isolation(&m_iso, "owner", "bal");
    let v_iso = prove_two_runs(&iso_m, &iso_laws, &mut opts);
    assert!(v_iso.proven && v_iso.checked, "tenant isolation must prove: {v_iso:?}");

    // 3. Agreement with hidden helper state:
    //    Machine A: `buf' = buf + x`, `out' = buf`
    //    Machine B: `buf' = x + buf`, `out' = buf`
    //    Agreement on `["out"]` needs hidden helper `a_buf == b_buf`, discovered by `prove_two_runs`!
    let mut ra = RuleBuilder::new("impl_a");
    let xa = ra.input("x");
    let bufa = ra.state("buf", 0);
    let outa = ra.state("out", 0);
    ra.set_state(&bufa, bufa.clone() + xa);
    ra.set_state(&outa, bufa.clone());
    let ma = ra.build();

    let mut rb = RuleBuilder::new("impl_b");
    let xb = rb.input("x");
    let bufb = rb.state("buf", 0);
    let outb = rb.state("out", 0);
    rb.set_state(&bufb, xb + bufb.clone());
    rb.set_state(&outb, bufb.clone());
    let mb = rb.build();

    let (ag_m, ag_laws) = agreement(&ma, &mb, &["out"]);
    let v_ag = prove_two_runs(&ag_m, &ag_laws, &mut opts);
    assert!(
        v_ag.proven && v_ag.checked,
        "agreement with hidden helper must prove via prove_two_runs: {v_ag:?}"
    );
}

// =================================================================================================
// 11. Distributed Environment Lifting (`system::in_env`)
// =================================================================================================

#[test]
fn system_in_env_atomic_vs_read_committed_snapshot_and_expiry() {
    // Single-call handler: if `used[k] == 0` then set `used[k] = 1` and increment `grants` (a 1-shot lock/grant).
    // Under Atomic isolation: `grants <= 1` (for single key `k = 0`) holds!
    // Under ReadCommitted: two concurrent calls (`p$ = 0` and `p$ = 1`) both read `used[0] == 0`
    // before either commits, so BOTH commit and `grants` reaches 2 (lost update / double grant)!
    // Under Snapshot: first committer wins, second call sees `used[0]` moved and aborts (`aborted$[p$] = 1`),
    // so `grants <= 1` STILL holds!
    let mut r = RuleBuilder::new("single_grant");
    let used = r.map("used", 0);
    let grants = r.state("grants", 0);
    let free = used.at(0u64).eq_to(0);
    r.set_state(&grants, when(free.clone(), grants.clone() + 1, grants.clone()));
    r.set_map(used.set(0u64, when(free, 1u64, used.at(0u64))));
    let handler = r.build();
    let at_most_one_grant = Law::new("at_most_one_grant", C::le(E::var("grants"), E::konst(1)));

    // 1. Atomic: safe! (needs helper `grants == 0 => used[0] == 0` or `grants <= used[0]`)
    let m_atomic = in_env(&handler, &EnvSpec::default());
    let mut opts = ProveOptions::default();
    let helper = Law::new("grants_le_used0", C::le(E::var("grants"), E::get("used", E::konst(0))));
    let v_atomic = prove_laws(&m_atomic, &[at_most_one_grant.clone(), helper], &mut opts);
    assert!(v_atomic.proven && v_atomic.checked, "atomic handler must be safe");

    // 2. ReadCommitted: concurrent calls p$=0 and p$=1 expose double grant (`grants == 2`)!
    let m_rc = in_env(
        &handler,
        &EnvSpec {
            isolation: IsolationLevel::ReadCommitted,
            keys_expire: false,
            retries: false,
            object_per_call: false,
        },
    );
    let ps = Env::new();
    let mut st = init_state(&m_rc, &ps).unwrap();
    // Call 0 begins (pc$=0->1), reads used[0]=0 (pc$=1->2)
    (st, _) = step_state(&m_rc, &ps, &st, &Request::from_scalars([("p$", 0)])).unwrap();
    (st, _) = step_state(&m_rc, &ps, &st, &Request::from_scalars([("p$", 0)])).unwrap();
    // Call 1 begins (pc$=0->1), reads used[0]=0 (pc$=1->2)
    (st, _) = step_state(&m_rc, &ps, &st, &Request::from_scalars([("p$", 1)])).unwrap();
    (st, _) = step_state(&m_rc, &ps, &st, &Request::from_scalars([("p$", 1)])).unwrap();
    // Both Call 0 and Call 1 commit -> grants becomes 2!
    (st, _) = step_state(&m_rc, &ps, &st, &Request::from_scalars([("p$", 0)])).unwrap();
    (st, _) = step_state(&m_rc, &ps, &st, &Request::from_scalars([("p$", 1)])).unwrap();
    assert_eq!(st.scalars["grants"], 2, "ReadCommitted must expose double-grant lost update");
    assert!(!eval_law(&at_most_one_grant, &ps, &st, &m_rc).unwrap());

    // 3. Snapshot: first committer wins, second aborts (`aborted$[1] == 1`) and `grants` stays 1!
    let m_snap = in_env(
        &handler,
        &EnvSpec {
            isolation: IsolationLevel::Snapshot,
            keys_expire: false,
            retries: false,
            object_per_call: false,
        },
    );
    let mut st_s = init_state(&m_snap, &ps).unwrap();
    // Call 0 begins + snapshots used[0]=0; Call 1 begins + snapshots used[0]=0
    (st_s, _) = step_state(&m_snap, &ps, &st_s, &Request::from_scalars([("p$", 0)])).unwrap();
    (st_s, _) = step_state(&m_snap, &ps, &st_s, &Request::from_scalars([("p$", 1)])).unwrap();
    // Call 0 commits -> grants=1, used[0]=1, aborted$[0]=0
    (st_s, _) = step_state(&m_snap, &ps, &st_s, &Request::from_scalars([("p$", 0)])).unwrap();
    // Call 1 attempts commit -> sees used[0] changed from 0 to 1 -> aborted$[1]=1, grants stays 1!
    (st_s, _) = step_state(&m_snap, &ps, &st_s, &Request::from_scalars([("p$", 1)])).unwrap();
    assert_eq!(st_s.scalars["grants"], 1, "Snapshot must abort conflicting second committer");
    assert_eq!(st_s.maps["aborted$"].get(&1).copied().unwrap_or(0), 1);

    // 4. Keys expire: even under Atomic isolation, expiring key 0 (`act$ = 1, key$ = 0`) allows a 2nd grant!
    let m_exp = in_env(
        &handler,
        &EnvSpec {
            isolation: IsolationLevel::Atomic,
            keys_expire: true,
            retries: false,
            object_per_call: false,
        },
    );
    let mut st_e = init_state(&m_exp, &ps).unwrap();
    (st_e, _) = step_state(&m_exp, &ps, &st_e, &Request::from_scalars([("act$", 0), ("key$", 0)])).unwrap();
    assert_eq!(st_e.scalars["grants"], 1);
    (st_e, _) = step_state(&m_exp, &ps, &st_e, &Request::from_scalars([("act$", 1), ("key$", 0)])).unwrap();
    (st_e, _) = step_state(&m_exp, &ps, &st_e, &Request::from_scalars([("act$", 0), ("key$", 0)])).unwrap();
    assert_eq!(st_e.scalars["grants"], 2, "Key expiry must reset used[0] and expose double grant");

    // 5. Serializable, RepeatableRead, retries, and object_per_call lifting
    let m_ser = in_env(
        &handler,
        &EnvSpec {
            isolation: IsolationLevel::Serializable,
            keys_expire: false,
            retries: true,
            object_per_call: true,
        },
    );
    assert!(m_ser.inputs.contains(&"p$".to_string()));
    assert!(
        m_ser.maps.as_ref().is_some_and(|ms| ms.contains_key("grants")),
        "object_per_call must lift constant scalar `grants` into a per-call map"
    );

    let m_rr = in_env(
        &handler,
        &EnvSpec {
            isolation: IsolationLevel::RepeatableRead,
            keys_expire: false,
            retries: false,
            object_per_call: false,
        },
    );
    assert!(
        m_rr.maps.as_ref().is_some_and(|ms| ms.contains_key("aborted$")),
        "RepeatableRead must use snapshot semantics with aborted$ per call"
    );
}

#[test]
fn branching_cdcl_dag_interpolation_and_cyclic_map_and_negative_checks() {
    // 1. Branching CDCL(T) DAG interpolation with disjunctions (exercises DagNode::Res!)
    //    A (hyps 0, 1): (x <= 2 || x == 3) && (y <= x + 1)    -> implies y <= 4
    //    B (hyps 2, 3): (z == 6 || z == 7) && (z <= y)        -> implies 6 <= y
    let goal = Goal::new(
        "branching_interp",
        vec![
            C::or(vec![
                C::le(E::var("x"), E::konst(2)),
                C::eq(E::var("x"), E::konst(3)),
            ]),
            C::le(E::var("y"), E::add(E::var("x"), E::konst(1))),
            C::or(vec![
                C::eq(E::var("z"), E::konst(6)),
                C::eq(E::var("z"), E::konst(7)),
            ]),
            C::le(E::var("z"), E::var("y")),
        ],
    );
    let mut budget = WorkBudget::new(1_000_000);
    let cdcl_opts = CdclOptions {
        model_only: true,
        record_dag: true,
        ..CdclOptions::default()
    };
    let dag = match grow_cdcl_with_dag(&goal, &Path::new(), &mut budget, &cdcl_opts) {
        CdclOutcome::Refuted { dag: Some(d), .. } | CdclOutcome::Proved { dag: d, .. } => d,
        other => panic!("expected Refuted with DAG, got {other:?}"),
    };
    assert!(
        dag.nodes
            .iter()
            .any(|n| matches!(n, gdp_wired_solver::cdcl::DagNode::Res { .. })),
        "branching goal should produce at least one DagNode::Res"
    );
    let shared: BTreeSet<String> = ["y".to_string()].into_iter().collect();
    let itp = extract_interpolant(&dag, &[0, 1], &shared)
        .expect("must extract interpolant across resolution DAG");

    let mut opts = ProveOptions::default();
    let g_ai = Goal::new(
        "branch_A_implies_I",
        vec![goal.hyps[0].clone(), goal.hyps[1].clone(), C::not(itp.clone())],
    );
    assert!(matches!(grow(&g_ai, &mut opts), ProveOutcome::Proved { .. }));
    let g_ib = Goal::new(
        "branch_I_and_B",
        vec![itp, goal.hyps[2].clone(), goal.hyps[3].clone()],
    );
    assert!(matches!(grow(&g_ib, &mut opts), ProveOutcome::Proved { .. }));

    // 2. `machine_to_cyclic` on a map machine with a `forall` law + negative check on tampered cyclic proof
    let mut rm = RuleBuilder::new("capped_map");
    let cap = rm.param("cap");
    let k = rm.input("k");
    let m = rm.map("bal", 0);
    rm.set_map(m.set(
        k.clone(),
        when(m.at(k.clone()).lt(&cap), m.at(k.clone()) + 1, m.at(k)),
    ));
    let mlaw = rm.forall_law(
        "bal_le_cap",
        "idx",
        m.at(gdp_wired_ir::Term::var("idx")).at_most(&cap),
    );
    let map_mach = rm.build();
    let mut map_cyc = machine_to_cyclic(&map_mach, std::slice::from_ref(&mlaw), &mut opts)
        .expect("machine_to_cyclic must handle map + forall law");
    assert_eq!(refuse_cyclic(&map_cyc), None);
    assert!(prove_cyclic(&map_cyc).proven);

    // Tamper with a node's conclusion -> `prove_cyclic` MUST refuse it!
    map_cyc.nodes[0].concl = C::lt(E::konst(0), E::konst(0));
    let bad_v = prove_cyclic(&map_cyc);
    assert!(!bad_v.proven && !bad_v.checked);
    assert_eq!(bad_v.stuck.as_deref(), Some("refused"));

    // 3. `find_never_ends` on an input-driven nonterminating loop (requires witness synthesis for `u`)
    let lp_inp = Loop {
        name: "input_forever".into(),
        params: vec![],
        inputs: vec!["u".into()],
        state: IndexMap::from([("x".into(), E::konst(1))]),
        cond: C::le(E::konst(1), E::var("x")),
        body: IndexMap::from([(
            "x".into(),
            E::ite(
                C::eq(E::var("u"), E::konst(1)),
                E::var("x"),
                E::sub(E::var("x"), E::konst(1)),
            ),
        )]),
        pre: None,
        assume: Some(C::le(E::var("u"), E::konst(1))),
    };
    let rec_inp = find_never_ends(&lp_inp, &mut opts)
        .expect("must find nontermination witness u = 1");
    assert!(check_recur(&lp_inp, &rec_inp));

    // 4. `find_leads_to` with Strong fairness
    let mut rs = RuleBuilder::new("strong_toggle");
    let act = rs.input("act");
    let flag = rs.state("flag", 0);
    let done = rs.state("done", 0);
    rs.assume(act.at_most(1));
    rs.set_state(&flag, when(act.eq_to(0), gdp_wired_ir::Term::konst(1) - flag.clone(), flag.clone()));
    rs.set_state(
        &done,
        when(act.eq_to(1).and(flag.eq_to(1)), 1, done.clone()),
    );
    let m_strong = rs.build();
    let (v_strong, rank_strong) = find_leads_to(
        &m_strong,
        &[],
        &C::le(E::konst(0), E::konst(0)),
        &C::eq(E::var("done"), E::konst(1)),
        vec![Helpful {
            when: Some(C::eq(E::var("flag"), E::konst(1))),
            request: IndexMap::from([("act".into(), E::konst(1))]),
        }, Helpful {
            when: Some(C::eq(E::var("flag"), E::konst(0))),
            request: IndexMap::from([("act".into(), E::konst(0))]),
        }],
        Fairness::Strong,
        &mut opts,
    );
    assert!(
        v_strong.proven && v_strong.checked,
        "strong fairness liveness must be synthesized and verified: {v_strong:?}"
    );
    assert!(rank_strong.is_some());
}

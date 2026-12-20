//! Comprehensive integration test suite for `gdp-wired-solver` Part 2:
//! Core Prover, CDCL(T), EPR, DAG-Split, BigInt, Liveness, Progress, Loops, Folds,
//! History, Sums, Nonlinear Products/Squares, and `div$k`/`mod$k` arithmetic facts.

use gdp_wired_ir::{
    BigInt, C, DirectFn, E, Fairness, FnDef, Fold, Goal, Helpful, History, HistoryPrune,
    HistoryRelation, Law, Liveness, Loop, Machine, MapUpdate, Progress, RuleBuilder, StepDef,
    StepLaw, StepWhen, Sum, Term, WorkBudget, big_const_e, when,
};
use gdp_wired_kernel::{
    Path, check, check_laws, check_laws_big, check_step_laws, leaf_constraints,
};
use gdp_wired_solver::{
    BigProveOutcome, CdclOptions, CdclOutcome, DagNode, EprDecision, FunctionInstanceLimits,
    FunctionInstanceResult, FunctionInstanceSpec, FunctionSortFn, GroupedSumCertificate,
    GroupedSumDecl, PreSplitOutcome, ProveOptions, ProveOutcome, TheoryReader, TheoryTrail,
    args_key, check_grouped_sum, decide_epr, extend_function_instances, find_selector, grow,
    grow_big, grow_cdcl, grow_cdcl_with_dag, has_dag_blowup, paired_args, patterns_of,
    pre_split_by_selector, prove_decision, prove_fold, prove_law, prove_laws, prove_laws_big,
    prove_laws_big_with_proof, prove_liveness, prove_loop, prove_progress, prove_step_laws,
    prove_step_laws_big,
};
use indexmap::IndexMap;
use std::collections::BTreeMap;

fn default_opts() -> ProveOptions {
    ProveOptions::default()
}

// =================================================================================================
// 1. Budget (proven+checked) AND UncappedBudget (SAT counterexample with concrete witness)
// =================================================================================================

#[test]
fn test_budget_proven_and_uncapped_refuted_with_witness() {
    // Capped Budget
    let mut b = RuleBuilder::new("Budget");
    let cap = b.param("cap");
    let cost = b.input("cost");
    let spent = b.state("spent", 0);
    let ok = b.flag("ok", (spent.clone() + cost.clone()).le(&cap));
    b.set_state(&spent, when(ok, spent.clone() + cost, spent.clone()));
    let within_cap = b.law("within cap", spent.le(&cap));
    let m = b.build();

    let mut opts = default_opts();
    let v = prove_law(&m, &within_cap, &mut opts);
    assert!(v.proven && v.checked, "Budget must be proven & kernel-checked: {v:?}");
    let proof = v.proof.as_ref().expect("Budget verdict must carry LawsProof");
    assert!(
        check_laws(&m, std::slice::from_ref(&within_cap), proof),
        "independent kernel check_laws must pass"
    );

    // UncappedBudget: omits guard check -> must return stuck="sat" with concrete witness!
    let mut ub = RuleBuilder::new("UncappedBudget");
    let cap_u = ub.param("cap");
    let cost_u = ub.input("cost");
    let spent_u = ub.state("spent", 0);
    ub.set_state(&spent_u, spent_u.clone() + cost_u);
    let within_cap_u = ub.law("within cap", spent_u.le(&cap_u));
    let mu = ub.build();

    let vu = prove_law(&mu, &within_cap_u, &mut opts);
    assert!(!vu.proven && !vu.checked, "UncappedBudget must not prove");
    assert_eq!(vu.stuck.as_deref(), Some("sat"));
    let w = vu.witness.expect("UncappedBudget must return concrete witness");
    let cap_v = *w.get("cap").unwrap_or(&0);
    let spent_v = *w.get("spent").unwrap_or(&0);
    let cost_v = *w.get("cost").unwrap_or(&0);
    assert!(spent_v <= cap_v, "pre-step invariant held: {w:?}");
    assert!(spent_v + cost_v > cap_v, "post-step violates cap: {w:?}");
}

// =================================================================================================
// 2. OneTimeTokens (maps + flags + forall law + step_law: proven+checked!)
// =================================================================================================

#[test]
fn test_one_time_tokens_maps_flags_forall_and_step_law() {
    let mut b = RuleBuilder::new("OneTimeTokens");
    let tok = b.input("tok");
    let used = b.map("Used", 0);
    let redeemed = b.state("redeemed", 0);

    let fresh = b.flag("fresh", used.at(&tok).eq_to(0));
    b.set_map(used.set(&tok, when(fresh.clone(), 1, used.at(&tok))));
    b.set_state(&redeemed, when(fresh.clone(), redeemed.clone() + 1, redeemed.clone()));

    let bounded = b.forall_law("used is boolean", "k", used.at(Term::var("k")).le(1));
    let m = b.build();

    // Step law 1: a fresh token gets marked used and stays <= 1
    // Step law 2: an already-used token is never accepted again (redeemed unchanged, Used'[tok] = 1)
    let sl_no_replay = StepLaw {
        name: "used token never re-redeemed".into(),
        when: Some(StepWhen::One(C::eq(E::get("Used", E::var("tok")), E::konst(1)))),
        then: C::and(vec![
            C::eq(E::var("redeemed'"), E::var("redeemed")),
            C::eq(E::get("Used'", E::var("tok")), E::konst(1)),
        ]),
        forall: None,
        keys: None,
        steps: Some(1),
    };
    let sl_monotone = StepLaw {
        name: "used tokens stay used for every key".into(),
        when: None,
        then: C::le(
            E::get("Used", E::var("k")),
            E::get("Used'", E::var("k")),
        ),
        forall: Some("k".into()),
        keys: None,
        steps: Some(1),
    };

    let mut opts = default_opts();
    let v = prove_step_laws(
        &m,
        std::slice::from_ref(&bounded),
        &[sl_no_replay.clone(), sl_monotone.clone()],
        &mut opts,
    );
    assert!(v.proven && v.checked, "OneTimeTokens must prove & check: {v:?}");
    let sp = v.step_proof.as_ref().expect("must return StepProof");
    assert!(check_step_laws(
        &m,
        std::slice::from_ref(&bounded),
        &[sl_no_replay, sl_monotone],
        sp
    ));
}

// =================================================================================================
// 3. Nonlinear: per-key quota with prod, squares (4ab <= (a+b)^2), and div$k/mod$k facts
// =================================================================================================

#[test]
fn test_nonlinear_quota_prod_squares_and_div_mod_facts() {
    let mut opts = default_opts();

    // 3a. Per-key quota with `prod`: Used[k] <= per * Seats[k]
    {
        let mut b = RuleBuilder::new("PerKeyQuota");
        let per = b.param("per");
        let k_in = b.input("k");
        let add_seats = b.input("add_seats");
        let use_amt = b.input("use_amt");
        let seats = b.map("Seats", 0);
        let used = b.map("Used", 0);

        let next_seats = seats.at(&k_in) + add_seats;
        let can_use = b.flag(
            "can_use",
            (used.at(&k_in) + use_amt.clone()).le(per.clone().prod(next_seats.clone())),
        );
        b.set_map(seats.set(&k_in, next_seats));
        b.set_map(used.set(
            &k_in,
            when(can_use, used.at(&k_in) + use_amt, used.at(&k_in)),
        ));

        let law = b.forall_law(
            "per-key usage within per * seats",
            "t",
            used.at(Term::var("t"))
                .le(per.prod(seats.at(Term::var("t")))),
        );
        let m = b.build();

        let v = prove_law(&m, &law, &mut opts);
        assert!(v.proven && v.checked, "PerKeyQuota prod law must prove: {v:?}");
        assert!(check_laws(&m, std::slice::from_ref(&law), v.proof.as_ref().unwrap()));
    }

    // 3b. Squares: 4*a*b <= (a + b)^2 directly via `grow` (uses sum-of-squares (a - b)^2 >= 0!)
    {
        let a = E::var("a");
        let b = E::var("b");
        let ab = E::prod(a.clone(), b.clone());
        let sum = E::add(a, b);
        let sq_sum = E::prod(sum.clone(), sum);
        let goal = Goal::new(
            "am-gm square 4ab <= (a+b)^2",
            vec![C::not(C::le(E::mul(4, ab), sq_sum))],
        );
        match grow(&goal, &mut opts) {
            ProveOutcome::Proved { tree } => {
                assert!(check(&goal, &tree), "square proof tree must pass kernel check");
            }
            other => panic!("expected 4ab <= (a+b)^2 to prove, got {other:?}"),
        }
    }

    // 3c. `div$100` / `mod$100` arithmetic facts: fee split conserving total
    {
        let mut fns = IndexMap::new();
        fns.insert(
            "div$100".to_string(),
            FnDef {
                js: "x => Math.floor(x / 100)".into(),
                lean: Some("fun x => x / 100".into()),
                recur: None,
                arity: None,
                call: None,
                direct: Some(Box::new(DirectFn::Div { divisor: 100 })),
            },
        );
        fns.insert(
            "mod$100".to_string(),
            FnDef {
                js: "x => x % 100".into(),
                lean: Some("fun x => x % 100".into()),
                recur: None,
                arity: None,
                call: None,
                direct: Some(Box::new(DirectFn::Mod { divisor: 100 })),
            },
        );
        let facts = vec![
            Law::forall(
                "mod$100: euclid",
                "x$m",
                C::eq(
                    E::var("x$m"),
                    E::add(
                        E::mul(100, E::get("div$100", E::var("x$m"))),
                        E::get("mod$100", E::var("x$m")),
                    ),
                ),
            ),
            Law::forall(
                "mod$100: bound",
                "x$m",
                C::lt(E::get("mod$100", E::var("x$m")), E::konst(100)),
            ),
        ];

        // Machine that distributes cents in whole-dollar chunks (div$100) + remainder dust (mod$100)
        // Law: 100 * dollars + dust = total && dust < 100
        let mut state = IndexMap::new();
        state.insert("total".into(), E::konst(0));
        state.insert("dollars".into(), E::konst(0));
        state.insert("dust".into(), E::konst(0));

        let new_total = E::add(E::var("total"), E::var("amt"));
        let mut step_state = IndexMap::new();
        step_state.insert("total".into(), new_total.clone());
        step_state.insert("dollars".into(), E::get("div$100", new_total.clone()));
        step_state.insert("dust".into(), E::get("mod$100", new_total));

        let m = Machine {
            name: "DollarDust".into(),
            params: vec![],
            inputs: vec!["amt".into()],
            state,
            step: StepDef {
                flags: None,
                state: Some(step_state),
                maps: None,
            },
            fns: Some(fns),
            facts: Some(facts),
            ..Machine::default()
        };
        let laws = vec![
            Law::new(
                "conserves total cents",
                C::eq(
                    E::add(E::mul(100, E::var("dollars")), E::var("dust")),
                    E::var("total"),
                ),
            ),
            Law::new("dust below 100", C::lt(E::var("dust"), E::konst(100))),
        ];

        let v = prove_laws(&m, &laws, &mut opts);
        assert!(v.proven && v.checked, "div$100/mod$100 machine must prove: {v:?}");
        assert!(check_laws(&m, &laws, v.proof.as_ref().unwrap()));
    }
}

// =================================================================================================
// 4. DocumentAccess stateless decision (`prove_decision`)
// =================================================================================================

#[test]
fn test_document_access_stateless_decision() {
    let mut opts = default_opts();

    // 4a. `gdp_fun!`-style machine: params = inputs, state = out.permit
    let mut state = IndexMap::new();
    state.insert(
        "out.permit".into(),
        E::ite(
            C::or(vec![
                C::eq(E::var("role"), E::konst(2)),
                C::eq(E::var("level"), E::konst(0)),
            ]),
            E::konst(1),
            E::konst(0),
        ),
    );
    let m = Machine {
        name: "DocumentAccess".into(),
        params: vec!["role".into(), "clearance".into(), "level".into()],
        inputs: vec![],
        state,
        pre: Some(C::lt(E::var("role"), E::konst(3))),
        ..Machine::default()
    };
    let good_laws = vec![
        Law::new(
            "level 0 always permitted",
            C::implies(
                C::eq(E::var("level"), E::konst(0)),
                C::eq(E::var("out.permit"), E::konst(1)),
            ),
        ),
        Law::new(
            "admin always permitted",
            C::implies(
                C::eq(E::var("role"), E::konst(2)),
                C::eq(E::var("out.permit"), E::konst(1)),
            ),
        ),
        Law::new(
            "guest denied classified doc",
            C::implies(
                C::and(vec![
                    C::eq(E::var("role"), E::konst(0)),
                    C::lt(E::konst(0), E::var("level")),
                ]),
                C::eq(E::var("out.permit"), E::konst(0)),
            ),
        ),
    ];
    let v = prove_decision(&m, &good_laws, &mut opts);
    assert!(v.proven && v.checked, "DocumentAccess laws must prove: {v:?}");
    assert!(check_laws(&m, &good_laws, v.proof.as_ref().unwrap()));

    // Broken decision law: guest always permitted -> SAT!
    let bad_law = Law::new(
        "everyone permitted",
        C::eq(E::var("out.permit"), E::konst(1)),
    );
    let v_bad = prove_decision(&m, std::slice::from_ref(&bad_law), &mut opts);
    assert!(!v_bad.proven && !v_bad.checked);
    assert_eq!(v_bad.stuck.as_deref(), Some("sat"));

    // 4b. Inputs + flags stateless decision machine
    let mut flags = IndexMap::new();
    flags.insert(
        "permit".into(),
        C::or(vec![
            C::eq(E::var("role"), E::konst(2)),
            C::le(E::var("level"), E::var("clearance")),
        ]),
    );
    let m_flags = Machine {
        name: "DocumentAccessFlags".into(),
        params: vec![],
        inputs: vec!["role".into(), "clearance".into(), "level".into()],
        state: IndexMap::new(),
        step: StepDef {
            flags: Some(flags),
            state: None,
            maps: None,
        },
        pre: None,
        assume: Some(C::lt(E::var("role"), E::konst(3))),
        ..Machine::default()
    };
    let flag_laws = vec![
        Law::new(
            "admin permitted",
            C::implies(C::eq(E::var("role"), E::konst(2)), C::flag("permit")),
        ),
        Law::new(
            "sufficient clearance permitted",
            C::implies(
                C::le(E::var("level"), E::var("clearance")),
                C::flag("permit"),
            ),
        ),
    ];
    let vf = prove_decision(&m_flags, &flag_laws, &mut opts);
    assert!(vf.proven && vf.checked, "flag-based DocumentAccess must prove: {vf:?}");
}

// =================================================================================================
// 5. Multi-step StepLaw (2 & 4 steps), Liveness (weak & strong), Progress, Loop, and Fold
// =================================================================================================

#[test]
fn test_multistep_liveness_progress_loop_and_fold() {
    let mut opts = default_opts();

    // 5a. Multi-step StepLaw (steps = 2 and steps = 4): counter increments by 1 per step
    {
        let mut b = RuleBuilder::new("Stepper");
        let inc = b.input("inc");
        let x = b.state("x", 0);
        b.assume(inc.le(1));
        b.set_state(&x, x.clone() + inc);
        let m = b.build();

        let sl2 = StepLaw {
            name: "2 steps add at most 2".into(),
            when: None,
            then: C::le(E::var("x'"), E::add(E::var("x"), E::konst(2))),
            forall: None,
            keys: None,
            steps: Some(2),
        };
        let sl4 = StepLaw {
            name: "4 steps with inc=1 add 4".into(),
            when: Some(StepWhen::Many(vec![
                C::eq(E::var("inc"), E::konst(1)),
                C::eq(E::var("inc"), E::konst(1)),
                C::eq(E::var("inc"), E::konst(1)),
                C::eq(E::var("inc"), E::konst(1)),
            ])),
            then: C::eq(E::var("x'"), E::add(E::var("x"), E::konst(4))),
            forall: None,
            keys: None,
            steps: Some(4),
        };
        let v = prove_step_laws(&m, &[], &[sl2.clone(), sl4.clone()], &mut opts);
        assert!(v.proven && v.checked, "2-step and 4-step laws must prove: {v:?}");
        assert!(check_step_laws(&m, &[], &[sl2, sl4], v.step_proof.as_ref().unwrap()));
    }

    // 5b. Weak-fairness Liveness & Progress: countdown queue drained by action=1
    {
        let mut b = RuleBuilder::new("DrainQueue");
        let action = b.input("action"); // 0 = idle, 1 = drain
        let pending = b.state("pending", 0);
        b.assume(action.le(1));
        b.set_state(
            &pending,
            when(action.eq_to(1), pending.clone() - 1, pending.clone()),
        );
        let m = b.build();

        let mut req_drain = IndexMap::new();
        req_drain.insert("action".into(), E::konst(1));

        // Progress: when pending > 0, action=1 is allowed and drops pending by 1
        let prog = Progress {
            name: "drain makes progress".into(),
            when: C::lt(E::konst(0), E::var("pending")),
            then: C::lt(E::var("pending'"), E::var("pending")),
            request: req_drain.clone(),
        };
        let vp = prove_progress(&m, &[], &prog, &mut opts);
        assert!(vp.proven && vp.checked, "Progress must prove: {vp:?}");

        // Weak fairness Liveness: eventually pending = 0
        let live_weak = Liveness {
            name: "queue eventually empties".into(),
            from: C::true_c(),
            to: C::eq(E::var("pending"), E::konst(0)),
            rank: vec![E::var("pending")],
            request: Some(req_drain),
            helpful: None,
            fairness: Some(Fairness::Weak),
            levels: None,
        };
        let vl = prove_liveness(&m, &[], &live_weak, &mut opts);
        assert!(vl.proven && vl.checked, "Weak liveness must prove: {vl:?}");
    }

    // 5c. Strong-fairness Liveness (2-phase handover with automatic level inference!)
    {
        // Phase 0 -> (action=1) -> Phase 1 -> (action=2) -> Phase 2 (done), idle action=0 stays.
        let mut b = RuleBuilder::new("TwoPhase");
        let action = b.input("action");
        let phase = b.state("phase", 0);
        b.assume(action.le(2));
        let next_phase = when(
            phase.eq_to(0).and(action.eq_to(1)),
            1,
            when(phase.eq_to(1).and(action.eq_to(2)), 2, phase.clone()),
        );
        b.set_state(&phase, next_phase);
        let inv = b.law("phase <= 2", phase.le(2));
        let m = b.build();

        let mut req1 = IndexMap::new();
        req1.insert("action".into(), E::konst(1));
        let mut req2 = IndexMap::new();
        req2.insert("action".into(), E::konst(2));

        let live_strong = Liveness {
            name: "reaches phase 2".into(),
            from: C::true_c(),
            to: C::eq(E::var("phase"), E::konst(2)),
            rank: vec![E::sub(E::konst(2), E::var("phase"))],
            request: None,
            helpful: Some(vec![
                Helpful {
                    when: Some(C::eq(E::var("phase"), E::konst(0))),
                    request: req1,
                },
                Helpful {
                    when: Some(C::eq(E::var("phase"), E::konst(1))),
                    request: req2,
                },
            ]),
            fairness: Some(Fairness::Strong),
            levels: None, // auto-inferred!
        };
        let vs = prove_liveness(&m, std::slice::from_ref(&inv), &live_strong, &mut opts);
        assert!(vs.proven && vs.checked, "Strong liveness must prove: {vs:?}");
    }

    // 5d. Loop termination with rank (Euclidean subtraction GCD!)
    {
        let mut state = IndexMap::new();
        state.insert("x".into(), E::var("a"));
        state.insert("y".into(), E::var("b"));
        let mut body = IndexMap::new();
        body.insert(
            "x".into(),
            E::ite(
                C::lt(E::var("y"), E::var("x")),
                E::sub(E::var("x"), E::var("y")),
                E::var("x"),
            ),
        );
        body.insert(
            "y".into(),
            E::ite(
                C::lt(E::var("y"), E::var("x")),
                E::var("y"),
                E::sub(E::var("y"), E::var("x")),
            ),
        );
        let lp = Loop {
            name: "gcd".into(),
            params: vec!["a".into(), "b".into()],
            inputs: vec![],
            state,
            cond: C::not(C::eq(E::var("x"), E::var("y"))),
            body,
            pre: Some(C::and(vec![
                C::lt(E::konst(0), E::var("a")),
                C::lt(E::konst(0), E::var("b")),
            ])),
            assume: None,
        };
        let positive = Law::new(
            "x and y positive",
            C::and(vec![
                C::lt(E::konst(0), E::var("x")),
                C::lt(E::konst(0), E::var("y")),
            ]),
        );
        let good_rank = vec![E::add(E::var("x"), E::var("y"))];
        let vl = prove_loop(&lp, std::slice::from_ref(&positive), &good_rank, &mut opts);
        assert!(vl.proven && vl.checked, "GCD loop must terminate: {vl:?}");

        // Bad rank `x` alone does not strictly decrease when `x < y`
        let bad_rank = vec![E::var("x")];
        let v_bad = prove_loop(&lp, std::slice::from_ref(&positive), &bad_rank, &mut opts);
        assert!(!v_bad.proven && !v_bad.checked);
    }

    // 5e. Fold over binary trees: spend roll-up (`spend <= count * cap`)
    {
        let mut leaf = IndexMap::new();
        leaf.insert("spend".into(), E::min(E::var("c"), E::var("cap")));
        leaf.insert("count".into(), E::konst(1));

        let mut node = IndexMap::new();
        node.insert(
            "spend".into(),
            E::add(
                E::add(E::var("l_spend"), E::var("r_spend")),
                E::min(E::var("c"), E::var("cap")),
            ),
        );
        node.insert(
            "count".into(),
            E::add(E::add(E::var("l_count"), E::var("r_count")), E::konst(1)),
        );

        let fold = Fold {
            name: "spend_rollup".into(),
            params: vec!["cap".into()],
            inputs: vec!["c".into()],
            leaf,
            node,
            pre: None,
            assume: None,
        };
        let law = Law::new(
            "within cap",
            C::le(E::var("spend"), E::prod(E::var("count"), E::var("cap"))),
        );
        let vf = prove_fold(&fold, std::slice::from_ref(&law), &mut opts);
        assert!(vf.proven && vf.checked, "Binary-tree Fold must prove: {vf:?}");

        // False fold law: spend <= cap (fails on multi-node trees!)
        let bad = Law::new("single cap", C::le(E::var("spend"), E::var("cap")));
        let vf_bad = prove_fold(&fold, std::slice::from_ref(&bad), &mut opts);
        assert!(!vf_bad.proven && !vf_bad.checked);
    }
}

// =================================================================================================
// 6. CDCL(T) multi-branching disjunction/flag goal -> kernel-checked Tree AND populated Dag
// =================================================================================================

#[test]
fn test_cdcl_multi_branching_disjunction_dag_and_reader_agreement() {
    // 6-variable disjunctive chain:
    //   (a = 0 \/ b = 0), (b >= 1 \/ c = 0), (c >= 1 \/ d = 0), (d >= 1 \/ e = 0),
    //   (e >= 1 \/ f = 0), (a >= 1 \/ f >= 1), plus extra disjunctions forcing real search +
    //   1-UIP clause learning and resolution DAG nodes!
    let mut hyps = vec![
        C::or(vec![
            C::eq(E::var("x0"), E::konst(0)),
            C::eq(E::var("x1"), E::konst(0)),
        ]),
        C::or(vec![
            C::le(E::konst(1), E::var("x1")),
            C::eq(E::var("x2"), E::konst(0)),
        ]),
        C::or(vec![
            C::le(E::konst(1), E::var("x2")),
            C::eq(E::var("x3"), E::konst(0)),
        ]),
        C::or(vec![
            C::le(E::konst(1), E::var("x3")),
            C::eq(E::var("x4"), E::konst(0)),
        ]),
        C::or(vec![
            C::le(E::konst(1), E::var("x4")),
            C::eq(E::var("x5"), E::konst(0)),
        ]),
        C::or(vec![
            C::le(E::konst(1), E::var("x0")),
            C::le(E::konst(1), E::var("x5")),
        ]),
        // Force conflict: x0 = 0 => x5 >= 1 => x4 >= 1 => x3 >= 1 => x2 >= 1 => x1 >= 1,
        // wait: if x0 = 0, first clause holds; need x0 >= 1 OR x1 = 0 AND x0 = 0 OR ...
        // Let's make an unsatisfiable 2-SAT + arithmetic chain over 6 variables:
        // x0 <= 0 -> x1 <= 0 -> x2 <= 0 -> x3 <= 0 -> x4 <= 0 -> x5 <= 0,
        // AND x0 >= 1 -> x5 >= 1, AND x0 + x5 >= 1, AND (x5 <= 0 \/ x0 <= 0) AND (x0 >= 1 \/ x5 <= 0)...
    ];
    // Add symmetric contradictions on both branches of x0:
    // If x0 >= 1: x1 = 0 -> x2 = 0 -> ... -> x5 = 0, contradicting x5 >= 1 below;
    // Wait: let's add explicit arithmetic sum constraint `x0 + x5 >= 1` AND `x0 + x5 <= 0` only via
    // disjunctions so CDCL has to branch and learn!
    hyps.clear();
    // 6-stage implication loop: (x_i <= 0 \/ x_{i+1} >= 1) and (x_i >= 1 \/ x_{i+1} <= 0)
    // Wait: make a pigeonhole/XOR-parity style unsatisfiable formula over 5 binary vars with linear arithmetic!
    // Each p_i in {0, 1}, and:
    //   (p0=0 \/ p1=0), (p0=1 \/ p1=1)  [p0 != p1]
    //   (p1=0 \/ p2=0), (p1=1 \/ p2=1)  [p1 != p2]
    //   (p2=0 \/ p3=0), (p2=1 \/ p3=1)  [p2 != p3]
    //   (p3=0 \/ p4=0), (p3=1 \/ p4=1)  [p3 != p4]
    //   (p4=0 \/ p0=0), (p4=1 \/ p0=1)  [p4 != p0]  <-- odd 5-cycle: UNSAT!
    for i in 0..5 {
        let p = E::var(format!("p{i}"));
        let q = E::var(format!("p{}", (i + 1) % 5));
        hyps.push(C::le(p.clone(), E::konst(1)));
        hyps.push(C::or(vec![C::eq(p.clone(), E::konst(0)), C::eq(q.clone(), E::konst(0))]));
        hyps.push(C::or(vec![C::eq(p, E::konst(1)), C::eq(q, E::konst(1))]));
    }
    let goal = Goal::new("cdcl_odd_5_cycle", hyps);

    // Verify TheoryReader exact row agreement with kernel::leaf_constraints
    {
        let mut trail = TheoryTrail::new();
        let mut reader = TheoryReader::new(goal.clone());
        reader.begin();
        let r_rows = reader.leaf_rows(&trail);
        let k_rows = leaf_constraints(&goal, &trail.to_path());
        assert_eq!(r_rows.len(), k_rows.len());
        for (a, b) in r_rows.iter().zip(k_rows.iter()) {
            assert_eq!(a.lin.canon(), b.lin.canon());
        }
        let atom = gdp_wired_ir::Lin::v("p0");
        trail.push(atom.canon(), atom.clone(), true, false);
        reader.touch(&atom.canon());
        reader.begin();
        let r_rows2 = reader.leaf_rows(&trail);
        let k_rows2 = leaf_constraints(&goal, &trail.to_path());
        assert_eq!(r_rows2.len(), k_rows2.len());
        for (a, b) in r_rows2.iter().zip(k_rows2.iter()) {
            assert_eq!(a.lin.canon(), b.lin.canon());
        }
    }

    // Run `grow_cdcl_with_dag` directly
    let mut budget = WorkBudget::new(10_000_000);
    let opts = CdclOptions::default();
    match grow_cdcl_with_dag(&goal, &Path::new(), &mut budget, &opts) {
        CdclOutcome::Proved { tree, dag, .. } => {
            assert!(
                check(&goal, &tree),
                "CDCL unfolded Tree MUST pass gdp_wired_kernel::check"
            );
            assert!(!dag.nodes.is_empty(), "CDCL Dag must be populated");
            assert!(dag.top < dag.nodes.len(), "Dag top index must be valid");
            assert!(
                dag.nodes.iter().any(|n| matches!(n, DagNode::Leaf { .. })),
                "Dag must contain Leaf nodes"
            );
            assert!(
                dag.nodes.iter().any(|n| matches!(n, DagNode::Res { .. })),
                "Dag must contain Res resolution nodes"
            );
        }
        other => panic!("expected CDCL Proved on odd 5-cycle, got {other:?}"),
    }

    // Run public `grow_cdcl` wrapper too
    let mut budget2 = WorkBudget::new(10_000_000);
    match grow_cdcl(&goal, &mut budget2) {
        ProveOutcome::Proved { tree } => {
            assert!(check(&goal, &tree));
        }
        other => panic!("expected grow_cdcl Proved, got {other:?}"),
    }

    // Also test a SAT 4-cycle (even parity) returns Sat with valid witness!
    let mut sat_hyps = Vec::new();
    for i in 0..4 {
        let p = E::var(format!("q{i}"));
        let q = E::var(format!("q{}", (i + 1) % 4));
        sat_hyps.push(C::le(p.clone(), E::konst(1)));
        sat_hyps.push(C::or(vec![C::eq(p.clone(), E::konst(0)), C::eq(q.clone(), E::konst(0))]));
        sat_hyps.push(C::or(vec![C::eq(p, E::konst(1)), C::eq(q, E::konst(1))]));
    }
    let sat_goal = Goal::new("cdcl_even_4_cycle", sat_hyps);
    let mut budget3 = WorkBudget::new(10_000_000);
    match grow_cdcl(&sat_goal, &mut budget3) {
        ProveOutcome::Sat { witness } => {
            for i in 0..4 {
                let a = *witness.get(&format!("q{i}")).unwrap_or(&0);
                let b = *witness.get(&format!("q{}", (i + 1) % 4)).unwrap_or(&0);
                assert!(a == 0 || a == 1);
                assert_ne!(a, b);
            }
        }
        other => panic!("expected grow_cdcl Sat on even 4-cycle, got {other:?}"),
    }
}

// =================================================================================================
// 7. EPR test on a 2-key transitive relation / entity-graph goal (`In[tup(x,y)]`)
// =================================================================================================

#[test]
fn test_epr_transitive_relation_entity_graph() {
    let tup = |a: &str, b: &str| E::tup(E::var(a), E::var(b));
    let in_rel = |a: &str, b: &str| E::get("In", tup(a, b));

    // Build an entity-graph machine with 2-key relation `In[tup(x, y)]`
    let mut maps = IndexMap::new();
    maps.insert("In".into(), 0u64);
    let mut m = Machine {
        name: "EntityGraph".into(),
        params: vec![],
        inputs: vec!["u".into(), "v".into()],
        state: IndexMap::new(),
        maps: Some(maps),
        ..Machine::default()
    };
    let refl_law = Law::forall(
        "reflexive",
        "x",
        C::eq(in_rel("x", "x"), E::konst(1)),
    );
    let trans_law = Law {
        name: "transitive".into(),
        holds: C::implies(
            C::and(vec![
                C::eq(in_rel("x", "y"), E::konst(1)),
                C::eq(in_rel("y", "z"), E::konst(1)),
            ]),
            C::eq(in_rel("x", "z"), E::konst(1)),
        ),
        forall: Some("x".into()),
        keys: Some(vec!["y".into(), "z".into()]),
        finite: None,
        stated: None,
        some: None,
        witness: None,
        ex: None,
    };

    // Check `patterns_of` detects 2-part tuple pattern `[0, 0]` for `In`!
    let pats = patterns_of(&m, &[refl_law.clone(), trans_law.clone()]);
    assert_eq!(pats.get("In").map(Vec::as_slice), Some(&[0, 0][..]));

    // 7a. Unsatisfiable 2-key relation goal with irrelevant distractor hypotheses:
    //   hyp 0: In[tup(a, b)] = 1
    //   hyp 1: In[tup(b, c)] = 1
    //   hyp 2: In[tup(d, e)] <= 1   (distractor)
    //   hyp 3: In[tup(e, f)] <= 1   (distractor)
    //   hyp 4: In[tup(a, b)] = 1 && In[tup(b, c)] = 1 => In[tup(a, c)] = 1  (transitivity instance)
    //   hyp 5: In[tup(c, c)] = 1    (reflexivity instance)
    //   hyp 6: !(In[tup(a, c)] = 1 && In[tup(c, c)] = 1)  (negated conclusion)
    let unsat_goal = Goal::new(
        "epr_entity_graph_transitivity",
        vec![
            C::eq(in_rel("a", "b"), E::konst(1)),
            C::eq(in_rel("b", "c"), E::konst(1)),
            C::le(in_rel("d", "e"), E::konst(1)),
            C::le(in_rel("e", "f"), E::konst(1)),
            C::implies(
                C::and(vec![
                    C::eq(in_rel("a", "b"), E::konst(1)),
                    C::eq(in_rel("b", "c"), E::konst(1)),
                ]),
                C::eq(in_rel("a", "c"), E::konst(1)),
            ),
            C::eq(in_rel("c", "c"), E::konst(1)),
            C::not(C::and(vec![
                C::eq(in_rel("a", "c"), E::konst(1)),
                C::eq(in_rel("c", "c"), E::konst(1)),
            ])),
        ],
    );

    let mut budget = WorkBudget::new(10_000_000);
    match decide_epr(&unsat_goal, &pats, &mut budget) {
        EprDecision::Unsat { core } => {
            assert!(!core.is_empty(), "EPR unsat core must be non-empty");
            assert!(
                !core.contains(&2) && !core.contains(&3),
                "EPR unsat core should drop distractor hypotheses 2 and 3, got {core:?}"
            );
            // Prove the core via `grow` and widen to the whole goal, then kernel-check!
            let mut opts = default_opts();
            let part = Goal::new(
                "core",
                core.iter().map(|&i| unsat_goal.hyps[i].clone()).collect(),
            );
            let ProveOutcome::Proved { tree: core_tree } = grow(&part, &mut opts) else {
                panic!("core must prove");
            };
            let widened = gdp_wired_solver::widen(
                &part,
                &unsat_goal,
                &core_tree,
                &IndexMap::new(),
                &Path::new(),
                &Path::new(),
                &mut opts,
            )
            .expect("widen must succeed");
            assert!(
                check(&unsat_goal, &widened),
                "widened EPR proof tree must pass gdp_wired_kernel::check"
            );
        }
        other => panic!("expected EPR Unsat with core, got {other:?}"),
    }

    // 7b. Satisfiable entity-graph goal (no transitivity hypothesis -> counterexample model!)
    let sat_goal = Goal::new(
        "epr_missing_transitivity",
        vec![
            C::eq(in_rel("a", "b"), E::konst(1)),
            C::eq(in_rel("b", "c"), E::konst(1)),
            C::not(C::eq(in_rel("a", "c"), E::konst(1))),
        ],
    );
    let mut budget2 = WorkBudget::new(10_000_000);
    match decide_epr(&sat_goal, &pats, &mut budget2) {
        EprDecision::Sat { witness, diagram } => {
            assert!(diagram.elements >= 2, "model must distinguish nodes: {diagram:?}");
            assert!(!witness.is_empty());
        }
        other => panic!("expected EPR Sat counterexample, got {other:?}"),
    }

    // 7c. Also verify `prove_laws` on a reflexive identity-step entity-graph machine!
    m.maps.as_mut().unwrap().insert("In".into(), 1); // start with all pairs = 1 (reflexive & transitive!)
    let mut opts = default_opts();
    let v = prove_laws(&m, &[refl_law, trans_law], &mut opts);
    assert!(v.proven && v.checked, "EntityGraph machine laws must prove: {v:?}");
}

// =================================================================================================
// 8. BigInt `prove_laws_big` on values > 2^53 (10^25 cap)
// =================================================================================================

#[test]
fn test_bigint_prove_laws_big_above_2_to_53() {
    let cap_val: BigInt = "10000000000000000000000000".parse().unwrap(); // 10^25 > 2^53
    let cap_e = big_const_e(&cap_val);

    let mut state = IndexMap::new();
    state.insert("spent".into(), E::konst(0));
    let mut step_state = IndexMap::new();
    step_state.insert(
        "spent".into(),
        E::ite(
            C::le(E::add(E::var("spent"), E::var("cost")), cap_e.clone()),
            E::add(E::var("spent"), E::var("cost")),
            E::var("spent"),
        ),
    );
    let m = Machine {
        name: "BigBudget".into(),
        params: vec![],
        inputs: vec!["cost".into()],
        state,
        step: StepDef {
            flags: None,
            state: Some(step_state),
            maps: None,
        },
        bigint: Some(true),
        ..Machine::default()
    };
    let law = Law::new("spent <= 10^25", C::le(E::var("spent"), cap_e.clone()));

    let mut opts = default_opts();
    let (v, big_proof) = prove_laws_big_with_proof(&m, std::slice::from_ref(&law), &mut opts);
    assert!(v.proven && v.checked, "BigInt 10^25 budget must prove & check: {v:?}");
    let bp = big_proof.expect("must return BigLawsProof");
    assert!(
        check_laws_big(&m, std::slice::from_ref(&law), &bp),
        "independent check_laws_big must pass"
    );

    // Also verify `prove_laws_big` and auto-dispatch in `prove_laws`
    let v2 = prove_laws_big(&m, std::slice::from_ref(&law), &mut opts);
    assert!(v2.proven && v2.checked);
    let v3 = prove_laws(&m, std::slice::from_ref(&law), &mut opts);
    assert!(v3.proven && v3.checked);

    // Direct `grow_big` test: x <= 10^25 && y <= 10^25 => x + y <= 2*10^25
    let two_cap: BigInt = "20000000000000000000000000".parse().unwrap();
    let big_goal = Goal::new(
        "big_sum_bound",
        vec![
            C::le(E::var("x"), cap_e.clone()),
            C::le(E::var("y"), cap_e),
            C::not(C::le(
                E::add(E::var("x"), E::var("y")),
                big_const_e(&two_cap),
            )),
        ],
    );
    match grow_big(&big_goal, &mut opts) {
        BigProveOutcome::Proved { tree } => {
            assert!(gdp_wired_kernel::check_big(&big_goal, &tree));
        }
        other => panic!("expected BigProveOutcome::Proved, got {other:?}"),
    }

    // Broken BigInt law: spent <= 10^25 - 1 -> SAT!
    let cap_minus_1: BigInt = "9999999999999999999999999".parse().unwrap();
    let bad_law = Law::new("too tight", C::le(E::var("spent"), big_const_e(&cap_minus_1)));
    let v_bad = prove_laws_big(&m, std::slice::from_ref(&bad_law), &mut opts);
    assert!(!v_bad.proven && !v_bad.checked);
    assert_eq!(v_bad.stuck.as_deref(), Some("sat"));
}

// =================================================================================================
// 9. History + Sum machine law proving
// =================================================================================================

#[test]
fn test_history_and_sum_machines() {
    let mut opts = default_opts();

    // 9a. History machine: sliding-window history with `record`, `sums`, `queries`,
    //     `relations` (per-record side goal), and `prune` (prune side goal)
    {
        let mut sums = IndexMap::new();
        sums.insert("log_total".into(), E::var("r.c"));
        let mut queries = IndexMap::new();
        queries.insert(
            "window_sum".into(),
            E::ite(
                C::lt(E::var("t"), E::add(E::var("r.t"), E::var("win"))),
                E::var("r.c"),
                E::konst(0),
            ),
        );

        let mut flags = IndexMap::new();
        flags.insert(
            "admit".into(),
            C::le(E::add(E::var("log_total"), E::var("c")), E::var("cap")),
        );
        let mut state = IndexMap::new();
        state.insert("total".into(), E::konst(0));
        let mut step_state = IndexMap::new();
        step_state.insert(
            "total".into(),
            E::ite(
                C::flag("admit"),
                E::add(E::var("total"), E::var("c")),
                E::var("total"),
            ),
        );

        let m = Machine {
            name: "HistoryBudget".into(),
            params: vec!["cap".into(), "win".into()],
            inputs: vec!["t".into(), "c".into(), "window_sum".into()],
            state,
            step: StepDef {
                flags: Some(flags),
                state: Some(step_state),
                maps: None,
            },
            history: Some(History {
                keep: C::flag("admit"),
                record: vec!["t".into(), "c".into()],
                sums,
                queries,
                relations: Some(vec![HistoryRelation {
                    when: C::le(E::konst(0), E::konst(0)),
                    holds: C::le(E::var("window_sum"), E::var("log_total")),
                }]),
                prune: Some(HistoryPrune {
                    order: "t".into(),
                    after: E::var("win"),
                }),
            }),
            ..Machine::default()
        };
        let laws = vec![
            Law::new("total equals log_total", C::eq(E::var("total"), E::var("log_total"))),
            Law::new("total <= cap", C::le(E::var("total"), E::var("cap"))),
        ];
        let v = prove_laws(&m, &laws, &mut opts);
        assert!(v.proven && v.checked, "History machine must prove & check: {v:?}");
        assert!(check_laws(&m, &laws, v.proof.as_ref().unwrap()));
    }

    // 9b. Sum machine: per-key balances `Bal[k]` with automatic ghost sum `total_bal = Σ_k Bal[k]`
    {
        let mut maps = IndexMap::new();
        maps.insert("Bal".into(), 0u64);

        let mut sums = IndexMap::new();
        sums.insert(
            "total_bal".into(),
            Sum {
                key: "k".into(),
                term: E::get("Bal", E::var("k")),
                reset: None,
            },
        );

        let mut flags = IndexMap::new();
        flags.insert(
            "ok".into(),
            C::le(E::add(E::var("total_bal"), E::var("amt")), E::var("cap")),
        );

        let mut step_maps = IndexMap::new();
        step_maps.insert(
            "Bal".into(),
            MapUpdate::Point {
                key: E::var("acct"),
                value: E::ite(
                    C::flag("ok"),
                    E::add(E::get("Bal", E::var("acct")), E::var("amt")),
                    E::get("Bal", E::var("acct")),
                ),
            },
        );

        let m = Machine {
            name: "SumLedger".into(),
            params: vec!["cap".into()],
            inputs: vec!["acct".into(), "amt".into()],
            state: IndexMap::new(),
            maps: Some(maps),
            step: StepDef {
                flags: Some(flags),
                state: None,
                maps: Some(step_maps),
            },
            sums: Some(sums),
            ..Machine::default()
        };
        let laws = vec![
            Law::new("total_bal <= cap", C::le(E::var("total_bal"), E::var("cap"))),
            Law::forall(
                "every account within cap",
                "k",
                C::le(E::get("Bal", E::var("k")), E::var("cap")),
            ),
        ];
        let v = prove_laws(&m, &laws, &mut opts);
        assert!(v.proven && v.checked, "Sum machine must prove & check: {v:?}");
        assert!(check_laws(&m, &laws, v.proof.as_ref().unwrap()));
    }
}

// =================================================================================================
// 10. Supporting modules: dag_split, function_instances, grouped_sum
// =================================================================================================

#[test]
fn test_dag_split_function_instances_and_grouped_sum() {
    // 10a. Selector pre-splitting produces a valid kernel-checked Tree!
    {
        // Action in 0..=3: each action preserves x <= cap via a deep chain of branches
        let act = E::var("act");
        let x = E::var("x");
        let cap = E::var("cap");
        let mut branch_expr = x.clone();
        for k in (0..=3u64).rev() {
            // Make each action's branch distinct and sizeable so specialization shrinks the DAG
            let mut body = E::ite(
                C::le(E::add(x.clone(), E::konst(k + 1)), cap.clone()),
                E::add(x.clone(), E::konst(k + 1)),
                x.clone(),
            );
            for j in 0..8u64 {
                body = E::ite(
                    C::le(E::add(body.clone(), E::konst(0)), cap.clone()),
                    body,
                    E::min(E::konst(j), cap.clone()),
                );
            }
            branch_expr = E::ite(C::eq(act.clone(), E::konst(k)), body, branch_expr);
        }
        let goal = Goal::new(
            "selector_presplit_test",
            vec![
                C::lt(act, E::konst(4)),
                C::le(x, cap.clone()),
                C::not(C::le(branch_expr, cap)),
            ],
        );
        let _blowup = has_dag_blowup(goal.hyps.last().unwrap());
        let orig = gdp_wired_solver::count_dag_hyps(&goal.hyps);
        let picked = find_selector(&goal, orig);
        assert_eq!(picked, Some(("act".to_string(), 3)));

        let mut budget = WorkBudget::new(10_000_000);
        let pre = pre_split_by_selector(
            &goal,
            orig,
            &mut budget,
            |g, b| {
                let mut o = ProveOptions {
                    budget: b.clone(),
                    ..ProveOptions::default()
                };
                let r = grow(g, &mut o);
                *b = o.budget;
                match r {
                    ProveOutcome::Proved { tree } => PreSplitOutcome::Proved { tree },
                    ProveOutcome::Sat { witness } => PreSplitOutcome::Sat { witness },
                    ProveOutcome::Unknown { why } => PreSplitOutcome::Unknown { why },
                }
            },
            |g, p, b| {
                let mut o = ProveOptions {
                    budget: b.clone(),
                    ..ProveOptions::default()
                };
                let r = gdp_wired_solver::grow_at(g, p, &mut o);
                *b = o.budget;
                match r {
                    ProveOutcome::Proved { tree } => Some(tree),
                    _ => None,
                }
            },
        )
        .expect("selector pre-split must run");
        match pre {
            PreSplitOutcome::Proved { tree } => {
                assert!(check(&goal, &tree), "stitched pre-split tree must pass kernel::check");
            }
            other => panic!("expected PreSplitOutcome::Proved, got {other:?}"),
        }
    }

    // 10b. `function_instances`: args_key / paired_args round-trip & sorted instance discovery
    {
        let args = vec![E::var("a"), E::var("b"), E::var("c")];
        let enc = args_key(&args);
        assert_eq!(paired_args(&enc, 3), Some(args));

        let mut fns = IndexMap::new();
        fns.insert(
            "owner".into(),
            FnDef {
                js: "x => 0".into(),
                lean: None,
                recur: None,
                arity: Some(1),
                call: None,
                direct: None,
            },
        );
        let fact = Law::forall(
            "owner_in_bounds",
            "d",
            C::implies(
                C::lt(E::var("d"), E::var("ND")),
                C::lt(E::get("owner", E::var("d")), E::var("NU")),
            ),
        );
        let m = Machine {
            name: "FnInstTest".into(),
            params: vec!["ND".into(), "NU".into()],
            inputs: vec!["doc".into()],
            fns: Some(fns),
            facts: Some(vec![fact]),
            ..Machine::default()
        };
        let mut sorts = BTreeMap::new();
        sorts.insert("Doc".into(), "ND".into());
        sorts.insert("User".into(), "NU".into());
        let mut fn_specs = BTreeMap::new();
        fn_specs.insert(
            "owner".into(),
            FunctionSortFn {
                args: vec!["Doc".into()],
                result: Some("User".into()),
            },
        );
        let spec = FunctionInstanceSpec {
            sorts,
            functions: fn_specs,
            maps: BTreeMap::new(),
            variables: BTreeMap::new(),
            limits: FunctionInstanceLimits::default(),
        };
        let g = Goal::new(
            "owner_goal",
            vec![
                C::lt(E::var("doc"), E::var("ND")),
                C::not(C::lt(E::get("owner", E::var("doc")), E::var("NU"))),
            ],
        );
        match extend_function_instances(&m, &spec, &IndexMap::new(), &[g]) {
            FunctionInstanceResult::Complete { instances, stats } => {
                assert!(stats.matched >= 1);
                assert!(
                    instances["owner_in_bounds"].contains(&E::var("doc")),
                    "must instantiate owner_in_bounds at `doc`: {instances:?}"
                );
            }
            FunctionInstanceResult::Limited { reason, .. } => {
                panic!("unexpected limit: {reason}")
            }
        }
    }

    // 10c. `grouped_sum`: verify grouped_sum_theory + check_grouped_sum end-to-end
    {
        // Each key `k` has a balance `Bal[k]`, all grouped into a single group `0` (observer `g`).
        let mut maps = IndexMap::new();
        maps.insert("Bal".into(), 0u64);
        let mut step_maps = IndexMap::new();
        step_maps.insert(
            "Bal".into(),
            MapUpdate::Point {
                key: E::var("acct"),
                value: E::ite(
                    C::eq(E::var("acct"), E::var("acct")),
                    E::get("Bal", E::var("acct")),
                    E::get("Bal", E::var("acct")),
                ),
            },
        );
        let source = Machine {
            name: "GroupedBal".into(),
            params: vec!["cap".into()],
            inputs: vec!["acct".into()],
            state: IndexMap::new(),
            maps: Some(maps),
            step: StepDef {
                flags: None,
                state: None,
                maps: Some(step_maps),
            },
            ..Machine::default()
        };
        let target_law = Law::forall(
            "bal within cap",
            "k",
            C::le(E::get("Bal", E::var("k")), E::var("cap")),
        );
        let guard_law = Law::forall(
            "bal within cap",
            "k",
            C::or(vec![
                C::not(C::eq(E::konst(0), E::var("g"))),
                target_law.holds.clone(),
            ]),
        );
        let mut sums = IndexMap::new();
        sums.insert(
            "grp_sum".into(),
            GroupedSumDecl {
                key: "k".into(),
                term: E::ite(
                    C::eq(E::konst(0), E::var("g")),
                    E::get("Bal", E::var("k")),
                    E::konst(0),
                ),
                params: vec!["g".into()],
                covers: None,
            },
        );
        let sum_law = Law::new("grp_sum <= cap", C::le(E::var("grp_sum"), E::var("cap")));
        let cert_laws = vec![sum_law, guard_law];

        // Construct placeholder cert to obtain plain machine + init/cover goals via grouped_sum_theory
        let draft = GroupedSumCertificate {
            kind: "grouped-sum".into(),
            observer: "g".into(),
            group: E::konst(0),
            sums: sums.clone(),
            laws: cert_laws.clone(),
            proof: gdp_wired_ir::LawsProof::default(),
        };
        let theory = gdp_wired_solver::grouped_sum_theory(&source, &target_law, &draft)
            .expect("grouped_sum_theory must validate");
        let mut opts = default_opts();
        let v = prove_laws(&theory.plain, &cert_laws, &mut opts);
        assert!(v.proven && v.checked, "grouped sum plain machine must prove: {v:?}");
        let mut proof = v.proof.unwrap();
        for g in theory.init_goals.iter().chain(theory.cover_goals.iter()) {
            let ProveOutcome::Proved { tree } = grow(g, &mut opts) else {
                panic!("side goal {} must prove", g.name);
            };
            proof.trees.insert(g.name.clone(), tree);
        }
        let cert = GroupedSumCertificate {
            kind: "grouped-sum".into(),
            observer: "g".into(),
            group: E::konst(0),
            sums,
            laws: cert_laws,
            proof,
        };
        assert!(
            check_grouped_sum(&source, &target_law, &cert),
            "check_grouped_sum must accept kernel-checked certificate"
        );
    }
}

// =================================================================================================
// 11. Quantified flag (`C::All` / `?flag`) + BigInt `prove_step_laws_big`
// =================================================================================================

#[test]
fn test_quantified_flag_and_bigint_step_law() {
    let mut opts = default_opts();

    // 11a. Quantified flag (`C::All`) release gate:
    //      `all_ok := forall k. Approved[k] == 1`
    //      `released' := ite(all_ok, 1, released)`
    //      Law: `forall q. released == 1 => Approved[q] == 1`
    {
        let mut maps = IndexMap::new();
        maps.insert("Approved".into(), 0u64);
        let mut state = IndexMap::new();
        state.insert("released".into(), E::konst(0));

        let mut flags = IndexMap::new();
        flags.insert(
            "all_ok".into(),
            C::All {
                key: "k".into(),
                keys: None,
                c: Box::new(C::eq(E::get("Approved", E::var("k")), E::konst(1))),
                witness: None,
                finite: None,
            },
        );
        let mut step_state = IndexMap::new();
        step_state.insert(
            "released".into(),
            E::ite(C::flag("all_ok"), E::konst(1), E::var("released")),
        );
        let mut step_maps = IndexMap::new();
        step_maps.insert(
            "Approved".into(),
            MapUpdate::Point {
                key: E::var("who"),
                value: E::ite(
                    C::eq(E::var("act"), E::konst(1)),
                    E::konst(1),
                    E::get("Approved", E::var("who")),
                ),
            },
        );

        let m = Machine {
            name: "AllApprovedGate".into(),
            params: vec![],
            inputs: vec!["who".into(), "act".into()],
            state,
            maps: Some(maps),
            step: StepDef {
                flags: Some(flags),
                state: Some(step_state),
                maps: Some(step_maps),
            },
            ..Machine::default()
        };
        let law = Law::forall(
            "released implies every key approved",
            "q",
            C::or(vec![
                C::not(C::eq(E::var("released"), E::konst(1))),
                C::eq(E::get("Approved", E::var("q")), E::konst(1)),
            ]),
        );
        let v = prove_law(&m, &law, &mut opts);
        assert!(v.proven && v.checked, "Quantified flag law must prove & check: {v:?}");
        assert!(check_laws(&m, std::slice::from_ref(&law), v.proof.as_ref().unwrap()));
    }

    // 11b. BigInt `prove_step_laws_big` on values > 2^53 (10^25 cap)
    {
        let cap_big: BigInt = "10000000000000000000000000".parse().unwrap();
        let mut state = IndexMap::new();
        state.insert("spent".into(), E::konst(0));
        let mut flags = IndexMap::new();
        flags.insert(
            "ok".into(),
            C::le(
                E::add(E::var("spent"), E::var("cost")),
                big_const_e(&cap_big),
            ),
        );
        let mut step_state = IndexMap::new();
        step_state.insert(
            "spent".into(),
            E::ite(
                C::flag("ok"),
                E::add(E::var("spent"), E::var("cost")),
                E::var("spent"),
            ),
        );
        let m = Machine {
            name: "BigStepBudget".into(),
            params: vec![],
            inputs: vec!["cost".into()],
            state,
            step: StepDef {
                flags: Some(flags),
                state: Some(step_state),
                maps: None,
            },
            ..Machine::default()
        };
        let law = Law::new("spent <= 10^25", C::le(E::var("spent"), big_const_e(&cap_big)));
        let sl = StepLaw {
            name: "spent non-decreasing across 2 steps and bounded by 10^25".into(),
            when: None,
            then: C::and(vec![
                C::le(E::var("spent"), E::var("spent'")),
                C::le(E::var("spent'"), big_const_e(&cap_big)),
            ]),
            forall: None,
            keys: None,
            steps: Some(2),
        };
        let v = prove_step_laws_big(
            &m,
            std::slice::from_ref(&law),
            std::slice::from_ref(&sl),
            &mut opts,
        );
        assert!(v.proven && v.checked, "BigInt step law must prove & check: {v:?}");
    }
}

// =================================================================================================
// 12. Word-division cuts (`div$2^32`/`mod$2^32`) + `grow` CDCL/EPR verification
// =================================================================================================

#[test]
fn test_word_division_and_grow_modes() {
    // 12a. Word division goal with `div$4294967296` / `mod$4294967296`
    {
        const BASE: u64 = 4_294_967_296;
        let d_x = E::get("div$4294967296", E::var("x"));
        let m_x = E::get("mod$4294967296", E::var("x"));
        let d_y = E::get("div$4294967296", E::var("y"));
        let m_y = E::get("mod$4294967296", E::var("y"));
        let sum = E::add(E::var("x"), E::var("y"));
        let d_sum = E::get("div$4294967296", sum.clone());
        let m_sum = E::get("mod$4294967296", sum.clone());

        let goal = Goal {
            name: "word division carry bound".into(),
            hyps: vec![
                C::eq(E::var("x"), E::add(E::mul(BASE, d_x.clone()), m_x.clone())),
                C::lt(m_x.clone(), E::konst(BASE)),
                C::eq(E::var("y"), E::add(E::mul(BASE, d_y.clone()), m_y.clone())),
                C::lt(m_y.clone(), E::konst(BASE)),
                C::eq(sum, E::add(E::mul(BASE, d_sum.clone()), m_sum.clone())),
                C::lt(m_sum, E::konst(BASE)),
                // Conclusion: div(x + y, 2^32) <= div(x, 2^32) + div(y, 2^32) + 1
                C::not(C::le(d_sum, E::add(E::add(d_x, d_y), E::konst(1)))),
            ],
            word_division: Some(true),
        };
        let mut opts = default_opts();
        match grow(&goal, &mut opts) {
            ProveOutcome::Proved { tree } => {
                assert!(check(&goal, &tree), "word-division proof must pass kernel check");
            }
            other => panic!("expected word-division carry bound to prove, got {other:?}"),
        }
    }

    // 12b. Multi-branching goal through `grow` with `use_cdcl: true`
    {
        let mut hyps = Vec::new();
        for i in 0..5 {
            hyps.push(C::le(E::var(format!("b{i}")), E::konst(1)));
        }
        for i in 0..5 {
            let j = (i + 1) % 5;
            hyps.push(C::or(vec![
                C::and(vec![
                    C::eq(E::var(format!("b{i}")), E::konst(0)),
                    C::eq(E::var(format!("b{j}")), E::konst(1)),
                ]),
                C::and(vec![
                    C::eq(E::var(format!("b{i}")), E::konst(1)),
                    C::eq(E::var(format!("b{j}")), E::konst(0)),
                ]),
            ]));
        }
        let goal = Goal::new("grow with cdcl enabled", hyps);
        let mut opts = ProveOptions {
            use_cdcl: true,
            ..default_opts()
        };
        match grow(&goal, &mut opts) {
            ProveOutcome::Proved { tree } => {
                assert!(check(&goal, &tree));
            }
            other => panic!("expected Proved, got {other:?}"),
        }
    }
}

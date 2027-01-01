//! Untrusted linear arithmetic solver, incremental dual Simplex, Fourier–Motzkin projection,
//! rational proof-tree prover, core split-tree prover, CDCL(T) with resolution DAG recording,
//! EPR abstraction, and DAG-split heuristics for the Rust `gdp-wired` core engine.

pub mod bv;
pub mod cdcl;
pub mod dag_split;
pub mod epr;
pub mod facial_lp;
pub mod function_instances;
pub mod grouped_sum;
pub mod lll_branch;
pub mod proof_reflex;
pub mod prove;
pub mod qprove;
pub mod reader;
pub mod simplex;
pub mod solver;
pub mod sos_prove;
pub mod word_division_cuts;

pub use bv::*;
pub use cdcl::{CdclOptions, CdclOutcome, Dag, DagNode, grow_cdcl, grow_cdcl_with_dag, unfold};
pub use dag_split::{
    DEFAULT_PRE_SPLIT_TERMS, DagInterner, HypAstInfo, PreSplitOutcome, ReaderTrail,
    SpecializedGoal, broken_of, count_dag_hyps, find_selector, has_dag_blowup, hyp_ast_info,
    key_value, order_path, pre_split_by_selector, root_upper_bounds, specialize_goal,
    widen_with_trail,
};
pub use epr::{
    Diagram, DiagramCell, EprDecision, EprOptions, Patterns, decide_epr, decide_epr_with_opts,
    patterns_of,
};
pub use facial_lp::{
    BigFacialLpVerdict, ExactOptResult, FacialLpOptions, FacialLpStats, FacialLpVerdict,
    farkas_core_to_big_steps, farkas_core_to_steps, optimize_linear_exact, solve_facial_lp,
    solve_facial_lp_big,
};
pub use lll_branch::{
    LllBranchOptions, LllBranchVerdict, LllSplitTree, LllStats, ThinDirection,
    check_lll_split_tree, find_thin_direction, lll_reduce, solve_lll_branch,
};
pub use proof_reflex::{
    ALL_SPLIT_ATOM_KINDS, SplitAtomFeatures, SplitAtomKind, SplitKindWeights, SplitReflexConfig,
    SplitTuning, active_split_reflex, classify_split_atom, score_split_atom_with,
    set_active_split_reflex,
};
pub use function_instances::{
    FunctionInstanceLimits, FunctionInstanceResult, FunctionInstanceSpec, FunctionInstanceStats,
    FunctionSortFn, FunctionSortMap, args_key, extend_function_instances, fn_keys,
    has_function_instances, match_many, match_term, pair_e, paired_args, with_facts,
};
pub use grouped_sum::{
    CheckedGroupedSumDecl, GroupedSumCertificate, GroupedSumDecl, GroupedSumTheory,
    check_grouped_sum, default_grouped_covers, grouped_sum_theory,
};
pub use prove::{
    BigProveOutcome, ProveOptions, ProveOutcome, cell_pair, count_leaves, count_leaves_big,
    decision_goals, facts_for, goal_needs_big, grow, grow_at, grow_big, grow_big_at,
    law_instances, lift, machine_needs_big, near_of, open_at, open_c, open_cells, open_e, open_h,
    prove_decision, prove_fold, prove_law, prove_laws, prove_laws_big, prove_laws_big_with_proof,
    prove_liveness, prove_loop, prove_progress, prove_step_laws, prove_step_laws_big,
    step_law_instances, tuple_cell_pairs, unit_atoms, widen,
};
pub use qprove::{
    DEFAULT_MAX_Q_NODES, QMachineResult, QProveResult, grow_q, grow_q_with_max_nodes, open_q,
    prove_q_machine, verify_q_machine, verify_q_tree,
};
pub use reader::{
    Clausal, ClausalClause, Lit, Reader, Reason, Row, TheoryReader, TheoryTrail, Trail, TrailAtom,
    empty_reason, join_reason, key_lin, lit_var, names_of, times, unit_reason,
};
pub use simplex::{
    DEFAULT_BLAND_THRESHOLD, ExactSimplex, FarkasCore, FloatSimplex, QDelta, Simplex,
    SimplexVerdict, extract_infeasible_rows,
};
pub use solver::{
    BigSolverVerdict, DEFAULT_MAX_ROWS, SolverVerdict, big_eq, big_le, big_lt, big_nat, big_negate,
    eq, le, lin_of_e, lt, lt_strict, nat, negate, negate_q, project_onto, project_out, project_var,
    refute_fast, refute_fast_big, refute_fast_big_with_opts, refute_fast_with_opts,
    replay_refutation, replay_refutation_big, replay_witness, replay_witness_big,
    replay_witness_rat, solve, solve_big, solve_big_with_max_rows, solve_with_max_rows, subst_lin,
};
pub use sos_prove::{
    QuadExpr, QuadImpliesProveResult, SosGoalProveResult, SosProveResult, prove_quad_implies,
    prove_sos, prove_sos_goal, prove_sos_refute,
};
pub use word_division_cuts::word_division_cuts;

#[cfg(test)]
mod tests {
    use super::*;
    use gdp_wired_ir::{
        BigInt, BigLin, BigRat, Constraint, E, Lin, QC, QE, QGoal, QLaw, QMachine, SAFE_MAX, Step,
        Tree, WorkBudget, lcg,
    };
    use indexmap::IndexMap;

    fn assert_tree_no_cuts(tree: &Tree) {
        match tree {
            Tree::Leaf {
                leaf,
                squares,
                products,
            } => {
                assert!(squares.as_ref().is_none_or(|s| s.is_empty()));
                assert!(products.as_ref().is_none_or(|p| p.is_empty()));
                for step in leaf {
                    assert!(
                        !matches!(step, Step::Cut { .. }),
                        "rational tree must never contain Step::Cut"
                    );
                }
            }
            Tree::Split { yes, no, .. } => {
                assert_tree_no_cuts(yes);
                assert_tree_no_cuts(no);
            }
        }
    }

    // ---------------------------------------------------------------------------------------------
    // 1. Safe-integer and rational `solve` tests
    // ---------------------------------------------------------------------------------------------

    #[test]
    fn solve_contradictions_and_transitive_chain() {
        let mut budget = WorkBudget::unlimited();
        // Direct contradiction: 1 <= 0
        let cs = vec![Constraint::new(Lin::k(1), "1 <= 0")];
        match solve(&cs, true, &mut budget) {
            SolverVerdict::Refuted { steps } => {
                assert!(replay_refutation(&cs, &steps, true));
                assert_eq!(steps, vec![Step::Input { index: 0 }]);
            }
            other => panic!("expected Refuted, got {other:?}"),
        }

        // Transitive chain: x <= y, y <= z, z < x
        let x = Lin::v("x");
        let y = Lin::v("y");
        let z = Lin::v("z");
        let chain = vec![le(&x, &y, None), le(&y, &z, None), lt(&z, &x, None)];
        match solve(&chain, true, &mut budget) {
            SolverVerdict::Refuted { steps } => {
                assert!(replay_refutation(&chain, &steps, true));
            }
            other => panic!("expected Refuted, got {other:?}"),
        }
    }

    #[test]
    fn solve_gomory_cuts_over_z_vs_sat_over_q() {
        let mut budget = WorkBudget::unlimited();
        // 2x <= 1 and -2x <= -1  <=>  2x = 1
        let two_x = Lin::v("x").scale(2);
        let one = Lin::k(1);
        let cs = eq(&two_x, &one, Some("2x = 1"));

        // Over Z: must be refuted using Step::Cut!
        match solve(&cs, true, &mut budget) {
            SolverVerdict::Refuted { steps } => {
                assert!(
                    steps.iter().any(|s| matches!(s, Step::Cut { .. })),
                    "2x = 1 refutation over Z must use Step::Cut: {steps:?}"
                );
                assert!(replay_refutation(&cs, &steps, true));
                // Must be rejected if replayed as rational (no cuts allowed)
                assert!(!replay_refutation(&cs, &steps, false));
            }
            other => panic!("expected Refuted over Z, got {other:?}"),
        }

        // Over Q: satisfiable with x = 1/2!
        match solve(&cs, false, &mut budget) {
            SolverVerdict::Sat {
                rational: Some(rat),
                ..
            } => {
                assert_eq!(rat["x"], BigRat::new(BigInt::from(1i64), BigInt::from(2i64)));
                assert!(replay_witness_rat(&cs, &rat));
            }
            other => panic!("expected Sat over Q with rational witness, got {other:?}"),
        }

        // 3x + 3y = 2: refuted over Z via Cut
        let three_xy = Lin::v("x").scale(3).add(&Lin::v("y").scale(3));
        let cs2 = eq(&three_xy, &Lin::k(2), Some("3x + 3y = 2"));
        match solve(&cs2, true, &mut budget) {
            SolverVerdict::Refuted { steps } => {
                assert!(steps.iter().any(|s| matches!(s, Step::Cut { g: 3, .. })));
                assert!(replay_refutation(&cs2, &steps, true));
            }
            other => panic!("expected Refuted for 3x+3y=2, got {other:?}"),
        }
    }

    #[test]
    fn solve_satisfiable_integer_systems() {
        let mut budget = WorkBudget::unlimited();
        // x + 2y = 3, x >= 0, y >= 0
        let lhs = Lin::v("x").add(&Lin::v("y").scale(2));
        let mut cs = eq(&lhs, &Lin::k(3), None);
        cs.extend(nat(&["x", "y"]));
        match solve(&cs, true, &mut budget) {
            SolverVerdict::Sat { witness, rational } => {
                assert!(rational.is_none());
                assert!(replay_witness(&cs, &witness));
            }
            other => panic!("expected Sat, got {other:?}"),
        }

        // Empty constraint set is vacuously SAT
        match solve(&[], true, &mut budget) {
            SolverVerdict::Sat { witness, .. } => assert!(witness.is_empty()),
            other => panic!("expected Sat on empty constraints, got {other:?}"),
        }
    }

    #[test]
    fn solve_rational_strict_systems() {
        let mut budget = WorkBudget::unlimited();

        // Case 1: 0 < x < 1 -> SAT over Q, UNSAT over Z
        let q_open = vec![
            lt_strict(&Lin::v("x"), &Lin::k(1), Some("x < 1")),
            lt_strict(&Lin::k(0), &Lin::v("x"), Some("0 < x")),
        ];
        match solve(&q_open, false, &mut budget) {
            SolverVerdict::Sat {
                rational: Some(rat),
                ..
            } => {
                assert!(rat["x"] > BigRat::zero() && rat["x"] < BigRat::one());
                assert!(replay_witness_rat(&q_open, &rat));
            }
            other => panic!("expected Sat over Q for 0 < x < 1, got {other:?}"),
        }

        let z_open = vec![
            lt(&Lin::v("x"), &Lin::k(1), Some("x < 1")),
            lt(&Lin::k(0), &Lin::v("x"), Some("0 < x")),
        ];
        match solve(&z_open, true, &mut budget) {
            SolverVerdict::Refuted { steps } => {
                assert!(replay_refutation(&z_open, &steps, true));
            }
            other => panic!("expected Refuted over Z for 0 < x < 1, got {other:?}"),
        }

        // Case 2: x <= 0 and -x < 0 (i.e. x > 0) -> Refuted over Q, SAT over Z (strict ignored over Z)
        let cs = vec![
            Constraint::new(Lin::v("x"), "x <= 0"),
            Constraint::strict(Lin::v("x").scale(-1), "-x < 0"),
        ];
        match solve(&cs, false, &mut budget) {
            SolverVerdict::Refuted { steps } => {
                assert!(replay_refutation(&cs, &steps, false));
                assert!(!replay_refutation(&cs, &steps, true));
                assert!(steps.iter().all(|s| !matches!(s, Step::Cut { .. })));
            }
            other => panic!("expected Refuted over Q for x<=0 && -x<0, got {other:?}"),
        }
        match solve(&cs, true, &mut budget) {
            SolverVerdict::Sat { witness, .. } => {
                assert_eq!(witness["x"], 0);
                assert!(replay_witness(&cs, &witness));
            }
            other => panic!("expected Sat over Z when strict ignored, got {other:?}"),
        }
    }

    #[test]
    fn solve_inexact_dark_shadow_returns_unknown_never_wrong() {
        let mut budget = WorkBudget::unlimited();
        // 2x + 3y = 1, 0 <= x <= 1, 0 <= y <= 1: rationally SAT (x=1/2, y=0), integer UNSAT!
        let lhs = Lin::v("x").scale(2).add(&Lin::v("y").scale(3));
        let mut cs = eq(&lhs, &Lin::k(1), Some("2x + 3y = 1"));
        cs.extend(nat(&["x", "y"]));
        cs.push(le(&Lin::v("x"), &Lin::k(1), None));
        cs.push(le(&Lin::v("y"), &Lin::k(1), None));

        match solve(&cs, true, &mut budget) {
            SolverVerdict::Unknown { point } => {
                assert!(point.is_some());
            }
            SolverVerdict::Refuted { steps } => {
                // If somehow refuted, the derivation MUST replay cleanly!
                assert!(replay_refutation(&cs, &steps, true));
            }
            SolverVerdict::Sat { witness, .. } => {
                panic!("2x + 3y = 1 in [0,1]^2 has NO integer solution, got {witness:?}");
            }
        }
    }

    #[test]
    fn solve_random_small_systems_agree_with_brute_force() {
        let mut seed: u32 = 7;
        let mut rnd = |n: u32| -> i64 {
            seed = lcg(seed);
            (seed % n) as i64
        };
        let names = ["x", "y", "z"];
        let mut refuted = 0usize;
        let mut sat = 0usize;
        let mut unknown = 0usize;

        for _trial in 0..1_200 {
            let mut cs = nat(&names);
            for &name in &names {
                cs.push(le(&Lin::v(name), &Lin::k(6), None));
            }
            let extra = 1 + rnd(4);
            for i in 0..extra {
                let mut lin = Lin::k(rnd(13) - 6);
                for &name in &names {
                    let c = rnd(7) - 3;
                    if c != 0 {
                        lin = lin.add(&Lin::v(name).scale(c));
                    }
                }
                cs.push(Constraint::new(lin, format!("c{i}")));
            }

            let mut brute = false;
            'outer: for xv in 0..=6i64 {
                for yv in 0..=6i64 {
                    for zv in 0..=6i64 {
                        let mut w = IndexMap::new();
                        w.insert("x".to_string(), xv);
                        w.insert("y".to_string(), yv);
                        w.insert("z".to_string(), zv);
                        if replay_witness(&cs, &w) {
                            brute = true;
                            break 'outer;
                        }
                    }
                }
            }

            let mut budget = WorkBudget::unlimited();
            match solve(&cs, true, &mut budget) {
                SolverVerdict::Refuted { steps } => {
                    refuted += 1;
                    assert!(!brute, "refuted a brute-force SAT system!");
                    assert!(
                        replay_refutation(&cs, &steps, true),
                        "derivation failed replay!"
                    );
                }
                SolverVerdict::Sat { witness, .. } => {
                    sat += 1;
                    assert!(brute, "claimed SAT on a brute-force UNSAT system!");
                    assert!(replay_witness(&cs, &witness), "witness failed replay!");
                }
                SolverVerdict::Unknown { .. } => {
                    unknown += 1;
                }
            }
        }
        assert!(refuted > 100 && sat > 100, "unexpected distribution: refuted={refuted}, sat={sat}, unknown={unknown}");
    }

    #[test]
    fn solve_safe_int_overflow_never_emits_unsafe_step() {
        let mut budget = WorkBudget::unlimited();
        // Large safe coefficients whose cross-multiplication exceeds 2^53 - 1
        let big_c = 1_000_000_000i64; // 10^9; 10^9 * 10^9 = 10^18 > SAFE_MAX (~9e15)
        let cs = vec![
            Constraint::new(Lin::v("x").scale(big_c).add(&Lin::v("y").scale(big_c)), "r0"),
            Constraint::new(
                Lin::v("x")
                    .scale(-(big_c + 1))
                    .add(&Lin::v("y").scale(big_c + 1))
                    .add(&Lin::k(1)),
                "r1",
            ),
        ];
        let v = solve(&cs, true, &mut budget);
        if let SolverVerdict::Refuted { steps } = v {
            assert!(replay_refutation(&cs, &steps, true));
        }

        // Input exceeding SAFE_MAX is cleanly rejected (Unknown)
        let unsafe_cs = vec![Constraint::new(Lin::k(SAFE_MAX + 1), "overflow")];
        assert!(matches!(
            solve(&unsafe_cs, true, &mut budget),
            SolverVerdict::Unknown { .. }
        ));
    }

    #[test]
    fn refute_fast_finds_compact_farkas_proof() {
        let mut budget = WorkBudget::unlimited();
        let mut cs = Vec::new();
        // 40 irrelevant constraints on unrelated vars
        for i in 0..40 {
            let v = format!("u{i}");
            cs.push(le(&Lin::k(0), &Lin::v(&v), None));
            cs.push(le(&Lin::v(&v), &Lin::k(100), None));
        }
        // Embedded 3-row contradiction: x <= y, y <= z, z + 1 <= x
        cs.push(le(&Lin::v("x"), &Lin::v("y"), None));
        cs.push(le(&Lin::v("y"), &Lin::v("z"), None));
        cs.push(lt(&Lin::v("z"), &Lin::v("x"), None));

        let steps = refute_fast(&cs, &mut budget).expect("refute_fast must refute");
        assert!(replay_refutation(&cs, &steps, true));
        // Only the 3 conflicting inputs should appear in the pruned proof!
        let input_count = steps
            .iter()
            .filter(|s| matches!(s, Step::Input { .. }))
            .count();
        assert_eq!(input_count, 3);

        // Satisfiable system returns None
        let sat_cs = vec![le(&Lin::v("x"), &Lin::k(5), None), le(&Lin::k(0), &Lin::v("x"), None)];
        assert!(refute_fast(&sat_cs, &mut budget).is_none());
    }

    #[test]
    fn helpers_lin_of_e_and_negate() {
        let e = E::add(E::mul(3, E::var("x")), E::konst(7));
        let l = lin_of_e(&e).unwrap();
        assert_eq!(l.get("x"), 3);
        assert_eq!(l.constant(), 7);
        assert!(lin_of_e(&E::min(E::var("x"), E::var("y"))).is_none());
        assert!(lin_of_e(&E::konst((SAFE_MAX as u64) + 1)).is_none());

        let c = le(&Lin::v("x"), &Lin::k(5), Some("x <= 5"));
        let nc = negate(&c);
        // not (x - 5 <= 0) => 1 - (x - 5) <= 0 => -x + 6 <= 0 (x >= 6)
        assert_eq!(nc.lin.get("x"), -1);
        assert_eq!(nc.lin.constant(), 6);
    }

    // ---------------------------------------------------------------------------------------------
    // 2. Arbitrary-precision `solve_big` and `refute_fast_big` tests
    // ---------------------------------------------------------------------------------------------

    #[test]
    fn solve_big_above_2_to_53_refuted_and_sat() {
        let mut budget = WorkBudget::unlimited();
        let huge: BigInt = "1000000000000000000000000000000".parse().unwrap(); // 10^30 > 2^53
        let huge_plus_1 = &huge + &BigInt::one();

        // Refuted by cut: 2x = 2*10^30 + 1 (odd!)
        let two = BigInt::from(2i64);
        let rhs_odd = &(&two * &huge) + &BigInt::one();
        let cut_cs = big_eq(&BigLin::v("x").scale(&two), &BigLin::k(rhs_odd), None);
        match solve_big(&cut_cs, true, &mut budget) {
            BigSolverVerdict::Refuted { steps } => {
                assert!(replay_refutation_big(&cut_cs, &steps, true));
            }
            other => panic!("expected BigSolverVerdict::Refuted, got {other:?}"),
        }

        // Refuted by transitive chain > 2^53 (tiny gap of 1 invisible to f64): exact solve_big catches it!
        let chain_cs = vec![
            big_le(&BigLin::v("x"), &BigLin::k(huge.clone()), None),
            big_le(&BigLin::k(huge_plus_1.clone()), &BigLin::v("y"), None),
            big_le(&BigLin::v("y"), &BigLin::v("x"), None),
        ];
        match solve_big(&chain_cs, true, &mut budget) {
            BigSolverVerdict::Refuted { steps } => {
                assert!(replay_refutation_big(&chain_cs, &steps, true));
            }
            other => panic!("expected Refuted on huge chain, got {other:?}"),
        }

        // refute_fast_big on huge >2^53 constraints with a float-visible gap embedded in irrelevant rows
        let twice_huge = &two * &huge;
        let mut big_with_noise = Vec::new();
        for i in 0..20 {
            let v = format!("n{i}");
            big_with_noise.push(big_le(&BigLin::zero(), &BigLin::v(&v), None));
            big_with_noise.push(big_le(&BigLin::v(&v), &BigLin::k(huge.clone()), None));
        }
        big_with_noise.push(big_le(&BigLin::v("x"), &BigLin::k(huge.clone()), None));
        big_with_noise.push(big_le(&BigLin::k(twice_huge), &BigLin::v("y"), None));
        big_with_noise.push(big_le(&BigLin::v("y"), &BigLin::v("x"), None));
        let fast_steps = refute_fast_big(&big_with_noise, &mut budget).expect("refute_fast_big");
        assert!(replay_refutation_big(&big_with_noise, &fast_steps, true));

        // Satisfiable system > 2^53: x + y = 10^30, x >= 10^29, y >= 10^29
        let tenth: BigInt = "100000000000000000000000000000".parse().unwrap();
        let mut sat_cs = big_eq(
            &BigLin::v("x").add(&BigLin::v("y")),
            &BigLin::k(huge.clone()),
            None,
        );
        sat_cs.push(big_le(&BigLin::k(tenth.clone()), &BigLin::v("x"), None));
        sat_cs.push(big_le(&BigLin::k(tenth.clone()), &BigLin::v("y"), None));
        match solve_big(&sat_cs, true, &mut budget) {
            BigSolverVerdict::Sat { witness } => {
                assert!(replay_witness_big(&sat_cs, &witness));
                assert_eq!(&witness["x"] + &witness["y"], huge);
                assert!(witness["x"] >= tenth);
                assert!(witness["y"] >= tenth);
            }
            other => panic!("expected BigSolverVerdict::Sat, got {other:?}"),
        }
    }

    // ---------------------------------------------------------------------------------------------
    // 3. Incremental `Simplex`, `ExactSimplex`, Farkas core, and `extract_infeasible_rows` tests
    // ---------------------------------------------------------------------------------------------

    #[test]
    fn simplex_incremental_push_pop_model_and_farkas_core() {
        let mut sx = Simplex::new(false);

        // Base level: x >= 0, y >= 0, x + y <= 10
        let r0 = Lin::v("x").scale(-1); // -x <= 0
        let r1 = Lin::v("y").scale(-1); // -y <= 0
        let r2 = Lin::v("x").add(&Lin::v("y")).add(&Lin::k(-10)); // x + y - 10 <= 0
        sx.assert_bound(0, &r0, false);
        sx.assert_bound(1, &r1, false);
        sx.assert_bound(2, &r2, false);
        assert_eq!(sx.check_sat(), SimplexVerdict::Sat);
        let m0 = sx.model().expect("model on SAT").clone();
        let base_cs = vec![
            Constraint::new(r0.clone(), "r0"),
            Constraint::new(r1.clone(), "r1"),
            Constraint::new(r2.clone(), "r2"),
        ];
        assert!(replay_witness_rat(&base_cs, &m0));

        // Scope 1: assert x > 6 and y > 4 -> x + y > 10 contradicts r2 (x + y <= 10)!
        sx.push();
        assert_eq!(sx.level(), 1);
        let r3 = Lin::v("x").scale(-1).add(&Lin::k(6)); // -x + 6 < 0 (x > 6)
        let r4 = Lin::v("y").scale(-1).add(&Lin::k(4)); // -y + 4 < 0 (y > 4)
        sx.assert_bound(3, &r3, true);
        sx.assert_bound(4, &r4, true);

        let v = sx.check_sat();
        assert!(matches!(v, SimplexVerdict::Conflict { .. }), "expected Conflict, got {v:?}");
        let core = sx.extract_farkas_core().expect("must extract Farkas core");
        assert_eq!(core.rows, vec![2, 3, 4]);

        // Verify the exact Farkas linear combination sums to 0 on every variable and >= 0 (strict)!
        let all_rows: Vec<(Lin, bool)> = vec![
            (r0.clone(), false),
            (r1.clone(), false),
            (r2.clone(), false),
            (r3.clone(), true),
            (r4.clone(), true),
        ];
        let mut var_sums: IndexMap<String, BigRat> = IndexMap::new();
        let mut const_sum = BigRat::zero();
        let mut any_strict = false;
        for (id, lam) in &core.multipliers {
            assert!(lam.is_positive(), "Farkas multiplier must be > 0");
            let (ref lin, strict) = all_rows[*id];
            any_strict |= strict;
            for (k, c) in lin.iter_js_order() {
                let term = lam.mul(&BigRat::from_int(c));
                if k == "1" {
                    const_sum = const_sum.add(&term);
                } else {
                    let e = var_sums.entry(k.to_string()).or_insert_with(BigRat::zero);
                    *e = e.add(&term);
                }
            }
        }
        assert!(var_sums.values().all(|v| v.is_zero()), "Farkas var sums not zero: {var_sums:?}");
        assert!(
            const_sum.is_positive() || (any_strict && !const_sum.is_negative()),
            "Farkas const_sum invalid: {const_sum}, any_strict={any_strict}"
        );

        // Pop scope 1 -> SAT again!
        assert!(sx.pop());
        assert_eq!(sx.level(), 0);
        assert_eq!(sx.check_sat(), SimplexVerdict::Sat);

        // Scope 2: strict open interval 0 < x < 1, 0 < y < 1, x + y > 1 -> SAT with exact BigRat model!
        sx.push();
        let s1 = Lin::v("x").scale(-1); // -x < 0 (x > 0)
        let s2 = Lin::v("x").add(&Lin::k(-1)); // x - 1 < 0 (x < 1)
        let s3 = Lin::v("y").scale(-1); // -y < 0 (y > 0)
        let s4 = Lin::v("y").add(&Lin::k(-1)); // y - 1 < 0 (y < 1)
        let s5 = Lin::v("x").scale(-1).add(&Lin::v("y").scale(-1)).add(&Lin::k(1)); // -x - y + 1 < 0 (x + y > 1)
        sx.assert_bound(10, &s1, true);
        sx.assert_bound(11, &s2, true);
        sx.assert_bound(12, &s3, true);
        sx.assert_bound(13, &s4, true);
        sx.assert_bound(14, &s5, true);
        assert_eq!(sx.check_sat(), SimplexVerdict::Sat);
        let model = sx.model().expect("exact model for strict open system");
        let strict_cs = vec![
            Constraint::strict(s1, "x > 0"),
            Constraint::strict(s2, "x < 1"),
            Constraint::strict(s3, "y > 0"),
            Constraint::strict(s4, "y < 1"),
            Constraint::strict(s5, "x + y > 1"),
        ];
        assert!(
            replay_witness_rat(&strict_cs, model),
            "exact Simplex model failed strict check: {model:?}"
        );
        sx.pop();
    }

    #[test]
    fn extract_infeasible_rows_returns_minimal_core() {
        let mut budget = WorkBudget::unlimited();
        // Mix irrelevant rows, redundant bounds, and a 3-row minimal cycle: a <= b, b <= c, c < a
        let cs = vec![
            le(&Lin::k(0), &Lin::v("k1"), Some("k1 >= 0")),         // 0 irrelevant
            le(&Lin::v("k1"), &Lin::k(50), Some("k1 <= 50")),       // 1 irrelevant
            le(&Lin::v("a"), &Lin::v("b"), Some("a <= b")),         // 2 CORE
            le(&Lin::v("a"), &Lin::v("b").add(&Lin::k(5)), None),   // 3 redundant weaker bound
            le(&Lin::v("b"), &Lin::v("c"), Some("b <= c")),         // 4 CORE
            le(&Lin::k(0), &Lin::v("k2"), Some("k2 >= 0")),         // 5 irrelevant
            lt(&Lin::v("c"), &Lin::v("a"), Some("c < a")),          // 6 CORE
            le(&Lin::v("k2"), &Lin::k(99), Some("k2 <= 99")),       // 7 irrelevant
        ];

        let core = extract_infeasible_rows(&cs, true, &mut budget).expect("must find minimal core");
        assert_eq!(core, vec![2, 4, 6]);

        // Confirm minimality: dropping ANY single row from `core` makes it satisfiable!
        for drop in 0..core.len() {
            let sub: Vec<Constraint> = core
                .iter()
                .enumerate()
                .filter(|&(k, _)| k != drop)
                .map(|(_, &i)| cs[i].clone())
                .collect();
            assert!(matches!(
                solve(&sub, true, &mut budget),
                SolverVerdict::Sat { .. }
            ));
        }

        // Confirm compact refutation on `core` replays cleanly
        let core_cs: Vec<Constraint> = core.iter().map(|&i| cs[i].clone()).collect();
        match solve(&core_cs, true, &mut budget) {
            SolverVerdict::Refuted { steps } => {
                assert!(replay_refutation(&core_cs, &steps, true));
            }
            other => panic!("expected Refuted on minimal core, got {other:?}"),
        }
    }

    // ---------------------------------------------------------------------------------------------
    // 4. Fourier–Motzkin `project_out` / `project_var` tests
    // ---------------------------------------------------------------------------------------------

    #[test]
    fn project_out_budget_min_eliminating_c() {
        // System: s <= b + m, s' = s + min(c, m) (with s, b, m, c, s' >= 0)
        // Branch 1 (c <= m): s <= b + m, s' = s + c, c <= m, c >= 0
        let s = Lin::v("s");
        let sp = Lin::v("s'");
        let b = Lin::v("b");
        let m = Lin::v("m");
        let c = Lin::v("c");

        let mut branch1 = vec![
            le(&s, &b.add(&m), Some("s <= b + m")),
            le(&c, &m, Some("c <= m")),
        ];
        branch1.extend(eq(&sp, &s.add(&c), Some("s' = s + c")));
        branch1.extend(nat(&["s", "b", "m", "c", "s'"]));

        let proj1 = project_out(&branch1, &["c"], true, 256).expect("branch1 projection");
        // No projected constraint may mention `c`
        for row in &proj1 {
            assert_eq!(row.lin.get("c"), 0, "projected row still mentions c: {row:?}");
        }
        // Projected constraints MUST imply s' <= s + m, s <= s', and s <= b + m!
        let mut budget = WorkBudget::unlimited();
        for expected in [
            le(&sp, &s.add(&m), Some("s' <= s + m")),
            le(&s, &sp, Some("s <= s'")),
            le(&s, &b.add(&m), Some("s <= b + m")),
        ] {
            let mut check = proj1.clone();
            check.push(negate(&expected));
            assert!(
                matches!(solve(&check, true, &mut budget), SolverVerdict::Refuted { .. }),
                "branch1 projection must imply {}",
                expected.label
            );
        }

        // Branch 2 (m <= c): s <= b + m, s' = s + m, m <= c, c >= 0
        let mut branch2 = vec![
            le(&s, &b.add(&m), Some("s <= b + m")),
            le(&m, &c, Some("m <= c")),
        ];
        branch2.extend(eq(&sp, &s.add(&m), Some("s' = s + m")));
        branch2.extend(nat(&["s", "b", "m", "c", "s'"]));

        let proj2 = project_out(&branch2, &["c"], true, 256).expect("branch2 projection");
        for row in &proj2 {
            assert_eq!(row.lin.get("c"), 0);
        }
        let mut check2 = proj2.clone();
        check2.push(negate(&le(&sp, &s.add(&m), None)));
        assert!(matches!(
            solve(&check2, true, &mut budget),
            SolverVerdict::Refuted { .. }
        ));

        // Slack encoding w <= c, w <= m, s' = s + w, s <= b + m eliminating c and w:
        let w = Lin::v("w");
        let mut slack_sys = vec![
            le(&s, &b.add(&m), None),
            le(&w, &c, None),
            le(&w, &m, None),
        ];
        slack_sys.extend(eq(&sp, &s.add(&w), None));
        slack_sys.extend(nat(&["s", "b", "m", "c", "w", "s'"]));
        let proj_w = project_out(&slack_sys, &["c", "w"], true, 256).expect("slack projection");
        for row in &proj_w {
            assert_eq!(row.lin.get("c"), 0);
            assert_eq!(row.lin.get("w"), 0);
        }
        let mut check_w = proj_w.clone();
        check_w.push(negate(&le(&sp, &s.add(&m), None)));
        assert!(matches!(
            solve(&check_w, true, &mut budget),
            SolverVerdict::Refuted { .. }
        ));
    }

    // ---------------------------------------------------------------------------------------------
    // 5. Rational goal prover (`grow_q`) and machine prover (`prove_q_machine`) tests
    // ---------------------------------------------------------------------------------------------

    fn qv(name: &str) -> QE {
        QE::Var {
            name: name.to_string(),
        }
    }
    fn qc_int(n: i64) -> QE {
        QE::Const {
            q: BigRat::from_int(n),
        }
    }
    fn qc_frac(n: i64, d: i64) -> QE {
        QE::Const {
            q: BigRat::new(BigInt::from(n), BigInt::from(d)),
        }
    }
    fn qadd(a: QE, b: QE) -> QE {
        QE::Add {
            a: Box::new(a),
            b: Box::new(b),
        }
    }
    fn qsub(a: QE, b: QE) -> QE {
        QE::Sub {
            a: Box::new(a),
            b: Box::new(b),
        }
    }
    fn qmul(k: BigRat, a: QE) -> QE {
        QE::Mul {
            k,
            a: Box::new(a),
        }
    }
    fn qmin(a: QE, b: QE) -> QE {
        QE::Min {
            a: Box::new(a),
            b: Box::new(b),
        }
    }
    fn qif(c: QC, then: QE, els: QE) -> QE {
        QE::If {
            c: Box::new(c),
            then: Box::new(then),
            els: Box::new(els),
        }
    }
    fn qle(a: QE, b: QE) -> QC {
        QC::Le {
            a: Box::new(a),
            b: Box::new(b),
        }
    }
    fn qlt(a: QE, b: QE) -> QC {
        QC::Lt {
            a: Box::new(a),
            b: Box::new(b),
        }
    }
    fn qeq(a: QE, b: QE) -> QC {
        QC::Eq {
            a: Box::new(a),
            b: Box::new(b),
        }
    }
    fn qand(a: QC, b: QC) -> QC {
        QC::And {
            a: Box::new(a),
            b: Box::new(b),
        }
    }
    fn qor(a: QC, b: QC) -> QC {
        QC::Or {
            a: Box::new(a),
            b: Box::new(b),
        }
    }
    fn qnot(x: QC) -> QC {
        QC::Not { x: Box::new(x) }
    }

    #[test]
    fn qprove_goal_with_min_disjunction_and_counterexample() {
        let mut budget = WorkBudget::unlimited();

        // Goal: x >= 0, y >= 0, not(min(x, y) <= x && min(x, y) <= y) -> UNSAT (proven!)
        let goal = QGoal {
            name: "min_bounds".to_string(),
            hyps: vec![
                qle(qc_int(0), qv("x")),
                qle(qc_int(0), qv("y")),
                qnot(qand(
                    qle(qmin(qv("x"), qv("y")), qv("x")),
                    qle(qmin(qv("x"), qv("y")), qv("y")),
                )),
            ],
        };
        match grow_q(&goal, &mut budget) {
            QProveResult::Proven { tree, .. } => {
                assert!(verify_q_tree(&goal, &tree));
                assert_tree_no_cuts(&tree);
            }
            other => panic!("expected Proven for min_bounds, got {other:?}"),
        }

        // Falsifiable goal over Q: 0 < x < 1 (no contradiction!) -> Sat with exact rational witness!
        let sat_goal = QGoal {
            name: "open_unit".to_string(),
            hyps: vec![qlt(qc_int(0), qv("x")), qlt(qv("x"), qc_int(1))],
        };
        match grow_q(&sat_goal, &mut budget) {
            QProveResult::Sat { witness, .. } => {
                assert!(witness["x"] > BigRat::zero() && witness["x"] < BigRat::one());
            }
            other => panic!("expected Sat for 0 < x < 1 over Q, got {other:?}"),
        }
    }

    #[test]
    fn qprove_machine_fee_split_limiter_ledger_and_halve() {
        let mut budget = WorkBudget::unlimited();

        // 1. Fee split (2.5% = 1/40, 97.5% = 39/40): proven & checked!
        let mut fee_state = IndexMap::new();
        fee_state.insert("total".to_string(), qc_int(0));
        fee_state.insert("fee".to_string(), qc_int(0));
        fee_state.insert("payout".to_string(), qc_int(0));

        let mut fee_step = IndexMap::new();
        fee_step.insert("total".to_string(), qadd(qv("total"), qv("payment")));
        fee_step.insert(
            "fee".to_string(),
            qadd(
                qv("fee"),
                qmul(BigRat::new(BigInt::from(1i64), BigInt::from(40i64)), qv("payment")),
            ),
        );
        fee_step.insert(
            "payout".to_string(),
            qadd(
                qv("payout"),
                qmul(BigRat::new(BigInt::from(39i64), BigInt::from(40i64)), qv("payment")),
            ),
        );

        let fee_machine = QMachine {
            name: "fee_split".to_string(),
            params: vec![],
            inputs: vec!["payment".to_string()],
            state: fee_state.clone(),
            step: fee_step.clone(),
            pre: None,
            assume: Some(qle(qc_int(0), qv("payment"))),
        };
        let fee_laws = vec![
            QLaw {
                name: "parts_sum".to_string(),
                holds: qeq(qadd(qv("fee"), qv("payout")), qv("total")),
            },
            QLaw {
                name: "fee_fortieth".to_string(),
                holds: qeq(qmul(BigRat::from_int(40i64), qv("fee")), qv("total")),
            },
        ];
        let res = prove_q_machine(&fee_machine, &fee_laws, &mut budget);
        assert!(res.proven && res.checked, "fee_split should prove: {res:?}");
        for pair in res.trees.as_ref().unwrap().values() {
            assert_tree_no_cuts(&pair.start);
            assert_tree_no_cuts(&pair.step);
        }

        // Broken fee split (payout = 97.6% = 122/125): must fail with SAT witness, and good proof must NOT verify on it!
        let mut bad_step = fee_step;
        bad_step.insert(
            "payout".to_string(),
            qadd(
                qv("payout"),
                qmul(
                    BigRat::new(BigInt::from(122i64), BigInt::from(125i64)),
                    qv("payment"),
                ),
            ),
        );
        let bad_machine = QMachine {
            step: bad_step,
            ..fee_machine.clone()
        };
        assert!(!verify_q_machine(
            &bad_machine,
            &fee_laws,
            res.trees.as_ref().unwrap()
        ));
        let bad_res = prove_q_machine(&bad_machine, &fee_laws, &mut budget);
        assert!(!bad_res.proven && bad_res.stuck.as_deref() == Some("sat"));

        // 2. Fractional rate limiter with `min(cap, tokens + 2/5) - cost`:
        let mut lim_state = IndexMap::new();
        lim_state.insert("tokens".to_string(), qv("cap"));
        let mut lim_step = IndexMap::new();
        let refilled = qmin(qv("cap"), qadd(qv("tokens"), qc_frac(2, 5)));
        lim_step.insert("tokens".to_string(), qsub(refilled.clone(), qv("cost")));
        let lim_machine = QMachine {
            name: "limiter".to_string(),
            params: vec!["cap".to_string()],
            inputs: vec!["cost".to_string()],
            state: lim_state,
            step: lim_step,
            pre: Some(qle(qc_int(0), qv("cap"))),
            assume: Some(qand(qle(qc_int(0), qv("cost")), qle(qv("cost"), refilled))),
        };
        let lim_laws = vec![
            QLaw {
                name: "nonneg".to_string(),
                holds: qle(qc_int(0), qv("tokens")),
            },
            QLaw {
                name: "capped".to_string(),
                holds: qle(qv("tokens"), qv("cap")),
            },
        ];
        let lim_res = prove_q_machine(&lim_machine, &lim_laws, &mut budget);
        assert!(lim_res.proven && lim_res.checked, "limiter should prove: {lim_res:?}");

        // 3. Decimal ledger with `if`, `or`, `and`, `=`:
        let mut led_state = IndexMap::new();
        led_state.insert("a".to_string(), qc_int(0));
        led_state.insert("b".to_string(), qc_int(0));
        led_state.insert("inflow".to_string(), qc_int(0));
        led_state.insert("outflow".to_string(), qc_int(0));
        let mut led_step = IndexMap::new();
        let is_dep = qeq(qv("op"), qc_int(0));
        let is_wdr = qeq(qv("op"), qc_int(1));
        let is_xfr = qeq(qv("op"), qc_int(2));
        led_step.insert(
            "a".to_string(),
            qif(
                is_dep.clone(),
                qadd(qv("a"), qv("amount")),
                qsub(qv("a"), qv("amount")),
            ),
        );
        led_step.insert(
            "b".to_string(),
            qif(is_xfr.clone(), qadd(qv("b"), qv("amount")), qv("b")),
        );
        led_step.insert(
            "inflow".to_string(),
            qif(is_dep.clone(), qadd(qv("inflow"), qv("amount")), qv("inflow")),
        );
        led_step.insert(
            "outflow".to_string(),
            qif(
                is_wdr.clone(),
                qadd(qv("outflow"), qv("amount")),
                qv("outflow"),
            ),
        );
        let led_machine = QMachine {
            name: "ledger".to_string(),
            params: vec![],
            inputs: vec!["op".to_string(), "amount".to_string()],
            state: led_state,
            step: led_step,
            pre: None,
            assume: Some(qand(
                qle(qc_int(0), qv("amount")),
                qor(
                    is_dep,
                    qor(
                        qand(is_wdr, qle(qv("amount"), qv("a"))),
                        qand(is_xfr, qle(qv("amount"), qv("a"))),
                    ),
                ),
            )),
        };
        let led_laws = vec![
            QLaw {
                name: "a_nonneg".to_string(),
                holds: qle(qc_int(0), qv("a")),
            },
            QLaw {
                name: "b_nonneg".to_string(),
                holds: qle(qc_int(0), qv("b")),
            },
            QLaw {
                name: "conservation".to_string(),
                holds: qeq(qadd(qv("a"), qv("b")), qsub(qv("inflow"), qv("outflow"))),
            },
        ];
        let led_res = prove_q_machine(&led_machine, &led_laws, &mut budget);
        assert!(led_res.proven && led_res.checked, "ledger should prove: {led_res:?}");

        // 4. Strict inequality machine: halving a positive amount keeps it strictly positive (s > 0)
        let mut halve_state = IndexMap::new();
        halve_state.insert("s".to_string(), qc_int(1));
        let mut halve_step = IndexMap::new();
        halve_step.insert(
            "s".to_string(),
            qmul(BigRat::new(BigInt::from(1i64), BigInt::from(2i64)), qv("s")),
        );
        let halve_machine = QMachine {
            name: "halve".to_string(),
            params: vec![],
            inputs: vec![],
            state: halve_state,
            step: halve_step,
            pre: None,
            assume: None,
        };
        let halve_laws = vec![QLaw {
            name: "s_pos".to_string(),
            holds: qlt(qc_int(0), qv("s")),
        }];
        let halve_res = prove_q_machine(&halve_machine, &halve_laws, &mut budget);
        assert!(halve_res.proven && halve_res.checked, "halve should prove: {halve_res:?}");

        // 5. Malformed machine (pre mentions state) is refused!
        let bad_pre = QMachine {
            pre: Some(qle(qv("s"), qc_int(0))),
            ..halve_machine
        };
        let refused = prove_q_machine(&bad_pre, &halve_laws, &mut budget);
        assert!(!refused.proven && !refused.checked && refused.stuck.as_deref() == Some("refused"));

        // 6. Midpoint: lo < hi => lo < (lo + hi)/2 < hi
        let mut mid_state = IndexMap::new();
        mid_state.insert("lo".to_string(), qc_int(0));
        mid_state.insert("hi".to_string(), qc_int(0));
        mid_state.insert("m".to_string(), qc_int(0));
        let mut mid_step = IndexMap::new();
        mid_step.insert("lo".to_string(), qv("x"));
        mid_step.insert("hi".to_string(), qv("y"));
        mid_step.insert(
            "m".to_string(),
            qmul(
                BigRat::new(BigInt::from(1i64), BigInt::from(2i64)),
                qadd(qv("x"), qv("y")),
            ),
        );
        let mid_machine = QMachine {
            name: "midpoint".to_string(),
            params: vec![],
            inputs: vec!["x".to_string(), "y".to_string()],
            state: mid_state,
            step: mid_step,
            pre: None,
            assume: None,
        };
        let mid_laws = vec![QLaw {
            name: "strict_mid".to_string(),
            holds: qor(
                qnot(qlt(qv("lo"), qv("hi"))),
                qand(qlt(qv("lo"), qv("m")), qlt(qv("m"), qv("hi"))),
            ),
        }];
        let mid_res = prove_q_machine(&mid_machine, &mid_laws, &mut budget);
        assert!(mid_res.proven && mid_res.checked, "midpoint should prove: {mid_res:?}");

        // 7. Non-inductive law fails on @step with SAT witness
        let mut climb_state = IndexMap::new();
        climb_state.insert("s".to_string(), qc_int(0));
        let mut climb_step = IndexMap::new();
        climb_step.insert("s".to_string(), qadd(qv("s"), qv("up")));
        let climb_machine = QMachine {
            name: "climb".to_string(),
            params: vec![],
            inputs: vec!["up".to_string()],
            state: climb_state,
            step: climb_step,
            pre: None,
            assume: Some(qand(qle(qc_int(0), qv("up")), qle(qv("up"), qc_int(1)))),
        };
        let climb_laws = vec![QLaw {
            name: "s <= 2".to_string(),
            holds: qle(qv("s"), qc_int(2)),
        }];
        let climb_res = prove_q_machine(&climb_machine, &climb_laws, &mut budget);
        assert!(!climb_res.proven);
        assert_eq!(climb_res.stuck.as_deref(), Some("sat"));
        assert_eq!(climb_res.goal.as_deref(), Some("s <= 2 @step"));
        assert!(climb_res.witness.is_some());

        // 8. Law mentioning input is refused
        let bad_law = vec![QLaw {
            name: "uses_input".to_string(),
            holds: qle(qv("up"), qc_int(1)),
        }];
        let bad_law_res = prove_q_machine(&climb_machine, &bad_law, &mut budget);
        assert!(!bad_law_res.proven && bad_law_res.stuck.as_deref() == Some("refused"));
    }

    #[test]
    fn solve_negative_cuts_cell_names_and_budget_limits() {
        let mut budget = WorkBudget::unlimited();

        // Negative odd equality: 2x = -3 -> refuted via Step::Cut with negative ceil_div!
        let cs = eq(&Lin::v("x").scale(2), &Lin::k(-3), Some("2x = -3"));
        match solve(&cs, true, &mut budget) {
            SolverVerdict::Refuted { steps } => {
                assert!(steps.iter().any(|s| matches!(s, Step::Cut { g: 2, .. })));
                assert!(replay_refutation(&cs, &steps, true));
            }
            other => panic!("expected Refuted for 2x = -3, got {other:?}"),
        }

        // Map/tuple cell names containing colons, commas, brackets must never collide in sig/key maps!
        let c1 = Lin::v("M[x:1,y:2]");
        let c2 = Lin::v("M[⟨a:1|b:1⟩]");
        let cell_cs = vec![
            le(&c1, &c2, None),
            le(&c2, &Lin::k(5), None),
            lt(&Lin::k(5), &c1, None),
        ];
        match solve(&cell_cs, true, &mut budget) {
            SolverVerdict::Refuted { steps } => {
                assert!(replay_refutation(&cell_cs, &steps, true));
            }
            other => panic!("expected Refuted on map-cell vars, got {other:?}"),
        }

        // Strict rational multi-var chain: 0 < x < y < z < 1 -> SAT over Q!
        let q_chain = vec![
            lt_strict(&Lin::k(0), &Lin::v("x"), None),
            lt_strict(&Lin::v("x"), &Lin::v("y"), None),
            lt_strict(&Lin::v("y"), &Lin::v("z"), None),
            lt_strict(&Lin::v("z"), &Lin::k(1), None),
        ];
        match solve(&q_chain, false, &mut budget) {
            SolverVerdict::Sat {
                rational: Some(rat),
                ..
            } => {
                assert!(replay_witness_rat(&q_chain, &rat));
                assert!(BigRat::zero() < rat["x"]);
                assert!(rat["x"] < rat["y"]);
                assert!(rat["y"] < rat["z"]);
                assert!(rat["z"] < BigRat::one());
            }
            other => panic!("expected Sat over Q for 0 < x < y < z < 1, got {other:?}"),
        }

        // Budget exhaustion returns Unknown cleanly
        let mut zero_budget = WorkBudget::new(0);
        assert!(matches!(
            solve(&cell_cs, true, &mut zero_budget),
            SolverVerdict::Unknown { .. }
        ));
    }

    #[test]
    fn simplex_exact_retract_after_conflict_and_shared_slack_farkas() {
        // Test shared slack conflict: 2x + 4y <= 2 and -3x - 6y <= -4 (same slack σ = x + 2y!)
        let mut sx = ExactSimplex::new(false);
        let r0 = Lin::v("x").scale(2).add(&Lin::v("y").scale(4)).add(&Lin::k(-2));
        let r1 = Lin::v("x").scale(-3).add(&Lin::v("y").scale(-6)).add(&Lin::k(4));
        sx.assert_bound(0, &r0, false);
        sx.assert_bound(1, &r1, false);
        assert_eq!(sx.check_sat(), SimplexVerdict::Conflict { rows: vec![0, 1] });
        let core = sx.last_farkas_core().expect("Farkas core on shared slack");
        assert_eq!(core.rows, vec![0, 1]);
        // Check exact Farkas combination: (1/2)*(2x+4y-2) + (1/3)*(-3x-6y+4) = 1/3 > 0
        let mut sum_x = BigRat::zero();
        let mut sum_y = BigRat::zero();
        let mut sum_c = BigRat::zero();
        for (id, lam) in &core.multipliers {
            let lin = if *id == 0 { &r0 } else { &r1 };
            sum_x = sum_x.add(&lam.mul(&BigRat::from_int(lin.get("x"))));
            sum_y = sum_y.add(&lam.mul(&BigRat::from_int(lin.get("y"))));
            sum_c = sum_c.add(&lam.mul(&BigRat::from_int(lin.constant())));
        }
        assert!(sum_x.is_zero() && sum_y.is_zero() && sum_c.is_positive());

        // Test deferred nonbasic settle after unrelated conflict retraction!
        let mut esx = ExactSimplex::new(false);
        esx.assert_bound(0, &Lin::v("y").scale(-1).add(&Lin::k(5)), false); // y >= 5
        assert_eq!(esx.check_sat(), SimplexVerdict::Sat);
        assert!(esx.model()["y"] >= BigRat::from_int(5i64));
        esx.push();
        // Tighten y to y <= 2 (so y must settle) AND introduce crossing conflict on x simultaneously!
        esx.retract(0);
        esx.assert_bound(1, &Lin::v("y").add(&Lin::k(-2)), false); // y <= 2
        esx.push();
        esx.assert_bound(2, &Lin::v("x").add(&Lin::k(-1)), false); // x <= 1
        esx.assert_bound(3, &Lin::v("x").scale(-1).add(&Lin::k(4)), false); // x >= 4
        assert!(matches!(esx.check_sat(), SimplexVerdict::Conflict { .. }));
        // Pop only x's conflict; y <= 2 must STILL be respected!
        assert!(esx.pop());
        assert_eq!(esx.check_sat(), SimplexVerdict::Sat);
        assert!(
            esx.model()["y"] <= BigRat::from_int(2i64),
            "y must be settled to <= 2 after popping unrelated x conflict, got {:?}",
            esx.model()
        );
        // Pop back to level 0: y >= 5 restored!
        assert!(esx.pop());
        assert!(!esx.pop()); // level 0 pop returns false
        assert_eq!(esx.check_sat(), SimplexVerdict::Sat);
        assert!(esx.model()["y"] >= BigRat::from_int(5i64));

        // Test FloatSimplex greedy mode and integral cut conflict detection
        let mut isx = Simplex::new(true);
        isx.set_greedy(8);
        let cut_cs = eq(&Lin::v("x").scale(2), &Lin::k(1), Some("2x = 1"));
        isx.load(&cut_cs);
        assert_eq!(isx.check_sat(), SimplexVerdict::Conflict { rows: vec![0, 1] });
    }

    #[test]
    fn project_var_and_project_onto_integral_cut() {
        // 2x + 2y <= 3 and -2x + 2y <= 3 eliminating x -> 4y <= 6 -> integral cut y <= 1!
        let r0 = Lin::v("x").scale(2).add(&Lin::v("y").scale(2)).add(&Lin::k(-3));
        let r1 = Lin::v("x").scale(-2).add(&Lin::v("y").scale(2)).add(&Lin::k(-3));
        let proj = project_var(&[r0.clone(), r1.clone()], "x", true, 64).unwrap();
        assert_eq!(proj.len(), 1);
        assert_eq!(proj[0].get("x"), 0);
        assert_eq!(proj[0].get("y"), 1);
        assert_eq!(proj[0].constant(), -1); // y - 1 <= 0  <=>  y <= 1

        // project_onto keeping only ["y"]
        let cs = vec![Constraint::new(r0, "r0"), Constraint::new(r1, "r1")];
        let onto = project_onto(&cs, &["y"], true, 64).unwrap();
        assert_eq!(onto, proj);
    }

    #[test]
    fn verify_q_tree_rejects_cuts_and_tampering() {
        let mut budget = WorkBudget::unlimited();
        let goal = QGoal {
            name: "simple_unsat".to_string(),
            hyps: vec![qle(qv("x"), qc_int(0)), qlt(qc_int(0), qv("x"))],
        };
        let tree = match grow_q(&goal, &mut budget) {
            QProveResult::Proven { tree, .. } => tree,
            other => panic!("expected Proven, got {other:?}"),
        };
        assert!(verify_q_tree(&goal, &tree));

        // Injecting a Step::Cut into a rational leaf MUST be rejected!
        let tampered = Tree::Leaf {
            leaf: vec![
                Step::Input { index: 0 },
                Step::Cut { of: 0, g: 1 },
            ],
            squares: None,
            products: None,
        };
        assert!(!verify_q_tree(&goal, &tampered));
    }

    // ---------------------------------------------------------------------------------------------
    // 6. Track 4 — Three-Tier Untrusted Arithmetic Fallback (Tier 1, Tier 2, Tier 3)
    // ---------------------------------------------------------------------------------------------

    fn deformed_klee_minty_polytope(d: usize, seed0: u32) -> Vec<Constraint> {
        let mut s = seed0;
        let mut rnd = || -> u32 {
            s = s.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
            s
        };
        let mut rows = Vec::new();
        for i in 0..d {
            let nm = format!("x{i:02}");
            rows.push(Constraint::new(Lin::v(&nm).scale(-1), format!("{nm} >= 0")));
            rows.push(Constraint::new(
                Lin::v(&nm).add(&Lin::k(-1000)),
                format!("{nm} <= 1000"),
            ));
        }
        for i in 1..d {
            let a = format!("x{:02}", i - 1);
            let b = format!("x{i:02}");
            rows.push(Constraint::new(
                Lin::v(&a).add(&Lin::v(&b).scale(-4)).add(&Lin::k(10)),
                format!("km_lo_{i}"),
            ));
            rows.push(Constraint::new(
                Lin::v(&a).add(&Lin::v(&b).scale(4)).add(&Lin::k(-3990)),
                format!("km_hi_{i}"),
            ));
        }
        for r in 0..d * 2 {
            let mut lin = Lin::zero();
            let mut sum: i64 = 0;
            let mut count = 0usize;
            for i in 0..d {
                let c = ((rnd() % 7) as i64) - 3;
                if c != 0 {
                    lin = lin.add(&Lin::v(format!("x{i:02}")).scale(c));
                    sum += c * 500;
                    count += 1;
                }
            }
            if count < 2 {
                continue;
            }
            lin = lin.add(&Lin::k(-sum));
            rows.push(Constraint::new(lin, format!("facet_{r}")));
        }
        rows
    }

    fn high_pivot_coupled_polytope(
        n: usize,
        m: usize,
        seed0: u32,
        infeasible: bool,
    ) -> Vec<Constraint> {
        let mut s = seed0;
        let mut rnd = || -> u32 {
            s = s.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
            s
        };
        let mut rows = Vec::new();
        for i in 0..n {
            let nm = format!("x{i:02}");
            rows.push(Constraint::new(Lin::v(&nm).scale(-1), format!("{nm} >= 0")));
            rows.push(Constraint::new(
                Lin::v(&nm).add(&Lin::k(-100)),
                format!("{nm} <= 100"),
            ));
        }
        let mut coupled: Vec<Lin> = Vec::new();
        for r in 0..m {
            let mut lin = Lin::zero();
            let mut sum: i64 = 0;
            let mut count = 0usize;
            for i in 0..n {
                let c = ((rnd() % 9) as i64) - 4;
                if c != 0 {
                    lin = lin.add(&Lin::v(format!("x{i:02}")).scale(c));
                    sum += c * 50;
                    count += 1;
                }
            }
            if count < 2 {
                continue;
            }
            lin = lin.add(&Lin::k(-sum));
            coupled.push(lin.clone());
            rows.push(Constraint::new(lin, format!("c_{r}")));
        }
        if infeasible && coupled.len() >= 2 {
            let contra = coupled[0]
                .scale(-1)
                .add(&coupled[1].scale(-1))
                .add(&Lin::k(1));
            rows.push(Constraint::new(contra, "embedded_farkas"));
        }
        rows
    }

    #[test]
    fn tier1_klee_minty_subexp_simplex_beats_bland_and_is_deterministic() {
        let rows = deformed_klee_minty_polytope(55, 4);

        // Pure Bland stalls past 4,000 pivots
        let mut bland = FloatSimplex::new(false);
        bland.bland_threshold = usize::MAX;
        assert_eq!(bland.load(&rows), SimplexVerdict::Sat);
        assert_eq!(bland.check(4_000), SimplexVerdict::Unknown);
        assert_eq!(bland.pivots, 4_000);

        // Tier-1 Random-Facet / Randomized-Edge fallback finishes well under budget and deterministically
        let mut sx1 = FloatSimplex::new(false);
        assert_eq!(sx1.load(&rows), SimplexVerdict::Sat);
        let v1 = sx1.check(4_000);
        assert_eq!(v1, SimplexVerdict::Sat);
        assert!(sx1.fallback_pivots > 0);
        assert!(sx1.pivots < 2_000);
        for r in &rows {
            let mut sum = r.lin.constant() as f64;
            let mut mag = 1.0 + (r.lin.constant().abs() as f64);
            for (nm, c) in r.lin.iter_js_order() {
                if nm != "1" && c != 0 {
                    let term = (c as f64) * sx1.value(sx1.index_of(nm).unwrap());
                    sum += term;
                    mag += term.abs();
                }
            }
            let rel_tol = 1e-6 * mag;
            assert!(sum <= rel_tol, "row {} residual {} > tol {}", r.label, sum, rel_tol);
        }

        let mut sx2 = FloatSimplex::new(false);
        assert_eq!(sx2.load(&rows), SimplexVerdict::Sat);
        let v2 = sx2.check(4_000);
        assert_eq!(v2, v1);
        assert_eq!(sx2.pivots, sx1.pivots);
        assert_eq!(sx2.fallback_pivots, sx1.fallback_pivots);

        // High-pivot infeasible coupled polytope (n=65, m=200): Bland stalls at 2,000, Tier-1 finds conflict fast!
        let unsat_big = high_pivot_coupled_polytope(65, 200, 2, true);
        let mut bland_u = FloatSimplex::new(false);
        bland_u.bland_threshold = usize::MAX;
        assert_eq!(bland_u.load(&unsat_big), SimplexVerdict::Sat);
        assert_eq!(bland_u.check(2_000), SimplexVerdict::Unknown);

        let mut sub_u = FloatSimplex::new(false);
        assert_eq!(sub_u.load(&unsat_big), SimplexVerdict::Sat);
        let uv = sub_u.check(2_000);
        assert!(matches!(uv, SimplexVerdict::Conflict { .. }), "got {uv:?}");
        assert!(sub_u.fallback_pivots > 0);
        assert!(sub_u.pivots < 1_000);

        // ExactSimplex Tier-1 fallback on an infeasible coupled polytope -> exact kernel-checked Farkas core!
        let exact_unsat = high_pivot_coupled_polytope(12, 36, 5, true);
        let mut esx = ExactSimplex::new(false);
        esx.bland_threshold = 4;
        assert_eq!(esx.load(&exact_unsat), SimplexVerdict::Sat);
        let ev = esx.check(4_000);
        assert!(matches!(ev, SimplexVerdict::Conflict { .. }), "got {ev:?}");
        let core = esx.last_farkas_core().expect("exact Farkas core");
        let steps = farkas_core_to_steps(&exact_unsat, core).expect("steps from core");
        assert!(replay_refutation(&exact_unsat, &steps, false));
        println!(
            "[Rust Bench Tier-1] KM55-SAT: bland=unknown@4000 vs subexp=sat@{} (fb={}); Coupled65-UNSAT: bland=unknown@2000 vs subexp=conflict@{} (fb={}); ExactSimplex pivots={} (fb={})",
            sx1.pivots, sx1.fallback_pivots, sub_u.pivots, sub_u.fallback_pivots, esx.pivots, esx.fallback_pivots
        );
    }

    #[test]
    fn tier2_facial_lp_decimal38_ill_conditioned_and_fm_blowup() {
        let mut budget = WorkBudget::unlimited();

        // 1. High-precision decimal(0..38) system (10^36 scale, 1-ulp gap invisible to f64)
        let s: BigInt = "1000000000000000000000000000000000000".parse().unwrap();
        let hundred = BigInt::from(100i64);
        let s100 = &s * &hundred;
        let s100_plus_1 = &s100 + &BigInt::one();
        let neg_one = BigInt::from(-1i64);

        let mut big_cs: Vec<gdp_wired_ir::BigConstraint> = Vec::new();
        for i in 0..8 {
            let p = format!("pos_{i}");
            big_cs.push(gdp_wired_ir::BigConstraint::new(
                BigLin::v(&p).scale(&neg_one),
                format!("{p} >= 0"),
            ));
            big_cs.push(gdp_wired_ir::BigConstraint::new(
                BigLin::v(&p).add(&BigLin::k(-&s)),
                format!("{p} <= 10^36"),
            ));
        }
        // Hidden 4-cycle implicit face: a0 <= a1 <= a2 <= a3 <= a0
        big_cs.push(gdp_wired_ir::BigConstraint::new(
            BigLin::v("a0").sub(&BigLin::v("a1")),
            "a0<=a1",
        ));
        big_cs.push(gdp_wired_ir::BigConstraint::new(
            BigLin::v("a1").sub(&BigLin::v("a2")),
            "a1<=a2",
        ));
        big_cs.push(gdp_wired_ir::BigConstraint::new(
            BigLin::v("a2").sub(&BigLin::v("a3")),
            "a2<=a3",
        ));
        big_cs.push(gdp_wired_ir::BigConstraint::new(
            BigLin::v("a3").sub(&BigLin::v("a0")),
            "a3<=a0",
        ));
        big_cs.push(gdp_wired_ir::BigConstraint::new(
            BigLin::v("a0")
                .scale(&s)
                .add(&BigLin::v("b").scale(&BigInt::from(3i64)))
                .add(&BigLin::k(-&s100)),
            "cap_hi",
        ));
        big_cs.push(gdp_wired_ir::BigConstraint::new(
            BigLin::v("a3")
                .scale(&(-&s))
                .add(&BigLin::v("b").scale(&BigInt::from(-3i64)))
                .add(&BigLin::k(s100_plus_1)),
            "cap_lo",
        ));

        match solve_facial_lp_big(&big_cs, &FacialLpOptions::default(), &mut budget) {
            BigFacialLpVerdict::Refuted { steps, core, stats } => {
                assert!(stats.face_rounds > 0);
                assert!(core.rows.len() <= 6);
                assert!(replay_refutation_big(&big_cs, &steps, false));
                println!(
                    "[Rust Bench Tier-2 decimal38] face_rounds={} pivots={} support={} steps={}",
                    stats.face_rounds,
                    stats.pivots,
                    stats.support_size,
                    steps.len()
                );
            }
            other => panic!("expected BigFacialLpVerdict::Refuted, got {other:?}"),
        }

        // Also verified through solve_big_with_max_rows(..., false) fallback!
        match solve_big_with_max_rows(&big_cs, 10, false, &mut budget) {
            BigSolverVerdict::Refuted { steps } => {
                assert!(replay_refutation_big(&big_cs, &steps, false));
            }
            other => panic!("expected solve_big fallback Refuted, got {other:?}"),
        }

        // 2. FM max_rows blowup + strict hidden cyclic face, verified via solve_with_max_rows(..., false) AND qkernel!
        let mut blowup_cs: Vec<Constraint> = Vec::new();
        for i in 0..6 {
            for j in 6..12 {
                blowup_cs.push(Constraint::new(
                    Lin::v(format!("u{i}"))
                        .sub(&Lin::v(format!("u{j}")))
                        .add(&Lin::k(-10)),
                    "b1",
                ));
                blowup_cs.push(Constraint::new(
                    Lin::v(format!("u{j}"))
                        .add(&Lin::v(format!("u{i}")).scale(-2))
                        .add(&Lin::k(-10)),
                    "b2",
                ));
            }
        }
        blowup_cs.push(Constraint::new(Lin::v("p0").sub(&Lin::v("p1")), "p0<=p1"));
        blowup_cs.push(Constraint::new(Lin::v("p1").sub(&Lin::v("p2")), "p1<=p2"));
        blowup_cs.push(Constraint::new(Lin::v("p2").sub(&Lin::v("p3")), "p2<=p3"));
        blowup_cs.push(Constraint::new(Lin::v("p3").sub(&Lin::v("p0")), "p3<=p0"));
        blowup_cs.push(Constraint::strict(Lin::v("p0").sub(&Lin::v("p2")), "p0<p2"));

        match solve_with_max_rows(&blowup_cs, 50, false, &mut budget) {
            SolverVerdict::Refuted { steps } => {
                assert!(replay_refutation(&blowup_cs, &steps, false));
                assert!(steps.iter().all(|s| !matches!(s, Step::Cut { .. })));
                let inputs = steps
                    .iter()
                    .filter(|s| matches!(s, Step::Input { .. }))
                    .count();
                assert!(inputs <= 4, "expected sparse Farkas support, got {inputs}");
            }
            other => panic!("expected Refuted via Tier-2 fallback, got {other:?}"),
        }

        // Verify a rational QGoal using strict cyclic face checks directly via unmodified gdp_wired_kernel::check_q_tree!
        let q_goal = QGoal {
            name: "strict_cyclic_face".to_string(),
            hyps: vec![
                qle(qv("p0"), qv("p1")),
                qle(qv("p1"), qv("p2")),
                qle(qv("p2"), qv("p3")),
                qle(qv("p3"), qv("p0")),
                qlt(qv("p0"), qv("p2")),
            ],
        };
        let rows = gdp_wired_kernel::q_leaf_rows(&q_goal, &gdp_wired_kernel::Path::new());
        match solve_facial_lp(&rows, &FacialLpOptions::default(), &mut budget) {
            FacialLpVerdict::Refuted { steps, .. } => {
                let tree = Tree::Leaf {
                    leaf: steps,
                    squares: None,
                    products: None,
                };
                assert!(gdp_wired_kernel::check_q_tree(&q_goal, &tree));
            }
            other => panic!("expected FacialLpVerdict::Refuted for q_goal, got {other:?}"),
        }
    }

    #[test]
    fn tier3_lll_reduction_dark_shadow_sheared_slab_and_frobenius() {
        let mut budget = WorkBudget::unlimited();

        // 1. Exact LLL reduces sheared unimodular 2D basis
        let b2 = vec![
            vec![BigInt::from(1i64), BigInt::from(1000i64)],
            vec![BigInt::from(1i64), BigInt::from(1001i64)],
        ];
        let (red2, _swaps) = lll_reduce(&b2, 500);
        assert_eq!(red2.len(), 2);
        for row in &red2 {
            let n2 = &(&row[0] * &row[0]) + &(&row[1] * &row[1]);
            assert_eq!(n2, BigInt::one());
        }

        // 2. Canonical dark shadow: 2x + 3y = 1 in [0, 1]^2 now REFUTED directly by solve()!
        let mut cs_dark = eq(
            &Lin::v("x").scale(2).add(&Lin::v("y").scale(3)),
            &Lin::k(1),
            Some("2x + 3y = 1"),
        );
        cs_dark.extend(nat(&["x", "y"]));
        cs_dark.push(le(&Lin::v("x"), &Lin::k(1), None));
        cs_dark.push(le(&Lin::v("y"), &Lin::k(1), None));
        match solve(&cs_dark, true, &mut budget) {
            SolverVerdict::Refuted { steps } => {
                assert!(replay_refutation(&cs_dark, &steps, true));
                assert!(steps.iter().any(|s| matches!(s, Step::Cut { .. })));
            }
            other => panic!("expected Refuted for 2x+3y=1 in [0,1]^2, got {other:?}"),
        }

        // 3. Dark-shadow SAT: 6x + 10y + 15z = 31, x,y,z >= 0
        let mut cs_sat = eq(
            &Lin::v("x")
                .scale(6)
                .add(&Lin::v("y").scale(10))
                .add(&Lin::v("z").scale(15)),
            &Lin::k(31),
            Some("6x + 10y + 15z = 31"),
        );
        cs_sat.extend(nat(&["x", "y", "z"]));
        match solve(&cs_sat, true, &mut budget) {
            SolverVerdict::Sat { witness, .. } => {
                assert!(replay_witness(&cs_sat, &witness));
            }
            other => panic!("expected Sat for 6x+10y+15z=31, got {other:?}"),
        }

        // 4. Twisted unimodularly-sheared thin slab U = [[5, 7], [2, 3]]: 1 <= 15x + 21y <= 2, 0 <= 2x + 3y <= 20
        let slab_cs = vec![
            Constraint::new(
                Lin::v("x").scale(15).add(&Lin::v("y").scale(21)).add(&Lin::k(-2)),
                "3(5x+7y)<=2",
            ),
            Constraint::new(
                Lin::v("x").scale(-15).add(&Lin::v("y").scale(-21)).add(&Lin::k(1)),
                "3(5x+7y)>=1",
            ),
            Constraint::new(
                Lin::v("x").scale(2).add(&Lin::v("y").scale(3)).add(&Lin::k(-20)),
                "2x+3y<=20",
            ),
            Constraint::new(
                Lin::v("x").scale(-2).add(&Lin::v("y").scale(-3)),
                "2x+3y>=0",
            ),
        ];
        let (thin, _, swaps) = find_thin_direction(&slab_cs, None, 2_000, &mut budget);
        let thin = thin.expect("thin direction on sheared slab");
        assert_eq!(thin.int_slices, BigInt::zero());
        assert_eq!(thin.direction.get("x").copied(), Some(5));
        assert_eq!(thin.direction.get("y").copied(), Some(7));
        match solve(&slab_cs, true, &mut budget) {
            SolverVerdict::Refuted { steps } => {
                assert!(replay_refutation(&slab_cs, &steps, true));
                println!(
                    "[Rust Bench Tier-3 Sheared Slab] lll_swaps={} steps={}",
                    swaps,
                    steps.len()
                );
            }
            other => panic!("expected Refuted on sheared slab, got {other:?}"),
        }

        // 5. 3D Frobenius coin problem g(6, 10, 15) = 29
        let mut frob3 = eq(
            &Lin::v("x")
                .scale(6)
                .add(&Lin::v("y").scale(10))
                .add(&Lin::v("z").scale(15)),
            &Lin::k(29),
            Some("6x+10y+15z=29"),
        );
        frob3.extend(nat(&["x", "y", "z"]));
        match solve_lll_branch(&frob3, &LllBranchOptions::default(), &mut budget) {
            LllBranchVerdict::Refuted { steps, stats } => {
                assert!(replay_refutation(&frob3, &steps, true));
                println!(
                    "[Rust Bench Tier-3 Frobenius3] flat Refuted steps={} cuts={} nodes={}",
                    steps.len(),
                    stats.cuts_emitted,
                    stats.branch_nodes
                );
            }
            LllBranchVerdict::SplitRefuted { tree, stats } => {
                assert!(check_lll_split_tree(&frob3, &tree));
                println!(
                    "[Rust Bench Tier-3 Frobenius3] SplitRefuted cuts={} nodes={}",
                    stats.cuts_emitted, stats.branch_nodes
                );
            }
            other => panic!("expected Frobenius3 refuted, got {other:?}"),
        }

        // 6. Sheared integer-empty diamond with capped cuts -> exercises LllSplitTree verification!
        let diamond_cs = vec![
            Constraint::new(
                Lin::v("x").scale(25).add(&Lin::v("y").scale(40)).add(&Lin::k(-7)),
                "d0",
            ),
            Constraint::new(
                Lin::v("x").scale(-25).add(&Lin::v("y").scale(-40)).add(&Lin::k(3)),
                "d1",
            ),
            Constraint::new(
                Lin::v("x").scale(5).add(&Lin::v("y").scale(10)).add(&Lin::k(-2)),
                "d2",
            ),
            Constraint::new(
                Lin::v("x").scale(-5).add(&Lin::v("y").scale(-10)).add(&Lin::k(-2)),
                "d3",
            ),
        ];
        let cap_opts = LllBranchOptions {
            max_cut_rounds: 1,
            max_branch_nodes: 32,
            max_depth: 8,
            max_opt_pivots: 2_000,
        };
        match solve_lll_branch(&diamond_cs, &cap_opts, &mut budget) {
            LllBranchVerdict::Refuted { steps, .. } => {
                assert!(replay_refutation(&diamond_cs, &steps, true));
            }
            LllBranchVerdict::SplitRefuted { tree, .. } => {
                assert!(check_lll_split_tree(&diamond_cs, &tree));
            }
            other => panic!("expected Refuted or SplitRefuted on sheared diamond, got {other:?}"),
        }
    }
}

//! Comprehensive integration tests for Track A (`authz`: Beyond-Cedar entity hierarchies &
//! stateful authorization) and Track B (`unsafe_safety`: Tier 1 proof-carrying `unsafe`
//! primitives + Tier 2 Stage-1 Rust `unsafe` safety obligation extractor).

use gdp_wired_gdp::{Brand, Proof, name2};
use gdp_wired_ir::{
    Env, Request, State, Term, Verdict, allowed, cpair, eval_c, eval_law, init_state, step_state,
};
use gdp_wired_kernel::scope;
use gdp_wired_workflows::authz::{
    EntityDag, EntitySchema, MutableHierarchyBuilder, PolicySpec, TreeError, TreeHierarchy,
    TreeIndex, always_allows_obligation, check_policy_obligation_at, disjointness_obligation,
    equivalence_obligation, never_allows_obligation, prove_machine_laws, prove_machine_steps,
    prove_qf_goal, subsumption_obligation, two_request_noninterference_obligation,
    verify_policy_obligation,
};
use gdp_wired_workflows::unsafe_safety::{
    CheckedSlice, HasSpace, InBounds, InitSlot, MiriReplayPlan, NonEmpty, RingBuffer,
    SafetySiteKind, SiteStatus, SliceInBounds, SlotInitialized, SlotPhase, check_rust_safety,
    check_rust_safety_with, extract_rust_safety_obligations, init_slot_machine,
    ring_buffer_machine, slice_bounds_machine,
};
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use std::mem::size_of;
use std::rc::Rc;

// =================================================================================================
// Track A Tests: TreeHierarchy, EntityDag, MutableHierarchyBuilder, PolicySpec
// =================================================================================================

#[test]
fn tree_hierarchy_euler_tour_matches_exact_graph_reachability_and_proves_axioms() {
    // Realistic multi-level Org -> Dept -> Team -> Project hierarchy (plus second root forest):
    //   Org1 (1)
    //   ├── DeptEng (2)
    //   │   ├── TeamCore (4)
    //   │   │   ├── ProjKernel (7)
    //   │   │   └── ProjSolver (8)
    //   │   └── TeamInfra (5)
    //   │       └── ProjCloud (9)
    //   └── DeptSales (3)
    //       └── ProjCrm (6)
    //   Org2 (10)
    //   └── ProjOther (11)
    let edges: Vec<(u64, u64)> = vec![
        (2, 1),
        (3, 1),
        (4, 2),
        (5, 2),
        (6, 3),
        (7, 4),
        (8, 4),
        (9, 5),
        (11, 10),
    ];
    let index = TreeIndex::from_edges(&edges).expect("valid forest must index cleanly");
    let tree = TreeHierarchy::default();

    // Compute ground-truth reflexive-transitive reachability directly from the parent edges.
    let nodes = index.nodes();
    assert_eq!(nodes.len(), 11);
    let parent_map: BTreeMap<u64, u64> = edges.iter().copied().collect();
    let is_graph_ancestor = |child: u64, ancestor: u64| -> bool {
        let mut cur = child;
        loop {
            if cur == ancestor {
                return true;
            }
            match parent_map.get(&cur) {
                Some(&p) => cur = p,
                None => return false,
            }
        }
    };

    // Build a Machine declaring `enter` & `exit` and verify `eval_c` on `in_tree` for ALL 11x11 pairs!
    let mut rb = gdp_wired_ir::RuleBuilder::new("tree_eval");
    tree.register_maps(&mut rb);
    let m = rb.build();
    let laws = tree.well_formed_laws();
    assert!(scope(&m, &laws).is_ok(), "tree well-formed laws must pass kernel scope");

    let st = index.to_state(&tree);
    let in_cond = tree.in_tree(Term::var("child"), Term::var("ancestor"));
    for &c in &nodes {
        for &a in &nodes {
            let expected = is_graph_ancestor(c, a);
            assert_eq!(index.is_descendant(c, a), expected);
            let env = Env::from([("child".to_string(), c), ("ancestor".to_string(), a)]);
            let got = eval_c(&in_cond.0, &env, &st, &m).unwrap();
            assert_eq!(
                got, expected,
                "Euler-tour in_tree({c}, {a}) mismatch: got {got}, expected {expected}"
            );
        }
    }

    // Spot-check transitivity & disjoint branches explicitly.
    assert!(index.is_descendant(7, 4)); // ProjKernel -> TeamCore
    assert!(index.is_descendant(4, 2)); // TeamCore -> DeptEng
    assert!(index.is_descendant(7, 1)); // ProjKernel -> Org1 (3 hops!)
    assert!(!index.is_descendant(7, 5)); // ProjKernel NOT in TeamInfra
    assert!(!index.is_descendant(7, 3)); // ProjKernel NOT in DeptSales
    assert!(!index.is_descendant(7, 10)); // ProjKernel NOT in Org2
    assert!(!index.is_descendant(1, 7)); // Org1 NOT in ProjKernel

    // Well-formedness and laminar interval laws hold on the Euler-tour state!
    for law in &laws {
        assert!(
            eval_law(law, &Env::new(), &st, &m).unwrap(),
            "law `{}` must hold on TreeIndex state",
            law.name
        );
    }

    // Zero-quantifier kernel proofs of reflexivity & transitivity!
    let refl = prove_qf_goal(&tree.reflexivity_goal());
    assert!(refl.proven && refl.checked, "tree reflexivity must be kernel-proven: {refl:?}");
    let trans = prove_qf_goal(&tree.transitivity_goal());
    assert!(trans.proven && trans.checked, "tree transitivity must be kernel-proven: {trans:?}");

    // TreeIndex rejects DAG diamond (multiple parents) and cycles!
    let diamond = vec![(3, 1), (3, 2)];
    assert!(matches!(
        TreeIndex::from_edges(&diamond),
        Err(TreeError::MultipleParents { child: 3, .. })
    ));
    let cycle = vec![(1, 2), (2, 3), (3, 1)];
    assert!(matches!(
        TreeIndex::from_edges(&cycle),
        Err(TreeError::CycleDetected { .. })
    ));
    let self_loop = vec![(4, 4)];
    assert!(matches!(
        TreeIndex::from_edges(&self_loop),
        Err(TreeError::CycleDetected { node: 4 })
    ));
}

#[test]
fn entity_dag_axioms_schema_and_diamond_reachability() {
    // Cedar-style schema: User -> Team -> Org, Project -> Org.
    let schema = EntitySchema::new(["User", "Team", "Org", "Project"])
        .allow_parent("User", "Team")
        .allow_parent("Team", "Org")
        .allow_parent("Project", "Org");

    let user_ty = schema.type_id("User").unwrap();
    let team_ty = schema.type_id("Team").unwrap();
    let org_ty = schema.type_id("Org").unwrap();
    let proj_ty = schema.type_id("Project").unwrap();

    assert!(schema.is_parent_allowed("User", "Team"));
    assert!(!schema.is_parent_allowed("Org", "User"));
    assert_eq!(
        schema.reachable_ancestor_type_ids("User"),
        BTreeSet::from([user_ty, team_ty, org_ty])
    );
    assert_eq!(
        schema.reachable_ancestor_type_ids("Project"),
        BTreeSet::from([proj_ty, org_ty])
    );

    let dag = EntityDag::default()
        .with_antisymmetry(true)
        .with_schema("entity_type", schema);

    let mut rb = gdp_wired_ir::RuleBuilder::new("cedar_dag");
    dag.register_maps(&mut rb);
    let m = rb.build();
    let laws = dag.axiom_laws();
    assert!(
        scope(&m, &laws).is_ok(),
        "EntityDag EPR axiom laws must pass kernel scope: {:?}",
        scope(&m, &laws)
    );

    // Diamond DAG: alice(1:User) -> team_a(2:Team) & team_b(3:Team); both -> org(4:Org); proj(5:Project) -> org(4).
    let entities = [1u64, 2, 3, 4, 5];
    let mut st = State::default();
    dag.populate_dag_state(&mut st, &entities, &[(1, 2), (1, 3), (2, 4), (3, 4), (5, 4)]);
    st.maps.insert(
        "entity_type".into(),
        BTreeMap::from([
            (1, user_ty),
            (2, team_ty),
            (3, team_ty),
            (4, org_ty),
            (5, proj_ty),
        ]),
    );
    st.defaults.insert("entity_type".into(), org_ty);

    // Check diamond transitive membership: alice(1) in org(4) via both teams!
    let check_in = |c: u64, a: u64| {
        let cond = dag.in_dag(Term::konst(c), Term::konst(a));
        eval_c(&cond.0, &Env::new(), &st, &m).unwrap()
    };
    assert!(check_in(1, 1));
    assert!(check_in(1, 2));
    assert!(check_in(1, 3));
    assert!(check_in(1, 4));
    assert!(check_in(5, 4));
    assert!(!check_in(1, 5));
    assert!(!check_in(4, 1));
    assert!(!check_in(2, 3));

    // Verify all EPR axiom laws (boolean, reflexivity, transitivity, antisymmetry, schema) on concrete pairs.
    assert!(eval_law(&dag.boolean_law(), &Env::new(), &st, &m).unwrap());
    let refl_law = dag.reflexivity_law();
    for &e in &entities {
        assert!(
            eval_c(&refl_law.holds, &Env::from([("x".to_string(), e)]), &st, &m).unwrap(),
            "reflexivity must hold for entity {e}"
        );
    }
    assert!(eval_law(&dag.transitivity_law(), &Env::new(), &st, &m).unwrap());
    assert!(eval_law(&dag.antisymmetry_law(), &Env::new(), &st, &m).unwrap());
    for slaw in dag.schema_laws() {
        assert!(
            eval_law(&slaw, &Env::new(), &st, &m).unwrap(),
            "schema law `{}` must hold on well-typed diamond DAG",
            slaw.name
        );
    }
}

#[test]
fn mutable_monotonic_dag_each_transitive_closure_and_quota() {
    let dag = EntityDag::default().with_antisymmetry(true);
    let spec = MutableHierarchyBuilder::monotonic_dag("mutable_dag_quota", dag.clone())
        .enforce_acyclic(true)
        .with_quota("budget", "cost")
        .build();

    // Must pass trusted kernel scoping with zero modifications to the kernel!
    assert!(
        scope(&spec.machine, &spec.laws).is_ok(),
        "monotonic DAG machine must pass kernel scope: {:?}",
        scope(&spec.machine, &spec.laws)
    );

    let (a, b, c, d) = (1u64, 2u64, 3u64, 4u64);
    let params = Env::from([("budget".to_string(), 100)]);
    let mut st = init_state(&spec.machine, &params).unwrap();
    dag.seed_state(&mut st, &[a, b, c, d], true);

    let is_in = |s: &State, x: u64, y: u64| -> bool {
        let k = cpair(x, y).unwrap();
        s.maps
            .get("in_rel")
            .and_then(|m| m.get(&k))
            .copied()
            .unwrap_or(0)
            == 1
    };

    // Initially only reflexive pairs hold.
    assert!(is_in(&st, a, a));
    assert!(!is_in(&st, a, b));
    assert!(!is_in(&st, a, c));

    // Spend before membership grant is denied!
    let spend_ac_30 = spec.spend_monotonic_request(a, c, 30);
    let (st_denied, flags_denied) = step_state(&spec.machine, &params, &st, &spend_ac_30).unwrap();
    assert_eq!(flags_denied.get("?spend_ok"), Some(&0));
    assert_eq!(st_denied.scalars["spent"], 0);
    st = st_denied;

    // Step 1: add_edge(A, B) -> in_rel[A, B] == 1.
    let (st1, flags1) = step_state(
        &spec.machine,
        &params,
        &st,
        &gdp_wired_workflows::authz::MutableHierarchySpec::add_edge_request(a, b),
    )
    .unwrap();
    assert_eq!(flags1.get("?add_edge"), Some(&1));
    assert!(is_in(&st1, a, b));
    assert!(!is_in(&st1, a, c));

    // Step 2: add_edge(B, C) -> in_rel[B, C] == 1 AND in_rel[A, C] == 1 AUTOMATICALLY via `Each`!
    let (st2, flags2) = step_state(
        &spec.machine,
        &params,
        &st1,
        &gdp_wired_workflows::authz::MutableHierarchySpec::add_edge_request(b, c),
    )
    .unwrap();
    assert_eq!(flags2.get("?add_edge"), Some(&1));
    assert!(is_in(&st2, a, b));
    assert!(is_in(&st2, b, c));
    assert!(
        is_in(&st2, a, c),
        "transitive closure `Each` update must set in_rel[A, C] == 1 automatically"
    );
    assert!(!is_in(&st2, c, a));

    // Step 3: add_edge(C, D) -> in_rel[A, D] == 1 and in_rel[B, D] == 1 automatically!
    let (st3, _) = step_state(
        &spec.machine,
        &params,
        &st2,
        &gdp_wired_workflows::authz::MutableHierarchySpec::add_edge_request(c, d),
    )
    .unwrap();
    assert!(is_in(&st3, a, d));
    assert!(is_in(&st3, b, d));
    assert!(is_in(&st3, c, d));

    // Step 4: Attempting cycle-creating add_edge(D, A) is rejected by the acyclicity guard!
    let (st4, flags4) = step_state(
        &spec.machine,
        &params,
        &st3,
        &gdp_wired_workflows::authz::MutableHierarchySpec::add_edge_request(d, a),
    )
    .unwrap();
    assert_eq!(flags4.get("?add_edge"), Some(&0));
    assert!(!is_in(&st4, d, a));

    // Step 5: Now A is transitively in C, so spend(A, C, 30) succeeds!
    let (st5, flags5) = step_state(&spec.machine, &params, &st4, &spend_ac_30).unwrap();
    assert_eq!(flags5.get("?spend_ok"), Some(&1));
    assert_eq!(st5.scalars["spent"], 30);

    // Spend exceeding remaining budget (30 + 80 = 110 > 100) is denied!
    let spend_ac_80 = spec.spend_monotonic_request(a, c, 80);
    let (st6, flags6) = step_state(&spec.machine, &params, &st5, &spend_ac_80).unwrap();
    assert_eq!(flags6.get("?spend_ok"), Some(&0));
    assert_eq!(st6.scalars["spent"], 30);

    // Every invariant law holds on the final state!
    for law in &spec.laws {
        assert!(
            eval_law(law, &params, &st6, &spec.machine).unwrap(),
            "law `{}` failed on final monotonic DAG state",
            law.name
        );
    }
}

#[test]
fn mutable_layered_hierarchy_grant_revoke_and_spend_quota() {
    // 4-layer hierarchy: User -> Team -> Dept -> Org (edge layers 0, 1, 2).
    let builder = MutableHierarchyBuilder::layered(
        "org_layered_spend",
        ["User", "Team", "Dept", "Org"],
    )
    .with_quota("budget", "cost");
    let not_member_cond = builder.not_in_layered(Term::konst(10), Term::konst(400));
    let spec = builder.build();

    assert!(
        scope(&spec.machine, &spec.laws).is_ok(),
        "layered DAG machine must pass kernel scope: {:?}",
        scope(&spec.machine, &spec.laws)
    );

    let (user, team1, team2, dept, org) = (10u64, 20u64, 21u64, 300u64, 400u64);
    let params = Env::from([("budget".to_string(), 100)]);
    let mut st = init_state(&spec.machine, &params).unwrap();

    // Before grant: universal non-membership holds and spend is denied!
    assert!(eval_c(&not_member_cond.0, &params, &st, &spec.machine).unwrap());
    let req_spend_40 = spec.spend_layered_request(user, org, &[team1, dept], 40);
    let (st_a, fl_a) = step_state(&spec.machine, &params, &st, &req_spend_40).unwrap();
    assert_eq!(fl_a.get("?spend_ok"), Some(&0));
    assert_eq!(st_a.scalars["spent"], 0);
    st = st_a;

    // Grant path: user -> team1 (layer 0), team1 -> dept (layer 1), dept -> org (layer 2).
    for req in [
        gdp_wired_workflows::authz::MutableHierarchySpec::grant_layer_request(0, user, team1),
        gdp_wired_workflows::authz::MutableHierarchySpec::grant_layer_request(1, team1, dept),
        gdp_wired_workflows::authz::MutableHierarchySpec::grant_layer_request(2, dept, org),
    ] {
        let (next, fl) = step_state(&spec.machine, &params, &st, &req).unwrap();
        assert_eq!(fl.get("?grant_edge"), Some(&1));
        st = next;
    }

    // Spend 40 via (team1, dept) succeeds!
    let (st_s1, fl_s1) = step_state(&spec.machine, &params, &st, &req_spend_40).unwrap();
    assert_eq!(fl_s1.get("?spend_ok"), Some(&1));
    assert_eq!(st_s1.scalars["spent"], 40);
    st = st_s1;

    // REVOKE user -> team1: further spend via (team1, dept) is IMMEDIATELY DENIED!
    let revoke_u_t1 =
        gdp_wired_workflows::authz::MutableHierarchySpec::revoke_layer_request(0, user, team1);
    let (st_rev, fl_rev) = step_state(&spec.machine, &params, &st, &revoke_u_t1).unwrap();
    assert_eq!(fl_rev.get("?revoke_edge"), Some(&1));
    st = st_rev;

    let req_spend_10 = spec.spend_layered_request(user, org, &[team1, dept], 10);
    let (st_denied, fl_denied) = step_state(&spec.machine, &params, &st, &req_spend_10).unwrap();
    assert_eq!(fl_denied.get("?spend_ok"), Some(&0));
    assert_eq!(st_denied.scalars["spent"], 40);
    st = st_denied;

    // Grant alternate path user -> team2 -> dept (dept -> org still active!):
    for req in [
        gdp_wired_workflows::authz::MutableHierarchySpec::grant_layer_request(0, user, team2),
        gdp_wired_workflows::authz::MutableHierarchySpec::grant_layer_request(1, team2, dept),
    ] {
        let (next, _) = step_state(&spec.machine, &params, &st, &req).unwrap();
        st = next;
    }
    // Old revoked witness (team1, dept) STILL denied, new witness (team2, dept) allowed!
    let (_, fl_old) = step_state(&spec.machine, &params, &st, &req_spend_10).unwrap();
    assert_eq!(fl_old.get("?spend_ok"), Some(&0));

    let req_spend_50_alt = spec.spend_layered_request(user, org, &[team2, dept], 50);
    let (st_s2, fl_s2) = step_state(&spec.machine, &params, &st, &req_spend_50_alt).unwrap();
    assert_eq!(fl_s2.get("?spend_ok"), Some(&1));
    assert_eq!(st_s2.scalars["spent"], 90);
    st = st_s2;

    // Revoking dept -> org breaks ALL paths into org immediately!
    let revoke_d_o =
        gdp_wired_workflows::authz::MutableHierarchySpec::revoke_layer_request(2, dept, org);
    let (st_rev_org, _) = step_state(&spec.machine, &params, &st, &revoke_d_o).unwrap();
    st = st_rev_org;

    let req_spend_5_alt = spec.spend_layered_request(user, org, &[team2, dept], 5);
    let (st_after_org_rev, fl_after_org_rev) =
        step_state(&spec.machine, &params, &st, &req_spend_5_alt).unwrap();
    assert_eq!(fl_after_org_rev.get("?spend_ok"), Some(&0));
    assert_eq!(st_after_org_rev.scalars["spent"], 90);

    for law in &spec.laws {
        assert!(eval_law(law, &params, &st_after_org_rev, &spec.machine).unwrap());
    }

    // Kernel-prove the quota invariant and both membership-enforcement step laws directly!
    let quota_law = spec
        .laws
        .iter()
        .find(|l| l.name == "quota_never_exceeded")
        .cloned()
        .unwrap();
    let kernel_v = prove_machine_steps(&spec.machine, &[quota_law], &spec.step_laws);
    assert!(
        kernel_v.proven && kernel_v.checked,
        "layered hierarchy quota & revocation step laws must be kernel-proven: {kernel_v:?}"
    );
}

#[test]
fn policy_spec_cedar_semantics_symcc_obligations_and_noninterference() {
    // 1. Cedar default-deny + forbid-overrides-permit semantics.
    let mut p_base = PolicySpec::new("doc_policy");
    let role = p_base.input("role"); // 0=guest, 1=staff, 2=admin
    let suspended = p_base.input("suspended"); // 0/1
    let level = p_base.input("level"); // 0..=3
    p_base.assume(role.at_most(2).and(suspended.at_most(1)).and(level.at_most(3)));
    p_base.permit("staff_or_admin", role.at_least(1).and(level.at_most(2)));
    p_base.permit("admin_top_secret", role.eq_to(2));
    p_base.forbid("suspended_users", suspended.eq_to(1));

    // Admin not suspended reading level 3 -> allowed.
    assert!(
        p_base
            .evaluate(
                &Env::new(),
                &State::default(),
                &Request::from_scalars([("role", 2), ("suspended", 0), ("level", 3)])
            )
            .unwrap()
    );
    // Admin suspended -> FORBID overrides PERMIT -> denied!
    assert!(
        !p_base
            .evaluate(
                &Env::new(),
                &State::default(),
                &Request::from_scalars([("role", 2), ("suspended", 1), ("level", 0)])
            )
            .unwrap()
    );
    // Guest not suspended -> no permit matches -> default-deny!
    assert!(
        !p_base
            .evaluate(
                &Env::new(),
                &State::default(),
                &Request::from_scalars([("role", 0), ("suspended", 0), ("level", 0)])
            )
            .unwrap()
    );

    // 2. always_allows & never_allows obligations (kernel-verified!).
    let mut p_always = PolicySpec::new("always_allow_all");
    let x = p_always.input("x");
    p_always.permit("any_x", x.at_least(0));
    let aa_ob = always_allows_obligation(&p_always);
    assert!(scope(&aa_ob.0, std::slice::from_ref(&aa_ob.1)).is_ok());
    let aa_verdict = verify_policy_obligation(&aa_ob, prove_machine_laws);
    assert!(aa_verdict.proven && aa_verdict.checked, "always_allows must prove: {aa_verdict:?}");

    let aa_fail = verify_policy_obligation(&always_allows_obligation(&p_base), prove_machine_laws);
    assert!(!aa_fail.proven && aa_fail.stuck.as_deref() == Some("sat"));

    let mut p_never = PolicySpec::new("blanket_forbid");
    let r = p_never.input("role");
    p_never.permit("allow_admin", r.eq_to(2));
    p_never.forbid("forbid_all", r.at_least(0));
    let na_ob = never_allows_obligation(&p_never);
    assert!(scope(&na_ob.0, std::slice::from_ref(&na_ob.1)).is_ok());
    let na_verdict = verify_policy_obligation(&na_ob, prove_machine_laws);
    assert!(na_verdict.proven && na_verdict.checked, "never_allows must prove: {na_verdict:?}");

    // 3. Subsumption over TreeHierarchy (0-quantifier kernel proof of hierarchical implication!).
    let tree = TreeHierarchy::default();
    let mut p_proj = PolicySpec::new("permit_project_descendants");
    p_proj.with_tree_hierarchy(&tree);
    let res = p_proj.input("res");
    let proj = p_proj.param("proj");
    let org = p_proj.param("org");
    // Assume `proj` is inside `org` in the Euler-tour tree!
    p_proj.assume(tree.in_tree(&proj, &org));
    p_proj.permit("in_project", tree.in_tree(&res, &proj));

    let mut p_org = PolicySpec::new("permit_org_descendants");
    p_org.with_tree_hierarchy(&tree);
    let res2 = p_org.input("res");
    let org2 = p_org.param("org");
    p_org.permit("in_org", tree.in_tree(&res2, &org2));

    let sub_ob = subsumption_obligation(&p_proj, &p_org);
    assert!(scope(&sub_ob.0, std::slice::from_ref(&sub_ob.1)).is_ok());
    let sub_verdict = verify_policy_obligation(&sub_ob, prove_machine_laws);
    assert!(
        sub_verdict.proven && sub_verdict.checked,
        "project policy must be kernel-proven subsumed by org policy: {sub_verdict:?}"
    );
    // Reverse subsumption (org => project) MUST FAIL!
    let rev_sub_verdict =
        verify_policy_obligation(&subsumption_obligation(&p_org, &p_proj), prove_machine_laws);
    assert!(!rev_sub_verdict.proven && rev_sub_verdict.stuck.as_deref() == Some("sat"));

    // 4. Equivalence (two refactored policy sets expressing the same rule!).
    let mut p_v1 = PolicySpec::new("v1");
    let role1 = p_v1.input("role");
    let locked1 = p_v1.input("locked");
    p_v1.assume(role1.at_most(2).and(locked1.at_most(1)));
    p_v1.permit("non_guest", role1.at_least(1));
    p_v1.forbid("locked_out", locked1.eq_to(1));

    let mut p_v2 = PolicySpec::new("v2");
    let role2 = p_v2.input("role");
    let locked2 = p_v2.input("locked");
    p_v2.assume(role2.at_most(2).and(locked2.at_most(1)));
    p_v2.permit("staff_unlocked", role2.eq_to(1).and(locked2.eq_to(0)));
    p_v2.permit("admin_unlocked", role2.eq_to(2).and(locked2.eq_to(0)));

    let eq_ob = equivalence_obligation(&p_v1, &p_v2);
    assert!(scope(&eq_ob.0, std::slice::from_ref(&eq_ob.1)).is_ok());
    let eq_verdict = verify_policy_obligation(&eq_ob, prove_machine_laws);
    assert!(eq_verdict.proven && eq_verdict.checked, "v1 and v2 must be kernel-proven equivalent: {eq_verdict:?}");

    // 5. Disjointness (guest-only vs admin-only policies).
    let mut p_guest = PolicySpec::new("guest_only");
    let rg = p_guest.input("role");
    p_guest.permit("is_guest", rg.eq_to(0));

    let mut p_admin = PolicySpec::new("admin_only");
    let ra = p_admin.input("role");
    p_admin.permit("is_admin", ra.eq_to(2));

    let disj_ob = disjointness_obligation(&p_guest, &p_admin);
    assert!(scope(&disj_ob.0, std::slice::from_ref(&disj_ob.1)).is_ok());
    let disj_verdict = verify_policy_obligation(&disj_ob, prove_machine_laws);
    assert!(disj_verdict.proven && disj_verdict.checked, "guest & admin must be disjoint: {disj_verdict:?}");

    // Non-disjoint pair (p_v1 and p_admin overlap when role=2, locked=0) MUST fail!
    let not_disj = verify_policy_obligation(&disjointness_obligation(&p_v1, &p_admin), prove_machine_laws);
    assert!(!not_disj.proven && not_disj.stuck.as_deref() == Some("sat"));

    // 6. Beyond-Cedar Two-Request Noninterference!
    // (a) Leaky policy: depends on secret `audit_flag` -> MUST FAIL!
    let mut p_leaky = PolicySpec::new("leaky");
    let role_l = p_leaky.input("role");
    let secret_l = p_leaky.input("secret");
    p_leaky.assume(role_l.at_most(2).and(secret_l.at_most(1)));
    p_leaky.permit("role_and_secret", role_l.eq_to(1).and(secret_l.eq_to(1)));

    let ni_leaky = two_request_noninterference_obligation(&p_leaky, &["role"]);
    assert!(scope(&ni_leaky.0, std::slice::from_ref(&ni_leaky.1)).is_ok());
    let ni_leaky_v = verify_policy_obligation(&ni_leaky, prove_machine_laws);
    assert!(!ni_leaky_v.proven && ni_leaky_v.stuck.as_deref() == Some("sat"));

    // Concrete attack pair: same public `role = 1`, different `secret` (0 vs 1) breaks `ok == 1`!
    let attack_req = Request::from_scalars([
        ("role_1", 1),
        ("role_2", 1),
        ("secret_1", 0),
        ("secret_2", 1),
    ]);
    assert!(allowed(&ni_leaky.0, &Env::new(), &init_state(&ni_leaky.0, &Env::new()).unwrap(), &attack_req).unwrap());
    assert!(!check_policy_obligation_at(&ni_leaky, &Env::new(), None, &attack_req).unwrap());

    // Mismatched public inputs (`role_1 != role_2`) are rejected by `assume`!
    let bad_pub_req = Request::from_scalars([
        ("role_1", 0),
        ("role_2", 1),
        ("secret_1", 0),
        ("secret_2", 0),
    ]);
    assert!(!allowed(&ni_leaky.0, &Env::new(), &init_state(&ni_leaky.0, &Env::new()).unwrap(), &bad_pub_req).unwrap());

    // (b) Noninterfering policy: secret branch is masked by a forbid -> KERNEL-PROVEN!
    let mut p_safe = PolicySpec::new("safe_masked");
    let role_s = p_safe.input("role");
    let secret_s = p_safe.input("secret");
    p_safe.assume(role_s.at_most(2).and(secret_s.at_most(1)));
    p_safe.permit("public_admin", role_s.eq_to(2));
    p_safe.permit("secret_staff", role_s.eq_to(1).and(secret_s.eq_to(1)));
    p_safe.forbid("block_all_staff", role_s.eq_to(1));

    let ni_safe = two_request_noninterference_obligation(&p_safe, &["role"]);
    let ni_safe_v = verify_policy_obligation(&ni_safe, prove_machine_laws);
    assert!(
        ni_safe_v.proven && ni_safe_v.checked,
        "masked policy must be kernel-proven noninterfering: {ni_safe_v:?}"
    );

    // (c) Noninterference combined with TreeHierarchy: resource containment depends only on
    // public `(res, org)` and never leaks secret `audit_token` -> KERNEL-PROVEN!
    let mut p_tree_ni = PolicySpec::new("tree_noninterfering");
    p_tree_ni.with_tree_hierarchy(&tree);
    let r_ni = p_tree_ni.input("res");
    let o_ni = p_tree_ni.input("org");
    let _secret_tok = p_tree_ni.input("audit_token");
    p_tree_ni.permit("in_org", tree.in_tree(r_ni, o_ni));
    let tree_ni_ob = two_request_noninterference_obligation(&p_tree_ni, &["res", "org"]);
    let tree_ni_v = verify_policy_obligation(&tree_ni_ob, prove_machine_laws);
    assert!(
        tree_ni_v.proven && tree_ni_v.checked,
        "tree-hierarchy noninterference must be kernel-proven: {tree_ni_v:?}"
    );
}

// =================================================================================================
// Track B Tier 1 Tests: RingBuffer<T>, CheckedSlice<'a, T>, InitSlot<T>
// =================================================================================================

struct DropCounter {
    id: usize,
    drops: Rc<Cell<usize>>,
}

impl DropCounter {
    fn new(id: usize, drops: &Rc<Cell<usize>>) -> Self {
        Self {
            id,
            drops: Rc::clone(drops),
        }
    }
}

impl Drop for DropCounter {
    fn drop(&mut self) {
        self.drops.set(self.drops.get() + 1);
    }
}

#[test]
fn tier1_zero_sized_proof_tokens_and_kernel_verified_machines() {
    assert_eq!(size_of::<Proof<InBounds, (Brand<'_>, Brand<'_>)>>(), 0);
    assert_eq!(size_of::<Proof<HasSpace, Brand<'_>>>(), 0);
    assert_eq!(size_of::<Proof<NonEmpty, Brand<'_>>>(), 0);
    assert_eq!(size_of::<Proof<SliceInBounds, (Brand<'_>, Brand<'_>)>>(), 0);
    assert_eq!(size_of::<Proof<SlotInitialized, Brand<'_>>>(), 0);

    // Independently prove all three Tier-1 machines via gdp-wired-kernel!
    let (rb_m, rb_laws) = ring_buffer_machine();
    let rb_v = prove_machine_laws(&rb_m, &rb_laws);
    assert!(rb_v.proven && rb_v.checked, "ring_buffer_machine must be kernel-proven: {rb_v:?}");

    let (sl_m, sl_laws, sl_steps) = slice_bounds_machine();
    let sl_v = prove_machine_steps(&sl_m, &sl_laws, &sl_steps);
    assert!(sl_v.proven && sl_v.checked, "slice_bounds_machine must be kernel-proven: {sl_v:?}");

    let (is_m, is_laws, is_steps) = init_slot_machine();
    let is_v = prove_machine_steps(&is_m, &is_laws, &is_steps);
    assert!(is_v.proven && is_v.checked, "init_slot_machine must be kernel-proven: {is_v:?}");
}

#[test]
fn ring_buffer_wraparound_1000_ops_and_exact_drop_counting() {
    // Precondition cap >= 1 refuses cap == 0.
    assert!(RingBuffer::<u64>::try_new(0).is_err());

    // 1. Wraparound stress test: 1,200 mixed push/pop ops on odd capacity 7 vs VecDeque oracle.
    let mut ring = RingBuffer::<usize>::new(7);
    let mut oracle = std::collections::VecDeque::new();
    assert_eq!(ring.capacity(), 7);
    assert!(ring.is_empty());
    assert!(!ring.is_full());
    assert_eq!(ring.pop(), None);

    let mut next_val = 0usize;
    let mut state: u32 = 0x5eed_cafe;
    for _step in 0..1_200 {
        state = state.wrapping_mul(1_103_515_245).wrapping_add(12_345);
        let do_push = (state >> 16).is_multiple_of(2);
        if do_push {
            let v = next_val;
            next_val += 1;
            if oracle.len() < 7 {
                assert_eq!(ring.push(v), Ok(()));
                oracle.push_back(v);
            } else {
                assert!(ring.is_full());
                assert_eq!(ring.push(v), Err(v));
            }
        } else {
            assert_eq!(ring.peek(), oracle.front());
            assert_eq!(ring.pop(), oracle.pop_front());
        }
        assert_eq!(ring.len(), oracle.len());
        assert_eq!(ring.is_empty(), oracle.is_empty());
        assert_eq!(ring.is_full(), oracle.len() == 7);
    }

    // Drain remaining and check exact FIFO order.
    while let Some(expected) = oracle.pop_front() {
        assert_eq!(ring.pop(), Some(expected));
    }
    assert!(ring.is_empty());
    assert_eq!(ring.pop(), None);

    // 2. Exact Drop counting across wraparound and partial-full drop!
    let drops = Rc::new(Cell::new(0usize));
    let mut created = 0usize;
    {
        let mut r = RingBuffer::new(5);
        // Push 5 items (indices 0..5).
        for i in 0..5 {
            created += 1;
            assert!(r.push(DropCounter::new(i, &drops)).is_ok());
        }
        // Full rejection returns Err(val), which drops immediately when discarded.
        created += 1;
        let rejected = r.push(DropCounter::new(99, &drops)).err().unwrap();
        assert_eq!(rejected.id, 99);
        drop(rejected);
        assert_eq!(drops.get(), 1);

        // Pop 3 items (head wraps to 3), dropping them.
        for expected_id in 0..3 {
            let popped = r.pop().unwrap();
            assert_eq!(popped.id, expected_id);
        }
        assert_eq!(drops.get(), 4);

        // Push 2 more items (wrapping tail from 0 -> 2; live slots are now [3, 4, 0, 1]!).
        for i in 10..12 {
            created += 1;
            assert!(r.push(DropCounter::new(i, &drops)).is_ok());
        }
        assert_eq!(r.len(), 4);
        assert_eq!(r.peek().unwrap().id, 3);
        // Drop `r` while 4 items remain wrapped across the end of the buffer!
    }
    assert_eq!(
        drops.get(),
        created,
        "every created DropCounter must drop exactly once (no leaks, no double-drop)"
    );
}

#[test]
fn checked_slice_zero_cost_proof_access_and_soundness() {
    let data = [10u32, 20, 30, 40, 50];
    let checked = CheckedSlice::new(&data);
    assert_eq!(checked.len(), 5);
    assert!(!checked.is_empty());

    // Direct proof-carrying `unsafe_get_unchecked` through `name2`.
    for (idx, &expected) in data.iter().enumerate() {
        let got = name2(checked.as_slice(), idx, |s_named, i_named| {
            let proof: Proof<SliceInBounds, (Brand<'_>, Brand<'_>)> =
                checked.check(&s_named, &i_named).expect("in-bounds index must mint proof");
            *CheckedSlice::unsafe_get_unchecked(s_named, i_named, proof)
        });
        assert_eq!(got, expected);
        assert_eq!(checked.get(idx), Some(&expected));
    }

    // Out-of-bounds indices fail closed (`None`).
    assert_eq!(checked.get(5), None);
    assert_eq!(checked.get(999), None);

    // Soundness: attempting to mint a proof for a SHORTER slice using a guard for a longer slice fails closed!
    let shorter = [1u32, 2];
    name2(shorter.as_slice(), 3usize, |short_n, idx_n| {
        assert!(
            checked.check(&short_n, &idx_n).is_none(),
            "CheckedSlice must refuse mismatched shorter slice length"
        );
    });

    // Empty slice never mints a proof for index 0.
    let empty: [u32; 0] = [];
    let checked_empty = CheckedSlice::new(&empty);
    assert!(checked_empty.is_empty());
    assert_eq!(checked_empty.get(0), None);
}

#[test]
fn init_slot_lifecycle_no_double_init_no_read_before_init_no_double_drop() {
    let drops = Rc::new(Cell::new(0usize));

    // Lifecycle 1: explicit Uninit -> Init -> Read -> Drop -> post-Drop refusals.
    {
        let mut slot: InitSlot<DropCounter> = InitSlot::new();
        assert_eq!(slot.phase(), SlotPhase::Uninit);
        assert!(!slot.is_init());
        assert!(slot.get().is_none());
        assert!(slot.peek().is_none());
        assert!(!slot.drop_in_place());
        assert!(slot.take().is_none());

        // Initialize once.
        assert!(slot.init(DropCounter::new(42, &drops)).is_ok());
        assert_eq!(slot.phase(), SlotPhase::Init);
        assert!(slot.is_init());
        assert_eq!(slot.peek().unwrap().id, 42);
        assert_eq!(slot.get().unwrap().id, 42);
        let with_p = slot.with_proof(|val, proof| {
            assert_eq!(size_of_val(&proof), 0);
            val.id
        });
        assert_eq!(with_p, Some(42));

        // Double-init is refused and returns the rejected value without overwriting slot!
        let rejected = slot.init(DropCounter::new(99, &drops)).err().unwrap();
        assert_eq!(rejected.id, 99);
        assert_eq!(slot.peek().unwrap().id, 42);
        drop(rejected);
        assert_eq!(drops.get(), 1); // only `rejected` dropped

        // Explicit drop transitions Init -> Dropped and drops id=42 exactly once.
        assert!(slot.drop_in_place());
        assert_eq!(slot.phase(), SlotPhase::Dropped);
        assert_eq!(drops.get(), 2);

        // Post-drop: no double-drop, no read, no re-init!
        assert!(!slot.drop_in_place());
        assert!(slot.get().is_none());
        assert!(slot.peek().is_none());
        assert!(slot.take().is_none());
        let rejected2 = slot.init(DropCounter::new(100, &drops)).err().unwrap();
        drop(rejected2);
        assert_eq!(drops.get(), 3);
    }
    // Dropping `slot` in `Dropped` state MUST NOT double-drop!
    assert_eq!(drops.get(), 3);

    // Lifecycle 2: `Drop` on an `Init` slot drops the inner value automatically.
    {
        let mut slot = InitSlot::new();
        assert!(slot.init(DropCounter::new(7, &drops)).is_ok());
    }
    assert_eq!(drops.get(), 4);

    // Lifecycle 3: `take()` moves the value out and transitions to `Dropped`.
    {
        let mut slot = InitSlot::new();
        assert!(slot.init(DropCounter::new(8, &drops)).is_ok());
        let moved = slot.take().unwrap();
        assert_eq!(moved.id, 8);
        assert_eq!(slot.phase(), SlotPhase::Dropped);
        assert_eq!(drops.get(), 4); // not yet dropped
        drop(moved);
        assert_eq!(drops.get(), 5);
    }
    assert_eq!(drops.get(), 5); // no double-drop on `slot` drop!
}

// =================================================================================================
// Track B Tier 2 Tests: Stage-1 Rust `unsafe` Safety Obligation Extractor (`syn 2`)
// =================================================================================================

#[test]
fn extract_and_prove_guarded_get_unchecked_and_refute_unguarded_and_mutated() {
    let safe_src = r#"
        pub fn guarded_read(arr: &[u32], i: usize) -> u32 {
            if i < arr.len() {
                unsafe { *arr.get_unchecked(i) }
            } else {
                0
            }
        }

        pub fn early_return_read(arr: &[u32], i: usize) -> u32 {
            if i >= arr.len() {
                return 0;
            }
            unsafe { *arr.get_unchecked(i) }
        }

        pub fn loop_sum(arr: &[u32]) -> u32 {
            let mut acc = 0u32;
            for i in 0..arr.len() {
                acc = acc.wrapping_add(unsafe { *arr.get_unchecked(i) });
            }
            acc
        }
    "#;

    let report = check_rust_safety(safe_src);
    assert!(report.refusals.is_empty(), "unexpected refusals: {:?}", report.refusals);
    assert!(!report.assumptions.is_empty());
    assert_eq!(report.functions_analyzed.len(), 3);
    assert_eq!(report.results.len(), 3);
    assert!(report.all_proven, "all 3 guarded get_unchecked sites must be proven: {report:?}");
    for r in &report.results {
        assert_eq!(r.site.kind, SafetySiteKind::SliceGetUnchecked);
        assert_eq!(r.status, SiteStatus::Proven);
        assert!(r.site.span_line >= 1);
    }

    // Unguarded `get_unchecked` -> BROKEN with concrete witness + MiriReplayPlan!
    let unsafe_src = r#"
        pub fn unguarded_read(arr: &[u32], i: usize) -> u32 {
            unsafe { *arr.get_unchecked(i) }
        }
    "#;
    let bad_report = check_rust_safety(unsafe_src);
    assert!(!bad_report.all_proven);
    assert_eq!(bad_report.results.len(), 1);
    assert_eq!(bad_report.results[0].site.kind, SafetySiteKind::SliceGetUnchecked);
    assert_eq!(bad_report.results[0].status, SiteStatus::Broken);
    let plan: &MiriReplayPlan = bad_report.results[0]
        .miri_plan
        .as_ref()
        .expect("broken site must include a MiriReplayPlan");
    assert!(plan.command.iter().any(|c| c == "miri"));
    assert!(plan.harness_source.contains("unguarded_read"));

    // SSA soundness: mutating `i` after `if i < arr.len()` MUST be caught as BROKEN!
    let mutated_src = r#"
        pub fn mutated_after_check(arr: &[u32], mut i: usize) -> u32 {
            if i < arr.len() {
                i = i + 1;
                unsafe { *arr.get_unchecked(i) }
            } else {
                0
            }
        }
    "#;
    let mut_report = check_rust_safety(mutated_src);
    assert!(!mut_report.all_proven);
    assert_eq!(mut_report.results[0].status, SiteStatus::Broken);
}

#[test]
fn extract_and_check_unchecked_arithmetic_div_zero_signed_overflow_and_unreachable() {
    let src = r#"
        pub fn safe_unchecked_add(a: u8, b: u8) -> u8 {
            if a <= 100 && b <= 100 {
                unsafe { a.unchecked_add(b) }
            } else {
                0
            }
        }

        pub fn broken_unchecked_add(a: u8, b: u8) -> u8 {
            if a <= 200 && b <= 200 {
                unsafe { a.unchecked_add(b) }
            } else {
                0
            }
        }

        pub fn safe_div(x: u32, d: u32) -> u32 {
            if d != 0 {
                x / d
            } else {
                0
            }
        }

        pub fn broken_div(x: u32, d: u32) -> u32 {
            x / d
        }

        pub fn safe_signed_add(a: i8, b: i8) -> i8 {
            if a >= 0 && a <= 50 && b >= 0 && b <= 50 {
                a + b
            } else {
                0
            }
        }

        pub fn broken_signed_add(a: i8, b: i8) -> i8 {
            a + b
        }

        pub fn safe_unreachable(x: u32) -> u32 {
            if x < 10 {
                1
            } else if x >= 10 {
                2
            } else {
                unsafe { std::hint::unreachable_unchecked() }
            }
        }
    "#;

    let report = check_rust_safety(src);
    assert!(report.refusals.is_empty(), "unexpected refusals: {:?}", report.refusals);
    assert!(!report.all_proven); // 3 intentionally broken functions!

    let by_fn = |name: &str| {
        report
            .results
            .iter()
            .find(|r| r.site.function == name)
            .unwrap_or_else(|| panic!("missing site for `{name}`"))
    };

    assert_eq!(
        by_fn("safe_unchecked_add").site.kind,
        SafetySiteKind::UncheckedArithmetic { op: "add".into() }
    );
    assert_eq!(by_fn("safe_unchecked_add").status, SiteStatus::Proven);

    assert_eq!(
        by_fn("broken_unchecked_add").site.kind,
        SafetySiteKind::UncheckedArithmetic { op: "add".into() }
    );
    assert_eq!(by_fn("broken_unchecked_add").status, SiteStatus::Broken);

    assert_eq!(by_fn("safe_div").site.kind, SafetySiteKind::DivOrRemByZero);
    assert_eq!(by_fn("safe_div").status, SiteStatus::Proven);

    assert_eq!(by_fn("broken_div").site.kind, SafetySiteKind::DivOrRemByZero);
    assert_eq!(by_fn("broken_div").status, SiteStatus::Broken);
    let div_wit = &by_fn("broken_div").miri_plan.as_ref().unwrap().counterexample;
    assert_eq!(div_wit.get("d"), Some(&0));

    assert_eq!(
        by_fn("safe_signed_add").site.kind,
        SafetySiteKind::SignedOverflow {
            op: "add".into(),
            width: 8
        }
    );
    assert_eq!(by_fn("safe_signed_add").status, SiteStatus::Proven);

    assert_eq!(
        by_fn("broken_signed_add").site.kind,
        SafetySiteKind::SignedOverflow {
            op: "add".into(),
            width: 8
        }
    );
    assert_eq!(by_fn("broken_signed_add").status, SiteStatus::Broken);

    assert_eq!(
        by_fn("safe_unreachable").site.kind,
        SafetySiteKind::UnreachableUnchecked
    );
    assert_eq!(by_fn("safe_unreachable").status, SiteStatus::Proven);
}

#[test]
fn extract_local_len_alias_assert_refinement_usize_arith_unchecked_index_and_impl_methods() {
    let src = r#"
        pub struct FastReader;

        impl FastReader {
            pub fn alias_len_read(&self, arr: &[u64], i: usize) -> u64 {
                let n = arr.len();
                if i < n {
                    unsafe { *arr.get_unchecked(i) }
                } else {
                    0
                }
            }

            pub fn assert_guarded_index(&self, arr: &[u64], i: usize) -> u64 {
                assert!(i < arr.len());
                arr[i]
            }
        }

        pub fn safe_usize_add_and_sub(a: usize, b: usize) -> usize {
            if a <= 100 && b <= 100 {
                let s = unsafe { a.unchecked_add(b) };
                if s >= b {
                    unsafe { s.unchecked_sub(b) }
                } else {
                    0
                }
            } else {
                0
            }
        }
    "#;

    let report = check_rust_safety(src);
    assert!(report.refusals.is_empty(), "unexpected refusals: {:?}", report.refusals);
    assert!(report.all_proven, "all sites must be kernel-proven: {report:?}");
    assert_eq!(
        report.functions_analyzed,
        vec![
            "FastReader::alias_len_read",
            "FastReader::assert_guarded_index",
            "safe_usize_add_and_sub",
        ]
    );
    assert!(
        report
            .results
            .iter()
            .any(|r| r.site.kind == SafetySiteKind::UncheckedIndex && r.status == SiteStatus::Proven)
    );
    assert!(report.results.iter().any(|r| {
        r.site.kind == SafetySiteKind::UncheckedArithmetic { op: "sub".into() }
            && r.status == SiteStatus::Proven
    }));
}

#[test]
fn extract_refuses_raw_pointer_deref_transmute_asm_and_ffi_fail_closed() {
    // 1. Raw pointer dereference
    let ptr_src = r#"
        pub unsafe fn deref_raw(p: *const u32) -> u32 {
            unsafe { *p }
        }
    "#;
    let ptr_ext = extract_rust_safety_obligations(ptr_src);
    assert!(
        !ptr_ext.refusals.is_empty(),
        "raw pointer parameter and deref must be refused"
    );
    assert!(ptr_ext.refusals.iter().any(|r| r.contains("raw pointer")));
    assert!(!check_rust_safety(ptr_src).all_proven);

    // 2. `std::mem::transmute`
    let transmute_src = r#"
        pub fn pun(x: u32) -> f32 {
            unsafe { std::mem::transmute(x) }
        }
    "#;
    let transmute_ext = extract_rust_safety_obligations(transmute_src);
    assert!(transmute_ext.refusals.iter().any(|r| r.contains("transmute")));
    assert!(!check_rust_safety(transmute_src).all_proven);

    // 3. Inline `asm!`
    let asm_src = r#"
        pub fn nop() {
            unsafe { core::arch::asm!("nop"); }
        }
    "#;
    let asm_ext = extract_rust_safety_obligations(asm_src);
    assert!(asm_ext.refusals.iter().any(|r| r.contains("asm!")));
    assert!(!check_rust_safety(asm_src).all_proven);

    // 4. `extern "C"` FFI block
    let ffi_src = r#"
        extern "C" {
            fn foreign_fn(x: u32) -> u32;
        }
    "#;
    let ffi_ext = extract_rust_safety_obligations(ffi_src);
    assert!(ffi_ext.refusals.iter().any(|r| r.contains("FFI")));
    assert!(!check_rust_safety(ffi_src).all_proven);

    // 5. `check_rust_safety_with` refuses unchecked custom verdicts fail-closed!
    let simple = r#"
        pub fn ok_read(arr: &[u32], i: usize) -> u32 {
            if i < arr.len() { unsafe { *arr.get_unchecked(i) } } else { 0 }
        }
    "#;
    let report = check_rust_safety_with(simple, |_goal| {
        let mut v = Verdict::proven_checked(None);
        v.checked = false; // tampered / unchecked verdict!
        v
    });
    assert!(!report.all_proven);
    assert_eq!(report.results[0].status, SiteStatus::Unproven);
}

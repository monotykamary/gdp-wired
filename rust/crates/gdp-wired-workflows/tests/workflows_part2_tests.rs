//! Integration tests for Wave 2 high-level workflows in `gdp-wired-workflows`:
//! `synth`, `evolve`, `contracts`, `conflicts`, `inspect`, and `keyed_live`.

use gdp_wired_ir::{
    C, Cond, E, Env, Fairness, Helpful, Law, Machine, Request, RuleBuilder, StepLaw, StepWhen,
    Term, init_state, min, step_state, when,
};
use gdp_wired_solver::{ProveOptions, prove_laws, prove_step_laws};
use gdp_wired_workflows::conflicts::{
    CheckConflictsOptions, MachineEntry, SatisfiabilityConflictKind, SchemaConflictKind,
    check_conflicts,
};
use gdp_wired_workflows::contracts::{Contract, prove_contract, prove_with_contracts};
use gdp_wired_workflows::evolve::{
    DiffKind, DiffOptions, MigrationOptions, diff_rules, prove_migration,
};
use gdp_wired_workflows::inspect::{BoundDirection, audit_rule, bounds_of};
use gdp_wired_workflows::keyed_live::{KeyedLivenessSpec, prove_leads_to_for_all};
use gdp_wired_workflows::synth::{
    SynthesizeGuardOptions, repair_rule, replace_flag, synthesize_guard,
    synthesize_guard_with_steps,
};
use indexmap::IndexMap;

// =================================================================================================
// 1. synth — Guard synthesis & rule repair
// =================================================================================================

#[test]
fn synth_budget_synthesizes_weakest_guard_s_le_b() {
    // Draft budget with unguarded `admit = true`: s' = if admit { s + min(c, m) } else { s }
    let mut rb = RuleBuilder::new("budget");
    let b = rb.param("b");
    let m = rb.param("m");
    let c = rb.input("c");
    let s = rb.state("s", 0);
    let admit = rb.flag("admit", Cond::yes());
    rb.set_state(&s, when(admit, s.clone() + min(c, m.clone()), s.clone()));
    let bounded = rb.law("spend stays within b + m", s.at_most(b.clone() + m.clone()));
    let draft = rb.build();

    // Draft is broken before repair.
    let mut opts = ProveOptions::default();
    assert!(!prove_laws(&draft, std::slice::from_ref(&bounded), &mut opts).proven);

    // Synthesize weakest guard over `reads = ["s", "b", "m"]` (hiding request cost `c`).
    let synth_opts = SynthesizeGuardOptions {
        reads: vec!["s".into(), "b".into(), "m".into()],
        check_weakest: true,
        prove_opts: ProveOptions::default(),
    };
    let res = synthesize_guard(&draft, "admit", std::slice::from_ref(&bounded), &synth_opts);
    assert!(res.proven, "expected proven, why={:?}", res.why);
    assert!(res.checked);
    assert!(res.weakest, "guard should be proven weakest/tight");
    assert!(res.tight_witness.is_some(), "must provide a tight_witness");
    assert_eq!(res.guard, Some(C::le(E::var("s"), E::var("b"))));
    assert_eq!(res.guard_source.as_deref(), Some("s <= b"));

    // Verify repaired machine directly with the kernel and execute at boundary s == b vs s > b.
    let repaired = res.repaired.expect("repaired machine");
    let v = prove_laws(&repaired, std::slice::from_ref(&bounded), &mut opts);
    assert!(v.proven && v.checked);

    let via_repair = repair_rule(&draft, "admit", std::slice::from_ref(&bounded), &synth_opts)
        .expect("repair_rule must succeed");
    assert_eq!(via_repair.step.flags, repaired.step.flags);

    let params: Env = [("b".to_string(), 10), ("m".to_string(), 4)]
        .into_iter()
        .collect();
    let mut st = init_state(&repaired, &params).unwrap();
    (st, _) = step_state(&repaired, &params, &st, &Request::from_scalars([("c", 10)])).unwrap();
    assert_eq!(st.scalars["s"], 4);
    (st, _) = step_state(&repaired, &params, &st, &Request::from_scalars([("c", 10)])).unwrap();
    assert_eq!(st.scalars["s"], 8);
    (st, _) = step_state(&repaired, &params, &st, &Request::from_scalars([("c", 2)])).unwrap();
    assert_eq!(st.scalars["s"], 10); // s == b
    (st, _) = step_state(&repaired, &params, &st, &Request::from_scalars([("c", 4)])).unwrap();
    assert_eq!(st.scalars["s"], 14); // admitted at s == b -> s = b + m
    (st, _) = step_state(&repaired, &params, &st, &Request::from_scalars([("c", 1)])).unwrap();
    assert_eq!(st.scalars["s"], 14); // denied at s > b
}

#[test]
fn synth_maps_forall_and_step_laws_plus_edge_cases() {
    // Per-key caps over Acct[acct] <= 1, Day[day] <= d, and step law granted => ok >= 1.
    let mut rb = RuleBuilder::new("caps");
    let d = rb.param("d");
    let acct = rb.input("acct");
    let day = rb.input("day");
    let ok = rb.input("ok");
    let acct_map = rb.map("Acct", 0);
    let day_map = rb.map("Day", 0);
    let granted = rb.flag("granted", Cond::yes());
    rb.set_map(acct_map.bump(&acct, granted.clone()));
    rb.set_map(day_map.bump(&day, granted.clone()));

    let k = Term::var("k");
    let acct_cap = rb.forall_law("acct cap", "k", acct_map.at(&k).at_most(1));
    let day_cap = rb.forall_law("day cap", "k", day_map.at(&k).at_most(&d));
    let only_when_ok = rb.step_law("only grant when ok", Some(granted), ok.at_least(1));
    let draft = rb.build();

    let synth_opts = SynthesizeGuardOptions {
        reads: vec!["ok".into(), "Acct".into(), "Day".into(), "d".into()],
        check_weakest: true,
        prove_opts: ProveOptions::default(),
    };
    let res = synthesize_guard_with_steps(
        &draft,
        "granted",
        &[acct_cap.clone(), day_cap.clone()],
        std::slice::from_ref(&only_when_ok),
        &synth_opts,
    );
    assert!(res.proven && res.checked, "why={:?}", res.why);
    assert!(res.weakest);
    let repaired = res.repaired.expect("repaired caps machine");
    let mut popts = ProveOptions::default();
    let v = prove_step_laws(&repaired, &[acct_cap, day_cap], &[only_when_ok], &mut popts);
    assert!(v.proven && v.checked);

    // Edge cases: missing flag, empty laws, unknown read, replace_flag.
    let bad_flag = synthesize_guard(&draft, "missing", &[Law::new("t", C::true_c())], &synth_opts);
    assert!(!bad_flag.proven);
    let bad_laws = synthesize_guard(&draft, "granted", &[], &synth_opts);
    assert!(!bad_laws.proven);
    let bad_read = synthesize_guard(
        &draft,
        "granted",
        &[Law::new("t", C::true_c())],
        &SynthesizeGuardOptions {
            reads: vec!["ghost".into()],
            ..Default::default()
        },
    );
    assert!(!bad_read.proven);

    let patched = replace_flag(&draft, "granted", C::lt(E::konst(0), E::konst(0)));
    assert_eq!(
        patched.step.flags.as_ref().unwrap()["granted"],
        C::lt(E::konst(0), E::konst(0))
    );

    // Trivially safe rule -> synthesizes `true`
    let mut rb_safe = RuleBuilder::new("already-safe");
    let cap_s = rb_safe.param("cap");
    let c_s = rb_safe.input("c");
    let s_s = rb_safe.state("s", 0);
    let go_s = rb_safe.flag("go", Cond::yes());
    rb_safe.set_state(&s_s, when(go_s, min(s_s.clone() + c_s, cap_s.clone()), s_s.clone()));
    let safe_law = rb_safe.law("s <= cap", s_s.at_most(cap_s));
    let r_safe = synthesize_guard(&rb_safe.build(), "go", &[safe_law], &SynthesizeGuardOptions::default());
    assert!(r_safe.proven && r_safe.checked && r_safe.weakest);
    assert_eq!(r_safe.guard_source.as_deref(), Some("true"));

    // Always-breaking rule -> synthesizes `false` with tight_witness
    let mut rb_zero = RuleBuilder::new("always-breaks");
    let _c_z = rb_zero.input("c");
    let s_z = rb_zero.state("s", 0);
    let go_z = rb_zero.flag("go", Cond::yes());
    rb_zero.set_state(&s_z, when(go_z, s_z.clone() + 1, s_z.clone()));
    let zero_law = rb_zero.law("s == 0", s_z.eq_to(0));
    let r_zero = synthesize_guard(
        &rb_zero.build(),
        "go",
        &[zero_law],
        &SynthesizeGuardOptions {
            reads: vec!["s".into()],
            check_weakest: true,
            prove_opts: ProveOptions::default(),
        },
    );
    assert!(r_zero.proven && r_zero.checked && r_zero.weakest);
    assert_eq!(r_zero.guard_source.as_deref(), Some("false"));
    assert!(r_zero.tight_witness.is_some());

    // Exact guard when incoming request cost is visible: `cost + used <= cap`
    let mut rb_vis = RuleBuilder::new("strict-budget");
    let cap_v = rb_vis.param("cap");
    let cost_v = rb_vis.input("cost");
    let used_v = rb_vis.state("used", 0);
    let allow_v = rb_vis.flag("allow", Cond::yes());
    rb_vis.set_state(&used_v, when(allow_v, used_v.clone() + cost_v, used_v.clone()));
    let vis_law = rb_vis.law("used <= cap", used_v.at_most(cap_v));
    let r_vis = synthesize_guard(
        &rb_vis.build(),
        "allow",
        &[vis_law],
        &SynthesizeGuardOptions {
            reads: vec!["used".into(), "cost".into(), "cap".into()],
            check_weakest: true,
            prove_opts: ProveOptions::default(),
        },
    );
    assert!(r_vis.proven && r_vis.checked && r_vis.weakest);
    assert!(r_vis.tight_witness.is_some());
}

// =================================================================================================
// 2. evolve — Semantic rule diffing & live-state migration
// =================================================================================================

fn build_quota_v1() -> (Machine, Law) {
    let mut rb = RuleBuilder::new("quota-v1");
    let cap = rb.param("cap");
    let cost = rb.input("cost");
    let used = rb.state("used", 0);
    let allow = rb.flag("allow", (used.clone() + cost.clone()).at_most(&cap));
    rb.set_state(&used, when(allow, used.clone() + cost, used.clone()));
    let inv = rb.law("used <= cap", used.at_most(cap));
    (rb.build(), inv)
}

fn build_quota_v2_refactor() -> (Machine, Law) {
    let mut rb = RuleBuilder::new("quota-v2-refactor");
    let cap = rb.param("cap");
    let cost = rb.input("cost");
    let remaining = rb.state("remaining", &cap);
    let allow = rb.flag("allow", cost.at_most(&remaining));
    rb.set_state(
        &remaining,
        when(allow, remaining.clone() - cost, remaining.clone()),
    );
    let inv = rb.law("remaining <= cap", remaining.at_most(cap));
    (rb.build(), inv)
}

fn build_quota_v2_burst() -> (Machine, Law) {
    let mut rb = RuleBuilder::new("quota-v2-burst");
    let cap = rb.param("cap");
    let max_burst = rb.param("maxBurst");
    let cost = rb.input("cost");
    let remaining = rb.state("remaining", &cap);
    let allow = rb.flag(
        "allow",
        cost.at_most(&remaining).and(cost.at_most(&max_burst)),
    );
    rb.set_state(
        &remaining,
        when(allow, remaining.clone() - cost, remaining.clone()),
    );
    let inv = rb.law("remaining <= cap", remaining.at_most(cap));
    (rb.build(), inv)
}

#[test]
fn evolve_diff_rules_classifies_all_four_relations_with_witnesses() {
    let (v1, v1_inv) = build_quota_v1();
    let (v2_refactor, _) = build_quota_v2_refactor();
    let (v2_burst, _) = build_quota_v2_burst();

    let mut refactor_map = IndexMap::new();
    refactor_map.insert("remaining".to_string(), E::sub(E::var("cap"), E::var("used")));

    // 1) Equivalent (pure state refactor: used -> remaining = cap - used)
    let eq_diff = diff_rules(
        &v1,
        &v2_refactor,
        &DiffOptions {
            compare_flag_old: "allow".into(),
            compare_flag_new: "allow".into(),
            old_laws: vec![v1_inv.clone()],
            state_map: refactor_map.clone(),
            prove_opts: ProveOptions::default(),
        },
    );
    assert_eq!(eq_diff.classification, DiffKind::Equivalent);
    assert!(eq_diff.newly_allowed.proven && eq_diff.newly_allowed.checked);
    assert!(eq_diff.newly_denied.proven && eq_diff.newly_denied.checked);

    // 2) Strictly tighter (adds burst cap `cost <= maxBurst`)
    let tight_diff = diff_rules(
        &v1,
        &v2_burst,
        &DiffOptions {
            compare_flag_old: "allow".into(),
            compare_flag_new: "allow".into(),
            old_laws: vec![v1_inv.clone()],
            state_map: refactor_map,
            prove_opts: ProveOptions::default(),
        },
    );
    assert_eq!(tight_diff.classification, DiffKind::StrictlyTighter);
    assert!(tight_diff.newly_allowed.proven && tight_diff.newly_allowed.checked);
    assert!(!tight_diff.newly_allowed.possible);
    assert!(tight_diff.newly_denied.possible);
    let w = tight_diff.newly_denied.witness.expect("newly_denied witness");
    assert!(w["cost"] > w["maxBurst"]);
    assert!(w["used"] + w["cost"] <= w["cap"]);

    // 3) Strictly looser (same state map, ignores `cost` in guard: `used <= cap`)
    let mut rb_loose = RuleBuilder::new("quota-overshoot");
    let cap_l = rb_loose.param("cap");
    let cost_l = rb_loose.input("cost");
    let used_l = rb_loose.state("used", 0);
    let allow_l = rb_loose.flag("allow", used_l.at_most(&cap_l));
    rb_loose.set_state(&used_l, when(allow_l, used_l.clone() + cost_l, used_l.clone()));
    let overshoot = rb_loose.build();

    let mut id_map = IndexMap::new();
    id_map.insert("used".to_string(), E::var("used"));
    let loose_diff = diff_rules(
        &v1,
        &overshoot,
        &DiffOptions {
            compare_flag_old: "allow".into(),
            compare_flag_new: "allow".into(),
            old_laws: vec![v1_inv.clone()],
            state_map: id_map,
            prove_opts: ProveOptions::default(),
        },
    );
    assert_eq!(loose_diff.classification, DiffKind::StrictlyLooser);
    assert!(loose_diff.newly_denied.proven && loose_diff.newly_denied.checked);
    assert!(loose_diff.newly_allowed.possible);
    let lw = loose_diff.newly_allowed.witness.expect("newly_allowed witness");
    assert!(lw["used"] + lw["cost"] > lw["cap"]);
    assert!(lw["used"] <= lw["cap"]);

    // 4) Incomparable (no state_map -> synchronized two-runs: `cost >= 2` vs `cost <= 3`)
    let mut rb_a = RuleBuilder::new("strict-a");
    let cap_a = rb_a.param("cap");
    let cost_a = rb_a.input("cost");
    let used_a = rb_a.state("used", 0);
    let allow_a = rb_a.flag(
        "allow",
        (used_a.clone() + cost_a.clone())
            .at_most(&cap_a)
            .and(cost_a.at_least(2)),
    );
    rb_a.set_state(&used_a, when(allow_a, used_a.clone() + cost_a, used_a.clone()));
    let strict_a = rb_a.build();

    let mut rb_b = RuleBuilder::new("strict-b");
    let cap_b = rb_b.param("cap");
    let cost_b = rb_b.input("cost");
    let used_b = rb_b.state("used", 0);
    let allow_b = rb_b.flag(
        "allow",
        (used_b.clone() + cost_b.clone())
            .at_most(&cap_b)
            .and(cost_b.at_most(3)),
    );
    rb_b.set_state(&used_b, when(allow_b, used_b.clone() + cost_b, used_b.clone()));
    let strict_b = rb_b.build();

    let inc_diff = diff_rules(&strict_a, &strict_b, &DiffOptions::same_flag("allow"));
    assert_eq!(inc_diff.classification, DiffKind::Incomparable);
    assert!(inc_diff.newly_allowed.possible);
    assert!(inc_diff.newly_allowed.witness.is_some());
    assert!(inc_diff.newly_denied.possible);
    assert!(inc_diff.newly_denied.witness.is_some());
}

#[test]
fn evolve_prove_migration_proves_valid_and_catches_broken() {
    let (v1, v1_inv) = build_quota_v1();
    let (v2_burst, v2_burst_inv) = build_quota_v2_burst();
    let (v2_refactor, v2_refactor_inv) = build_quota_v2_refactor();

    // Valid migration: {used, cap} -> {remaining = cap - used}, preserving remaining + used == cap
    let mut good_mig = IndexMap::new();
    good_mig.insert("remaining".to_string(), E::sub(E::var("cap"), E::var("used")));
    let ok = prove_migration(
        &v1,
        &v2_burst,
        &MigrationOptions {
            v1_laws: vec![v1_inv.clone()],
            v2_laws: vec![v2_burst_inv],
            migrate: good_mig,
            preserves: Some(C::eq(
                E::add(E::var("remaining"), E::var("used")),
                E::var("cap"),
            )),
            prove_opts: ProveOptions::default(),
        },
    );
    assert!(ok.proven, "expected migration proven, why={:?}", ok.why);
    assert!(ok.checked);
    assert!(ok.v1_ok);
    assert!(ok.transfer_ok);
    assert!(ok.v2_from_any_ok);

    // Broken migration: sets remaining = cap + 1, violating v2's invariant `remaining <= cap`!
    let mut bad_mig = IndexMap::new();
    bad_mig.insert("remaining".to_string(), E::add(E::var("cap"), E::konst(1)));
    let bad = prove_migration(
        &v1,
        &v2_refactor,
        &MigrationOptions {
            v1_laws: vec![v1_inv.clone()],
            v2_laws: vec![v2_refactor_inv.clone()],
            migrate: bad_mig,
            preserves: None,
            prove_opts: ProveOptions::default(),
        },
    );
    assert!(!bad.proven);
    assert!(!bad.checked);
    assert!(bad.v1_ok);
    assert!(!bad.transfer_ok);
    assert!(bad.v2_from_any_ok);
    assert!(bad.witness.is_some());

    // Broken preserves relation: lands in v2_laws (`remaining = 0 <= cap`), but violates `remaining + used == cap`!
    let mut bad_pres_mig = IndexMap::new();
    bad_pres_mig.insert("remaining".to_string(), E::konst(0));
    let bad_pres = prove_migration(
        &v1,
        &v2_refactor,
        &MigrationOptions {
            v1_laws: vec![v1_inv],
            v2_laws: vec![v2_refactor_inv],
            migrate: bad_pres_mig,
            preserves: Some(C::eq(
                E::add(E::var("remaining"), E::var("used")),
                E::var("cap"),
            )),
            prove_opts: ProveOptions::default(),
        },
    );
    assert!(!bad_pres.proven);
    assert!(bad_pres.v1_ok);
    assert!(!bad_pres.transfer_ok);
    assert!(bad_pres.v2_from_any_ok);
}

// =================================================================================================
// 3. contracts — Modular assume-guarantee contracts
// =================================================================================================

#[test]
fn contracts_prove_contract_and_prove_with_contracts_budget_ledger() {
    // Module 1 (Budget / Ledger provider): owns `ops` (private) and `held` (exported map),
    // guarantees `forall a: held[a] <= max_hold`.
    let mut rb_ledger = RuleBuilder::new("ledger");
    let max_hold = rb_ledger.param("max_hold");
    let acct = rb_ledger.input("acct");
    let amt = rb_ledger.input("amt");
    let ops = rb_ledger.state("ops", 0);
    let held = rb_ledger.map("held", 0);
    let can_hold = rb_ledger.flag("can_hold", (held.at(&acct) + amt.clone()).at_most(&max_hold));
    rb_ledger.set_state(&ops, ops.clone() + 1);
    rb_ledger.set_map(held.set(
        &acct,
        when(can_hold, held.at(&acct) + amt, held.at(&acct)),
    ));
    let a = Term::var("a");
    let hold_cap = rb_ledger.forall_law("per-account hold cap", "a", held.at(&a).at_most(&max_hold));
    let ledger = rb_ledger.build();

    let ledger_contract = Contract {
        name: "ledger-contract".into(),
        shared_state: Vec::new(),
        shared_maps: vec!["held".into()],
        rely: Vec::new(),
        guarantee: vec![hold_cap],
    };

    let mut opts = ProveOptions::default();
    let cert = prove_contract(&ledger, &ledger_contract, &[], &mut opts);
    assert!(cert.proven && cert.checked, "why={:?}", cert.verdict.why);
    assert_eq!(cert.contract, "ledger-contract");

    // Module 2 (Settlement / Budget consumer): reads `held` (contract-owned, read-only),
    // updates `captured`, and proves `forall a: captured[a] <= max_hold` against `ledger_contract`
    // WITHOUT flattening `ledger`'s private state `ops`!
    let mut rb_settle = RuleBuilder::new("settlement");
    let s_max = rb_settle.param("max_hold");
    let s_acct = rb_settle.input("acct");
    let capture = rb_settle.input("capture");
    let s_held = rb_settle.map("held", 0);
    let captured = rb_settle.map("captured", 0);
    rb_settle.set_map(captured.set(
        &s_acct,
        when(
            (captured.at(&s_acct) + capture.clone()).at_most(s_held.at(&s_acct)),
            captured.at(&s_acct) + capture,
            captured.at(&s_acct),
        ),
    ));
    let captured_under_max = rb_settle.forall_law(
        "captured <= max_hold",
        "a",
        captured.at(&a).at_most(&s_max),
    );
    let captured_under_held = rb_settle.forall_law(
        "captured <= held",
        "a",
        captured.at(&a).at_most(s_held.at(&a)),
    );
    let settlement = rb_settle.build();

    let ok_v = prove_with_contracts(
        &settlement,
        std::slice::from_ref(&ledger_contract),
        std::slice::from_ref(&captured_under_max),
        &mut opts,
    );
    assert!(ok_v.proven && ok_v.checked, "why={:?}", ok_v.why);

    // Without a monotonicity step guarantee on `held`, `captured <= held` MUST fail because an
    // abstract provider turn can shrink `held[a]` below `captured[a]` (soundness check!).
    let unsafe_v = prove_with_contracts(
        &settlement,
        std::slice::from_ref(&ledger_contract),
        &[captured_under_held],
        &mut opts,
    );
    assert!(!unsafe_v.proven);

    // Scalar shared-state contract: Budget exposes scalar `limit <= max_budget`; Spender relies on
    // `limit <= max_budget` to prove `spent <= max_budget`.
    let mut rb_bud = RuleBuilder::new("budget-allocator");
    let max_b = rb_bud.param("max_budget");
    let delta = rb_bud.input("delta");
    let limit = rb_bud.state("limit", 0);
    rb_bud.set_state(
        &limit,
        when((limit.clone() + delta.clone()).at_most(&max_b), limit.clone() + delta, limit.clone()),
    );
    let limit_bound = rb_bud.law("limit <= max_budget", limit.at_most(&max_b));
    let budget_alloc = rb_bud.build();

    let budget_contract = Contract {
        name: "budget-contract".into(),
        shared_state: vec!["limit".into()],
        shared_maps: Vec::new(),
        rely: Vec::new(),
        guarantee: vec![limit_bound],
    };
    let bud_cert = prove_contract(&budget_alloc, &budget_contract, &[], &mut opts);
    assert!(bud_cert.proven && bud_cert.checked);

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
    let spent_bound = rb_spend.law("spent <= max_budget", spent.at_most(&sp_max));
    let spender = rb_spend.build();

    let sp_v = prove_with_contracts(
        &spender,
        std::slice::from_ref(&budget_contract),
        std::slice::from_ref(&spent_bound),
        &mut opts,
    );
    assert!(sp_v.proven && sp_v.checked, "why={:?}", sp_v.why);

    // Consumer mutating a contract-owned scalar is rejected fail-closed.
    let mut rb_rogue = RuleBuilder::new("rogue");
    let _r_max = rb_rogue.param("max_budget");
    let r_limit = rb_rogue.state("limit", 0);
    rb_rogue.set_state(&r_limit, r_limit.clone() + 1);
    let rogue = rb_rogue.build();
    let rogue_v = prove_with_contracts(
        &rogue,
        std::slice::from_ref(&budget_contract),
        &[Law::new("triv", C::true_c())],
        &mut opts,
    );
    assert!(!rogue_v.proven);
    assert!(rogue_v.why.as_deref().unwrap_or("").contains("mutates"));

    // Contract with `rely`: settlement proves `forall a: captured[a] <= max_hold` assuming
    // `rely: [forall a: held[a] <= max_hold]` via `prove_contract`, and fails without `rely`.
    let settle_contract_with_rely = Contract {
        name: "settlement-with-rely".into(),
        shared_state: Vec::new(),
        shared_maps: vec!["captured".into()],
        rely: ledger_contract.guarantee.clone(),
        guarantee: vec![captured_under_max.clone()],
    };
    let settle_cert_ok = prove_contract(&settlement, &settle_contract_with_rely, &[], &mut opts);
    assert!(
        settle_cert_ok.proven && settle_cert_ok.checked,
        "why={:?}",
        settle_cert_ok.verdict.why
    );

    let settle_contract_no_rely = Contract {
        name: "settlement-no-rely".into(),
        shared_state: Vec::new(),
        shared_maps: vec!["captured".into()],
        rely: Vec::new(),
        guarantee: vec![captured_under_max],
    };
    let settle_cert_fail = prove_contract(&settlement, &settle_contract_no_rely, &[], &mut opts);
    assert!(!settle_cert_fail.proven);
}

// =================================================================================================
// 4. conflicts — Codebase-wide multi-rule conflict detection
// =================================================================================================

#[test]
fn conflicts_catches_all_classes_and_proves_safe_mutual_writers() {
    let default_opts = CheckConflictsOptions::default();

    // (a) Schema init mismatch & scalar-vs-map collision
    let mut rb_b1 = RuleBuilder::new("billing");
    let bal1 = rb_b1.state("balance", 0);
    rb_b1.set_state(&bal1, bal1.clone());
    let billing = rb_b1.build();

    let mut rb_b2 = RuleBuilder::new("refund");
    let bal2 = rb_b2.state("balance", 100);
    rb_b2.set_state(&bal2, bal2.clone());
    let refund_init = rb_b2.build();

    let rep_init = check_conflicts(
        &[
            MachineEntry {
                name: "billing".into(),
                machine: billing.clone(),
                laws: Vec::new(),
                step_laws: Vec::new(),
                bindings: IndexMap::new(),
            },
            MachineEntry {
                name: "refund".into(),
                machine: refund_init,
                laws: Vec::new(),
                step_laws: Vec::new(),
                bindings: IndexMap::new(),
            },
        ],
        &default_opts,
    );
    assert!(!rep_init.conflict_free);
    assert!(rep_init.schema_conflicts.iter().any(|c| {
        c.kind == SchemaConflictKind::InitMismatch && c.symbol == "balance"
    }));

    // (b) Contradictory invariants across rules (`x <= 5` vs `x >= 10`)
    let mut rb_lo = RuleBuilder::new("low");
    let x_lo = rb_lo.state("x", 0);
    rb_lo.set_state(&x_lo, x_lo.clone());
    let low_law = rb_lo.law("x <= 5", x_lo.at_most(5));
    let low_m = rb_lo.build();

    let mut rb_hi = RuleBuilder::new("high");
    let x_hi = rb_hi.state("x", 0);
    rb_hi.set_state(&x_hi, x_hi.clone());
    let high_law = rb_hi.law("x >= 10", x_hi.at_least(10));
    let high_m = rb_hi.build();

    let rep_contra = check_conflicts(
        &[
            MachineEntry {
                name: "low".into(),
                machine: low_m,
                laws: vec![low_law],
                step_laws: Vec::new(),
                bindings: IndexMap::new(),
            },
            MachineEntry {
                name: "high".into(),
                machine: high_m,
                laws: vec![high_law],
                step_laws: Vec::new(),
                bindings: IndexMap::new(),
            },
        ],
        &default_opts,
    );
    assert!(!rep_contra.conflict_free);
    assert!(rep_contra.satisfiability_conflicts.iter().any(|c| {
        c.kind == SatisfiabilityConflictKind::ContradictoryLaws && c.proven && c.checked
    }));

    // (c) Owicki–Gries interference when Rule B overwrites Rule A's bounded counter
    let mut rb_a = RuleBuilder::new("bounded-counter");
    let cap_a = rb_a.param("cap");
    let inc_a = rb_a.input("inc");
    let cnt_a = rb_a.state("cnt", 0);
    rb_a.set_state(
        &cnt_a,
        when((cnt_a.clone() + inc_a.clone()).at_most(&cap_a), cnt_a.clone() + inc_a, cnt_a.clone()),
    );
    let cnt_law = rb_a.law("cnt <= cap", cnt_a.at_most(&cap_a));
    let rule_a = rb_a.build();

    // Buggy Rule B uses a local alias `counter` bound to `cnt` and increments without checking `cap`!
    let mut rb_bad = RuleBuilder::new("unguarded-writer");
    let bump = rb_bad.input("bump");
    let counter_b = rb_bad.state("counter", 0);
    rb_bad.set_state(&counter_b, counter_b.clone() + bump);
    let rule_b_bad = rb_bad.build();

    let mut alias_bindings = IndexMap::new();
    alias_bindings.insert("counter".to_string(), "cnt".to_string());

    let rep_og_bad = check_conflicts(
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
                bindings: alias_bindings.clone(),
            },
        ],
        &default_opts,
    );
    assert!(!rep_og_bad.conflict_free);
    assert!(!rep_og_bad.proven_conflict_free);
    assert_eq!(rep_og_bad.interference_conflicts.len(), 1);
    let ic = &rep_og_bad.interference_conflicts[0];
    assert_eq!(ic.writer, "unguarded-writer");
    assert_eq!(ic.target, "bounded-counter");
    assert_eq!(ic.law, "cnt <= cap");
    assert_eq!(ic.shared_symbols, vec!["cnt".to_string()]);
    assert!(ic.witness.is_some());

    // Safe mutual writer: Rule B respects `counter + bump <= cap` (and decrements safely).
    let mut rb_safe = RuleBuilder::new("safe-writer");
    let cap_s = rb_safe.param("cap");
    let delta_s = rb_safe.input("delta");
    let counter_s = rb_safe.state("counter", 0);
    rb_safe.set_state(&counter_s, counter_s.clone() - delta_s);
    let safe_law = rb_safe.law("counter <= cap", counter_s.at_most(cap_s));
    let rule_b_safe = rb_safe.build();

    let rep_og_ok = check_conflicts(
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
                bindings: alias_bindings,
            },
        ],
        &default_opts,
    );
    assert!(rep_og_ok.conflict_free, "conflicts={rep_og_ok:?}");
    assert!(rep_og_ok.proven_conflict_free);
    assert!(rep_og_ok.checked);

    // (d) Cross-rule dead flag: compliance-lock keeps `frozen == 1`, killing `canWithdraw`.
    let mut rb_lock = RuleBuilder::new("compliance-lock");
    let frz1 = rb_lock.state("frozen", 1);
    rb_lock.set_state(&frz1, frz1.clone());
    let frozen_inv = rb_lock.law("account stays frozen", frz1.eq_to(1));
    let lock_m = rb_lock.build();

    let mut rb_wd = RuleBuilder::new("withdraw-service");
    let amt_wd = rb_wd.input("amt");
    let frz2 = rb_wd.state("frozen", 1);
    let _can_wd = rb_wd.flag("canWithdraw", frz2.eq_to(0).and(amt_wd.gt(0)));
    rb_wd.set_state(&frz2, frz2.clone());
    let wd_m = rb_wd.build();

    let rep_dead = check_conflicts(
        &[
            MachineEntry {
                name: "compliance-lock".into(),
                machine: lock_m,
                laws: vec![frozen_inv],
                step_laws: Vec::new(),
                bindings: IndexMap::new(),
            },
            MachineEntry {
                name: "withdraw-service".into(),
                machine: wd_m,
                laws: Vec::new(),
                step_laws: Vec::new(),
                bindings: IndexMap::new(),
            },
        ],
        &default_opts,
    );
    assert!(!rep_dead.conflict_free);
    assert_eq!(rep_dead.dead_transition_conflicts.len(), 1);
    assert_eq!(rep_dead.dead_transition_conflicts[0].flag, "canWithdraw");
    assert_eq!(
        rep_dead.dead_transition_conflicts[0].disabled_rule,
        "withdraw-service"
    );
    assert_eq!(
        rep_dead.dead_transition_conflicts[0].disabled_by,
        "compliance-lock"
    );
    assert!(rep_dead.dead_transition_conflicts[0].proven_unreachable);

    // (e) Map-based Owicki–Gries interference (checkout vs buggy refund with alias binding)
    //     and safe mutual writers proving `proven_conflict_free == true`!
    let mut rb_chk = RuleBuilder::new("checkout");
    let c_acct = rb_chk.input("acct");
    let c_amt = rb_chk.input("amt");
    let c_op = rb_chk.input("op");
    let c_bal = rb_chk.map("balance", 0);
    let c_res = rb_chk.map("reserved", 0);
    rb_chk.set_map(c_bal.set(
        &c_acct,
        when(c_op.eq_to(0), c_bal.at(&c_acct) + c_amt.clone(), c_bal.at(&c_acct)),
    ));
    rb_chk.set_map(c_res.set(
        &c_acct,
        when(
            c_op.eq_to(1)
                .and((c_res.at(&c_acct) + c_amt.clone()).at_most(c_bal.at(&c_acct))),
            c_res.at(&c_acct) + c_amt,
            c_res.at(&c_acct),
        ),
    ));
    let ka = Term::var("a");
    let chk_law = rb_chk.forall_law(
        "reserved <= balance",
        "a",
        c_res.at(&ka).at_most(c_bal.at(&ka)),
    );
    let checkout_m = rb_chk.build();

    let mut rb_bugref = RuleBuilder::new("refund-buggy");
    let br_acct = rb_bugref.input("acct");
    let br_amt = rb_bugref.input("amt");
    let br_bal = rb_bugref.map("acctBal", 0);
    rb_bugref.set_map(br_bal.set(
        &br_acct,
        when(
            br_amt.at_most(br_bal.at(&br_acct)),
            br_bal.at(&br_acct) - br_amt,
            br_bal.at(&br_acct),
        ),
    ));
    let buggy_refund_m = rb_bugref.build();

    let mut map_bind = IndexMap::new();
    map_bind.insert("acctBal".to_string(), "balance".to_string());

    let map_og_bad = check_conflicts(
        &[
            MachineEntry {
                name: "checkout".into(),
                machine: checkout_m.clone(),
                laws: vec![chk_law.clone()],
                step_laws: Vec::new(),
                bindings: IndexMap::new(),
            },
            MachineEntry {
                name: "refund".into(),
                machine: buggy_refund_m,
                laws: Vec::new(),
                step_laws: Vec::new(),
                bindings: map_bind.clone(),
            },
        ],
        &default_opts,
    );
    assert!(!map_og_bad.conflict_free);
    assert_eq!(map_og_bad.interference_conflicts.len(), 1);
    assert_eq!(map_og_bad.interference_conflicts[0].writer, "refund");
    assert_eq!(map_og_bad.interference_conflicts[0].target, "checkout");
    assert_eq!(
        map_og_bad.interference_conflicts[0].shared_symbols,
        vec!["balance".to_string()]
    );

    let mut rb_saferef = RuleBuilder::new("refund-safe");
    let sr_acct = rb_saferef.input("acct");
    let sr_amt = rb_saferef.input("amt");
    let sr_bal = rb_saferef.map("acctBal", 0);
    let sr_res = rb_saferef.map("reserved", 0);
    rb_saferef.set_map(sr_bal.set(
        &sr_acct,
        when(
            (sr_res.at(&sr_acct) + sr_amt.clone()).at_most(sr_bal.at(&sr_acct)),
            sr_bal.at(&sr_acct) - sr_amt,
            sr_bal.at(&sr_acct),
        ),
    ));
    let safe_refund_m = rb_saferef.build();

    let map_og_ok = check_conflicts(
        &[
            MachineEntry {
                name: "checkout".into(),
                machine: checkout_m,
                laws: vec![chk_law],
                step_laws: Vec::new(),
                bindings: IndexMap::new(),
            },
            MachineEntry {
                name: "refund-safe".into(),
                machine: safe_refund_m,
                laws: Vec::new(),
                step_laws: Vec::new(),
                bindings: map_bind,
            },
        ],
        &default_opts,
    );
    assert!(map_og_ok.conflict_free, "conflicts={map_og_ok:?}");
    assert!(map_og_ok.proven_conflict_free);
    assert!(map_og_ok.checked);

    // (f) Pass 4: Decision conflict on shared flag `allow` + Pass 1 scalar/map collision
    let (gw_m, _) = build_quota_v1();
    let mut rb_svc = RuleBuilder::new("billing-service");
    let sv_cap = rb_svc.param("cap");
    let sv_cost = rb_svc.input("cost");
    let sv_used = rb_svc.state("used", 0);
    let sv_allow = rb_svc.flag(
        "allow",
        (sv_used.clone() + sv_cost.clone())
            .at_most(&sv_cap)
            .and(sv_cost.at_most(5)),
    );
    rb_svc.set_state(&sv_used, when(sv_allow, sv_used.clone() + sv_cost, sv_used.clone()));
    let svc_m = rb_svc.build();

    let dec_rep = check_conflicts(
        &[
            MachineEntry {
                name: "api-gateway".into(),
                machine: gw_m,
                laws: Vec::new(),
                step_laws: Vec::new(),
                bindings: IndexMap::new(),
            },
            MachineEntry {
                name: "billing-service".into(),
                machine: svc_m,
                laws: Vec::new(),
                step_laws: Vec::new(),
                bindings: IndexMap::new(),
            },
        ],
        &CheckConflictsOptions {
            compare_flags: vec!["allow".into()],
            check_interference: false,
            ..Default::default()
        },
    );
    assert!(!dec_rep.conflict_free);
    assert_eq!(dec_rep.decision_conflicts.len(), 1);
    assert_eq!(dec_rep.decision_conflicts[0].flag, "allow");
    assert_eq!(
        dec_rep.decision_conflicts[0].diff.classification,
        DiffKind::StrictlyTighter
    );

    // Scalar vs map collision
    let mut rb_asmap = RuleBuilder::new("as-map");
    let mk = rb_asmap.input("k");
    let mb = rb_asmap.map("balance", 0);
    rb_asmap.set_map(mb.set(&mk, 1));
    let col_rep = check_conflicts(
        &[
            MachineEntry {
                name: "billing".into(),
                machine: billing,
                laws: Vec::new(),
                step_laws: Vec::new(),
                bindings: IndexMap::new(),
            },
            MachineEntry {
                name: "as-map".into(),
                machine: rb_asmap.build(),
                laws: Vec::new(),
                step_laws: Vec::new(),
                bindings: IndexMap::new(),
            },
        ],
        &default_opts,
    );
    assert!(!col_rep.conflict_free);
    assert!(col_rep.schema_conflicts.iter().any(|c| {
        c.kind == SchemaConflictKind::ScalarMapCollision && c.symbol == "balance"
    }));
}

// =================================================================================================
// 5. inspect — Hygiene audits & tight extremal bounds
// =================================================================================================

#[test]
fn inspect_audit_rule_and_bounds_of_budget() {
    let mut opts = ProveOptions::default();

    // Dirty rule: dead flag (`unreachable_promo`), always-true flag (`always_on`),
    // vacuous step law, and shadowed `if` arm (inner `is_vip` inside else of outer `is_vip`).
    let mut rb_dirty = RuleBuilder::new("discount-policy");
    let max_d = rb_dirty.param("max_discount");
    let tier = rb_dirty.input("tier");
    let coupon = rb_dirty.input("coupon");
    let applied = rb_dirty.state("applied", 0);
    let is_vip = rb_dirty.flag("is_vip", tier.eq_to(2).and(coupon.gt(50)));
    let dead_promo = rb_dirty.flag("unreachable_promo", tier.eq_to(0).and(tier.eq_to(1)));
    let _always_on = rb_dirty.flag("always_on", applied.at_most(&max_d));
    rb_dirty.set_state(
        &applied,
        when(
            is_vip.clone(),
            &max_d,
            when(
                is_vip,
                0,
                when(coupon.at_most(&max_d), coupon, &max_d),
            ),
        ),
    );
    let cap_law = rb_dirty.law("discount capped", applied.at_most(&max_d));
    let vac_step = StepLaw {
        name: "promo never triggers".into(),
        when: Some(StepWhen::One(dead_promo.0)),
        then: C::eq(E::var("applied'"), E::var("applied")),
        forall: None,
        keys: None,
        steps: None,
    };
    let dirty = rb_dirty.build();

    let report = audit_rule(&dirty, &[cap_law], &[vac_step], &mut opts);
    assert!(!report.clean);
    assert!(!report.pre_unsatisfiable);
    assert!(!report.assume_unsatisfiable);
    assert_eq!(report.dead_flags, vec!["unreachable_promo".to_string()]);
    assert_eq!(report.always_true_flags, vec!["always_on".to_string()]);
    assert_eq!(
        report.vacuous_step_laws,
        vec!["promo never triggers".to_string()]
    );
    assert!(!report.shadowed_arms.is_empty());
    assert_eq!(report.shadowed_arms[0].state_field, "applied");
    assert!(report.shadowed_arms[0].proven_unreachable);

    // Unsatisfiable precondition caught
    let mut rb_badpre = RuleBuilder::new("bad-pre");
    let pa = rb_badpre.param("a");
    let pb = rb_badpre.param("b");
    rb_badpre.pre(pa.lt(&pb).and(pb.lt(&pa)));
    let s0 = rb_badpre.state("s", 0);
    rb_badpre.set_state(&s0, s0.clone());
    let bad_pre_report = audit_rule(&rb_badpre.build(), &[], &[], &mut opts);
    assert!(!bad_pre_report.clean);
    assert!(bad_pre_report.pre_unsatisfiable);

    // Unsatisfiable assume caught
    let mut rb_badasm = RuleBuilder::new("bad-assume");
    let ic = rb_badasm.input("c");
    rb_badasm.assume(ic.eq_to(0).and(ic.eq_to(1)));
    let s_asm = rb_badasm.state("s", 0);
    rb_badasm.set_state(&s_asm, s_asm.clone());
    let bad_asm_report = audit_rule(&rb_badasm.build(), &[], &[], &mut opts);
    assert!(!bad_asm_report.clean);
    assert!(bad_asm_report.assume_unsatisfiable);

    // Clean rule passes with `clean == true`
    let mut rb_clean = RuleBuilder::new("clean-counter");
    let cap = rb_clean.param("cap");
    let c = rb_clean.input("c");
    let s = rb_clean.state("s", 0);
    let fits = rb_clean.flag("fits", (s.clone() + c.clone()).at_most(&cap));
    rb_clean.set_state(&s, when(fits, s.clone() + c, s.clone()));
    let clean_law = rb_clean.law("s <= cap", s.at_most(cap));
    let clean_report = audit_rule(&rb_clean.build(), &[clean_law], &[], &mut opts);
    assert!(clean_report.clean, "clean_report={clean_report:?}");
    assert!(clean_report.dead_flags.is_empty());
    assert!(clean_report.always_true_flags.is_empty());
    assert!(clean_report.shadowed_arms.is_empty());

    // bounds_of on Budget: proves tight upper bound `b + m` with witness!
    let mut rb_bud = RuleBuilder::new("budget");
    let b = rb_bud.param("b");
    let m = rb_bud.param("m");
    let bc = rb_bud.input("c");
    let bs = rb_bud.state("s", 0);
    rb_bud.set_state(&bs, when(bs.lt(&b), bs.clone() + min(bc, m), bs.clone()));
    let budget = rb_bud.build();

    let brep = bounds_of(
        &budget,
        &[],
        &E::var("s"),
        &["b".into(), "m".into()],
        BoundDirection::Upper,
        &mut opts,
    );
    let upper = brep.upper.expect("upper bound must be found");
    assert!(upper.proven && upper.checked);
    assert_eq!(upper.text, "b + m");
    assert_eq!(upper.coefs.get("b"), Some(&1));
    assert_eq!(upper.coefs.get("m"), Some(&1));
    assert_eq!(upper.constant, 0);
    assert!(upper.tight, "bound b + m must be tight");
    assert!(upper.tight_witness.is_some());

    // bounds_of with BoundDirection::Both on a floored counter (`floor <= x <= floor + span`)
    let mut rb_fl = RuleBuilder::new("floored");
    let floor = rb_fl.param("floor");
    let span = rb_fl.param("span");
    let delta = rb_fl.input("delta");
    let fx = rb_fl.state("x", &floor);
    rb_fl.set_state(
        &fx,
        when(
            (fx.clone() + delta.clone()).at_most(floor + span),
            fx.clone() + delta,
            fx.clone(),
        ),
    );
    let floored = rb_fl.build();
    let both_rep = bounds_of(
        &floored,
        &[],
        &E::var("x"),
        &["floor".into(), "span".into()],
        BoundDirection::Both,
        &mut opts,
    );
    let lo = both_rep.lower.expect("lower bound");
    assert!(lo.proven && lo.checked && lo.tight);
    assert_eq!(lo.text, "floor");
    let hi = both_rep.upper.expect("upper bound");
    assert!(hi.proven && hi.checked && hi.tight);
    assert_eq!(hi.text, "floor + span");
}

// =================================================================================================
// 6. keyed_live — Per-key liveness
// =================================================================================================

#[test]
fn keyed_live_proves_per_key_ticket_draining_and_catches_stalling() {
    // Per-key ticket queue:
    //   op == 0: drain 1 ticket from `pending[key]` (if `pending[key] > 0`)
    //   op == 1: no-op (or enqueue only when `pending[key] == 0`, so once pending[k] > 0 it stays
    //            bounded and strictly decreases whenever `drain(k)` runs under weak fairness!)
    let mut rb = RuleBuilder::new("ticket-drainer");
    let op = rb.input("op");
    let key = rb.input("key");
    let pending = rb.map("pending", 0);
    let cur = pending.at(&key);
    rb.set_map(pending.set(
        &key,
        when(
            op.eq_to(0).and(cur.gt(0)),
            cur.clone() - 1,
            when(op.eq_to(1).and(cur.eq_to(0)), 3, cur),
        ),
    ));
    let drainer = rb.build();

    let mut helpful_req = IndexMap::new();
    helpful_req.insert("op".to_string(), E::konst(0));
    helpful_req.insert("key".to_string(), E::var("k"));

    let spec = KeyedLivenessSpec {
        name: "every key drains its pending tickets".into(),
        key_var: "k".into(),
        from: C::lt(E::konst(0), E::get("pending", E::var("k"))),
        to: C::eq(E::get("pending", E::var("k")), E::konst(0)),
        rank: vec![E::get("pending", E::var("k"))],
        helpful: vec![Helpful {
            when: None,
            request: helpful_req.clone(),
        }],
        fairness: Fairness::Weak,
    };

    let mut opts = ProveOptions::default();
    let v = prove_leads_to_for_all(&drainer, &[], &spec, &mut opts);
    assert!(v.proven && v.checked, "expected keyed liveness proven, why={:?}", v.why);

    // Broken drainer: fails to decrement when `pending[key] == 1` -> stalls forever!
    let mut rb_broken = RuleBuilder::new("ticket-drainer-broken");
    let b_op = rb_broken.input("op");
    let b_key = rb_broken.input("key");
    let b_pending = rb_broken.map("pending", 0);
    let b_cur = b_pending.at(&b_key);
    rb_broken.set_map(b_pending.set(
        &b_key,
        when(
            b_op.eq_to(0).and(b_cur.gt(1)),
            b_cur.clone() - 1,
            b_cur,
        ),
    ));
    let broken = rb_broken.build();
    let v_bad = prove_leads_to_for_all(&broken, &[], &spec, &mut opts);
    assert!(!v_bad.proven, "stalling ticket drainer must not be proven live");

    // Multi-phase per-key job queue with `forall` invariant (`retries[k] <= max_retries`)
    // and existing `k$live` parameter to verify fresh observer collision avoidance!
    let mut rb_jq = RuleBuilder::new("job-queue");
    let max_ret = rb_jq.param("max_retries");
    let _collision = rb_jq.param("k$live");
    let jq_op = rb_jq.input("op"); // 0 = enqueue, 1 = poll
    let job_id = rb_jq.input("job_id");
    let jq_ok = rb_jq.input("ok"); // 0 = fail, 1 = succeed
    let status = rb_jq.map("status", 0); // 0=idle, 1=queued, 2=done, 3=dead
    let retries = rb_jq.map("retries", 0);
    let cur_st = status.at(&job_id);
    let running = jq_op.eq_to(1).and(cur_st.eq_to(1));
    let can_retry = retries.at(&job_id).lt(&max_ret);
    rb_jq.set_map(status.set(
        &job_id,
        when(
            jq_op.eq_to(0).and(cur_st.eq_to(0)),
            1,
            when(
                running.clone().and(jq_ok.at_least(1)),
                2,
                when(
                    running.clone().and(jq_ok.eq_to(0)).and(can_retry.clone().not()),
                    3,
                    cur_st,
                ),
            ),
        ),
    ));
    rb_jq.set_map(retries.set(
        &job_id,
        when(
            running.and(jq_ok.eq_to(0)).and(can_retry),
            retries.at(&job_id) + 1,
            retries.at(&job_id),
        ),
    ));
    let kk = Term::var("k");
    let retries_inv = rb_jq.forall_law("retries <= max_retries", "k", retries.at(&kk).at_most(&max_ret));
    let jq = rb_jq.build();

    let mut jq_req = IndexMap::new();
    jq_req.insert("op".to_string(), E::konst(1));
    jq_req.insert("job_id".to_string(), E::var("j"));
    let jq_spec = KeyedLivenessSpec {
        name: "every queued job eventually settles".into(),
        key_var: "j".into(),
        from: C::eq(E::get("status", E::var("j")), E::konst(1)),
        to: C::or(vec![
            C::eq(E::get("status", E::var("j")), E::konst(2)),
            C::eq(E::get("status", E::var("j")), E::konst(3)),
        ]),
        rank: vec![E::sub(
            E::add(E::var("max_retries"), E::konst(1)),
            E::get("retries", E::var("j")),
        )],
        helpful: vec![Helpful {
            when: None,
            request: jq_req,
        }],
        fairness: Fairness::Weak,
    };
    let v_jq = prove_leads_to_for_all(&jq, &[retries_inv], &jq_spec, &mut opts);
    assert!(v_jq.proven && v_jq.checked, "job queue liveness failed: {:?}", v_jq.why);
}

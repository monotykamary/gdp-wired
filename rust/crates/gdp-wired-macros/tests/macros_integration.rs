use gdp_wired_ir::{
    allowed, eval_c, eval_e, eval_law, init_state, search, step_state, Env, Machine, Request,
    SeededRng, State, StepLaw, StepWhen, C, E,
};
use gdp_wired_macros::{gdp_chart, gdp_fun, gdp_rule, GdpChoice};
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

// ============================================================================
// Helper: compare two `gdp_wired_ir::State`s functionally (all scalars + all map keys)
// ============================================================================

fn assert_states_equivalent(native: &State, ir: &State, m: &Machine) {
    assert_eq!(
        native.scalars, ir.scalars,
        "scalar state mismatch between native Rust and IR evaluator"
    );
    if let Some(maps) = &m.maps {
        for map_name in maps.keys() {
            let mut keys = BTreeSet::new();
            keys.insert(0u64);
            let mut max_k = 0u64;
            if let Some(c) = native.maps.get(map_name) {
                for &k in c.keys() {
                    keys.insert(k);
                    max_k = max_k.max(k + 1);
                }
            }
            if let Some(c) = ir.maps.get(map_name) {
                for &k in c.keys() {
                    keys.insert(k);
                    max_k = max_k.max(k + 1);
                }
            }
            keys.insert(max_k);
            let empty_env = Env::new();
            for k in keys {
                let expr = E::get(map_name.clone(), E::konst(k));
                let nv = eval_e(&expr, &empty_env, native, m).unwrap();
                let iv = eval_e(&expr, &empty_env, ir, m).unwrap();
                assert_eq!(
                    nv, iv,
                    "map `{map_name}[{k}]` mismatch: native={nv}, ir={iv}"
                );
            }
        }
    }
}

/// Evaluate a `StepLaw` on a concrete step `(before_state, req) -> after_state`
/// by building the primed environment (`s'`, `m'`) matching `kernel/kernel.ts`.
fn eval_step_law_concrete(
    sl: &StepLaw,
    m: &Machine,
    params: &Env,
    before: &State,
    after: &State,
    req: &Request,
    flags_env: &Env,
) -> bool {
    let mut env = flags_env.clone();
    for (k, &v) in params {
        env.entry(k.clone()).or_insert(v);
    }
    let mut combined = before.clone();
    for (k, &v) in &after.scalars {
        combined.scalars.insert(format!("{k}'"), v);
    }
    for (mname, cells) in &after.maps {
        combined.maps.insert(format!("{mname}'"), cells.clone());
    }
    for (mname, &def) in &after.defaults {
        combined.defaults.insert(format!("{mname}'"), def);
    }
    for (inp, &v) in &req.scalars {
        env.entry(inp.clone()).or_insert(v);
    }

    let check_at = |env_cur: &Env| -> bool {
        let when_holds = match &sl.when {
            None => true,
            Some(StepWhen::One(c)) => eval_c(c, env_cur, &combined, m).unwrap(),
            Some(StepWhen::Many(cs)) => cs
                .iter()
                .all(|c| eval_c(c, env_cur, &combined, m).unwrap()),
        };
        if !when_holds {
            return true;
        }
        eval_c(&sl.then, env_cur, &combined, m).unwrap()
    };

    if let Some(fk) = &sl.forall {
        let mut keys = BTreeSet::new();
        let mut past = 0u64;
        keys.insert(0u64);
        for cells in combined.maps.values() {
            for &k in cells.keys() {
                keys.insert(k);
                past = past.max(k + 1);
            }
        }
        keys.insert(past);
        for k in keys {
            let mut e2 = env.clone();
            e2.insert(fk.clone(), k);
            if !check_at(&e2) {
                return false;
            }
        }
        true
    } else {
        check_at(&env)
    }
}

// ============================================================================
// 1. `#[derive(GdpChoice)]` Tests
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize, GdpChoice)]
pub enum Role {
    Guest,
    Member,
    Admin,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize, GdpChoice)]
pub enum TokenAction {
    Issue = 0,
    Redeem = 1,
    Revoke = 2,
}

#[test]
fn gdp_choice_round_trips() {
    assert_eq!(Role::COUNT, 3);
    assert_eq!(Role::NAMES, &["Guest", "Member", "Admin"]);
    assert_eq!(Role::Guest.as_u64(), 0);
    assert_eq!(Role::Member.as_u64(), 1);
    assert_eq!(Role::Admin.as_u64(), 2);

    for (idx, role) in [Role::Guest, Role::Member, Role::Admin].into_iter().enumerate() {
        let n: u64 = role.into();
        assert_eq!(n, idx as u64);
        assert_eq!(Role::try_from_u64(n), Some(role));
        assert_eq!(Role::try_from(n), Ok(role));
    }
    assert_eq!(Role::try_from_u64(3), None);
    assert!(Role::try_from(3).is_err());
    assert!(Role::try_from(999).is_err());

    assert_eq!(TokenAction::COUNT, 3);
    assert_eq!(TokenAction::NAMES, &["Issue", "Redeem", "Revoke"]);
    assert_eq!(TokenAction::try_from(0), Ok(TokenAction::Issue));
    assert_eq!(TokenAction::try_from(1), Ok(TokenAction::Redeem));
    assert_eq!(TokenAction::try_from(2), Ok(TokenAction::Revoke));
    assert!(TokenAction::try_from(3).is_err());
}

// ============================================================================
// 2. `gdp_rule!` — Budget
// ============================================================================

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

#[test]
fn budget_native_and_ir_randomized_agreement() {
    assert_eq!(Budget::LAW_BOUNDED, "spend stays within b + m");
    assert_eq!(Budget::STEP_LAW_MONO, "s never decreases");
    assert_eq!(Budget::LAW_MONO, "s never decreases");
    assert_eq!(Budget::STEP_LAW_BOUNDED_INC, "each step increases s by at most m");

    // Precondition rejection
    assert!(Budget::new(BudgetParams { b: 1001, m: 10 }).is_err());

    // Direct execution + flags + serde round-trip
    let mut b = Budget::new(BudgetParams { b: 100, m: 30 }).unwrap();
    assert_eq!(b.params(), &BudgetParams { b: 100, m: 30 });
    assert_eq!(b.state().s, 0);
    assert!(b.flags(&BudgetInput { c: 50 }).admit);
    assert!(b.flag(BudgetFlag::Admit, &BudgetInput { c: 50 }));
    assert_eq!(b.flags(&BudgetInput { c: 50 }).active(), vec![BudgetFlag::Admit]);

    // Input assumption rejection does not mutate state
    assert!(!b.allowed(&BudgetInput { c: 501 }));
    assert!(b.step(BudgetInput { c: 501 }).is_err());
    assert_eq!(b.state().s, 0);

    b.step(BudgetInput { c: 50 }).unwrap();
    assert_eq!(b.state().s, 30);
    b.step(BudgetInput { c: 20 }).unwrap();
    assert_eq!(b.state().s, 50);
    b.step(BudgetInput { c: 100 }).unwrap();
    assert_eq!(b.state().s, 80);
    b.step(BudgetInput { c: 100 }).unwrap();
    assert_eq!(b.state().s, 110); // >= b = 100
    assert!(!b.flags(&BudgetInput { c: 10 }).admit);
    b.step(BudgetInput { c: 10 }).unwrap();
    assert_eq!(b.state().s, 110); // frozen once s >= b

    let json = serde_json::to_string(&b).unwrap();
    let b2: Budget = serde_json::from_str(&json).unwrap();
    assert_eq!(b, b2);

    // Randomized differential testing against `gdp_wired_ir::eval`
    let m = Budget::machine();
    let laws = Budget::laws();
    let step_laws = Budget::step_laws();
    assert_eq!(laws.len(), 1);
    assert_eq!(step_laws.len(), 2);

    let mut rng = SeededRng::new(42);
    for _run in 0..50 {
        let params = BudgetParams {
            b: rng.next_below(1200),
            m: rng.next_below(150),
        };
        let env = params.to_env();
        let native_init = Budget::new(params.clone());
        let ir_init = init_state(&m, &env);
        assert_eq!(native_init.is_ok(), ir_init.is_ok());
        let (Ok(mut native), Ok(mut ir_st)) = (native_init, ir_init) else {
            continue;
        };
        assert_states_equivalent(&native.to_ir_state(), &ir_st, &m);
        for law in &laws {
            assert!(eval_law(law, &env, &ir_st, &m).unwrap());
        }

        for _step in 0..25 {
            let inp = BudgetInput {
                c: rng.next_below(650),
            };
            let req = inp.to_request();
            let native_allowed = native.allowed(&inp);
            let ir_allowed = allowed(&m, &env, &ir_st, &req).unwrap();
            assert_eq!(native_allowed, ir_allowed);

            // Check flag agreement before stepping
            let native_admit = native.flags(&inp).admit;
            let ir_admit = eval_c(&C::flag("admit"), &env, &ir_st, &m).unwrap();
            assert_eq!(native_admit, ir_admit);

            let prev_ir = ir_st.clone();
            let native_res = native.step(inp);
            if !ir_allowed {
                assert!(native_res.is_err());
                continue;
            }
            native_res.unwrap();
            let (next_ir, flags_env) = step_state(&m, &env, &ir_st, &req).unwrap();
            assert_eq!(flags_env.get("?admit").copied(), Some(u64::from(native_admit)));
            assert_states_equivalent(&native.to_ir_state(), &next_ir, &m);

            for law in &laws {
                assert!(eval_law(law, &env, &next_ir, &m).unwrap());
            }
            for sl in &step_laws {
                assert!(eval_step_law_concrete(
                    sl, &m, &env, &prev_ir, &next_ir, &req, &flags_env
                ));
            }
            ir_st = next_ir;
        }
    }
}

// ============================================================================
// 3. `gdp_rule!` — OneTimeTokens (maps, flags, GdpChoice, forall law, step_law)
// ============================================================================

gdp_rule! {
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
        step_law no_double_redeem("a redeemed token stays redeemed") forall t {
            when { before.status[t] == 2 }
            then { after.status[t] == 2 && after.uses[t] == before.uses[t] }
        }
        step_law issued_mono("issued_count is monotonic") {
            then { next.issued_count >= issued_count }
        }
    }
}

#[test]
fn one_time_tokens_native_and_ir_randomized_agreement() {
    assert_eq!(OneTimeTokens::LAW_SINGLE_USE, "every token is redeemed at most once");
    assert_eq!(OneTimeTokens::STEP_LAW_NO_DOUBLE_REDEEM, "a redeemed token stays redeemed");

    let m = OneTimeTokens::machine();
    let laws = OneTimeTokens::laws();
    let step_laws = OneTimeTokens::step_laws();
    assert_eq!(laws.len(), 4);
    assert_eq!(step_laws.len(), 2);

    // Verify no counterexample found by bounded search for any invariant law
    for law in &laws {
        assert!(
            search(&m, law, 6, 150).is_none(),
            "unexpected counterexample for law `{}`",
            law.name
        );
    }

    // Randomized runs checking 100% native vs IR agreement on scalars, maps, flags, laws, step_laws
    let mut rng = SeededRng::new(9999);
    let actions = [TokenAction::Issue, TokenAction::Redeem, TokenAction::Revoke];
    for _run in 0..40 {
        let params = OneTimeTokensParams {
            max_issued: rng.next_below(20),
        };
        let env = params.to_env();
        let mut native = OneTimeTokens::new(params).unwrap();
        let mut ir_st = init_state(&m, &env).unwrap();
        assert_states_equivalent(&native.to_ir_state(), &ir_st, &m);

        for _step in 0..30 {
            let inp = OneTimeTokensInput {
                action: actions[rng.next_below(3) as usize],
                token: rng.next_below(8),
            };
            let req = inp.to_request();

            let nflags = native.flags(&inp);
            assert!(allowed(&m, &env, &ir_st, &req).unwrap());
            assert!(native.allowed(&inp));

            let prev_ir = ir_st.clone();
            native.step(inp).unwrap();
            let (next_ir, flags_env) = step_state(&m, &env, &ir_st, &req).unwrap();

            assert_eq!(flags_env.get("?can_issue").copied(), Some(u64::from(nflags.can_issue)));
            assert_eq!(flags_env.get("?can_redeem").copied(), Some(u64::from(nflags.can_redeem)));
            assert_eq!(flags_env.get("?can_revoke").copied(), Some(u64::from(nflags.can_revoke)));
            assert_states_equivalent(&native.to_ir_state(), &next_ir, &m);

            for law in &laws {
                assert!(
                    eval_law(law, &env, &next_ir, &m).unwrap(),
                    "law `{}` failed",
                    law.name
                );
            }
            for sl in &step_laws {
                assert!(
                    eval_step_law_concrete(sl, &m, &env, &prev_ir, &next_ir, &req, &flags_env),
                    "step_law `{}` failed",
                    sl.name
                );
            }
            ir_st = next_ir;
        }
    }
}

// ============================================================================
// 4. `gdp_rule!` — Advanced types & operators:
//    `UpTo<N>`, `Bool`, `Option<Nat>`, `div_by`, `mod_by`, `max`, `*`, `-`, `MapUpdate::Each`, custom `crate = ...`
// ============================================================================

gdp_rule! {
    #[crate = ::gdp_wired_ir]
    pub rule RichRule {
        params { cap: UpTo<200>, divisor_bonus: Bool }
        inputs { amt: UpTo<100>, key: Nat, reset_all: Bool, opt_override: Option<Nat> }
        state  {
            total: Nat = 0,
            last_rem: Nat = 0,
            armed: Bool = true,
            best: Option<Nat> = None,
        }
        maps   { bucket: Map<Nat, Nat> = 5 }
        step {
            total = if reset_all {
                0
            } else {
                min(cap, total + amt.div_by(4) + if divisor_bonus { 1 } else { 0 })
            };
            last_rem = amt.mod_by(4);
            armed = !reset_all && (total < cap);
            best = if opt_override.is_some() {
                Some(max(best.unwrap_or(0), opt_override.unwrap_or(0)))
            } else if reset_all {
                None
            } else {
                best
            };
            bucket[each k] = if reset_all {
                0
            } else if k == key {
                bucket[k] + (amt - 10)
            } else {
                bucket[k]
            };
        }
        law rem_small("remainder mod 4 is below 4") {
            last_rem < 4
        }
        law total_capped("total never exceeds cap") {
            total <= cap
        }
        law best_sound("if best is None then unwrap_or(0) == 0") {
            best.is_none() => best.unwrap_or(0) == 0
        }
    }
}

#[test]
fn rich_rule_types_div_mod_option_and_map_each_agreement() {
    // UpTo<200> bound enforced on params
    assert!(RichRule::new(RichRuleParams {
        cap: 201,
        divisor_bonus: false
    })
    .is_err());

    let m = RichRule::machine();
    // Verify div$4 and mod$4 were registered in Machine.fns and Machine.facts
    assert!(m.fns.as_ref().unwrap().contains_key("div$4"));
    assert!(m.fns.as_ref().unwrap().contains_key("mod$4"));
    assert_eq!(m.facts.as_ref().unwrap().len(), 2);

    let laws = RichRule::laws();
    let mut rng = SeededRng::new(777);

    for _run in 0..25 {
        let params = RichRuleParams {
            cap: rng.next_below(201),
            divisor_bonus: rng.next_below(2) == 1,
        };
        let env = params.to_env();
        let mut native = RichRule::new(params).unwrap();
        let mut ir_st = init_state(&m, &env).unwrap();
        assert_states_equivalent(&native.to_ir_state(), &ir_st, &m);

        for _step in 0..20 {
            let opt = if rng.next_below(3) == 0 {
                None
            } else {
                Some(rng.next_below(50))
            };
            let inp = RichRuleInput {
                amt: rng.next_below(120), // sometimes > 100 to test UpTo<100> rejection!
                key: rng.next_below(5),
                reset_all: rng.next_below(5) == 0,
                opt_override: opt,
            };
            let req = inp.to_request();
            let ir_ok = allowed(&m, &env, &ir_st, &req).unwrap();
            assert_eq!(native.allowed(&inp), ir_ok);

            let nres = native.step(inp);
            if !ir_ok {
                assert!(nres.is_err());
                continue;
            }
            nres.unwrap();
            let (next_ir, _) = step_state(&m, &env, &ir_st, &req).unwrap();
            assert_states_equivalent(&native.to_ir_state(), &next_ir, &m);
            for law in &laws {
                assert!(eval_law(law, &env, &next_ir, &m).unwrap());
            }
            ir_st = next_ir;
        }
    }
}

// ============================================================================
// 5. `gdp_fun!` — DocumentAccess
// ============================================================================

gdp_fun! {
    pub fn DocumentAccess {
        inputs { role: Role, clearance: Nat, level: Nat }
        returns { permit: bool = role == 2 || level == 0 }
        law public_ok("level 0 always permitted") {
            implies(level == 0, out.permit)
        }
        law admin_ok("admin always permitted") {
            role == Role::Admin => out.permit
        }
    }
}

#[test]
fn document_access_fun_native_and_ir_agreement() {
    assert_eq!(DocumentAccess::LAW_PUBLIC_OK, "level 0 always permitted");
    assert_eq!(DocumentAccess::LAW_ADMIN_OK, "admin always permitted");

    let m = DocumentAccess::machine();
    let laws = DocumentAccess::laws();
    assert_eq!(laws.len(), 2);

    // Bounded search finds no counterexample
    for law in &laws {
        assert!(search(&m, law, 0, 200).is_none());
    }

    let roles = [Role::Guest, Role::Member, Role::Admin];
    for role in roles {
        for clearance in 0..=4 {
            for level in 0..=4 {
                let inp = DocumentAccessInput {
                    role,
                    clearance,
                    level,
                };
                let out = DocumentAccess::run(&inp);
                let expected = role == Role::Admin || level == 0;
                assert_eq!(out.permit, expected);

                let env = inp.to_env();
                let st = init_state(&m, &env).unwrap();
                assert_eq!(st, out.to_ir_state());

                for law in &laws {
                    assert!(eval_law(law, &env, &st, &m).unwrap());
                }
            }
        }
    }

    // Serde round-trip
    let sample = DocumentAccessOutput { permit: true };
    let json = serde_json::to_string(&sample).unwrap();
    assert_eq!(serde_json::from_str::<DocumentAccessOutput>(&json).unwrap(), sample);
}

// ============================================================================
// 6. `gdp_chart!` — OrderFlow (flat) & PaymentFlow (hierarchical + events)
// ============================================================================

gdp_chart! {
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

#[test]
fn order_flow_flat_chart_native_and_ir_agreement() {
    assert_eq!(OrderFlowPhase::COUNT, 4);
    assert_eq!(
        OrderFlowPhase::NAMES,
        &["Draft", "Submitted", "Approved", "Cancelled"]
    );
    assert_eq!(OrderFlow::LAW_BOUNDED, "total <= limit");

    // Path 1: Draft -> Submitted -> Approved
    let mut flow = OrderFlow::new(OrderFlowParams { limit: 100 }).unwrap();
    assert_eq!(flow.phase(), OrderFlowPhase::Draft);
    assert_eq!(flow.state().total, 0);

    flow.step(OrderFlowInput { amount: 75 }).unwrap();
    assert_eq!(flow.phase(), OrderFlowPhase::Submitted);
    assert_eq!(flow.state().total, 75);

    flow.step(OrderFlowInput { amount: 999 }).unwrap();
    assert_eq!(flow.phase(), OrderFlowPhase::Approved);
    assert_eq!(flow.state().total, 75);

    // Path 2: Draft -> Cancelled when amount > limit
    let mut flow2 = OrderFlow::new(OrderFlowParams { limit: 100 }).unwrap();
    flow2.step(OrderFlowInput { amount: 150 }).unwrap();
    assert_eq!(flow2.phase(), OrderFlowPhase::Cancelled);
    assert_eq!(flow2.state().total, 0);

    // Randomized differential check against IR
    let m = OrderFlow::machine();
    let laws = OrderFlow::laws();
    assert!(search(&m, &laws[0], 5, 200).is_none());

    let mut rng = SeededRng::new(2026);
    for _run in 0..40 {
        let params = OrderFlowParams {
            limit: rng.next_below(100),
        };
        let env = params.to_env();
        let mut native = OrderFlow::new(params).unwrap();
        let mut ir_st = init_state(&m, &env).unwrap();
        assert_states_equivalent(&native.to_ir_state(), &ir_st, &m);

        for _step in 0..10 {
            let inp = OrderFlowInput {
                amount: rng.next_below(150),
            };
            let req = inp.to_request();
            native.step(inp).unwrap();
            let (next_ir, _) = step_state(&m, &env, &ir_st, &req).unwrap();
            assert_states_equivalent(&native.to_ir_state(), &next_ir, &m);
            assert!(eval_law(&laws[0], &env, &next_ir, &m).unwrap());
            ir_st = next_ir;
        }
    }
}

gdp_chart! {
    pub chart PaymentFlow {
        states {
            New,
            Active {
                initial Paid;
                Paid,
                Shipped,
            },
            Refunded,
            Delivered,
        }
        initial New;
        params { limit: Nat }
        inputs { amount: Nat }
        state  { total: Nat = 0, events_seen: Nat = 0 }
        transitions {
            on Pay:     New -> Active when amount <= limit { total = amount; events_seen = events_seen + 1; }
            on Ship:    Active::Paid -> Active::Shipped { events_seen = events_seen + 1; }
            // Compound outer transition: from ANY child of Active -> Refunded
            on Refund:  Active -> Refunded { total = 0; events_seen = events_seen + 1; }
            // More specific inner transition on the same event would override outer; here Deliver from Shipped
            on Deliver: Active::Shipped -> Delivered { events_seen = events_seen + 1; }
        }
        law bounded("total <= limit") { total <= limit }
        law refunded_zero("refunded order has zero total") {
            in_state(Refunded) => total == 0
        }
        step_law delivered_sticky("delivered never leaves delivered") {
            when { in_state(Delivered) }
            then { after.in_state(Delivered) }
        }
    }
}

#[test]
fn payment_flow_hierarchical_chart_native_and_ir_agreement() {
    assert_eq!(PaymentFlowPhase::COUNT, 5);
    assert_eq!(
        PaymentFlowPhase::NAMES,
        &["New", "Active::Paid", "Active::Shipped", "Refunded", "Delivered"]
    );
    assert!(PaymentFlowPhase::ActivePaid.is_in_active());
    assert!(PaymentFlowPhase::ActiveShipped.is_in_active());
    assert!(!PaymentFlowPhase::New.is_in_active());
    assert!(!PaymentFlowPhase::Delivered.is_in_active());

    let mut pf = PaymentFlow::new(PaymentFlowParams { limit: 500 }).unwrap();
    assert_eq!(pf.phase(), PaymentFlowPhase::New);
    pf.step(PaymentFlowEvent::Pay, PaymentFlowInput { amount: 250 })
        .unwrap();
    assert_eq!(pf.phase(), PaymentFlowPhase::ActivePaid);
    assert!(pf.phase().is_in_active());

    pf.step(PaymentFlowEvent::Ship, PaymentFlowInput { amount: 0 })
        .unwrap();
    assert_eq!(pf.phase(), PaymentFlowPhase::ActiveShipped);

    // Refund works from Active::Shipped via compound source `Active`!
    pf.step(PaymentFlowEvent::Refund, PaymentFlowInput { amount: 0 })
        .unwrap();
    assert_eq!(pf.phase(), PaymentFlowPhase::Refunded);
    assert_eq!(pf.state().total, 0);

    // Randomized differential check against IR
    let m = PaymentFlow::machine();
    let laws = PaymentFlow::laws();
    let step_laws = PaymentFlow::step_laws();
    let events = [
        PaymentFlowEvent::Pay,
        PaymentFlowEvent::Ship,
        PaymentFlowEvent::Refund,
        PaymentFlowEvent::Deliver,
    ];

    let mut rng = SeededRng::new(31415);
    for _run in 0..40 {
        let params = PaymentFlowParams {
            limit: rng.next_below(200),
        };
        let env = params.to_env();
        let mut native = PaymentFlow::new(params).unwrap();
        let mut ir_st = init_state(&m, &env).unwrap();
        assert_states_equivalent(&native.to_ir_state(), &ir_st, &m);

        for _step in 0..15 {
            let ev = events[rng.next_below(4) as usize];
            let inp = PaymentFlowInput {
                amount: rng.next_below(250),
            };
            let req = PaymentFlow::request_for(ev, &inp);
            let prev_ir = ir_st.clone();
            native.step(ev, inp).unwrap();
            let (next_ir, flags_env) = step_state(&m, &env, &ir_st, &req).unwrap();
            assert_states_equivalent(&native.to_ir_state(), &next_ir, &m);
            for law in &laws {
                assert!(eval_law(law, &env, &next_ir, &m).unwrap());
            }
            for sl in &step_laws {
                assert!(eval_step_law_concrete(
                    sl, &m, &env, &prev_ir, &next_ir, &req, &flags_env
                ));
            }
            ir_st = next_ir;
        }
    }
}

// ============================================================================
// 7. Negative verification: buggy rule produces counterexample via IR `search()`
// ============================================================================

gdp_rule! {
    pub rule UncappedBudget {
        params { b: Nat, m: Nat }
        inputs { c: Nat }
        state  { s: Nat = 0 }
        step   { s = if s < b { s + c } else { s }; }
        law bounded("spend stays within b + m") { s <= b + m }
    }
}

#[test]
fn buggy_rule_ir_finds_counterexample_matching_native_execution() {
    let m = UncappedBudget::machine();
    let laws = UncappedBudget::laws();
    let cex = search(&m, &laws[0], 4, 200).expect("uncapped budget must violate law");

    // Replay the IR counterexample through the compiled native Rust rule!
    let mut native = UncappedBudget::new(UncappedBudgetParams {
        b: cex.params["b"],
        m: cex.params["m"],
    })
    .unwrap();
    for req in &cex.trace {
        native
            .step(UncappedBudgetInput {
                c: req.scalars["c"],
            })
            .unwrap();
    }
    assert_eq!(native.state().s, cex.final_state.scalars["s"]);
    assert!(native.state().s > native.params().b + native.params().m);
}

// ============================================================================
// 8. Simultaneous swap, chained flags, assume-on-flag, GdpChoice state,
//    Mul vs Prod IR shape, hygiene, and custom `crate = ...` facade path
// ============================================================================

mod facade {
    pub use gdp_wired_ir as ir;
}

gdp_rule! {
    crate = facade::ir;
    pub rule SwapAndScale {
        params { init_a: Nat, init_b: Nat }
        inputs { k: Nat, next_role: Role }
        state  {
            a: Nat = init_a,
            b: Nat = init_b,
            scaled: Nat = 0,
            prod_val: Nat = 0,
            role: Role = Role::Guest,
        }
        flags {
            small_k = k <= 10;
            valid_k = small_k && k >= 1;
        }
        assume { flag::valid_k }
        step {
            a = b;
            b = a;
            scaled = 3 * k;
            prod_val = a * k;
            role = next_role;
        }
        law sum_preserved("a + b stays equal to init_a + init_b") {
            a + b == init_a + init_b
        }
    }
}

#[test]
fn simultaneous_swap_chained_flags_mul_vs_prod_and_custom_crate_path() {
    let m = SwapAndScale::machine();
    let step_st = m.step.state.as_ref().unwrap();
    // `3 * k` must compile to linear `E::Mul { k: 3, .. }`, while `a * k` compiles to `E::Prod`
    assert_eq!(step_st["scaled"], E::mul(3, E::var("k")));
    assert_eq!(step_st["prod_val"], E::prod(E::var("a"), E::var("k")));

    let params = SwapAndScaleParams {
        init_a: 7,
        init_b: 13,
    };
    let env = params.to_env();
    let mut native = SwapAndScale::new(params).unwrap();
    let mut ir_st = init_state(&m, &env).unwrap();
    assert_eq!(native.state().a, 7);
    assert_eq!(native.state().b, 13);
    assert_states_equivalent(&native.to_ir_state(), &ir_st, &m);

    // k = 0 violates `valid_k` flag used in `assume`
    let bad_inp = SwapAndScaleInput {
        k: 0,
        next_role: Role::Admin,
    };
    assert!(!native.allowed(&bad_inp));
    assert!(!allowed(&m, &env, &ir_st, &bad_inp.to_request()).unwrap());
    assert!(native.step(bad_inp).is_err());

    // Valid step swaps a and b simultaneously and sets role to Role::Admin
    let inp1 = SwapAndScaleInput {
        k: 4,
        next_role: Role::Admin,
    };
    let req1 = inp1.to_request();
    assert!(native.allowed(&inp1));
    assert!(allowed(&m, &env, &ir_st, &req1).unwrap());
    native.step(inp1).unwrap();
    let (next_ir, _) = step_state(&m, &env, &ir_st, &req1).unwrap();
    assert_eq!(native.state().a, 13);
    assert_eq!(native.state().b, 7);
    assert_eq!(native.state().scaled, 12);
    assert_eq!(native.state().prod_val, 28); // pre-state a (=7) * 4 = 28!
    assert_eq!(native.state().role, Role::Admin);
    assert_states_equivalent(&native.to_ir_state(), &next_ir, &m);
    assert!(eval_law(&SwapAndScale::laws()[0], &env, &next_ir, &m).unwrap());
    ir_st = next_ir;

    // Second swap restores (7, 13)
    let inp2 = SwapAndScaleInput {
        k: 2,
        next_role: Role::Member,
    };
    let req2 = inp2.to_request();
    native.step(inp2).unwrap();
    let (next_ir2, _) = step_state(&m, &env, &ir_st, &req2).unwrap();
    assert_eq!(native.state().a, 7);
    assert_eq!(native.state().b, 13);
    assert_eq!(native.state().prod_val, 26); // pre-state a (=13) * 2 = 26!
    assert_eq!(native.state().role, Role::Member);
    assert_states_equivalent(&native.to_ir_state(), &next_ir2, &m);
}

gdp_chart! {
    #[ir_crate = facade::ir]
    pub chart SpecificityChart {
        states {
            Active {
                initial Paid;
                Paid,
                Shipped,
            },
            Cancelled,
            Refunded,
        }
        initial Active;
        state { code: Nat = 0 }
        transitions {
            // Outer declared BEFORE inner: inner must still take priority when in Active::Shipped!
            on Cancel: Active -> Cancelled { code = 1; }
            on Cancel: Active::Shipped -> Refunded { code = 2; }
            on Ship:   Active::Paid -> Active::Shipped { code = 10; }
        }
        law valid_code("code stays <= 10") { code <= 10 }
    }
}

#[test]
fn hierarchical_chart_inner_transition_overrides_outer() {
    let m = SpecificityChart::machine();
    let env = SpecificityChartParams {}.to_env();

    // Case 1: Cancel from Active::Paid -> outer fires -> Cancelled (code = 1)
    let mut c1 = SpecificityChart::new(SpecificityChartParams {}).unwrap();
    assert_eq!(c1.phase(), SpecificityChartPhase::ActivePaid);
    let mut ir1 = init_state(&m, &env).unwrap();
    let req_cancel = SpecificityChart::request_for(SpecificityChartEvent::Cancel, &SpecificityChartInput {});
    c1.step(SpecificityChartEvent::Cancel, SpecificityChartInput {}).unwrap();
    let (ir1_next, _) = step_state(&m, &env, &ir1, &req_cancel).unwrap();
    assert_eq!(c1.phase(), SpecificityChartPhase::Cancelled);
    assert_eq!(c1.state().code, 1);
    assert_states_equivalent(&c1.to_ir_state(), &ir1_next, &m);

    // Case 2: Ship then Cancel from Active::Shipped -> inner overrides outer -> Refunded (code = 2)
    let mut c2 = SpecificityChart::new(SpecificityChartParams {}).unwrap();
    let req_ship = SpecificityChart::request_for(SpecificityChartEvent::Ship, &SpecificityChartInput {});
    c2.step(SpecificityChartEvent::Ship, SpecificityChartInput {}).unwrap();
    let (ir2_mid, _) = step_state(&m, &env, &ir1, &req_ship).unwrap();
    ir1 = ir2_mid;
    assert_eq!(c2.phase(), SpecificityChartPhase::ActiveShipped);

    c2.step(SpecificityChartEvent::Cancel, SpecificityChartInput {}).unwrap();
    let (ir2_next, _) = step_state(&m, &env, &ir1, &req_cancel).unwrap();
    assert_eq!(c2.phase(), SpecificityChartPhase::Refunded);
    assert_eq!(c2.state().code, 2);
    assert_states_equivalent(&c2.to_ir_state(), &ir2_next, &m);
}

gdp_fun! {
    crate = facade::ir;
    pub fn RoleEscalation {
        params { floor: Nat }
        inputs { role: Role, score: Nat }
        returns {
            effective: Role = if score >= floor { Role::Admin } else { role },
            bonus: Option<Nat> = if score >= floor { Some(score - floor) } else { None },
        }
        law high_score_is_admin("score >= floor grants Admin and Some bonus") {
            (score >= floor) => (out.effective == Role::Admin && out.bonus.is_some())
        }
    }
}

#[test]
fn fun_with_params_choice_and_option_return() {
    let m = RoleEscalation::machine();
    let laws = RoleEscalation::laws();
    let params = RoleEscalationParams { floor: 50 };

    for (role, score) in [(Role::Guest, 10), (Role::Member, 50), (Role::Guest, 75)] {
        let inp = RoleEscalationInput { role, score };
        let out = RoleEscalation::run(&params, &inp);
        let env = RoleEscalation::env_for(&params, &inp);
        let st = init_state(&m, &env).unwrap();
        assert_eq!(st, out.to_ir_state());
        assert!(eval_law(&laws[0], &env, &st, &m).unwrap());
    }
}

gdp_rule! {
    /// Hygiene test: user fields named `params`, `input`, `state`, `m`.
    pub rule HygieneCheck {
        params { params: Nat }
        inputs { input: Nat }
        state  { state: Nat = params, m: Nat = 0 }
        step {
            state = state + input;
            m = m + 1;
        }
        law non_decreasing("state >= params") { state >= params }
    }
}

#[test]
fn hygiene_for_reserved_rust_field_names() {
    let mut h = HygieneCheck::new(HygieneCheckParams { params: 5 }).unwrap();
    h.step(HygieneCheckInput { input: 3 }).unwrap();
    assert_eq!(h.state().state, 8);
    assert_eq!(h.state().m, 1);

    let m = HygieneCheck::machine();
    let env = h.params().to_env();
    let st0 = init_state(&m, &env).unwrap();
    let (st1, _) = step_state(&m, &env, &st0, &HygieneCheckInput { input: 3 }.to_request()).unwrap();
    assert_states_equivalent(&h.to_ir_state(), &st1, &m);
    assert!(eval_law(&HygieneCheck::laws()[0], &env, &st1, &m).unwrap());
}

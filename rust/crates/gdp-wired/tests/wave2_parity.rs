//! Wave 2 Rust DSL types & core workflows parity tests:
//! - Proc-macro `Int`, `Decimal<PLACES>`, `FixedWord<BITS>`, `Variant<T>`, `#[derive(GdpVariant)]`
//! - Programmatic `IntTerm`, `DecimalTerm` (with `RoundingMode`), `FixedWordTerm`, `VariantTerm`
//! - Core workflows: `compose`, `relational`, `mutate`, `prove_never_ends`

use gdp_wired::prelude::*;
use indexmap::IndexMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize, GdpVariant)]
pub enum LedgerAction {
    Hold,
    Credit(u64),
    Debit(u64),
}

gdp_rule! {
    pub rule SignedOverdraftAccount {
        params {
            overdraft_limit: Nat,
            max_credit: Decimal<2>,
            port_id: FixedWord<8>,
        }
        inputs {
            action: Variant<LedgerAction>,
        }
        state {
            balance: Int = 0,
            last_tag: Nat = 0,
        }
        pre {
            max_credit >= 0
        }
        flags {
            can_debit = action.tag() == LedgerAction::TAG_DEBIT
                && balance - action.payload() >= -overdraft_limit;
            can_credit = action.tag() == LedgerAction::TAG_CREDIT
                && balance + action.payload() <= max_credit;
        }
        step {
            balance = if can_credit {
                balance + action.payload()
            } else if can_debit {
                balance - action.payload()
            } else {
                balance
            };
            last_tag = action.tag();
        }
        law within_overdraft("balance never falls below -overdraft_limit") {
            balance >= -overdraft_limit
        }
        law below_credit_cap("balance never exceeds max_credit") {
            balance <= max_credit
        }
        law valid_last_tag("last_tag always valid variant tag") {
            last_tag < 3
        }
    }
}

gdp_fun! {
    pub fn SignedClamp {
        inputs {
            x: Int,
            floor: Int,
        }
        returns {
            clamped_val: Int = if x < floor { floor } else { x },
            nonneg_mag: Nat = x.abs(),
            pos_part: Nat = x.clamped(),
            neg_flag: Bool = x.is_negative(),
            q: Int = x / 4,
            r: Nat = x % 4,
        }
        law respects_floor("clamped_val >= floor") {
            out.clamped_val >= floor
        }
        law euclidean_divmod("4 * q + r == x") {
            4 * out.q + out.r == x
        }
        law rem_range("r < 4") {
            out.r < 4
        }
        law neg_matches("neg_flag iff x < 0") {
            (out.neg_flag => x < 0) && (!out.neg_flag => x >= 0)
        }
    }
}

#[test]
fn macro_int_decimal_fixedword_and_variant_prove_and_execute() {
    // 1. Kernel-checked proof of SignedOverdraftAccount
    let m = SignedOverdraftAccount::machine();
    let laws = SignedOverdraftAccount::laws();
    let v = prove_rule(&m, &laws);
    assert!(v.proven && v.checked, "SignedOverdraftAccount failed: {v:?}");

    // 2. Native compiled Rust execution matches symbolic laws
    let mut acc = SignedOverdraftAccount::new(SignedOverdraftAccountParams {
        overdraft_limit: 50,
        max_credit: 200,
        port_id: 80,
    })
    .expect("valid params");

    // FixedWord<8> runtime guard rejects > 255
    assert!(SignedOverdraftAccount::new(SignedOverdraftAccountParams {
        overdraft_limit: 50,
        max_credit: 200,
        port_id: 256,
    })
    .is_err());

    acc.step(SignedOverdraftAccountInput {
        action: LedgerAction::Debit(40),
    })
    .unwrap();
    assert_eq!(acc.state.balance, -40);
    assert_eq!(acc.state.last_tag, LedgerAction::TAG_DEBIT);

    // Overdraft attempt (-40 - 20 = -60 < -50) is denied!
    acc.step(SignedOverdraftAccountInput {
        action: LedgerAction::Debit(20),
    })
    .unwrap();
    assert_eq!(acc.state.balance, -40);

    acc.step(SignedOverdraftAccountInput {
        action: LedgerAction::Credit(100),
    })
    .unwrap();
    assert_eq!(acc.state.balance, 60);
    assert_eq!(acc.state.last_tag, LedgerAction::TAG_CREDIT);

    // 3. Stateless signed gdp_fun! proves and executes with exact Euclidean div/mod
    let fm = SignedClamp::machine();
    let fl = SignedClamp::laws();
    let fv = prove_decision(&fm, &fl);
    assert!(fv.proven && fv.checked, "SignedClamp failed: {fv:?}");

    let out = SignedClamp::run(&SignedClampInput { x: -7, floor: -5 });
    assert_eq!(out.clamped_val, -5);
    assert_eq!(out.nonneg_mag, 7);
    assert_eq!(out.pos_part, 0);
    assert!(out.neg_flag);
    assert_eq!(out.q, -2);
    assert_eq!(out.r, 1);
    assert_eq!(4 * out.q + out.r as i64, -7);
}

#[test]
fn programmatic_decimal_rounding_and_fixed_word_prove_via_kernel() {
    // 1. Decimal rounding (HalfUp / HalfEven / HalfDown / HalfAway) stays on tick
    let mut r = RuleBuilder::new("decimal_tick_round");
    r.register_div_mod(5);
    r.register_div_mod(10);
    r.register_div_mod(2);
    let price = r.decimal_param("price", 2);
    let rounded = price.round_to_ticks(5, RoundingMode::HalfEven);
    let _st = r.decimal_state("out_price", &rounded);
    let out_price = DecimalTerm::var("out_price", 2);
    let on_tick_law = r.law("on_5cent_tick", out_price.on_tick(5));
    let m = r.build();
    let v = prove_decision(&m, &[on_tick_law]);
    assert!(v.proven && v.checked, "decimal HalfEven tick proof failed: {v:?}");

    // 2. FixedWordTerm 8-bit saturating add stays within [0, 255]
    let mut fw = RuleBuilder::new("u8_sat_counter");
    let inc = fw.fixed_word_input("inc", 8, false);
    let cnt = fw.fixed_word_state("cnt", &FixedWordTerm::konst(8, false, 0));
    let next = cnt.add(&inc, OverflowMode::Saturate);
    fw.set_fixed_word_state(&cnt, &next);
    let bounded = fw.law("u8_bounded", cnt.limb_bounds());
    let fwm = fw.build();
    let fv = prove_rule(&fwm, &[bounded]);
    assert!(fv.proven && fv.checked, "FixedWordTerm u8 saturating add failed: {fv:?}");
}

#[test]
fn wave2_workflows_compose_relational_mutate_nonterm() {
    // Build a simple bounded counter machine
    let mut r = RuleBuilder::new("quota");
    let cap = r.param("cap");
    let amt = r.input("amt");
    let _secret = r.input("secret");
    let used = r.state("used", 0);
    let ok = r.flag("ok", (used.clone() + amt.clone()).at_most(cap.clone()));
    r.set_state(&used, when(ok, used.clone() + amt, used.clone()));
    let m = r.build();
    let laws = vec![Law::new("under_cap", C::le(E::var("used"), E::var("cap")))];

    // 1. Composition: product & refinement
    let prod = product(&m, &m, &ProductOptions::default()).unwrap();
    let v_prod = prove_rule(&prod, &agree_laws(&m));
    assert!(v_prod.proven && v_prod.checked);

    // 2. Relational: noninterference of `used` from `secret`
    let ni = noninterference(&m, &["secret"], &["used"], RefusalPolicy::Same).unwrap();
    let mut opts = ProveOptions::default();
    let v_ni = prove_two_runs(&ni, None, None, &mut opts);
    assert!(v_ni.proven && v_ni.checked);

    // 3. Mutation testing: catches guard negation & branch swap
    let mut_rep = check_law_mutations(&m, &laws, false, &MutateOptions::default());
    assert!(mut_rep.baseline_proven && mut_rep.killed >= 2);

    // 4. Nontermination: infinite loop proven by recurrent set & verified by check_recur
    let mut l_state = IndexMap::new();
    l_state.insert("x".to_string(), E::konst(1));
    let mut l_body = IndexMap::new();
    l_body.insert("x".to_string(), E::add(E::var("x"), E::konst(1)));
    let lp = Loop {
        name: "count_forever".to_string(),
        params: vec![],
        inputs: vec![],
        state: l_state,
        cond: C::le(E::konst(1), E::var("x")),
        body: l_body,
        pre: None,
        assume: None,
    };
    let recur = prove_never_ends(&lp).expect("must find nontermination certificate");
    assert!(gdp_wired::kernel::check_recur(&lp, &recur));
}

//! Integration tests for RustHornBelt `(now, fin)` prophecy-variable `&mut` borrow verification
//! (`gdp_wired_workflows::prophecy`) and Rattle-style `ClaimBoundary` / `TrustReport` integration.

use gdp_wired_ir::{C, E};
use gdp_wired_workflows::prophecy::{
    ProphecyBoolExpr, ProphecyBorrow, ProphecyCallArg, ProphecyContract, ProphecyFunction,
    ProphecyObligationKind, ProphecyParam, ProphecyReturn, ProphecyStatus, ProphecyStmt,
    ProphecyValExpr, RESULT_FIN_VAR, RESULT_NOW_VAR, fin_var, now_var, verify_prophecy_module,
    verify_prophecy_rust,
};
use gdp_wired_workflows::trust_report::TrustReport;

// =================================================================================================
// 1. Source-Level Rust `&mut` Verification (Examples 1, 2, 3 + Advanced Prophecy Patterns)
// =================================================================================================

#[test]
fn example1_transfer_proves_conservation_and_monotonicity_kernel_checked() {
    let src = r#"
        /// Transfers `amt` from `from` to `to` while conserving total value.
        /// requires: amt <= from.now
        /// ensures: from.fin + to.fin == from.now + to.now && to.fin >= to.now
        pub fn transfer(from: &mut u64, to: &mut u64, amt: u64) {
            *from -= amt;
            *to += amt;
        }
    "#;

    let report = verify_prophecy_rust(src);
    assert!(
        report.all_proven,
        "expected transfer to prove cleanly, got: {report:#?}"
    );
    assert!(report.refusals.is_empty());
    assert_eq!(report.functions.len(), 1);

    let f = &report.functions[0];
    assert_eq!(f.name, "transfer");
    assert_eq!(f.status, ProphecyStatus::Proven);
    assert!(f.kernel_checked);
    assert!(!f.returns_mut);
    assert_eq!(f.borrows.len(), 2);
    assert_eq!(f.borrows[0], ProphecyBorrow::new("from"));
    assert_eq!(f.borrows[1], ProphecyBorrow::new("to"));
    // Both NoUnderflow (`amt <= from.now`) and Postcondition are kernel-checked!
    assert!(f
        .obligations
        .iter()
        .any(|o| o.kind == ProphecyObligationKind::NoUnderflow && o.kernel_checked));
    assert!(f
        .obligations
        .iter()
        .any(|o| o.kind == ProphecyObligationKind::Postcondition && o.kernel_checked));
    assert!(f.obligations.iter().all(|o| o.proof_digest.is_some()));
}

#[test]
fn example2_pick_max_and_bump_max_proves_modularly_via_prophecy_variables() {
    let src = r#"
        /// ensures: (a.now >= b.now => result.now == a.now && a.fin == result.fin && b.fin == b.now)
        ///       && (a.now < b.now  => result.now == b.now && b.fin == result.fin && a.fin == a.now)
        pub fn pick_max<'a>(a: &'a mut u64, b: &'a mut u64) -> &'a mut u64 {
            if *a >= *b {
                a
            } else {
                b
            }
        }

        /// ensures: a.fin + b.fin == a.now + b.now + 1
        /// ensures: a.fin >= a.now && b.fin >= b.now
        /// ensures: max(a.fin, b.fin) == max(a.now, b.now) + 1
        pub fn bump_max(a: &mut u64, b: &mut u64) {
            *pick_max(a, b) += 1;
        }
    "#;

    let report = verify_prophecy_rust(src);
    assert!(
        report.all_proven,
        "expected pick_max + bump_max to prove cleanly, got: {report:#?}"
    );
    assert_eq!(report.functions.len(), 2);

    let pick = &report.functions[0];
    assert_eq!(pick.name, "pick_max");
    assert!(pick.returns_mut);
    assert_eq!(pick.status, ProphecyStatus::Proven);
    assert!(pick.kernel_checked);

    let bump = &report.functions[1];
    assert_eq!(bump.name, "bump_max");
    assert!(!bump.returns_mut);
    assert_eq!(bump.status, ProphecyStatus::Proven);
    assert!(bump.kernel_checked);
    assert_eq!(bump.assumed_callees, vec!["pick_max".to_string()]);
}

#[test]
fn example3_broken_transfer_refuted_with_concrete_counterexample_witness() {
    let src = r#"
        /// requires: amt <= from.now
        /// ensures: from.fin + to.fin == from.now + to.now && to.fin >= to.now
        pub fn broken_transfer(from: &mut u64, to: &mut u64, amt: u64) {
            // Bug: forgot `*from -= amt;`!
            *to += amt;
        }
    "#;

    let report = verify_prophecy_rust(src);
    assert!(!report.all_proven);
    assert_eq!(report.functions.len(), 1);

    let f = &report.functions[0];
    assert_eq!(f.name, "broken_transfer");
    assert_eq!(f.status, ProphecyStatus::Refuted);
    assert!(!f.kernel_checked);
    let wit = f
        .counterexample
        .as_ref()
        .expect("broken transfer must produce a concrete counterexample witness");
    let amt = *wit.get("amt").expect("witness contains amt");
    let from_now = *wit.get("from$now").expect("witness contains from$now");
    let to_now = *wit.get("to$now").expect("witness contains to$now");
    let from_fin = *wit.get("from$fin").expect("witness contains from$fin");
    let to_fin = *wit.get("to$fin").expect("witness contains to$fin");
    // Witness satisfies requires (`amt <= from.now`) and violates conservation (`from.fin + to.fin != from.now + to.now`).
    assert!(amt <= from_now, "witness must satisfy requires: {wit:?}");
    assert_ne!(
        from_fin + to_fin,
        from_now + to_now,
        "witness must violate conservation: {wit:?}"
    );
}

#[test]
fn conditional_reborrow_pick_bool_chained_reborrows_and_local_mut_borrows() {
    let src = r#"
        // ensures: (cond => now(result) == now(a) && fin(a) == fin(result) && fin(b) == now(b))
        //       && (!cond => now(result) == now(b) && fin(b) == fin(result) && fin(a) == now(a))
        pub fn pick<'a>(cond: bool, a: &'a mut u64, b: &'a mut u64) -> &'a mut u64 {
            if cond { a } else { b }
        }

        // ensures: fin(a) + fin(b) == now(a) + now(b) + 1
        pub fn bump_picked(cond: bool, a: &mut u64, b: &mut u64) {
            *pick(cond, a, b) += 1;
        }

        /// ensures: (a.now >= b.now => result.now == a.now && a.fin == result.fin && b.fin == b.now)
        ///       && (a.now < b.now  => result.now == b.now && b.fin == result.fin && a.fin == a.now)
        pub fn pick_max<'a>(a: &'a mut u64, b: &'a mut u64) -> &'a mut u64 {
            if *a >= *b { a } else { b }
        }

        /// Chained `&mut`-returning helper calls + repeated reborrow!
        /// ensures: a.fin + b.fin + c.fin == a.now + b.now + c.now + 2
        pub fn bump_max3_twice(a: &mut u64, b: &mut u64, c: &mut u64) {
            let ab = pick_max(a, b);
            let top = pick_max(ab, c);
            *top += 1;
            *pick_max(a, b) += 1;
        }

        /// Reborrow via `if` into local borrow `r`, mutate `*r`, and return `r`.
        /// ensures: (cond => result.now == a.now + 1 && a.fin == result.fin && b.fin == b.now)
        ///       && (!cond => result.now == b.now + 1 && b.fin == result.fin && a.fin == a.now)
        pub fn pick_and_bump<'a>(cond: bool, a: &'a mut u64, b: &'a mut u64) -> &'a mut u64 {
            let r = if cond { a } else { b };
            *r += 1;
            r
        }

        /// Local `let mut` scalars passed by `&mut` into a `&mut`-returning helper!
        /// ensures: result == x + y + 1
        pub fn sum_after_bump(x: u64, y: u64) -> u64 {
            let mut a = x;
            let mut b = y;
            *pick_max(&mut a, &mut b) += 1;
            a + b
        }

        /// Swap preserves sum and exchanges exact values.
        /// ensures: a.fin == b.now && b.fin == a.now && a.fin + b.fin == a.now + b.now
        pub fn swap_pair(a: &mut u64, b: &mut u64) {
            std::mem::swap(a, b);
        }
    "#;

    let report = verify_prophecy_rust(src);
    assert!(
        report.all_proven,
        "expected all prophecy patterns to prove cleanly, got: {report:#?}"
    );
    assert_eq!(report.functions.len(), 7);
    assert!(report
        .functions
        .iter()
        .all(|f| f.status == ProphecyStatus::Proven && f.kernel_checked));
}

#[test]
fn struct_mut_fields_and_impl_methods_prove_cleanly() {
    let src = r#"
        pub struct Wallet {
            pub balance: u64,
            pub spent: u64,
        }

        impl Wallet {
            /// requires: amt <= self.balance.now
            /// ensures: self.balance.fin + self.spent.fin == self.balance.now + self.spent.now
            /// ensures: self.spent.fin == self.spent.now + amt
            pub fn spend(&mut self, amt: u64) {
                self.balance -= amt;
                self.spent += amt;
            }

            /// ensures: result.now == self.balance.now && self.balance.fin == result.fin && self.spent.fin == self.spent.now
            pub fn balance_mut(&mut self) -> &mut u64 {
                &mut self.balance
            }
        }

        /// requires: amt <= w1.balance.now
        /// ensures: w1.balance.fin + w2.balance.fin == w1.balance.now + w2.balance.now
        /// ensures: w1.spent.fin == w1.spent.now && w2.spent.fin == w2.spent.now
        pub fn move_balance(w1: &mut Wallet, w2: &mut Wallet, amt: u64) {
            let b1 = w1.balance_mut();
            *b1 -= amt;
            *w2.balance_mut() += amt;
        }
    "#;

    let report = verify_prophecy_rust(src);
    assert!(
        report.all_proven,
        "expected struct &mut fields and methods to prove cleanly, got: {report:#?}"
    );
    assert_eq!(report.functions.len(), 3);
    assert!(report.functions[0].borrows.len() == 2);
}

#[test]
fn modular_callee_precondition_checked_and_violation_refuted() {
    let src = r#"
        /// requires: amt <= x.now
        /// ensures: x.fin + amt == x.now
        pub fn withdraw(x: &mut u64, amt: u64) {
            *x -= amt;
        }

        /// Caller satisfies `withdraw`'s precondition via guard.
        /// ensures: x.fin <= x.now
        pub fn safe_withdraw(x: &mut u64, amt: u64) {
            if *x >= amt {
                withdraw(x, amt);
            }
        }

        /// Caller violates `withdraw`'s precondition (`amt` may exceed `*x`).
        /// ensures: x.fin <= x.now
        pub fn unsafe_withdraw(x: &mut u64, amt: u64) {
            withdraw(x, amt);
        }
    "#;

    let report = verify_prophecy_rust(src);
    assert!(!report.all_proven);
    assert_eq!(report.functions.len(), 3);

    let withdraw = report.functions.iter().find(|f| f.name == "withdraw").unwrap();
    assert_eq!(withdraw.status, ProphecyStatus::Proven);
    assert!(withdraw.kernel_checked);

    let safe_w = report
        .functions
        .iter()
        .find(|f| f.name == "safe_withdraw")
        .unwrap();
    assert_eq!(safe_w.status, ProphecyStatus::Proven);
    assert!(safe_w.kernel_checked);
    assert!(safe_w
        .obligations
        .iter()
        .any(|o| o.kind == ProphecyObligationKind::CallPrecondition && o.kernel_checked));

    let unsafe_w = report
        .functions
        .iter()
        .find(|f| f.name == "unsafe_withdraw")
        .unwrap();
    assert_eq!(unsafe_w.status, ProphecyStatus::Refuted);
    assert!(!unsafe_w.kernel_checked);
    assert!(unsafe_w
        .obligations
        .iter()
        .any(|o| o.kind == ProphecyObligationKind::CallPrecondition
            && o.status == ProphecyStatus::Refuted));
}

#[test]
fn missing_underflow_precondition_caught_fail_closed() {
    let src = r#"
        /// ensures: x.fin <= x.now
        pub fn unchecked_dec(x: &mut u64) {
            *x -= 1;
        }
    "#;

    let report = verify_prophecy_rust(src);
    assert!(!report.all_proven);
    let f = &report.functions[0];
    assert_eq!(f.status, ProphecyStatus::Refuted);
    assert!(f
        .obligations
        .iter()
        .any(|o| o.kind == ProphecyObligationKind::NoUnderflow
            && o.status == ProphecyStatus::Refuted));
    let wit = f.counterexample.as_ref().expect("underflow witness");
    assert_eq!(wit.get("x$now").copied(), Some(0));
}

// =================================================================================================
// 2. Fail-Closed Refusals on Unsupported Rust Constructs
// =================================================================================================

#[test]
fn fail_closed_refusals_on_raw_ptrs_interior_mut_loops_unsafe_floats_recursion_and_aliasing() {
    // 1. Raw pointers
    let raw_ptr = verify_prophecy_rust("pub fn bad_ptr(p: *mut u64) { let _ = p; }");
    assert!(!raw_ptr.all_proven);
    assert_eq!(raw_ptr.functions[0].status, ProphecyStatus::Refused);
    assert!(raw_ptr.functions[0].refusals[0].contains("raw pointer"));

    // 2. Interior mutability: Cell & RefCell
    let cell_src = verify_prophecy_rust(
        "use std::cell::Cell; pub fn bad_cell(c: &Cell<u64>) { let _ = c; }",
    );
    assert!(!cell_src.all_proven);
    assert_eq!(cell_src.functions[0].status, ProphecyStatus::Refused);
    assert!(cell_src.functions[0].refusals[0].contains("interior mutability"));

    let refcell_src = verify_prophecy_rust(
        "use std::cell::RefCell; pub fn bad_refcell(c: &RefCell<u64>) { let _ = c; }",
    );
    assert!(!refcell_src.all_proven);
    assert_eq!(refcell_src.functions[0].status, ProphecyStatus::Refused);
    assert!(refcell_src.functions[0].refusals[0].contains("interior mutability"));

    // 3. Loops without invariants
    let loop_src = verify_prophecy_rust(
        r#"
        /// ensures: x.fin >= x.now
        pub fn bad_loop(x: &mut u64, n: u64) {
            let mut i = 0;
            while i < n {
                *x += 1;
                i += 1;
            }
        }
        "#,
    );
    assert!(!loop_src.all_proven);
    assert_eq!(loop_src.functions[0].status, ProphecyStatus::Refused);
    assert!(loop_src.functions[0].refusals[0].contains("loops"));

    // 4. Unsafe block & unsafe fn
    let unsafe_block = verify_prophecy_rust(
        r#"
        /// ensures: x.fin == x.now
        pub fn bad_unsafe(x: &mut u64) {
            unsafe { *x += 0; }
        }
        "#,
    );
    assert!(!unsafe_block.all_proven);
    assert_eq!(unsafe_block.functions[0].status, ProphecyStatus::Refused);
    assert!(unsafe_block.functions[0].refusals[0].contains("unsafe"));

    let unsafe_fn = verify_prophecy_rust("pub unsafe fn bad_unsafe_fn(x: &mut u64) { *x += 1; }");
    assert!(!unsafe_fn.all_proven);
    assert_eq!(unsafe_fn.functions[0].status, ProphecyStatus::Refused);

    // 5. Floats
    let float_src = verify_prophecy_rust("pub fn bad_float(x: &mut f64) { *x += 1.0; }");
    assert!(!float_src.all_proven);
    assert_eq!(float_src.functions[0].status, ProphecyStatus::Refused);
    assert!(float_src.functions[0].refusals[0].contains("floating-point"));

    // 6. Recursion
    let rec_src = verify_prophecy_rust(
        r#"
        /// ensures: x.fin >= x.now
        pub fn rec(x: &mut u64) {
            if *x > 0 {
                rec(x);
            }
        }
        "#,
    );
    assert!(!rec_src.all_proven);
    assert!(rec_src
        .refusals
        .iter()
        .any(|r| r.contains("recursive call cycle")));

    // 7. Aliased `&mut` call arguments
    let alias_src = verify_prophecy_rust(
        r#"
        /// ensures: a.fin == a.now + 1 && b.fin == b.now + 1
        pub fn inc2(a: &mut u64, b: &mut u64) {
            *a += 1;
            *b += 1;
        }
        /// ensures: x.fin == x.now + 2
        pub fn aliased_call(x: &mut u64) {
            inc2(x, x);
        }
        "#,
    );
    assert!(!alias_src.all_proven);
    let aliased = alias_src
        .functions
        .iter()
        .find(|f| f.name == "aliased_call")
        .unwrap();
    assert_eq!(aliased.status, ProphecyStatus::Refused);
    assert!(aliased.refusals[0].contains("aliased"));

    // 8. `.fin` in `requires:` is rejected fail-closed
    let bad_req = verify_prophecy_rust(
        r#"
        /// requires: x.fin >= 1
        /// ensures: x.fin >= 1
        pub fn bad_contract(x: &mut u64) { *x += 1; }
        "#,
    );
    assert!(!bad_req.all_proven);
    assert_eq!(bad_req.functions[0].status, ProphecyStatus::Refused);
}

// =================================================================================================
// 3. Direct Programmatic Prophecy IR (`ProphecyFunction` / `ProphecyContract`)
// =================================================================================================

#[test]
fn programmatic_prophecy_ir_conditional_reborrow_proves_kernel_checked() {
    let pick_contract = ProphecyContract::new(
        Vec::new(),
        vec![C::and(vec![
            C::implies(
                C::eq(E::var("cond"), E::konst(1)),
                C::and(vec![
                    C::eq(E::var(RESULT_NOW_VAR), E::var(now_var("a"))),
                    C::eq(E::var(fin_var("a")), E::var(RESULT_FIN_VAR)),
                    C::eq(E::var(fin_var("b")), E::var(now_var("b"))),
                ]),
            ),
            C::implies(
                C::not(C::eq(E::var("cond"), E::konst(1))),
                C::and(vec![
                    C::eq(E::var(RESULT_NOW_VAR), E::var(now_var("b"))),
                    C::eq(E::var(fin_var("b")), E::var(RESULT_FIN_VAR)),
                    C::eq(E::var(fin_var("a")), E::var(now_var("a"))),
                ]),
            ),
        ])],
    );

    let pick_fn = ProphecyFunction {
        name: "pick".into(),
        params: vec![
            ProphecyParam::boolean("cond"),
            ProphecyParam::mut_nat("a"),
            ProphecyParam::mut_nat("b"),
        ],
        ret: ProphecyReturn::MutNat,
        contract: pick_contract,
        body: vec![ProphecyStmt::If {
            cond: ProphecyBoolExpr::var("cond"),
            then_body: vec![ProphecyStmt::ReturnMut("a".into())],
            else_body: vec![ProphecyStmt::ReturnMut("b".into())],
        }],
    };

    let bump_fn = ProphecyFunction {
        name: "bump".into(),
        params: vec![
            ProphecyParam::boolean("cond"),
            ProphecyParam::mut_nat("a"),
            ProphecyParam::mut_nat("b"),
        ],
        ret: ProphecyReturn::Unit,
        contract: ProphecyContract::new(
            Vec::new(),
            vec![C::eq(
                E::add(E::var(fin_var("a")), E::var(fin_var("b"))),
                E::add(
                    E::add(E::var(now_var("a")), E::var(now_var("b"))),
                    E::konst(1),
                ),
            )],
        ),
        body: vec![
            ProphecyStmt::CallMut {
                callee: "pick".into(),
                args: vec![
                    ProphecyCallArg::Bool(ProphecyBoolExpr::var("cond")),
                    ProphecyCallArg::MutBorrow("a".into()),
                    ProphecyCallArg::MutBorrow("b".into()),
                ],
                dest: "r".into(),
            },
            ProphecyStmt::Write {
                target: "r".into(),
                value: ProphecyValExpr::add(ProphecyValExpr::deref("r"), ProphecyValExpr::konst(1)),
            },
            ProphecyStmt::Expire("r".into()),
            ProphecyStmt::ReturnUnit,
        ],
    };

    let report = verify_prophecy_module(&[pick_fn, bump_fn]);
    assert!(report.all_proven, "programmatic prophecy module failed: {report:#?}");
    assert!(report
        .functions
        .iter()
        .all(|f| f.status == ProphecyStatus::Proven && f.kernel_checked));
}

// =================================================================================================
// 4. TrustReport::record_prophecy + ClaimBoundary / ThreatSummary Integration
// =================================================================================================

#[test]
fn trust_report_records_prophecy_and_exposes_rattle_style_claim_boundaries() {
    let summary = TrustReport::default_threat_summary();
    assert!(summary.total_layers >= 10);
    assert!(summary.trusted_layers.iter().any(|l| l == "gdp-wired-ir"));
    assert!(summary.trusted_layers.iter().any(|l| l == "gdp-wired-kernel"));
    assert!(summary
        .trusted_layers
        .iter()
        .any(|l| l == "gdp-wired-workflows::prophecy"));
    assert!(summary.untrusted_layers.iter().any(|l| l == "gdp-wired-solver"));
    assert!(summary.untrusted_layers.iter().any(|l| l == "gdp-wired-discover"));
    assert!(summary.untrusted_layers.iter().any(|l| l == "gdp-wired-ffi"));

    // Clean prophecy report enters `proved` under `kernel:prophecy` and assumptions enter `trusted`!
    let ok_src = r#"
        /// requires: amt <= from.now
        /// ensures: from.fin + to.fin == from.now + to.now && to.fin >= to.now
        pub fn transfer(from: &mut u64, to: &mut u64, amt: u64) {
            *from -= amt;
            *to += amt;
        }
    "#;
    let ok_rep = verify_prophecy_rust(ok_src);
    let mut trust = TrustReport::new();
    trust.record_prophecy(&ok_rep);
    assert!(trust.is_clean(), "expected clean TrustReport:\n{}", trust.render_text());
    assert!(trust
        .proved
        .iter()
        .any(|e| e.scope == "kernel:prophecy" && e.name == "prophecy::transfer"));
    assert!(trust
        .trusted
        .iter()
        .any(|e| e.scope == "tcb:prophecy_assumption"));

    // Tampered unchecked prophecy report MUST be refused into `unproved`!
    let mut tampered = ok_rep.clone();
    tampered.functions[0].kernel_checked = false;
    let mut trust_tampered = TrustReport::new();
    trust_tampered.record_prophecy(&tampered);
    assert!(!trust_tampered.is_clean());
    assert!(trust_tampered
        .unproved
        .iter()
        .any(|e| e.scope == "prophecy:unchecked"));

    // Refuted prophecy report marks TrustReport unclean with counterexample detail!
    let bad_rep = verify_prophecy_rust(
        r#"
        /// requires: amt <= from.now
        /// ensures: from.fin + to.fin == from.now + to.now
        pub fn bad_transfer(from: &mut u64, to: &mut u64, amt: u64) {
            *to += amt;
        }
        "#,
    );
    let mut trust_bad = TrustReport::new();
    trust_bad.record_prophecy(&bad_rep);
    assert!(!trust_bad.is_clean());
    assert!(trust_bad
        .unproved
        .iter()
        .any(|e| e.scope == "prophecy:refuted"));
}

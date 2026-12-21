//! Zero-cost Ghosts of Departed Proofs (GDP) for Rust (`gdp-wired-gdp`).
//!
//! Joins Rust's compile-time lifetime branding (inspired by `ghost-cell`, `generativity`, and
//! `@gdp-ts/core`) with `gdp-wired`'s kernel-checked proofs:
//!
//! - [`name`], [`name2`], [`name3`] mint fresh **invariant** lifetimes attached to [`Named<'id, T>`]
//!   (and copyable zero-sized [`Brand<'id>`] tokens), so distinct values can never unify or be
//!   swapped across proof boundaries.
//! - [`define_proof!`] declares a sealed proof tag with a module-private [`Prover<Tag>`]
//!   capability token that external modules cannot forge.
//! - [`Proof<Tag, Names>`] is strictly zero-sized (`size_of == 0`) with a crate-private
//!   constructor: it is minted solely by verified [`Guard`] and [`Gate`] instances.
//! - [`Guard<Tag>`] enforces stateless proven checks (refusing empty laws, missing flags,
//!   failing preconditions, unverified verdicts, or assumption-tainted verdicts) and fails closed
//!   on disallowed requests.
//! - [`Gate<Tag>`] enforces stateful proven machines (refusing empty laws+step laws, missing
//!   flags, failing preconditions, or unverified verdicts), leaves state untouched on disallowed
//!   requests, and supports explicit state persistence via [`Gate::state`] / [`Gate::restore_state`].

// `Unproven` carries the full `Verdict` inline (for direct `.verdict` inspection on failed
// Guard/Gate construction — a cold startup path, never the hot `mint`/`request` path).
#![allow(clippy::result_large_err)]

pub mod brand;
pub mod gate;
pub mod ghost_cell;
pub mod guard;
pub mod proof;
pub mod verify;

pub use brand::{name, name2, name3, Brand, Named};
pub use gate::Gate;
pub use ghost_cell::{GhostCell, GhostToken};
pub use guard::Guard;
pub use proof::{Proof, ProofTag, Prover};
pub use verify::{FnVerifier, ProofVerifier, Unproven};

// Re-export the core IR types appearing in Guard / Gate / ProofVerifier signatures.
pub use gdp_wired_ir::{
    all, any, max, min, not, when, Cond, Env, EvalError, Law, Machine, MapRef, Request,
    RuleBuilder, State, StepLaw, Term, Verdict,
};

/// Convenience constructor mirroring `core/gdp.ts`'s `guard(...)`.
pub fn guard<Tag, F>(
    prover: Prover<Tag>,
    machine: Machine,
    flag: impl Into<String>,
    params: Env,
    laws: Vec<Law>,
    verify: F,
) -> Result<Guard<Tag>, Unproven>
where
    F: FnOnce(&Machine, &[Law]) -> Verdict,
{
    Guard::new(prover, machine, flag, params, laws, verify)
}

/// Convenience constructor mirroring `core/gdp.ts`'s `gate(...)`.
#[allow(clippy::too_many_arguments)]
pub fn gate<Tag, F>(
    prover: Prover<Tag>,
    machine: Machine,
    flag: impl Into<String>,
    params: Env,
    laws: Vec<Law>,
    step_laws: Vec<StepLaw>,
    initial_state: Option<State>,
    verify: F,
) -> Result<Gate<Tag>, Unproven>
where
    F: FnOnce(&Machine, &[Law], &[StepLaw]) -> Verdict,
{
    Gate::new(
        prover,
        machine,
        flag,
        params,
        laws,
        step_laws,
        initial_state,
        verify,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use gdp_wired_ir::SAFE_MAX;
    use std::collections::BTreeMap;
    use std::mem::{align_of, size_of};

    // --- Trusted module: document access control (Guard) ----------------------------------------
    mod access_auth {
        use super::*;

        define_proof!(
            /// Proof that a user is permitted to read a document.
            pub struct CanRead;
            /// Secondary proof tag demonstrating multi-tag support in one module.
            pub struct CanAdmin => CAN_ADMIN;
        );

        // Role encodings: 0 = guest, 1 = staff, 2 = admin.
        pub const GUEST: u64 = 0;
        pub const STAFF: u64 = 1;
        pub const ADMIN: u64 = 2;

        pub fn access_machine() -> (Machine, Vec<Law>) {
            let mut r = RuleBuilder::new("document access");
            let role = r.input("role");
            let has_clearance = r.input("has_clearance");
            let clearance = r.input("clearance");
            let level = r.input("level");
            let has_same_dept = r.input("has_same_dept");
            let same_dept = r.input("same_dept");

            // Domain assumptions: valid role (0..=2), valid levels/clearances (0..=3), booleans (0..=1).
            r.assume(all([
                role.at_most(2),
                has_clearance.at_most(1),
                clearance.at_most(3),
                level.at_most(3),
                has_same_dept.at_most(1),
                same_dept.at_most(1),
            ]));

            let cleared = has_clearance.eq_to(1).and(level.at_most(&clearance));
            let in_dept = has_same_dept.eq_to(1).and(same_dept.eq_to(1));

            let guest_ok = role.eq_to(GUEST).and(level.eq_to(0));
            let staff_ok = role.eq_to(STAFF).and(cleared.clone()).and(in_dept.clone());
            let admin_ok = role.eq_to(ADMIN).and(cleared.clone());
            let permit = r.flag("permit", any([guest_ok, staff_ok, admin_ok]));

            let laws = vec![
                r.law(
                    "without a clearance on file, only public documents",
                    has_clearance.eq_to(0).and(permit.clone()).implies(level.eq_to(0)),
                ),
                r.law(
                    "above public, clearance covers level",
                    permit.clone().and(level.gt(0)).implies(cleared),
                ),
                r.law(
                    "staff need a known same-department fact",
                    role.eq_to(STAFF).and(permit).implies(in_dept),
                ),
            ];
            (r.build(), laws)
        }

        pub fn build_guard(
            verify: impl FnOnce(&Machine, &[Law]) -> Verdict,
        ) -> Result<Guard<CanRead>, Unproven> {
            let (m, laws) = access_machine();
            Guard::new(CanRead::prover(), m, "permit", Env::new(), laws, verify)
        }

        pub fn build_guard_from_verified(verdict: Verdict) -> Result<Guard<CanRead>, Unproven> {
            let (m, laws) = access_machine();
            Guard::from_verified(CanRead::prover(), m, "permit", Env::new(), laws, verdict)
        }

        pub fn build_guard_with_verifier<V: ProofVerifier + ?Sized>(
            verifier: &V,
        ) -> Result<Guard<CanRead>, Unproven> {
            let (m, laws) = access_machine();
            Guard::with_verifier(CanRead::prover(), m, "permit", Env::new(), laws, verifier)
        }

        pub fn admin_prover() -> Prover<CanAdmin> {
            CAN_ADMIN
        }

        pub fn can_read_prover() -> Prover<CanRead> {
            CanRead::prover()
        }
    }

    // --- Trusted module: one-time reset tokens (Gate) -------------------------------------------
    mod token_auth {
        use super::*;

        define_proof!(
            /// Proof that a one-time token was validly redeemed on this step.
            pub struct Redeemed;
        );

        pub const OP_ISSUE: u64 = 0;
        pub const OP_REDEEM: u64 = 1;

        pub fn token_machine() -> (Machine, Vec<Law>) {
            let mut r = RuleBuilder::new("one-time tokens");
            let op = r.input("op");
            let token = r.input("token");
            let issued = r.map("Issued", 0);
            let used = r.map("Used", 0);

            r.assume(op.at_most(1));

            let issue = r.flag("issue", op.eq_to(OP_ISSUE).and(issued.at(&token).eq_to(0)));
            let redeem = r.flag(
                "redeem",
                op.eq_to(OP_REDEEM)
                    .and(issued.at(&token).eq_to(1))
                    .and(used.at(&token).eq_to(0)),
            );

            r.set_map(issued.bump(&token, issue));
            r.set_map(used.bump(&token, redeem));

            let t = Term::var("t");
            let laws = vec![
                r.forall_law("used at most as often as issued", "t", used.at(&t).at_most(issued.at(&t))),
                r.forall_law("issued at most once", "t", issued.at(&t).at_most(1)),
            ];
            (r.build(), laws)
        }

        pub fn build_gate(
            initial_state: Option<State>,
            verify: impl FnOnce(&Machine, &[Law], &[StepLaw]) -> Verdict,
        ) -> Result<Gate<Redeemed>, Unproven> {
            let (m, laws) = token_machine();
            Gate::new(
                Redeemed::prover(),
                m,
                "redeem",
                Env::new(),
                laws,
                Vec::new(),
                initial_state,
                verify,
            )
        }

        pub fn redeemed_prover() -> Prover<Redeemed> {
            Redeemed::prover()
        }
    }

    // --- Zero-cost layout & Send/Sync guarantees ------------------------------------------------

    #[test]
    fn zero_cost_proof_and_brand_layout() {
        use access_auth::{CanAdmin, CanRead};
        use token_auth::Redeemed;

        assert_eq!(
            size_of::<Proof<CanRead, (&Named<'_, u64>, &Named<'_, u64>)>>(),
            0
        );
        assert_eq!(
            align_of::<Proof<CanRead, (&Named<'_, u64>, &Named<'_, u64>)>>(),
            1
        );
        assert_eq!(size_of::<Proof<CanRead, (Brand<'_>, Brand<'_>)>>(), 0);
        assert_eq!(size_of::<Proof<Redeemed, &Named<'_, String>>>(), 0);
        assert_eq!(size_of::<Prover<CanRead>>(), 0);
        assert_eq!(size_of::<Prover<CanAdmin>>(), 0);
        assert_eq!(size_of::<Brand<'_>>(), 0);
        assert_eq!(size_of::<Named<'_, u64>>(), size_of::<u64>());
        assert_eq!(size_of::<Named<'_, String>>(), size_of::<String>());
        assert_eq!(
            size_of::<Option<Proof<CanRead, (&Named<'_, u64>, &Named<'_, u64>)>>>(),
            1
        );

        fn assert_send_sync<T: Send + Sync>() {}
        assert_send_sync::<Brand<'static>>();
        assert_send_sync::<Prover<CanRead>>();
        assert_send_sync::<Proof<CanRead, (&'static Named<'static, u64>, &'static Named<'static, u64>)>>();
        assert_send_sync::<Guard<CanRead>>();
        assert_send_sync::<Gate<Redeemed>>();
    }

    // --- Guard: access control happy paths & fail-closed guarantees -----------------------------

    #[test]
    fn guard_access_control_permits_and_denies_and_fails_closed() {
        use access_auth::{build_guard, CanRead, ADMIN, GUEST, STAFF};

        let guard = build_guard(|m, laws| {
            assert_eq!(m.name, "document access");
            assert_eq!(laws.len(), 3);
            Verdict::proven_checked(None)
        })
        .expect("verified guard must construct");

        assert_eq!(guard.kind(), "CanRead");
        assert_eq!(guard.flag(), "permit");
        assert_eq!(guard.machine().name, "document access");

        // Sensitive consumer requiring a proof bound to the exact `user` and `doc` brands.
        fn read_document<'a, 'b, 'u, 'd>(
            user: &'a Named<'u, u64>,
            doc: &'b Named<'d, u64>,
            proof: Proof<CanRead, (&'a Named<'u, u64>, &'b Named<'d, u64>)>,
        ) -> (&'static str, u64, u64) {
            (proof.kind(), *user.value(), *doc.value())
        }

        // Sensitive consumer using non-borrowing `Brand` tokens.
        fn read_document_branded<'u, 'd>(
            user: &Named<'u, u64>,
            doc: &Named<'d, u64>,
            proof: Proof<CanRead, (Brand<'u>, Brand<'d>)>,
        ) -> (&'static str, u64, u64) {
            (proof.kind(), *user.value(), *doc.value())
        }

        let make_req = |role, has_c, c, lvl, has_d, d| {
            Request::from_scalars([
                ("role", role),
                ("has_clearance", has_c),
                ("clearance", c),
                ("level", lvl),
                ("has_same_dept", has_d),
                ("same_dept", d),
            ])
        };

        name2(7u64, 42u64, |user, doc| {
            // Admin with clearance >= level is permitted.
            let p_admin = guard
                .mint(&make_req(ADMIN, 1, 3, 2, 0, 0), (&user, &doc))
                .expect("admin with clearance 3 reading level 2 must succeed");
            assert_eq!(read_document(&user, &doc, p_admin), ("CanRead", 7, 42));

            // Guest reading public document (level 0) is permitted (testing Brand tokens too).
            let p_guest = guard
                .mint(&make_req(GUEST, 0, 0, 0, 0, 0), (user.brand(), doc.brand()))
                .expect("guest reading public doc must succeed");
            assert_eq!(read_document_branded(&user, &doc, p_guest), ("CanRead", 7, 42));

            // Staff with clearance + known same_dept is permitted.
            let p_staff = guard
                .mint(&make_req(STAFF, 1, 2, 1, 1, 1), (&user, &doc))
                .expect("staff with clearance & same dept must succeed");
            assert_eq!(p_staff.kind(), "CanRead");

            // Unprivileged / missing-fact denials:
            // Guest reading non-public doc -> denied.
            assert!(guard
                .mint(&make_req(GUEST, 0, 0, 1, 0, 0), (&user, &doc))
                .is_none());
            // Staff without same_dept fact -> denied.
            assert!(guard
                .mint(&make_req(STAFF, 1, 2, 1, 0, 0), (&user, &doc))
                .is_none());
            // Admin with no clearance on file reading level 2 -> denied.
            assert!(guard
                .mint(&make_req(ADMIN, 0, 0, 2, 0, 0), (&user, &doc))
                .is_none());
            // Admin with insufficient clearance -> denied.
            assert!(guard
                .mint(&make_req(ADMIN, 1, 1, 2, 1, 1), (&user, &doc))
                .is_none());

            // Fail closed on `assume` violations:
            // Role 99 violates `role <= 2`.
            assert!(guard
                .mint(&make_req(99, 1, 3, 0, 1, 1), (&user, &doc))
                .is_none());
            // Level 4 violates `level <= 3` even when clearance is 4 (also violates `clearance <= 3`).
            assert!(guard
                .mint(&make_req(ADMIN, 1, 4, 4, 1, 1), (&user, &doc))
                .is_none());
            // Value beyond SAFE_MAX fails closed.
            assert!(guard
                .mint(&make_req(GUEST, 0, (SAFE_MAX as u64) + 1, 0, 0, 0), (&user, &doc))
                .is_none());
        });
    }

    #[test]
    fn guard_refuses_unproven_unchecked_assumptions_and_structural_errors() {
        use access_auth::{
            access_machine, build_guard, build_guard_from_verified, build_guard_with_verifier,
            can_read_prover,
        };

        // 1. Verdict not proven (with counterexample witness).
        let mut witness = BTreeMap::new();
        witness.insert("role".to_string(), 2);
        witness.insert("level".to_string(), 2);
        let failed = Verdict::failed(
            Some("above public, clearance covers level".into()),
            "sat",
            Some("admin bypassed clearance".into()),
            Some(witness.clone()),
        );
        let err = build_guard(|_, _| failed.clone()).unwrap_err();
        assert_eq!(err.verdict.witness, Some(witness));
        let msg = err.to_string();
        assert!(msg.contains("not proven"));
        assert!(msg.contains("role=2"));
        assert!(msg.contains("admin bypassed clearance"));

        // 2. Verdict proven == true, checked == false -> refused!
        let mut unchecked = Verdict::proven_checked(None);
        unchecked.checked = false;
        let err = build_guard(|_, _| unchecked).unwrap_err();
        assert!(err.to_string().contains("kernel did not check"));

        // 3. Verdict proven && checked, but non-empty `assumes` -> refused by Guard!
        let mut tainted = Verdict::proven_checked(None);
        tainted.assumes = vec!["reachable".into()];
        let err = build_guard(|_, _| tainted.clone()).unwrap_err();
        assert!(err.to_string().contains("assumptions"));
        assert!(build_guard_from_verified(tainted).is_err());

        // 4. Empty laws -> refused (and verifier must never even be called).
        let (m, _) = access_machine();
        let err = Guard::new(
            can_read_prover(),
            m.clone(),
            "permit",
            Env::new(),
            Vec::new(),
            |_, _| panic!("verifier must not run when laws are empty"),
        )
        .unwrap_err();
        assert!(err.to_string().contains("at least one law"));

        // 5. Missing flag -> refused (and verifier must never run).
        let (_, laws) = access_machine();
        let err = Guard::new(
            can_read_prover(),
            m,
            "nonexistent_flag",
            Env::new(),
            laws,
            |_, _| panic!("verifier must not run when flag is missing"),
        )
        .unwrap_err();
        assert!(err.to_string().contains("no flag `nonexistent_flag`"));

        // 6. Failing `pre` precondition -> refused.
        let mut r = RuleBuilder::new("capped");
        let cap = r.param("cap");
        let ask = r.input("ask");
        r.pre(cap.at_least(1));
        let ok = r.flag("ok", ask.at_most(&cap));
        let law = r.law("grant within cap", ok.implies(ask.at_most(&cap)));
        let cap_m = r.build();

        let bad_params = Env::from([("cap".to_string(), 0)]);
        let err = Guard::new(
            can_read_prover(),
            cap_m.clone(),
            "ok",
            bad_params,
            vec![law.clone()],
            |_, _| Verdict::proven_checked(None),
        )
        .unwrap_err();
        assert!(err.to_string().contains("precondition"));

        // Missing declared parameter -> refused.
        let err = Guard::new(
            can_read_prover(),
            cap_m,
            "ok",
            Env::new(),
            vec![law],
            |_, _| Verdict::proven_checked(None),
        )
        .unwrap_err();
        assert!(err.to_string().contains("missing required parameter `cap`"));

        // 7. `from_verified` and `with_verifier` accept a clean checked verdict.
        let g1 = build_guard_from_verified(Verdict::proven_checked(None)).unwrap();
        assert!(g1.verdict().proven && g1.verdict().checked);

        let verifier = FnVerifier::new(|_, _, _| Verdict::proven_checked(None));
        let g2 = build_guard_with_verifier(&verifier).unwrap();
        assert_eq!(g2.flag(), "permit");
    }

    // --- Gate: one-time tokens + state persistence ----------------------------------------------

    #[test]
    fn gate_one_time_tokens_mints_once_and_persists_state() {
        use token_auth::{build_gate, Redeemed, OP_ISSUE, OP_REDEEM};

        let mut gate = build_gate(None, |m, laws, step_laws| {
            assert_eq!(m.name, "one-time tokens");
            assert_eq!(laws.len(), 2);
            assert!(step_laws.is_empty());
            Verdict::proven_checked(None)
        })
        .expect("verified gate must construct");

        assert_eq!(gate.kind(), "Redeemed");

        fn consume_reset_token<'a, 't>(
            token: &'a Named<'t, u64>,
            proof: Proof<Redeemed, &'a Named<'t, u64>>,
        ) -> (&'static str, u64) {
            (proof.kind(), *token.value())
        }

        let issue_req = |tok| Request::from_scalars([("op", OP_ISSUE), ("token", tok)]);
        let redeem_req = |tok| Request::from_scalars([("op", OP_REDEEM), ("token", tok)]);

        name(7u64, |tok7| {
            // Cannot redeem before issue.
            assert!(gate.request(&redeem_req(*tok7.value()), &tok7).is_none());

            // Issue token 7: step updates Issued[7] = 1, but `redeem` flag is false -> None.
            assert!(gate.request(&issue_req(*tok7.value()), &tok7).is_none());
            assert_eq!(gate.state().maps["Issued"].get(&7), Some(&1));
            assert_eq!(gate.state().maps["Used"].get(&7), Some(&0));

            // First redeem succeeds and mints `Some(Proof<Redeemed, &Named<'t, u64>>)`.
            let proof = gate
                .request(&redeem_req(*tok7.value()), &tok7)
                .expect("first redeem after issue must mint proof");
            assert_eq!(consume_reset_token(&tok7, proof), ("Redeemed", 7));
            assert_eq!(gate.state().maps["Used"].get(&7), Some(&1));

            // Second redeem fails: already used!
            assert!(gate.request(&redeem_req(*tok7.value()), &tok7).is_none());

            // Attempting to re-issue and redeem token 7 still fails!
            assert!(!gate.step(&issue_req(*tok7.value())));
            assert!(gate.request(&redeem_req(*tok7.value()), &tok7).is_none());
        });

        // Disallowed op=99 leaves state completely untouched.
        let before_bad = gate.state().clone();
        name(99u64, |tok99| {
            let bad = Request::from_scalars([("op", 99), ("token", *tok99.value())]);
            assert!(gate.request(&bad, &tok99).is_none());
        });
        assert_eq!(gate.state(), &before_bad);

        // State persistence with `state()`, `restore_state(...)`, and `initial_state`.
        name(42u64, |tok42| {
            assert!(!gate.step(&issue_req(*tok42.value())));
            let snapshot_issued = gate.state().clone();

            // Redeem consumes token 42.
            assert!(gate.request(&redeem_req(*tok42.value()), &tok42).is_some());
            assert!(gate.request(&redeem_req(*tok42.value()), &tok42).is_none());

            // Restoring the snapshot rewinds to issued-not-yet-used.
            gate.restore_state(snapshot_issued.clone());
            assert!(gate.request(&redeem_req(*tok42.value()), &tok42).is_some());
            assert!(gate.request(&redeem_req(*tok42.value()), &tok42).is_none());

            // Constructing a brand-new Gate from `initial_state = Some(snapshot_issued)` resumes cleanly.
            let mut resumed = build_gate(Some(snapshot_issued), |_, _, _| Verdict::proven_checked(None))
                .expect("resumed gate must construct");
            assert!(resumed.request(&redeem_req(*tok42.value()), &tok42).is_some());
            assert!(resumed.request(&redeem_req(*tok42.value()), &tok42).is_none());
        });
    }

    // --- Gate: quota + step_laws + fail-closed state preservation + refusal tests ---------------

    #[test]
    fn gate_quota_assume_preserves_state_and_refuses_bad_setup() {
        define_proof!(pub struct Served;);

        let mut r = RuleBuilder::new("quota");
        let q = r.param("q");
        let cost = r.input("cost");
        let used = r.state("used", 0);
        r.pre(q.at_least(1));
        r.assume(cost.at_least(1));
        let served = r.flag("served", (used.clone() + cost.clone()).at_most(&q));
        r.set_state(&used, when(served.clone(), used.clone() + cost.clone(), used.clone()));
        let law = r.law("usage stays within quota", used.at_most(&q));
        let step_law = r.step_law("served implies positive cost", Some(served), cost.at_least(1));
        let mach = r.build();

        let params = Env::from([("q".to_string(), 8)]);

        // Gate allows non-empty `assumes` (e.g., reachable invariants discovered by solver)
        // so long as `verdict.proven && verdict.checked`.
        let mut reachable_verdict = Verdict::proven_checked(None);
        reachable_verdict.assumes = vec!["reachable".into()];

        let mut g = Gate::from_verified(
            Served::prover(),
            mach.clone(),
            "served",
            params.clone(),
            vec![law.clone()],
            vec![step_law.clone()],
            None,
            reachable_verdict,
        )
        .expect("gate with checked reachable verdict must construct");

        name("tenant-1", |tenant| {
            // Serve cost 5 -> used becomes 5.
            let p = g
                .request(&Request::from_scalars([("cost", 5)]), &tenant)
                .expect("5 <= 8 must mint Served");
            assert_eq!(p.kind(), "Served");
            assert_eq!(g.values().get("used"), Some(&5));

            // Disallowed cost 0 (violates `assume: cost >= 1`) -> None & state untouched.
            let st_before = g.state().clone();
            assert!(g
                .request(&Request::from_scalars([("cost", 0)]), &tenant)
                .is_none());
            assert_eq!(g.state(), &st_before);

            // Allowed cost 4 (5 + 4 = 9 > 8) -> step runs, flag false -> None, used stays 5.
            assert!(g
                .request(&Request::from_scalars([("cost", 4)]), &tenant)
                .is_none());
            assert_eq!(g.values().get("used"), Some(&5));

            // Allowed cost 3 (5 + 3 = 8 <= 8) -> mints Served, used becomes 8.
            assert!(g
                .request(&Request::from_scalars([("cost", 3)]), &tenant)
                .is_some());
            assert_eq!(g.values().get("used"), Some(&8));
        });

        // Gate accepts step_laws alone (empty `laws`, non-empty `step_laws`).
        assert!(Gate::new(
            Served::prover(),
            mach.clone(),
            "served",
            params.clone(),
            Vec::new(),
            vec![step_law.clone()],
            None,
            |_, _, _| Verdict::proven_checked(None),
        )
        .is_ok());

        // Refuses empty laws AND empty step_laws.
        assert!(Gate::new(
            Served::prover(),
            mach.clone(),
            "served",
            params.clone(),
            Vec::new(),
            Vec::new(),
            None,
            |_, _, _| panic!("must not verify empty laws"),
        )
        .is_err());

        // Refuses missing flag.
        assert!(Gate::new(
            Served::prover(),
            mach.clone(),
            "missing",
            params.clone(),
            vec![law.clone()],
            Vec::new(),
            None,
            |_, _, _| panic!("must not verify missing flag"),
        )
        .is_err());

        // Refuses failing `pre` even when `initial_state` is supplied.
        assert!(Gate::new(
            Served::prover(),
            mach.clone(),
            "served",
            Env::from([("q".to_string(), 0)]),
            vec![law.clone()],
            Vec::new(),
            Some(State::default()),
            |_, _, _| Verdict::proven_checked(None),
        )
        .is_err());

        // Refuses `!proven` and `!checked`.
        assert!(Gate::new(
            Served::prover(),
            mach.clone(),
            "served",
            params.clone(),
            vec![law.clone()],
            Vec::new(),
            None,
            |_, _, _| Verdict::failed(None, "sat", None, None),
        )
        .is_err());

        let mut unchecked = Verdict::proven_checked(None);
        unchecked.checked = false;
        assert!(Gate::new(
            Served::prover(),
            mach,
            "served",
            params,
            vec![law],
            Vec::new(),
            None,
            |_, _, _| unchecked,
        )
        .is_err());
    }

    #[test]
    fn name3_and_named_accessors_work() {
        let out = name3("alice".to_string(), 10u64, true, |a, b, c| {
            assert_eq!(a.value(), "alice");
            assert_eq!(a.as_ref(), "alice");
            assert_eq!(*b.value(), 10);
            assert!(*c.value());
            assert_eq!(format!("{b}"), "10");
            format!("{}:{}:{}", a.into_inner(), b.into_inner(), c.into_inner())
        });
        assert_eq!(out, "alice:10:true");

        // Ensure multi-tag prover const from `define_proof!(pub struct X => CONST;)` works.
        let _ = access_auth::admin_prover().kind();
        assert_eq!(access_auth::admin_prover().kind(), "CanAdmin");
        assert_eq!(token_auth::redeemed_prover().kind(), "Redeemed");
    }

    #[test]
    fn convenience_guard_and_gate_free_functions_work() {
        let (m, laws) = access_auth::access_machine();
        let g = guard(
            access_auth::can_read_prover(),
            m,
            "permit",
            Env::new(),
            laws,
            |_, _| Verdict::proven_checked(None),
        )
        .unwrap();
        assert_eq!(g.kind(), "CanRead");

        let (tm, tlaws) = token_auth::token_machine();
        let gt = gate(
            token_auth::redeemed_prover(),
            tm,
            "redeem",
            Env::new(),
            tlaws,
            Vec::new(),
            None,
            |_, _, _| Verdict::proven_checked(None),
        )
        .unwrap();
        assert_eq!(gt.kind(), "Redeemed");
    }

    #[test]
    fn end_to_end_lockout_gate_and_protection_guard_route() {
        // Mirrors `examples/gdp.ts`: combining a stateful `Gate<SignedIn>` (sign-in lockout)
        // with a stateless `Guard<CanSetProtection>` inside a `name2(user, project, ...)` route.
        mod route_proofs {
            use super::*;

            define_proof!(
                pub struct SignedIn;
                pub struct CanSetProtection;
            );

            // Role: 0 = owner, 1 = member, 2 = viewer, 3 = none.
            // Plan: 0 = free, 1 = pro, 2 = enterprise.
            pub const ROLE_OWNER: u64 = 0;
            pub const ROLE_VIEWER: u64 = 2;
            pub const PLAN_ENTERPRISE: u64 = 2;

            // Lockout kind: 0 = fail, 1 = success, 2 = unlock.
            pub const KIND_FAIL: u64 = 0;
            pub const KIND_SUCCESS: u64 = 1;
            pub const KIND_UNLOCK: u64 = 2;

            pub fn make_can_set_guard<V: ProofVerifier + ?Sized>(
                verifier: &V,
            ) -> Result<Guard<CanSetProtection>, Unproven> {
                let mut r = RuleBuilder::new("can set password protection");
                let role = r.input("role");
                let plan = r.input("plan");
                r.assume(role.at_most(3).and(plan.at_most(2)));
                let allow = r.flag(
                    "allow",
                    role.eq_to(0).or(role.eq_to(1)).and(plan.ne_to(0)),
                );
                let laws = vec![
                    r.law("viewer never changes protection", role.eq_to(2).and(allow.clone()).implies(Cond::no())),
                    r.law("free plan never has protection", plan.eq_to(0).and(allow).implies(Cond::no())),
                ];
                Guard::with_verifier(
                    CanSetProtection::prover(),
                    r.build(),
                    "allow",
                    Env::new(),
                    laws,
                    verifier,
                )
            }

            pub fn make_lockout_gate<V: ProofVerifier + ?Sized>(
                max_fails: u64,
                verifier: &V,
            ) -> Result<Gate<SignedIn>, Unproven> {
                let mut r = RuleBuilder::new("sign-in lockout");
                let max_f = r.param("maxFails");
                r.pre(max_f.at_least(1));
                let kind = r.input("kind");
                r.assume(kind.at_most(2));
                let fails = r.state("fails", 0);
                let locked = r.state("locked", 0);
                let signed_in = r.flag("signedIn", kind.eq_to(KIND_SUCCESS).and(locked.eq_to(0)));
                let is_fail_unlocked = kind.eq_to(KIND_FAIL).and(locked.eq_to(0));
                let is_unlock = kind.eq_to(KIND_UNLOCK);
                r.set_state(
                    &fails,
                    when(
                        is_fail_unlocked.clone(),
                        fails.clone() + 1,
                        when(signed_in.clone().or(is_unlock.clone()), 0, fails.clone()),
                    ),
                );
                r.set_state(
                    &locked,
                    when(
                        is_fail_unlocked.and((fails.clone() + 1).at_least(&max_f)),
                        1,
                        when(is_unlock, 0, locked.clone()),
                    ),
                );
                let laws = vec![
                    r.law("unlocked account is below maxFails", locked.eq_to(0).implies(fails.lt(&max_f))),
                    r.law("locked is boolean", locked.at_most(1)),
                ];
                let step_laws = vec![r.step_law(
                    "sign-in happens only while unlocked",
                    Some(signed_in),
                    locked.eq_to(0),
                )];
                Gate::with_verifier(
                    SignedIn::prover(),
                    r.build(),
                    "signedIn",
                    Env::from([("maxFails".to_string(), max_fails)]),
                    laws,
                    step_laws,
                    None,
                    verifier,
                )
            }
        }

        use route_proofs::{
            make_can_set_guard, make_lockout_gate, CanSetProtection, SignedIn, KIND_FAIL,
            KIND_SUCCESS, KIND_UNLOCK, PLAN_ENTERPRISE, ROLE_OWNER, ROLE_VIEWER,
        };

        // Sensitive operation demanding BOTH proofs over the matching `'u` and `'p` brands.
        fn set_password_protection<'a, 'b, 'u, 'p>(
            _user: &'a Named<'u, &'static str>,
            project: &'b Named<'p, &'static str>,
            _signed_in: Proof<SignedIn, &'a Named<'u, &'static str>>,
            _can_set: Proof<CanSetProtection, (&'a Named<'u, &'static str>, &'b Named<'p, &'static str>)>,
        ) -> &'static str {
            project.value()
        }

        let verifier = FnVerifier::new(|_, _, _| Verdict::proven_checked(None));
        let can_set_guard = make_can_set_guard(&verifier).unwrap();
        let mut account_gate = make_lockout_gate(3, &verifier).unwrap();

        let attempt = |account_gate: &mut Gate<SignedIn>,
                       user_id: &'static str,
                       password_ok: bool,
                       role: u64,
                       project_id: &'static str| {
            name2(user_id, project_id, |user, project| {
                let kind = if password_ok { KIND_SUCCESS } else { KIND_FAIL };
                let Some(signed_in) = account_gate.request(&Request::from_scalars([("kind", kind)]), &user) else {
                    return "not signed in";
                };
                let Some(can_set) = can_set_guard.mint(
                    &Request::from_scalars([("role", role), ("plan", PLAN_ENTERPRISE)]),
                    (&user, &project),
                ) else {
                    return "forbidden";
                };
                let _protected = set_password_protection(&user, &project, signed_in, can_set);
                "protected"
            })
        };

        let mut seen = vec![
            attempt(&mut account_gate, "bo", true, ROLE_VIEWER, "p1"),  // signed in, but viewer -> forbidden
            attempt(&mut account_gate, "ada", false, ROLE_OWNER, "p1"), // fail 1
            attempt(&mut account_gate, "ada", false, ROLE_OWNER, "p1"), // fail 2
            attempt(&mut account_gate, "ada", false, ROLE_OWNER, "p1"), // fail 3 -> locked!
            attempt(&mut account_gate, "ada", true, ROLE_OWNER, "p1"),  // locked -> right password still denied
        ];
        assert_eq!(account_gate.values().get("locked"), Some(&1));

        // Admin unlock clears the lock without minting a SignedIn proof.
        assert!(!account_gate.step(&Request::from_scalars([("kind", KIND_UNLOCK)])));
        assert_eq!(account_gate.values().get("locked"), Some(&0));

        seen.push(attempt(&mut account_gate, "ada", true, ROLE_OWNER, "p1"));
        assert_eq!(
            seen,
            vec![
                "forbidden",
                "not signed in",
                "not signed in",
                "not signed in",
                "not signed in",
                "protected",
            ]
        );
    }
}

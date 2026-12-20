//! First-class quorum and BFT pigeonhole intersection theories (`quorum_theory`,
//! `bft_quorum_theory`, `quorum_pigeonhole_laws`) matching `core/quorum.ts`.
//!
//! Provides exact natural-arithmetic quorum predicates, carried-set membership axioms,
//! and pigeonhole intersection machines/laws for:
//! - Majority:  `n > 0`, `2*|Q1| > n`, `2*|Q2| > n`                 ==> `|Q1 ∩ Q2| >= 1`
//! - Threshold: `2*k > n`, `k <= n`, `|Q1| >= k`, `|Q2| >= k`        ==> `|Q1 ∩ Q2| >= 1`
//! - Byzantine: `n > 3*f` (`3f + 1`), `|Q1| + f >= n`, `|Q2| + f >= n` (`2f + 1`) ==> `|Q1 ∩ Q2| > f`

use gdp_wired_ir::{
    C, Cond, Goal, Law, Machine, MapRef, RuleBuilder, StepLaw, Term, all, not, when,
};
use serde::{Deserialize, Serialize};

/// Arithmetic specification of a quorum policy.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum QuorumSpec {
    /// Strict majority: `2 * votes > total` (pre: `total > 0`).
    Majority { total: String },
    /// General `k`-of-`n` threshold: `votes >= required` (pre: `2 * required > total && required <= total`).
    Threshold { total: String, required: String },
    /// Byzantine fault-tolerant quorum: `total > 3 * faults` (`>= 3f + 1`),
    /// quorum size `votes + faults >= total` (`>= 2f + 1` when `n = 3f + 1`).
    Byzantine { total: String, faults: String },
}

impl QuorumSpec {
    pub fn majority(total: impl Into<String>) -> Self {
        Self::Majority { total: total.into() }
    }

    pub fn threshold(total: impl Into<String>, required: impl Into<String>) -> Self {
        Self::Threshold {
            total: total.into(),
            required: required.into(),
        }
    }

    pub fn byzantine(total: impl Into<String>, faults: impl Into<String>) -> Self {
        Self::Byzantine {
            total: total.into(),
            faults: faults.into(),
        }
    }

    pub fn total_param(&self) -> &str {
        match self {
            Self::Majority { total }
            | Self::Threshold { total, .. }
            | Self::Byzantine { total, .. } => total,
        }
    }

    /// Arithmetic condition checking that `votes` satisfies this quorum spec.
    pub fn met(&self, votes: impl Into<Term>) -> Cond {
        let v = votes.into();
        match self {
            Self::Majority { total } => (v * 2).gt(Term::var(total)),
            Self::Threshold { required, .. } => v.at_least(Term::var(required)),
            Self::Byzantine { total, faults } => (v + Term::var(faults)).at_least(Term::var(total)),
        }
    }

    /// Parameter precondition guaranteeing every pair of quorums intersects (at an honest node for BFT).
    pub fn precondition(&self) -> Cond {
        match self {
            Self::Majority { total } => Term::var(total).gt(0),
            Self::Threshold { total, required } => {
                let n = Term::var(total);
                let k = Term::var(required);
                (k.clone() * 2).gt(n.clone()).and(k.at_most(n))
            }
            Self::Byzantine { total, faults } => Term::var(total).gt(Term::var(faults) * 3),
        }
    }

    /// Pigeonhole intersection overlap guarantee on `inter = |Q1 ∩ Q2|`.
    pub fn overlap_guarantee(&self, inter: impl Into<Term>) -> Cond {
        let inter_t = inter.into();
        match self {
            Self::Majority { .. } | Self::Threshold { .. } => inter_t.at_least(1),
            Self::Byzantine { faults, .. } => inter_t.gt(Term::var(faults)),
        }
    }
}

/// Carried-set quorum intersection theory binding node count and quorum membership maps.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuorumTheory {
    pub spec: QuorumSpec,
    pub q1_map: String,
    pub q2_map: String,
    pub honest_map: Option<String>,
}

impl QuorumTheory {
    /// Switch this theory to a `k`-of-`n` threshold policy (`2*k > n && k <= n`).
    pub fn with_threshold(mut self, required_param: impl Into<String>) -> Self {
        let total = self.spec.total_param().to_string();
        self.spec = QuorumSpec::threshold(total, required_param);
        self.honest_map = None;
        self
    }

    /// Switch this theory to a BFT (`n > 3f`, `|Q| >= n - f`) policy with honest-node indicator map.
    pub fn with_byzantine(
        mut self,
        faults_param: impl Into<String>,
        honest_map: impl Into<String>,
    ) -> Self {
        let total = self.spec.total_param().to_string();
        self.spec = QuorumSpec::byzantine(total, faults_param);
        self.honest_map = Some(honest_map.into());
        self
    }

    pub fn q1(&self) -> MapRef {
        MapRef(self.q1_map.clone())
    }

    pub fn q2(&self) -> MapRef {
        MapRef(self.q2_map.clone())
    }

    pub fn honest(&self) -> Option<MapRef> {
        self.honest_map.as_ref().map(|h| MapRef(h.clone()))
    }

    /// Parameter precondition for this quorum policy.
    pub fn precondition(&self) -> Cond {
        self.spec.precondition()
    }

    /// Arithmetic condition checking `votes` meets this quorum policy.
    pub fn met(&self, votes: impl Into<Term>) -> Cond {
        self.spec.met(votes)
    }

    /// Assert that a carried map `q` is a 0/1 membership indicator set (`∀s, q[s] <= 1`).
    pub fn is_set(q: &MapRef) -> Cond {
        Cond(C::all("s", q.at(Term::var("s")).at_most(1).0))
    }

    /// Assert that every member `s` of quorum `q` satisfies `pred(s)`, optionally also
    /// instantiating at `witness` to guide EPR/instantiation provers.
    pub fn all_members(
        q: &MapRef,
        pred: impl Fn(Term) -> Cond,
        witness: Option<Term>,
    ) -> Cond {
        let s = Term::var("s");
        let body = q.at(s.clone()).eq_to(1).implies(pred(s));
        let universal = Cond(C::all("s", body.0));
        match witness {
            None => universal,
            Some(w) => universal.and(q.at(w.clone()).eq_to(1).implies(pred(w))),
        }
    }

    /// Pigeonhole intersection witness condition: `witness` belongs to both `q1` and `q2`
    /// (and is honest when `spec` is `Byzantine`).
    pub fn intersects(&self, witness: impl Into<Term>) -> Cond {
        let w = witness.into();
        let base = self.q1().at(w.clone()).eq_to(1).and(self.q2().at(w.clone()).eq_to(1));
        match (&self.spec, &self.honest_map) {
            (QuorumSpec::Byzantine { .. }, Some(h)) => {
                base.and(MapRef(h.clone()).at(w).eq_to(1))
            }
            (QuorumSpec::Byzantine { .. }, None) => {
                panic!("QuorumTheory(Byzantine)::intersects requires an `honest_map`")
            }
            _ => base,
        }
    }

    /// Combined carried-set axioms: `is_set(q1) ∧ is_set(q2) ∧ [is_set(honest)] ∧ intersects(witness)`.
    pub fn axioms(&self, witness: impl Into<Term>) -> Cond {
        let mut parts = vec![Self::is_set(&self.q1()), Self::is_set(&self.q2())];
        if let Some(h) = self.honest() {
            parts.push(Self::is_set(&h));
        }
        parts.push(self.intersects(witness));
        all(parts)
    }

    /// Build the exact pigeonhole verification machine, invariant laws, and step laws for this theory.
    pub fn pigeonhole_laws(&self) -> (Machine, Vec<Law>, Vec<StepLaw>) {
        quorum_pigeonhole_laws(&self.spec)
    }

    /// Build a standalone verification `Machine` + `Law`s combining carried-set quorum axioms
    /// with a safety check that no two quorums can unanimously endorse conflicting values.
    pub fn agreement_machine(&self) -> (Machine, Vec<Law>) {
        let mut rb = RuleBuilder::new(match &self.spec {
            QuorumSpec::Majority { .. } => "quorum_majority_agreement",
            QuorumSpec::Threshold { .. } => "quorum_threshold_agreement",
            QuorumSpec::Byzantine { .. } => "quorum_bft_agreement",
        });

        let total_name = self.spec.total_param().to_string();
        rb.param(&total_name);
        match &self.spec {
            QuorumSpec::Threshold { required, .. } => {
                rb.param(required);
            }
            QuorumSpec::Byzantine { faults, .. } => {
                rb.param(faults);
            }
            QuorumSpec::Majority { .. } => {}
        }
        rb.pre(self.precondition());

        let q1_votes = rb.input("q1_votes");
        let q2_votes = rb.input("q2_votes");
        let union = rb.input("union");
        let inter = rb.input("inter");
        let witness = rb.input("witness");

        let q1_m = rb.input_map(&self.q1_map);
        let q2_m = rb.input_map(&self.q2_map);
        let honest_m = self.honest_map.as_ref().map(|h| rb.input_map(h));

        let n_term = Term::var(&total_name);
        let mut assumes = vec![
            union.at_most(n_term),
            (q1_votes.clone() + q2_votes.clone()).eq_to(union + inter.clone()),
            self.met(q1_votes),
            self.met(q2_votes),
            Self::is_set(&q1_m),
            Self::is_set(&q2_m),
            self.intersects(witness),
        ];
        if let Some(hm) = &honest_m {
            assumes.push(Self::is_set(hm));
        }
        rb.assume(all(assumes));

        let ok = rb.state("ok", 1);
        let overlap = self.spec.overlap_guarantee(inter);
        let flag = rb.flag("overlap_holds", overlap);
        rb.set_state(&ok, when(flag, ok.clone(), Term::konst(0)));

        let law = rb.law(
            match &self.spec {
                QuorumSpec::Majority { .. } => "two_majorities_intersect",
                QuorumSpec::Threshold { .. } => "two_thresholds_intersect",
                QuorumSpec::Byzantine { .. } => "two_bft_quorums_share_honest_node",
            },
            ok.eq_to(1),
        );
        (rb.build(), vec![law])
    }
}

/// Construct a majority quorum theory over total-node parameter `n_nodes` and quorum maps `q1`, `q2`.
///
/// Use `.with_threshold(k)` or `.with_byzantine(f, honest)` (or `bft_quorum_theory`) for threshold/BFT quorums.
pub fn quorum_theory(n_nodes: &str, q1: &str, q2: &str) -> QuorumTheory {
    QuorumTheory {
        spec: QuorumSpec::majority(n_nodes),
        q1_map: q1.to_string(),
        q2_map: q2.to_string(),
        honest_map: None,
    }
}

/// Construct a Byzantine fault-tolerant (`n > 3f`, `|Q| >= n - f` i.e. `3f + 1` / `2f + 1`) quorum theory.
pub fn bft_quorum_theory(
    n_nodes: &str,
    faults: &str,
    q1: &str,
    q2: &str,
    honest: &str,
) -> QuorumTheory {
    quorum_theory(n_nodes, q1, q2).with_byzantine(faults, honest)
}

/// Build the exact arithmetic pigeonhole verification `(Machine, Vec<Law>, Vec<StepLaw>)`
/// matching `core/quorum.ts::proveQuorumPigeonhole`.
pub fn quorum_pigeonhole_laws(spec: &QuorumSpec) -> (Machine, Vec<Law>, Vec<StepLaw>) {
    let (name, law_name) = match spec {
        QuorumSpec::Majority { .. } => (
            "quorum-pigeonhole-majority",
            "two majorities intersect",
        ),
        QuorumSpec::Threshold { .. } => (
            "quorum-pigeonhole-threshold",
            "two intersecting thresholds share a member",
        ),
        QuorumSpec::Byzantine { .. } => (
            "quorum-pigeonhole-byzantine",
            "two BFT quorums intersect at an honest node",
        ),
    };

    let mut rb = RuleBuilder::new(name);
    let n = rb.param(spec.total_param());
    match spec {
        QuorumSpec::Majority { .. } => {}
        QuorumSpec::Threshold { required, .. } => {
            rb.param(required);
        }
        QuorumSpec::Byzantine { faults, .. } => {
            rb.param(faults);
        }
    }

    let q1 = rb.input("q1");
    let q2 = rb.input("q2");
    let union = rb.input("union");
    let inter = rb.input("inter");

    rb.pre(spec.precondition());
    rb.assume(all([
        union.at_most(n),
        (q1.clone() + q2.clone()).eq_to(union + inter.clone()),
        spec.met(q1),
        spec.met(q2),
    ]));

    let guarantee = spec.overlap_guarantee(inter);
    let ok = rb.state("ok", 1);
    let overlap_ok = rb.flag("overlap_ok", guarantee.clone());
    rb.set_state(&ok, when(overlap_ok, ok.clone(), Term::konst(0)));

    let inv_law = rb.law(law_name, ok.eq_to(1));
    let step_law = rb.step_law(law_name, None, guarantee);
    (rb.build(), vec![inv_law], vec![step_law])
}

/// Build the direct unsatisfiability `Goal` (`pre ∧ assume ∧ ¬guarantee`) for pigeonhole intersection.
pub fn pigeonhole_goal(spec: &QuorumSpec) -> Goal {
    let n = Term::var(spec.total_param());
    let q1 = Term::var("q1");
    let q2 = Term::var("q2");
    let union = Term::var("union");
    let inter = Term::var("inter");

    let hyps = vec![
        spec.precondition().0,
        union.at_most(n).0,
        (q1.clone() + q2.clone()).eq_to(union + inter.clone()).0,
        spec.met(q1).0,
        spec.met(q2).0,
        not(spec.overlap_guarantee(inter)).0,
    ];
    let name = match spec {
        QuorumSpec::Majority { .. } => "pigeonhole_majority_overlap",
        QuorumSpec::Threshold { .. } => "pigeonhole_threshold_overlap",
        QuorumSpec::Byzantine { .. } => "pigeonhole_byzantine_honest_overlap",
    };
    Goal::new(name, hyps)
}

#[cfg(test)]
mod tests {
    use super::*;
    use gdp_wired_ir::{Env, Request, allowed, eval_law, init_state, search, step_state};
    use std::collections::BTreeMap;

    #[test]
    fn bft_quorum_pigeonhole_3f_plus_1_and_2f_plus_1_overlap() {
        let spec = QuorumSpec::byzantine("n", "f");
        let (m, laws, step_laws) = quorum_pigeonhole_laws(&spec);
        assert_eq!(laws.len(), 1);
        assert_eq!(step_laws.len(), 1);

        // Precondition rejects n <= 3f (e.g. f=1, n=3)
        let bad_params: Env = [("n".into(), 3), ("f".into(), 1)].into_iter().collect();
        assert!(init_state(&m, &bad_params).is_err());

        // Precondition accepts n = 3f + 1 (f=1, n=4; 2f + 1 = 3)
        let params: Env = [("n".into(), 4), ("f".into(), 1)].into_iter().collect();
        let st0 = init_state(&m, &params).unwrap();
        assert!(eval_law(&laws[0], &params, &st0, &m).unwrap());

        // Valid BFT quorums: q1=3, q2=3, union=4, inter=2 (> f=1) -> allowed & ok stays 1
        let req_valid = Request::from_scalars([("q1", 3), ("q2", 3), ("union", 4), ("inter", 2)]);
        assert!(allowed(&m, &params, &st0, &req_valid).unwrap());
        let (st1, flags) = step_state(&m, &params, &st0, &req_valid).unwrap();
        assert_eq!(flags.get("?overlap_ok"), Some(&1));
        assert_eq!(st1.scalars["ok"], 1);
        assert!(eval_law(&laws[0], &params, &st1, &m).unwrap());

        // Impossible non-overlapping BFT quorums (q1=3, q2=3, union=5, inter=1) violate `union <= n`
        let req_impossible =
            Request::from_scalars([("q1", 3), ("q2", 3), ("union", 5), ("inter", 1)]);
        assert!(!allowed(&m, &params, &st0, &req_impossible).unwrap());

        // Counterexample search finds NO violation of BFT pigeonhole law!
        assert!(search(&m, &laws[0], 3, 400).is_none());

        // Check direct unsatisfiability goal structure
        let goal = pigeonhole_goal(&spec);
        assert_eq!(goal.hyps.len(), 6);
    }

    #[test]
    fn bft_quorum_theory_carried_sets_and_honest_witness() {
        let qt = bft_quorum_theory("n", "f", "q1", "q2", "honest");
        let (m, laws) = qt.agreement_machine();
        assert_eq!(laws.len(), 1);
        assert_eq!(laws[0].name, "two_bft_quorums_share_honest_node");

        // f = 1, n = 4 (nodes 0, 1, 2 honest; node 3 Byzantine)
        let params: Env = [("n".into(), 4), ("f".into(), 1)].into_iter().collect();
        let st0 = init_state(&m, &params).unwrap();

        let mut req = Request::from_scalars([
            ("q1_votes", 3),
            ("q2_votes", 3),
            ("union", 4),
            ("inter", 2),
            ("witness", 1),
        ]);
        // q1 = {0, 1, 3}, q2 = {1, 2, 3}, honest = {0, 1, 2}, witness = 1 (in q1, q2, honest)
        req.maps.insert(
            "q1".into(),
            BTreeMap::from([(0, 1), (1, 1), (3, 1)]),
        );
        req.maps.insert(
            "q2".into(),
            BTreeMap::from([(1, 1), (2, 1), (3, 1)]),
        );
        req.maps.insert(
            "honest".into(),
            BTreeMap::from([(0, 1), (1, 1), (2, 1)]),
        );

        assert!(allowed(&m, &params, &st0, &req).unwrap());
        let (st1, _) = step_state(&m, &params, &st0, &req).unwrap();
        assert!(eval_law(&laws[0], &params, &st1, &m).unwrap());

        // Picking Byzantine node 3 as witness is disallowed because honest[3] == 0!
        let mut req_byz_wit = req.clone();
        req_byz_wit.scalars.insert("witness".into(), 3);
        assert!(!allowed(&m, &params, &st0, &req_byz_wit).unwrap());
    }

    #[test]
    fn majority_and_threshold_quorum_pigeonhole_hold() {
        let qt_maj = quorum_theory("n", "q1", "q2");
        let (m_maj, l_maj, _) = qt_maj.pigeonhole_laws();
        assert!(search(&m_maj, &l_maj[0], 3, 300).is_none());

        let qt_thr = quorum_theory("n", "q1", "q2").with_threshold("k");
        let (m_thr, l_thr, _) = qt_thr.pigeonhole_laws();
        assert!(search(&m_thr, &l_thr[0], 3, 300).is_none());

        // Valid threshold precondition rejects n=2, k=1 (since 2*k > n fails).
        let bad_thr_params: Env = [("n".into(), 2), ("k".into(), 1)].into_iter().collect();
        assert!(init_state(&m_thr, &bad_thr_params).is_err());

        // Sanity: if threshold precondition were weakened (`k <= n` without `2*k > n`),
        // disjoint quorums q1=1, q2=1, union=2, inter=0 break the intersection law!
        let mut broken = m_thr.clone();
        broken.pre = Some(C::le(gdp_wired_ir::E::var("k"), gdp_wired_ir::E::var("n")));
        let st0 = init_state(&broken, &bad_thr_params).unwrap();
        let req_disjoint =
            Request::from_scalars([("q1", 1), ("q2", 1), ("union", 2), ("inter", 0)]);
        assert!(allowed(&broken, &bad_thr_params, &st0, &req_disjoint).unwrap());
        let (st1, _) = step_state(&broken, &bad_thr_params, &st0, &req_disjoint).unwrap();
        assert!(!eval_law(&l_thr[0], &bad_thr_params, &st1, &broken).unwrap());
    }
}

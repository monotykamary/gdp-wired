//! First-class quorum and BFT pigeonhole intersection theories (`quorum_theory`,
//! `bft_quorum_theory`, `quorum_pigeonhole_laws`) matching `core/quorum.ts`.
//!
//! Provides exact natural-arithmetic quorum predicates, carried-set membership axioms,
//! and pigeonhole intersection machines/laws for:
//! - Majority:  `n > 0`, `2*|Q1| > n`, `2*|Q2| > n`                 ==> `|Q1 ∩ Q2| >= 1`
//! - Threshold: `2*k > n`, `k <= n`, `|Q1| >= k`, `|Q2| >= k`        ==> `|Q1 ∩ Q2| >= 1`
//! - Byzantine: `n > 3*f` (`3f + 1`), `|Q1| + f >= n`, `|Q2| + f >= n` (`2f + 1`) ==> `|Q1 ∩ Q2| > f`

use gdp_wired_ir::{
    C, Cond, Constraint, Goal, Law, Lin, Machine, MapRef, RuleBuilder, Step, StepLaw, Term, all,
    ceil_div_i64, gcd_i64, not, when,
};
use gdp_wired_kernel::{check_refutation, check_witness};
use indexmap::IndexMap;
use serde::{Deserialize, Serialize};

/// Arithmetic specification of a quorum policy.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum QuorumSpec {
    /// Strict majority: `2 * votes > total` (pre: `total > 0`).
    Majority { total: String },
    /// General `k`-of-`n` threshold: `votes >= required` (pre: `2 * required > total && required <= total`).
    Threshold { total: String, required: String },
    /// Flexible Paxos asymmetric quorums: `q1 + q2 > total`, `q1 <= total`, `q2 <= total`.
    Flexible { total: String, q1: String, q2: String },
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

    pub fn flexible(
        total: impl Into<String>,
        q1: impl Into<String>,
        q2: impl Into<String>,
    ) -> Self {
        Self::Flexible {
            total: total.into(),
            q1: q1.into(),
            q2: q2.into(),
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
            | Self::Flexible { total, .. }
            | Self::Byzantine { total, .. } => total,
        }
    }

    /// Arithmetic condition checking that `votes` satisfies this quorum spec.
    pub fn met(&self, votes: impl Into<Term>) -> Cond {
        let v = votes.into();
        match self {
            Self::Majority { total } => (v * 2).gt(Term::var(total)),
            Self::Threshold { required, .. } => v.at_least(Term::var(required)),
            Self::Flexible { q1, .. } => v.at_least(Term::var(q1)),
            Self::Byzantine { total, faults } => (v + Term::var(faults)).at_least(Term::var(total)),
        }
    }

    /// Arithmetic condition checking that the second quorum's `votes` satisfies this quorum spec
    /// (distinct from `met` for Flexible Paxos where phase-1 uses `q1` and phase-2 uses `q2`).
    pub fn met_second(&self, votes: impl Into<Term>) -> Cond {
        let v = votes.into();
        match self {
            Self::Flexible { q2, .. } => v.at_least(Term::var(q2)),
            _ => self.met(v),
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
            Self::Flexible { total, q1, q2 } => {
                let n = Term::var(total);
                let t1 = Term::var(q1);
                let t2 = Term::var(q2);
                (t1.clone() + t2.clone())
                    .gt(n.clone())
                    .and(t1.at_most(n.clone()))
                    .and(t2.at_most(n))
            }
            Self::Byzantine { total, faults } => Term::var(total).gt(Term::var(faults) * 3),
        }
    }

    /// Pigeonhole intersection overlap guarantee on `inter = |Q1 ∩ Q2|`.
    pub fn overlap_guarantee(&self, inter: impl Into<Term>) -> Cond {
        let inter_t = inter.into();
        match self {
            Self::Majority { .. } | Self::Threshold { .. } | Self::Flexible { .. } => {
                inter_t.at_least(1)
            }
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
            QuorumSpec::Flexible { .. } => "quorum_flexible_agreement",
            QuorumSpec::Byzantine { .. } => "quorum_bft_agreement",
        });

        let total_name = self.spec.total_param().to_string();
        rb.param(&total_name);
        match &self.spec {
            QuorumSpec::Threshold { required, .. } => {
                rb.param(required);
            }
            QuorumSpec::Flexible { q1, q2, .. } => {
                rb.param(q1);
                rb.param(q2);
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
            self.spec.met_second(q2_votes),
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
                QuorumSpec::Flexible { .. } => "two_flexible_quorums_intersect",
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
        QuorumSpec::Flexible { .. } => (
            "quorum-pigeonhole-flexible",
            "two flexible quorums intersect",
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
        QuorumSpec::Flexible { q1, q2, .. } => {
            rb.param(q1);
            rb.param(q2);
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
        spec.met_second(q2),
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
        spec.met_second(q2).0,
        not(spec.overlap_guarantee(inter)).0,
    ];
    let name = match spec {
        QuorumSpec::Majority { .. } => "pigeonhole_majority_overlap",
        QuorumSpec::Threshold { .. } => "pigeonhole_threshold_overlap",
        QuorumSpec::Flexible { .. } => "pigeonhole_flexible_overlap",
        QuorumSpec::Byzantine { .. } => "pigeonhole_byzantine_honest_overlap",
    };
    Goal::new(name, hyps)
}

// ============================================================================
// Cutting-Planes / Pseudo-Boolean Quorum Bridge (S3 — matches `core/pb-quorum.ts`)
// ============================================================================

/// Specification of a concrete n-node Pseudo-Boolean quorum intersection or agreement obligation.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum PbQuorumSpec {
    /// Strict majority on `n` nodes (`2*|Q| >= n + 1`), requiring `min_overlap` shared nodes.
    Majority { n: usize, min_overlap: usize },
    /// Symmetric `k`-of-`n` threshold (`|Q| >= k`), requiring `min_overlap` shared nodes.
    Threshold { n: usize, k: usize, min_overlap: usize },
    /// Flexible Paxos (`|Q1| >= q1`, `|Q2| >= q2`), requiring `min_overlap` shared nodes (`q1 + q2 > n`).
    Flexible { n: usize, q1: usize, q2: usize, min_overlap: usize },
    /// BFT / Flexible BFT (`|Q1| >= q1`, `|Q2| >= q2`, `|Byzantine| <= f`), requiring `min_honest_overlap` honest nodes.
    Byzantine { n: usize, f: usize, q1: usize, q2: usize, min_honest_overlap: usize },
    /// Scaled supermajority (`scale * |Q1| >= rhs1`, `scale * |Q2| >= rhs2`, optional `f` faults) using GCD cuts.
    Supermajority { n: usize, scale: i64, rhs1: i64, rhs2: i64, f: usize, min_overlap: usize },
    /// Weighted PB quorums with positive integer weights and optional Byzantine fault weight budget.
    Weighted { weights: Vec<i64>, w1: i64, w2: i64, fault_weight: i64 },
}

/// Concrete node-level counterexample when quorum thresholds fail to guarantee overlap.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PbQuorumCounterexample {
    pub q1_members: Vec<usize>,
    pub q2_members: Vec<usize>,
    pub byzantine_members: Option<Vec<usize>>,
    pub total_overlap: Vec<usize>,
    pub honest_overlap: Vec<usize>,
}

/// Kernel-checked verdict of a concrete PB cutting-planes quorum obligation.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum PbQuorumVerdict {
    Proved {
        checked: bool,
        constraints: Vec<Constraint>,
        steps: Vec<Step>,
        cuts_used: usize,
        n: usize,
        guaranteed_overlap: i64,
    },
    Refuted {
        checked: bool,
        constraints: Vec<Constraint>,
        witness: IndexMap<String, i64>,
        counterexample: PbQuorumCounterexample,
        reason: String,
    },
}

/// Parametric (unbounded `n`) cutting-planes quorum theorem specifications.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum ParametricPbQuorumSpec {
    Majority,
    Threshold,
    Flexible,
    Byzantine,
    FlexibleByzantine,
    InvalidFlexibleLe,
    InvalidBftLe,
}

/// Kernel-checked verdict of a parametric cutting-planes quorum obligation.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum ParametricPbVerdict {
    Proved {
        checked: bool,
        constraints: Vec<Constraint>,
        steps: Vec<Step>,
        cuts_used: usize,
    },
    Refuted {
        checked: bool,
        constraints: Vec<Constraint>,
        witness: IndexMap<String, i64>,
        reason: String,
    },
}

fn make_lin(entries: impl IntoIterator<Item = (String, i64)>) -> Lin {
    let mut terms = IndexMap::new();
    for (k, v) in entries {
        if v != 0 {
            let slot = terms.entry(k).or_insert(0);
            *slot += v;
        }
    }
    terms.retain(|_, v| *v != 0);
    Lin { terms }
}

struct CuttingPlanesBuilder {
    constraints: Vec<Constraint>,
    steps: Vec<Step>,
    rows: Vec<Lin>,
    cuts_used: usize,
}

impl CuttingPlanesBuilder {
    fn new() -> Self {
        Self {
            constraints: Vec::new(),
            steps: Vec::new(),
            rows: Vec::new(),
            cuts_used: 0,
        }
    }

    fn add_constraint(&mut self, lin: Lin, label: impl Into<String>) -> usize {
        let idx = self.constraints.len();
        self.constraints.push(Constraint::new(lin, label));
        idx
    }

    fn input(&mut self, index: usize) -> usize {
        let id = self.steps.len();
        self.steps.push(Step::Input { index });
        self.rows.push(self.constraints[index].lin.clone());
        id
    }

    fn combine(&mut self, a: usize, b: usize, ma: i64, mb: i64) -> usize {
        let id = self.steps.len();
        let next = self.rows[a].scale(ma).add(&self.rows[b].scale(mb));
        self.steps.push(Step::Combine { a, b, ma, mb });
        self.rows.push(next);
        id
    }

    fn cut(&mut self, of: usize, g: i64) -> usize {
        assert!(g > 0, "cut divisor must be positive");
        let row = &self.rows[of];
        let mut out = IndexMap::new();
        for key in row.vars() {
            let c = row.get(key);
            assert!(c % g == 0, "cut divisor {g} does not divide {key}:{c}");
            let q = c / g;
            if q != 0 {
                out.insert(key.to_string(), q);
            }
        }
        let c1 = ceil_div_i64(row.constant(), g);
        if c1 != 0 {
            out.insert("1".to_string(), c1);
        }
        let id = self.steps.len();
        self.steps.push(Step::Cut { of, g });
        self.rows.push(Lin { terms: out });
        self.cuts_used += 1;
        id
    }

    fn add_bool_bounds(&mut self, name: &str) -> (usize, usize) {
        let lo = self.add_constraint(make_lin([(name.to_string(), -1)]), format!("{name} >= 0"));
        let hi = self.add_constraint(
            make_lin([(name.to_string(), 1), ("1".to_string(), -1)]),
            format!("{name} <= 1"),
        );
        (lo, hi)
    }
}

struct NormalizedUniform {
    n: usize,
    f: usize,
    has_bft: bool,
    c1: i64,
    rhs1: i64,
    c2: i64,
    rhs2: i64,
    eff_q1: i64,
    eff_q2: i64,
    target_overlap: i64,
}

fn normalize_uniform(spec: &PbQuorumSpec) -> NormalizedUniform {
    match spec {
        PbQuorumSpec::Majority { n, min_overlap } => {
            let rhs = (*n as i64) + 1;
            let eff = ceil_div_i64(rhs, 2);
            NormalizedUniform {
                n: *n,
                f: 0,
                has_bft: false,
                c1: 2,
                rhs1: rhs,
                c2: 2,
                rhs2: rhs,
                eff_q1: eff,
                eff_q2: eff,
                target_overlap: (*min_overlap).max(1) as i64,
            }
        }
        PbQuorumSpec::Threshold { n, k, min_overlap } => NormalizedUniform {
            n: *n,
            f: 0,
            has_bft: false,
            c1: 1,
            rhs1: *k as i64,
            c2: 1,
            rhs2: *k as i64,
            eff_q1: *k as i64,
            eff_q2: *k as i64,
            target_overlap: (*min_overlap).max(1) as i64,
        },
        PbQuorumSpec::Flexible { n, q1, q2, min_overlap } => NormalizedUniform {
            n: *n,
            f: 0,
            has_bft: false,
            c1: 1,
            rhs1: *q1 as i64,
            c2: 1,
            rhs2: *q2 as i64,
            eff_q1: *q1 as i64,
            eff_q2: *q2 as i64,
            target_overlap: (*min_overlap).max(1) as i64,
        },
        PbQuorumSpec::Byzantine { n, f, q1, q2, min_honest_overlap } => NormalizedUniform {
            n: *n,
            f: *f,
            has_bft: true,
            c1: 1,
            rhs1: *q1 as i64,
            c2: 1,
            rhs2: *q2 as i64,
            eff_q1: *q1 as i64,
            eff_q2: *q2 as i64,
            target_overlap: (*min_honest_overlap).max(1) as i64,
        },
        PbQuorumSpec::Supermajority { n, scale, rhs1, rhs2, f, min_overlap } => {
            assert!(*scale > 0, "supermajority scale must be positive");
            NormalizedUniform {
                n: *n,
                f: *f,
                has_bft: *f > 0,
                c1: *scale,
                rhs1: *rhs1,
                c2: *scale,
                rhs2: *rhs2,
                eff_q1: ceil_div_i64(*rhs1, *scale),
                eff_q2: ceil_div_i64(*rhs2, *scale),
                target_overlap: (*min_overlap).max(1) as i64,
            }
        }
        PbQuorumSpec::Weighted { .. } => unreachable!("handled by weighted path"),
    }
}

fn prove_weighted_pb(
    weights: &[i64],
    w1: i64,
    w2: i64,
    fault_weight: i64,
    include_votes: bool,
) -> PbQuorumVerdict {
    assert!(!weights.is_empty(), "weighted quorum requires non-empty weights");
    assert!(weights.iter().all(|&w| w > 0), "all weights must be positive");
    let n = weights.len();
    let has_bft = fault_weight > 0;

    let mut b = CuttingPlanesBuilder::new();
    let mut a_upper = Vec::with_capacity(n);
    let mut b_upper = Vec::with_capacity(n);
    for i in 0..n {
        let (_, au) = b.add_bool_bounds(&format!("a_{i}"));
        let (_, bu) = b.add_bool_bounds(&format!("b_{i}"));
        a_upper.push(au);
        b_upper.push(bu);
        if has_bft {
            b.add_bool_bounds(&format!("z_{i}"));
        }
        if include_votes {
            b.add_bool_bounds(&format!("v1_{i}"));
            b.add_bool_bounds(&format!("v2_{i}"));
        }
    }

    let mut q1_terms = vec![("1".to_string(), w1)];
    let mut q2_terms = vec![("1".to_string(), w2)];
    let mut f_terms = vec![("1".to_string(), -fault_weight)];
    for (i, &w) in weights.iter().enumerate() {
        q1_terms.push((format!("a_{i}"), -w));
        q2_terms.push((format!("b_{i}"), -w));
        f_terms.push((format!("z_{i}"), w));
    }
    let c_q1 = b.add_constraint(make_lin(q1_terms), format!("sum(w_i * a_i) >= {w1}"));
    let c_q2 = b.add_constraint(make_lin(q2_terms), format!("sum(w_i * b_i) >= {w2}"));
    let c_fault = if has_bft {
        Some(b.add_constraint(make_lin(f_terms), format!("sum(w_i * z_i) <= {fault_weight}")))
    } else {
        None
    };

    let mut c_back1 = Vec::with_capacity(n);
    let mut c_back2 = Vec::with_capacity(n);
    let mut c_disj = Vec::with_capacity(n);
    for i in 0..n {
        if include_votes {
            c_back1.push(b.add_constraint(
                make_lin([(format!("a_{i}"), 1), (format!("v1_{i}"), -1)]),
                format!("a_{i} <= v1_{i}"),
            ));
            c_back2.push(b.add_constraint(
                make_lin([(format!("b_{i}"), 1), (format!("v2_{i}"), -1)]),
                format!("b_{i} <= v2_{i}"),
            ));
            let mut terms = vec![
                (format!("v1_{i}"), 1),
                (format!("v2_{i}"), 1),
                ("1".to_string(), -1),
            ];
            if has_bft {
                terms.push((format!("z_{i}"), -1));
            }
            c_disj.push(b.add_constraint(make_lin(terms), format!("no equivocation({i})")));
        } else {
            let mut terms = vec![
                (format!("a_{i}"), 1),
                (format!("b_{i}"), 1),
                ("1".to_string(), -1),
            ];
            if has_bft {
                terms.push((format!("z_{i}"), -1));
            }
            c_disj.push(b.add_constraint(make_lin(terms), format!("node({i}) disjoint")));
        }
    }

    let g = weights.iter().copied().fold(weights[0], gcd_i64);
    let scaled_w: Vec<i64> = weights.iter().map(|&w| w / g).collect();
    let scaled_total: i64 = scaled_w.iter().sum();
    let scaled_w1 = ceil_div_i64(w1, g);
    let scaled_w2 = ceil_div_i64(w2, g);
    let scaled_f = fault_weight / g;

    if scaled_w1 > scaled_total || scaled_w2 > scaled_total {
        let use_q1 = scaled_w1 > scaled_total;
        let mut acc = b.input(if use_q1 { c_q1 } else { c_q2 });
        if g > 1 {
            acc = b.cut(acc, g);
        }
        let upper = if use_q1 { &a_upper } else { &b_upper };
        for i in 0..n {
            let u = b.input(upper[i]);
            acc = b.combine(acc, u, 1, scaled_w[i]);
        }
        let checked = check_refutation(&b.constraints, &b.steps, true);
        return PbQuorumVerdict::Proved {
            checked,
            constraints: b.constraints,
            steps: b.steps,
            cuts_used: b.cuts_used,
            n,
            guaranteed_overlap: 1,
        };
    }

    let margin = scaled_w1 + scaled_w2 - scaled_total - scaled_f;
    if margin > 0 {
        let mut s1 = b.input(c_q1);
        if g > 1 {
            s1 = b.cut(s1, g);
        }
        let mut s2 = b.input(c_q2);
        if g > 1 {
            s2 = b.cut(s2, g);
        }
        let mut acc = b.combine(s1, s2, 1, 1);
        if let Some(cf) = c_fault {
            let mut sf = b.input(cf);
            if g > 1 {
                sf = b.cut(sf, g);
            }
            acc = b.combine(acc, sf, 1, 1);
        }
        for i in 0..n {
            let node_step = if include_votes {
                let b1 = b.input(c_back1[i]);
                let b2 = b.input(c_back2[i]);
                let d = b.input(c_disj[i]);
                let tmp = b.combine(b1, b2, 1, 1);
                b.combine(tmp, d, 1, 1)
            } else {
                b.input(c_disj[i])
            };
            acc = b.combine(acc, node_step, 1, scaled_w[i]);
        }
        let checked = check_refutation(&b.constraints, &b.steps, true);
        return PbQuorumVerdict::Proved {
            checked,
            constraints: b.constraints,
            steps: b.steps,
            cuts_used: b.cuts_used,
            n,
            guaranteed_overlap: margin,
        };
    }

    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by(|&i, &j| weights[j].cmp(&weights[i]));
    let mut a_arr = vec![0i64; n];
    let mut b_arr = vec![0i64; n];
    let mut z_arr = vec![0i64; n];
    let mut rem_f = fault_weight;
    let mut cur1 = 0;
    let mut cur2 = 0;
    for idx in order {
        let w = weights[idx];
        if has_bft && w <= rem_f && (cur1 < w1 || cur2 < w2) {
            z_arr[idx] = 1;
            a_arr[idx] = 1;
            b_arr[idx] = 1;
            rem_f -= w;
            cur1 += w;
            cur2 += w;
        } else if cur1 < w1 {
            a_arr[idx] = 1;
            cur1 += w;
        } else if cur2 < w2 {
            b_arr[idx] = 1;
            cur2 += w;
        }
    }

    let mut witness = IndexMap::new();
    let mut q1_members = Vec::new();
    let mut q2_members = Vec::new();
    let mut byz_members = Vec::new();
    let mut total_overlap = Vec::new();
    let mut honest_overlap = Vec::new();
    for i in 0..n {
        witness.insert(format!("a_{i}"), a_arr[i]);
        witness.insert(format!("b_{i}"), b_arr[i]);
        if has_bft {
            witness.insert(format!("z_{i}"), z_arr[i]);
        }
        if include_votes {
            witness.insert(format!("v1_{i}"), a_arr[i]);
            witness.insert(format!("v2_{i}"), b_arr[i]);
        }
        if a_arr[i] == 1 {
            q1_members.push(i);
        }
        if b_arr[i] == 1 {
            q2_members.push(i);
        }
        if z_arr[i] == 1 {
            byz_members.push(i);
        }
        if a_arr[i] == 1 && b_arr[i] == 1 {
            total_overlap.push(i);
            if z_arr[i] == 0 {
                honest_overlap.push(i);
            }
        }
    }
    let checked = check_witness(&b.constraints, &witness);
    PbQuorumVerdict::Refuted {
        checked,
        constraints: b.constraints,
        witness,
        counterexample: PbQuorumCounterexample {
            q1_members,
            q2_members,
            byzantine_members: if has_bft { Some(byz_members) } else { None },
            total_overlap,
            honest_overlap,
        },
        reason: format!(
            "weighted thresholds {w1} + {w2} <= total {} + fault {fault_weight}",
            weights.iter().sum::<i64>()
        ),
    }
}

fn prove_uniform_pb(spec: &PbQuorumSpec, include_votes: bool) -> PbQuorumVerdict {
    let u = normalize_uniform(spec);
    let mut b = CuttingPlanesBuilder::new();
    let mut a_upper = Vec::with_capacity(u.n);
    let mut b_upper = Vec::with_capacity(u.n);

    for i in 0..u.n {
        let (_, au) = b.add_bool_bounds(&format!("a_{i}"));
        let (_, bu) = b.add_bool_bounds(&format!("b_{i}"));
        a_upper.push(au);
        b_upper.push(bu);
        if u.has_bft {
            b.add_bool_bounds(&format!("z_{i}"));
        }
        if u.target_overlap > 1 {
            b.add_bool_bounds(&format!("c_{i}"));
        }
        if include_votes {
            b.add_bool_bounds(&format!("v1_{i}"));
            b.add_bool_bounds(&format!("v2_{i}"));
        }
    }

    let mut q1_terms = vec![("1".to_string(), u.rhs1)];
    let mut q2_terms = vec![("1".to_string(), u.rhs2)];
    for i in 0..u.n {
        q1_terms.push((format!("a_{i}"), -u.c1));
        q2_terms.push((format!("b_{i}"), -u.c2));
    }
    let c_q1 = b.add_constraint(make_lin(q1_terms), format!("{} * |Q1| >= {}", u.c1, u.rhs1));
    let c_q2 = b.add_constraint(make_lin(q2_terms), format!("{} * |Q2| >= {}", u.c2, u.rhs2));

    let c_fault = if u.has_bft {
        let mut f_terms = vec![("1".to_string(), -(u.f as i64))];
        for i in 0..u.n {
            f_terms.push((format!("z_{i}"), 1));
        }
        Some(b.add_constraint(make_lin(f_terms), format!("|Byzantine| <= {}", u.f)))
    } else {
        None
    };

    let mut c_back1 = Vec::with_capacity(u.n);
    let mut c_back2 = Vec::with_capacity(u.n);
    let mut c_clause = Vec::with_capacity(u.n);
    for i in 0..u.n {
        if include_votes {
            c_back1.push(b.add_constraint(
                make_lin([(format!("a_{i}"), 1), (format!("v1_{i}"), -1)]),
                format!("Q1[{i}] -> V1[{i}]"),
            ));
            c_back2.push(b.add_constraint(
                make_lin([(format!("b_{i}"), 1), (format!("v2_{i}"), -1)]),
                format!("Q2[{i}] -> V2[{i}]"),
            ));
            let mut terms = vec![
                (format!("v1_{i}"), 1),
                (format!("v2_{i}"), 1),
                ("1".to_string(), -1),
            ];
            if u.has_bft {
                terms.push((format!("z_{i}"), -1));
            }
            if u.target_overlap > 1 {
                terms.push((format!("c_{i}"), -1));
            }
            c_clause.push(b.add_constraint(make_lin(terms), format!("no equivocation({i})")));
        } else {
            let mut terms = vec![
                (format!("a_{i}"), 1),
                (format!("b_{i}"), 1),
                ("1".to_string(), -1),
            ];
            if u.has_bft {
                terms.push((format!("z_{i}"), -1));
            }
            if u.target_overlap > 1 {
                terms.push((format!("c_{i}"), -1));
            }
            c_clause.push(b.add_constraint(make_lin(terms), format!("node({i}) not in honest overlap")));
        }
    }

    let c_cap = if u.target_overlap > 1 {
        let mut cap_terms = vec![("1".to_string(), -(u.target_overlap - 1))];
        for i in 0..u.n {
            cap_terms.push((format!("c_{i}"), 1));
        }
        Some(b.add_constraint(
            make_lin(cap_terms),
            format!("|honest overlap| <= {}", u.target_overlap - 1),
        ))
    } else {
        None
    };

    if u.eff_q1 > (u.n as i64) || u.eff_q2 > (u.n as i64) {
        let use_q1 = u.eff_q1 > (u.n as i64);
        let mut acc = b.input(if use_q1 { c_q1 } else { c_q2 });
        let scale_c = if use_q1 { u.c1 } else { u.c2 };
        if scale_c > 1 {
            acc = b.cut(acc, scale_c);
        }
        let upper = if use_q1 { &a_upper } else { &b_upper };
        for i in 0..u.n {
            let u_idx = b.input(upper[i]);
            acc = b.combine(acc, u_idx, 1, 1);
        }
        let checked = check_refutation(&b.constraints, &b.steps, true);
        return PbQuorumVerdict::Proved {
            checked,
            constraints: b.constraints,
            steps: b.steps,
            cuts_used: b.cuts_used,
            n: u.n,
            guaranteed_overlap: u.target_overlap,
        };
    }

    let guaranteed_overlap = u.eff_q1 + u.eff_q2 - (u.n as i64) - (u.f as i64);
    if guaranteed_overlap >= u.target_overlap {
        let mut s1 = b.input(c_q1);
        if u.c1 > 1 {
            s1 = b.cut(s1, u.c1);
        }
        let mut s2 = b.input(c_q2);
        if u.c2 > 1 {
            s2 = b.cut(s2, u.c2);
        }
        let mut acc = b.combine(s1, s2, 1, 1);
        if let Some(cf) = c_fault {
            let sf = b.input(cf);
            acc = b.combine(acc, sf, 1, 1);
        }
        if let Some(cc) = c_cap {
            let sc = b.input(cc);
            acc = b.combine(acc, sc, 1, 1);
        }
        for i in 0..u.n {
            let node_step = if include_votes {
                let b1 = b.input(c_back1[i]);
                let b2 = b.input(c_back2[i]);
                let cl = b.input(c_clause[i]);
                let tmp = b.combine(b1, b2, 1, 1);
                b.combine(tmp, cl, 1, 1)
            } else {
                b.input(c_clause[i])
            };
            acc = b.combine(acc, node_step, 1, 1);
        }
        let checked = check_refutation(&b.constraints, &b.steps, true);
        return PbQuorumVerdict::Proved {
            checked,
            constraints: b.constraints,
            steps: b.steps,
            cuts_used: b.cuts_used,
            n: u.n,
            guaranteed_overlap,
        };
    }

    // Build concrete counterexample witness directly verified by `check_witness`.
    let byz_count = u.f.min(u.n);
    let q1_need = u.eff_q1.max(0) as usize;
    let q2_need = u.eff_q2.max(0) as usize;
    let mut in_q1 = vec![false; u.n];
    let mut in_q2 = vec![false; u.n];
    let mut in_byz = vec![false; u.n];
    let mut q1_sz = 0;
    let mut q2_sz = 0;

    for i in 0..byz_count {
        in_byz[i] = true;
        if q1_sz < q1_need {
            in_q1[i] = true;
            q1_sz += 1;
        }
        if q2_sz < q2_need {
            in_q2[i] = true;
            q2_sz += 1;
        }
    }
    for i in byz_count..u.n {
        if q1_sz < q1_need {
            in_q1[i] = true;
            q1_sz += 1;
        }
    }
    for i in (byz_count..u.n).rev() {
        if q2_sz < q2_need {
            in_q2[i] = true;
            q2_sz += 1;
        }
    }

    let mut witness = IndexMap::new();
    let mut q1_members = Vec::new();
    let mut q2_members = Vec::new();
    let mut byz_members = Vec::new();
    let mut total_overlap = Vec::new();
    let mut honest_overlap = Vec::new();
    for i in 0..u.n {
        let a = if in_q1[i] { 1 } else { 0 };
        let bv = if in_q2[i] { 1 } else { 0 };
        let z = if in_byz[i] { 1 } else { 0 };
        witness.insert(format!("a_{i}"), a);
        witness.insert(format!("b_{i}"), bv);
        if u.has_bft {
            witness.insert(format!("z_{i}"), z);
        }
        if u.target_overlap > 1 {
            witness.insert(format!("c_{i}"), if a == 1 && bv == 1 && z == 0 { 1 } else { 0 });
        }
        if include_votes {
            witness.insert(format!("v1_{i}"), a);
            witness.insert(format!("v2_{i}"), bv);
        }
        if a == 1 {
            q1_members.push(i);
        }
        if bv == 1 {
            q2_members.push(i);
        }
        if z == 1 {
            byz_members.push(i);
        }
        if a == 1 && bv == 1 {
            total_overlap.push(i);
            if z == 0 {
                honest_overlap.push(i);
            }
        }
    }
    let checked = check_witness(&b.constraints, &witness);
    PbQuorumVerdict::Refuted {
        checked,
        constraints: b.constraints,
        witness,
        counterexample: PbQuorumCounterexample {
            q1_members,
            q2_members,
            byzantine_members: if u.has_bft { Some(byz_members) } else { None },
            total_overlap,
            honest_overlap,
        },
        reason: if u.has_bft {
            format!(
                "q1 ({}) + q2 ({}) <= n ({}) + f ({}) + {}: non-intersecting honest quorums exist",
                u.eff_q1,
                u.eff_q2,
                u.n,
                u.f,
                u.target_overlap - 1
            )
        } else {
            format!(
                "q1 ({}) + q2 ({}) <= n ({}) + {}: disjoint quorums exist",
                u.eff_q1,
                u.eff_q2,
                u.n,
                u.target_overlap - 1
            )
        },
    }
}

/// Emit and kernel-check (`gdp_wired_kernel::check_refutation` / `check_witness`) a polynomial-size
/// cutting-planes proof (or concrete counterexample) of PB quorum intersection.
pub fn prove_pb_quorum_intersection(spec: &PbQuorumSpec) -> PbQuorumVerdict {
    match spec {
        PbQuorumSpec::Weighted { weights, w1, w2, fault_weight } => {
            prove_weighted_pb(weights, *w1, *w2, *fault_weight, false)
        }
        _ => prove_uniform_pb(spec, false),
    }
}

/// Emit and kernel-check a polynomial-size cutting-planes proof (or concrete equivocation
/// counterexample) of end-to-end quorum agreement safety.
pub fn prove_pb_quorum_agreement(spec: &PbQuorumSpec) -> PbQuorumVerdict {
    match spec {
        PbQuorumSpec::Weighted { weights, w1, w2, fault_weight } => {
            prove_weighted_pb(weights, *w1, *w2, *fault_weight, true)
        }
        _ => prove_uniform_pb(spec, true),
    }
}

/// Direct O(1)-step parametric (unbounded `n`) cutting-planes refutations and invalid-spec refusals,
/// verified by `gdp_wired_kernel::check_refutation` / `check_witness`.
pub fn prove_parametric_pb_quorum(spec: ParametricPbQuorumSpec) -> ParametricPbVerdict {
    let mut b = CuttingPlanesBuilder::new();
    let c_union_le_n = b.add_constraint(
        make_lin([("union".into(), 1), ("n".into(), -1)]),
        "union <= n",
    );
    let c_incl_excl = b.add_constraint(
        make_lin([
            ("q1".into(), 1),
            ("q2".into(), 1),
            ("union".into(), -1),
            ("inter".into(), -1),
        ]),
        "q1 + q2 <= union + inter",
    );
    b.add_constraint(
        make_lin([
            ("q1".into(), -1),
            ("q2".into(), -1),
            ("union".into(), 1),
            ("inter".into(), 1),
        ]),
        "union + inter <= q1 + q2",
    );
    for name in ["n", "q1", "q2", "union", "inter"] {
        b.add_constraint(make_lin([(name.into(), -1)]), format!("{name} >= 0"));
    }

    match spec {
        ParametricPbQuorumSpec::Majority => {
            let c_q1 = b.add_constraint(
                make_lin([("q1".into(), -2), ("n".into(), 1), ("1".into(), 1)]),
                "2*q1 > n",
            );
            let c_q2 = b.add_constraint(
                make_lin([("q2".into(), -2), ("n".into(), 1), ("1".into(), 1)]),
                "2*q2 > n",
            );
            let c_neg = b.add_constraint(make_lin([("inter".into(), 1)]), "not (inter >= 1)");
            let iq1 = b.input(c_q1);
            let iq2 = b.input(c_q2);
            let s_sum = b.combine(iq1, iq2, 1, 1);
            let s_cut = b.cut(s_sum, 2);
            let ie = b.input(c_incl_excl);
            let s1 = b.combine(s_cut, ie, 1, 1);
            let uln = b.input(c_union_le_n);
            let s2 = b.combine(s1, uln, 1, 1);
            let neg = b.input(c_neg);
            b.combine(s2, neg, 1, 1);
            let checked = check_refutation(&b.constraints, &b.steps, true);
            ParametricPbVerdict::Proved {
                checked,
                constraints: b.constraints,
                steps: b.steps,
                cuts_used: b.cuts_used,
            }
        }
        ParametricPbQuorumSpec::Threshold => {
            b.add_constraint(make_lin([("k".into(), -1)]), "k >= 0");
            let c_pre = b.add_constraint(
                make_lin([("k".into(), -2), ("n".into(), 1), ("1".into(), 1)]),
                "2*k > n",
            );
            let c_q1 = b.add_constraint(make_lin([("q1".into(), -1), ("k".into(), 1)]), "q1 >= k");
            let c_q2 = b.add_constraint(make_lin([("q2".into(), -1), ("k".into(), 1)]), "q2 >= k");
            let c_neg = b.add_constraint(make_lin([("inter".into(), 1)]), "not (inter >= 1)");
            let iq1 = b.input(c_q1);
            let iq2 = b.input(c_q2);
            let s1 = b.combine(iq1, iq2, 1, 1);
            let ipre = b.input(c_pre);
            let s2 = b.combine(s1, ipre, 1, 1);
            let ie = b.input(c_incl_excl);
            let s3 = b.combine(s2, ie, 1, 1);
            let uln = b.input(c_union_le_n);
            let s4 = b.combine(s3, uln, 1, 1);
            let neg = b.input(c_neg);
            b.combine(s4, neg, 1, 1);
            let checked = check_refutation(&b.constraints, &b.steps, true);
            ParametricPbVerdict::Proved {
                checked,
                constraints: b.constraints,
                steps: b.steps,
                cuts_used: b.cuts_used,
            }
        }
        ParametricPbQuorumSpec::Flexible => {
            b.add_constraint(make_lin([("k1".into(), -1)]), "k1 >= 0");
            b.add_constraint(make_lin([("k2".into(), -1)]), "k2 >= 0");
            let c_pre = b.add_constraint(
                make_lin([
                    ("k1".into(), -1),
                    ("k2".into(), -1),
                    ("n".into(), 1),
                    ("1".into(), 1),
                ]),
                "k1 + k2 > n",
            );
            let c_q1 =
                b.add_constraint(make_lin([("q1".into(), -1), ("k1".into(), 1)]), "q1 >= k1");
            let c_q2 =
                b.add_constraint(make_lin([("q2".into(), -1), ("k2".into(), 1)]), "q2 >= k2");
            let c_neg = b.add_constraint(make_lin([("inter".into(), 1)]), "not (inter >= 1)");
            let iq1 = b.input(c_q1);
            let iq2 = b.input(c_q2);
            let s1 = b.combine(iq1, iq2, 1, 1);
            let ipre = b.input(c_pre);
            let s2 = b.combine(s1, ipre, 1, 1);
            let ie = b.input(c_incl_excl);
            let s3 = b.combine(s2, ie, 1, 1);
            let uln = b.input(c_union_le_n);
            let s4 = b.combine(s3, uln, 1, 1);
            let neg = b.input(c_neg);
            b.combine(s4, neg, 1, 1);
            let checked = check_refutation(&b.constraints, &b.steps, true);
            ParametricPbVerdict::Proved {
                checked,
                constraints: b.constraints,
                steps: b.steps,
                cuts_used: b.cuts_used,
            }
        }
        ParametricPbQuorumSpec::Byzantine => {
            b.add_constraint(make_lin([("f".into(), -1)]), "f >= 0");
            let c_pre = b.add_constraint(
                make_lin([("n".into(), -1), ("f".into(), 3), ("1".into(), 1)]),
                "n > 3*f",
            );
            let c_q1 = b.add_constraint(
                make_lin([("q1".into(), -1), ("f".into(), -1), ("n".into(), 1)]),
                "q1 + f >= n",
            );
            let c_q2 = b.add_constraint(
                make_lin([("q2".into(), -1), ("f".into(), -1), ("n".into(), 1)]),
                "q2 + f >= n",
            );
            let c_neg = b.add_constraint(
                make_lin([("inter".into(), 1), ("f".into(), -1)]),
                "not (inter > f)",
            );
            let iq1 = b.input(c_q1);
            let iq2 = b.input(c_q2);
            let s1 = b.combine(iq1, iq2, 1, 1);
            let ie = b.input(c_incl_excl);
            let s2 = b.combine(s1, ie, 1, 1);
            let uln = b.input(c_union_le_n);
            let s3 = b.combine(s2, uln, 1, 1);
            let neg = b.input(c_neg);
            let s4 = b.combine(s3, neg, 1, 1);
            let ipre = b.input(c_pre);
            b.combine(s4, ipre, 1, 1);
            let checked = check_refutation(&b.constraints, &b.steps, true);
            ParametricPbVerdict::Proved {
                checked,
                constraints: b.constraints,
                steps: b.steps,
                cuts_used: b.cuts_used,
            }
        }
        ParametricPbQuorumSpec::FlexibleByzantine => {
            b.add_constraint(make_lin([("f".into(), -1)]), "f >= 0");
            b.add_constraint(make_lin([("k1".into(), -1)]), "k1 >= 0");
            b.add_constraint(make_lin([("k2".into(), -1)]), "k2 >= 0");
            let c_pre = b.add_constraint(
                make_lin([
                    ("k1".into(), -1),
                    ("k2".into(), -1),
                    ("n".into(), 1),
                    ("f".into(), 1),
                    ("1".into(), 1),
                ]),
                "k1 + k2 > n + f",
            );
            let c_q1 =
                b.add_constraint(make_lin([("q1".into(), -1), ("k1".into(), 1)]), "q1 >= k1");
            let c_q2 =
                b.add_constraint(make_lin([("q2".into(), -1), ("k2".into(), 1)]), "q2 >= k2");
            let c_neg = b.add_constraint(
                make_lin([("inter".into(), 1), ("f".into(), -1)]),
                "not (inter > f)",
            );
            let iq1 = b.input(c_q1);
            let iq2 = b.input(c_q2);
            let s1 = b.combine(iq1, iq2, 1, 1);
            let ipre = b.input(c_pre);
            let s2 = b.combine(s1, ipre, 1, 1);
            let ie = b.input(c_incl_excl);
            let s3 = b.combine(s2, ie, 1, 1);
            let uln = b.input(c_union_le_n);
            let s4 = b.combine(s3, uln, 1, 1);
            let neg = b.input(c_neg);
            b.combine(s4, neg, 1, 1);
            let checked = check_refutation(&b.constraints, &b.steps, true);
            ParametricPbVerdict::Proved {
                checked,
                constraints: b.constraints,
                steps: b.steps,
                cuts_used: b.cuts_used,
            }
        }
        ParametricPbQuorumSpec::InvalidFlexibleLe => {
            b.add_constraint(make_lin([("k1".into(), -1)]), "k1 >= 0");
            b.add_constraint(make_lin([("k2".into(), -1)]), "k2 >= 0");
            b.add_constraint(
                make_lin([("k1".into(), 1), ("k2".into(), 1), ("n".into(), -1)]),
                "k1 + k2 <= n",
            );
            b.add_constraint(make_lin([("q1".into(), -1), ("k1".into(), 1)]), "q1 >= k1");
            b.add_constraint(make_lin([("q2".into(), -1), ("k2".into(), 1)]), "q2 >= k2");
            b.add_constraint(make_lin([("inter".into(), 1)]), "not (inter >= 1)");
            let witness: IndexMap<String, i64> = [
                ("n".into(), 4),
                ("k1".into(), 2),
                ("k2".into(), 2),
                ("q1".into(), 2),
                ("q2".into(), 2),
                ("union".into(), 4),
                ("inter".into(), 0),
            ]
            .into_iter()
            .collect();
            let checked = check_witness(&b.constraints, &witness);
            ParametricPbVerdict::Refuted {
                checked,
                constraints: b.constraints,
                witness,
                reason: "k1 + k2 <= n admits disjoint quorums".to_string(),
            }
        }
        ParametricPbQuorumSpec::InvalidBftLe => {
            b.add_constraint(make_lin([("f".into(), -1)]), "f >= 0");
            b.add_constraint(make_lin([("k1".into(), -1)]), "k1 >= 0");
            b.add_constraint(make_lin([("k2".into(), -1)]), "k2 >= 0");
            b.add_constraint(
                make_lin([
                    ("k1".into(), 1),
                    ("k2".into(), 1),
                    ("n".into(), -1),
                    ("f".into(), -1),
                ]),
                "k1 + k2 <= n + f",
            );
            b.add_constraint(make_lin([("q1".into(), -1), ("k1".into(), 1)]), "q1 >= k1");
            b.add_constraint(make_lin([("q2".into(), -1), ("k2".into(), 1)]), "q2 >= k2");
            b.add_constraint(
                make_lin([("inter".into(), 1), ("f".into(), -1)]),
                "not (inter > f)",
            );
            let witness: IndexMap<String, i64> = [
                ("n".into(), 4),
                ("f".into(), 1),
                ("k1".into(), 2),
                ("k2".into(), 3),
                ("q1".into(), 2),
                ("q2".into(), 3),
                ("union".into(), 4),
                ("inter".into(), 1),
            ]
            .into_iter()
            .collect();
            let checked = check_witness(&b.constraints, &witness);
            ParametricPbVerdict::Refuted {
                checked,
                constraints: b.constraints,
                witness,
                reason: "k1 + k2 <= n + f admits Byzantine-only intersection".to_string(),
            }
        }
    }
}

/// Emit a direct cutting-planes (`gdp_wired_kernel::check_refutation`) proof for a `QuorumSpec`.
pub fn prove_quorum_cutting_planes(spec: &QuorumSpec) -> ParametricPbVerdict {
    let pb = match spec {
        QuorumSpec::Majority { .. } => ParametricPbQuorumSpec::Majority,
        QuorumSpec::Threshold { .. } => ParametricPbQuorumSpec::Threshold,
        QuorumSpec::Flexible { .. } => ParametricPbQuorumSpec::Flexible,
        QuorumSpec::Byzantine { .. } => ParametricPbQuorumSpec::Byzantine,
    };
    prove_parametric_pb_quorum(pb)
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

    #[test]
    fn pb_majority_even_n_requires_gcd_cut_and_scales_polynomially() {
        let v4 = prove_pb_quorum_intersection(&PbQuorumSpec::Majority { n: 4, min_overlap: 2 });
        match v4 {
            PbQuorumVerdict::Proved { checked, constraints, steps, cuts_used, guaranteed_overlap, .. } => {
                assert!(checked);
                assert_eq!(cuts_used, 2);
                assert_eq!(guaranteed_overlap, 2);
                assert!(check_refutation(&constraints, &steps, true));
                // Rational LP checker MUST reject because GCD cuts are required!
                assert!(!check_refutation(&constraints, &steps, false));
            }
            other => panic!("expected Proved, got {other:?}"),
        }

        // Polynomial O(n) scaling at n = 100!
        let v100 = prove_pb_quorum_intersection(&PbQuorumSpec::Majority { n: 100, min_overlap: 1 });
        match v100 {
            PbQuorumVerdict::Proved { checked, constraints, steps, .. } => {
                assert!(checked);
                assert!(steps.len() < 320, "expected O(n) steps, got {}", steps.len());
                assert!(check_refutation(&constraints, &steps, true));
            }
            other => panic!("expected Proved, got {other:?}"),
        }
    }

    #[test]
    fn pb_flexible_paxos_and_bft_intersection_and_agreement_safety() {
        // Flexible Paxos: n = 50, q1 = 15, q2 = 36 (15 + 36 = 51 > 50).
        let flex = prove_pb_quorum_agreement(&PbQuorumSpec::Flexible {
            n: 50,
            q1: 15,
            q2: 36,
            min_overlap: 1,
        });
        match flex {
            PbQuorumVerdict::Proved { checked, constraints, steps, guaranteed_overlap, .. } => {
                assert!(checked);
                assert_eq!(guaranteed_overlap, 1);
                assert!(steps.len() < 320);
                assert!(check_refutation(&constraints, &steps, true));
            }
            other => panic!("expected Proved, got {other:?}"),
        }

        // Standard PBFT: n = 10, f = 3, q1 = 7, q2 = 7 (14 > 13).
        let bft = prove_pb_quorum_agreement(&PbQuorumSpec::Byzantine {
            n: 10,
            f: 3,
            q1: 7,
            q2: 7,
            min_honest_overlap: 1,
        });
        match bft {
            PbQuorumVerdict::Proved { checked, constraints, steps, .. } => {
                assert!(checked);
                assert!(check_refutation(&constraints, &steps, true));
            }
            other => panic!("expected Proved, got {other:?}"),
        }

        // Tendermint supermajority: n = 5, f = 1, 3*|Q| >= 11 => GCD cut g=3 gives |Q| >= 4 => honest overlap >= 2!
        let sup = prove_pb_quorum_intersection(&PbQuorumSpec::Supermajority {
            n: 5,
            scale: 3,
            rhs1: 11,
            rhs2: 11,
            f: 1,
            min_overlap: 2,
        });
        match sup {
            PbQuorumVerdict::Proved { checked, constraints, steps, cuts_used, guaranteed_overlap, .. } => {
                assert!(checked);
                assert_eq!(cuts_used, 2);
                assert_eq!(guaranteed_overlap, 2);
                assert!(check_refutation(&constraints, &steps, true));
                assert!(!check_refutation(&constraints, &steps, false));
            }
            other => panic!("expected Proved, got {other:?}"),
        }
    }

    #[test]
    fn pb_weighted_quorum_gcd_cut_and_refusal_counterexamples() {
        // Weights [2, 2, 4, 4], w1 = 7, w2 = 5 => gcd=2 cut proves intersection!
        let w_ok = prove_pb_quorum_intersection(&PbQuorumSpec::Weighted {
            weights: vec![2, 2, 4, 4],
            w1: 7,
            w2: 5,
            fault_weight: 0,
        });
        match w_ok {
            PbQuorumVerdict::Proved { checked, constraints, steps, cuts_used, .. } => {
                assert!(checked);
                assert_eq!(cuts_used, 2);
                assert!(check_refutation(&constraints, &steps, true));
                assert!(!check_refutation(&constraints, &steps, false));
            }
            other => panic!("expected Proved, got {other:?}"),
        }

        // q1 + q2 <= n MUST be refuted with a concrete check_witness-verified counterexample!
        let bad_flex = prove_pb_quorum_intersection(&PbQuorumSpec::Flexible {
            n: 10,
            q1: 4,
            q2: 6,
            min_overlap: 1,
        });
        match bad_flex {
            PbQuorumVerdict::Refuted { checked, constraints, witness, counterexample, .. } => {
                assert!(checked);
                assert!(check_witness(&constraints, &witness));
                assert_eq!(counterexample.q1_members.len(), 4);
                assert_eq!(counterexample.q2_members.len(), 6);
                assert!(counterexample.total_overlap.is_empty());
            }
            other => panic!("expected Refuted, got {other:?}"),
        }

        // BFT q1 + q2 <= n + f MUST be refuted with Byzantine-equivocation counterexample!
        let bad_bft = prove_pb_quorum_agreement(&PbQuorumSpec::Byzantine {
            n: 10,
            f: 3,
            q1: 6,
            q2: 7,
            min_honest_overlap: 1,
        });
        match bad_bft {
            PbQuorumVerdict::Refuted { checked, constraints, witness, counterexample, .. } => {
                assert!(checked);
                assert!(check_witness(&constraints, &witness));
                assert!(counterexample.honest_overlap.is_empty());
                assert_eq!(counterexample.byzantine_members.as_ref().unwrap().len(), 3);
            }
            other => panic!("expected Refuted, got {other:?}"),
        }
    }

    #[test]
    fn pb_parametric_and_tamper_resistance() {
        for spec in [
            QuorumSpec::majority("n"),
            QuorumSpec::threshold("n", "k"),
            QuorumSpec::flexible("n", "q1", "q2"),
            QuorumSpec::byzantine("n", "f"),
        ] {
            match prove_quorum_cutting_planes(&spec) {
                ParametricPbVerdict::Proved { checked, constraints, steps, .. } => {
                    assert!(checked);
                    assert!(check_refutation(&constraints, &steps, true));
                }
                other => panic!("expected Proved for {spec:?}, got {other:?}"),
            }
        }
        for bad in [
            ParametricPbQuorumSpec::InvalidFlexibleLe,
            ParametricPbQuorumSpec::InvalidBftLe,
        ] {
            match prove_parametric_pb_quorum(bad) {
                ParametricPbVerdict::Refuted { checked, constraints, witness, .. } => {
                    assert!(checked);
                    assert!(check_witness(&constraints, &witness));
                }
                other => panic!("expected Refuted for {bad:?}, got {other:?}"),
            }
        }

        // Tamper checks against gdp_wired_kernel::check_refutation:
        let v = prove_pb_quorum_intersection(&PbQuorumSpec::Majority { n: 6, min_overlap: 2 });
        let PbQuorumVerdict::Proved { constraints, steps, .. } = v else {
            panic!("expected Proved");
        };
        assert!(check_refutation(&constraints, &steps, true));

        // 1. Wrong cut divisor (3 instead of 2)
        let bad_div: Vec<Step> = steps
            .iter()
            .map(|s| match s {
                Step::Cut { of, .. } => Step::Cut { of: *of, g: 3 },
                other => other.clone(),
            })
            .collect();
        assert!(!check_refutation(&constraints, &bad_div, true));

        // 2. Non-positive multiplier in final combine
        let mut bad_mult = steps.clone();
        if let Some(Step::Combine { mb, .. }) = bad_mult.last_mut() {
            *mb = 0;
        }
        assert!(!check_refutation(&constraints, &bad_mult, true));

        // 3. Truncated proof
        assert!(!check_refutation(&constraints, &steps[..steps.len() - 1], true));

        // 4. Replaying proof on weakened (disjoint) constraints fails kernel check!
        let weak = prove_pb_quorum_intersection(&PbQuorumSpec::Flexible {
            n: 6,
            q1: 3,
            q2: 3,
            min_overlap: 1,
        });
        let PbQuorumVerdict::Refuted { constraints: weak_cs, .. } = weak else {
            panic!("expected Refuted");
        };
        assert!(!check_refutation(&weak_cs, &steps, true));
    }
}

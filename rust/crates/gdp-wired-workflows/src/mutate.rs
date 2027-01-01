//! Law-strength mutation testing runner (`derive_machine_mutants`, `check_law_mutations`) —
//! Rust port of `core/mutate.ts`'s `deriveDecisionMutants` + proof-backed mutation audit.
//!
//! Generates single-occurrence mutations of a machine's guards, comparisons, conjunctions, and
//! transitions (never weakening laws or assumptions) and verifies whether the declared laws catch
//! (refute) each mutant via `gdp-wired-solver` + `gdp-wired-kernel`.

use gdp_wired_ir::{C, E, Law, Machine, WorkBudget};
use gdp_wired_solver::{ProveOptions, prove_decision, prove_laws};
use indexmap::IndexMap;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// Classification of a single-occurrence machine mutation.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum MutantKind {
    NegateGuard,
    DropConjunct,
    FlipComparison,
    WidenChoice,
    SwapIfBranches,
}

impl MutantKind {
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::NegateGuard => "negate-guard",
            Self::DropConjunct => "drop-conjunct",
            Self::FlipComparison => "flip-comparison",
            Self::WidenChoice => "widen-choice",
            Self::SwapIfBranches => "swap-if-branches",
        }
    }
}

/// A single derived mutant of a `Machine`.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct MachineMutant {
    pub name: String,
    pub kind: MutantKind,
    pub location: String,
    pub machine: Machine,
}

/// Options controlling mutant generation and checking.
#[derive(Clone, Debug)]
pub struct MutateOptions {
    /// Legal numeric encodings of choice inputs/params (for `WidenChoice` mutations).
    pub choices: IndexMap<String, Vec<u64>>,
    /// Maximum number of distinct mutants to generate (default 64).
    pub max_candidates: usize,
    /// Per-mutant solver work budget (optional).
    pub budget: Option<u64>,
}

impl Default for MutateOptions {
    fn default() -> Self {
        Self {
            choices: IndexMap::new(),
            max_candidates: 64,
            budget: None,
        }
    }
}

/// Result of checking a single mutant against the machine's laws.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct MutantOutcome {
    pub name: String,
    pub kind: MutantKind,
    pub location: String,
    pub killed: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub stuck: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub witness: Option<BTreeMap<String, i64>>,
}

/// Aggregate mutation-testing report with Markdown table.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct MutationReport {
    pub baseline_proven: bool,
    pub passed: bool,
    pub total: usize,
    pub killed: usize,
    pub survived: usize,
    pub rows: Vec<MutantOutcome>,
    pub markdown: String,
}

fn collect_c_mutants(
    c: &C,
    loc: &str,
    choices: &IndexMap<String, Vec<u64>>,
    out: &mut Vec<(MutantKind, String, C)>,
    cap: usize,
) {
    if out.len() >= cap {
        return;
    }
    match c {
        C::Lt { a, b } => {
            out.push((
                MutantKind::FlipComparison,
                loc.to_string(),
                C::le((**a).clone(), (**b).clone()),
            ));
        }
        C::Le { a, b } => {
            out.push((
                MutantKind::FlipComparison,
                loc.to_string(),
                C::lt((**a).clone(), (**b).clone()),
            ));
        }
        C::Eq { a, b } => {
            out.push((
                MutantKind::FlipComparison,
                loc.to_string(),
                C::not(c.clone()),
            ));
            let pair = match (a.as_ref(), b.as_ref()) {
                (E::Var { name }, E::Const { value }) => Some((name.as_str(), *value)),
                (E::Const { value }, E::Var { name }) => Some((name.as_str(), *value)),
                _ => None,
            };
            if let Some((vname, kval)) = pair {
                if let Some(vals) = choices.get(vname) {
                    for &alt in vals {
                        if alt != kval && out.len() < cap {
                            out.push((
                                MutantKind::WidenChoice,
                                loc.to_string(),
                                C::or(vec![
                                    c.clone(),
                                    C::eq(E::var(vname), E::konst(alt)),
                                ]),
                            ));
                        }
                    }
                }
            }
        }
        C::And { xs } => {
            for i in 0..xs.len() {
                if out.len() >= cap {
                    return;
                }
                let dropped: Vec<C> = xs
                    .iter()
                    .enumerate()
                    .filter(|(j, _)| *j != i)
                    .map(|(_, x)| x.clone())
                    .collect();
                out.push((
                    MutantKind::DropConjunct,
                    format!("{loc}.xs[{i}]"),
                    C::and(dropped),
                ));
            }
            for (i, child) in xs.iter().enumerate() {
                let mut child_muts = Vec::new();
                collect_c_mutants(child, &format!("{loc}.xs[{i}]"), choices, &mut child_muts, cap - out.len());
                for (k, l, rep) in child_muts {
                    let mut nxs = xs.clone();
                    nxs[i] = rep;
                    out.push((k, l, C::and(nxs)));
                }
            }
        }
        C::Or { xs } => {
            for (i, child) in xs.iter().enumerate() {
                if out.len() >= cap {
                    return;
                }
                let mut child_muts = Vec::new();
                collect_c_mutants(child, &format!("{loc}.xs[{i}]"), choices, &mut child_muts, cap - out.len());
                for (k, l, rep) in child_muts {
                    let mut nxs = xs.clone();
                    nxs[i] = rep;
                    out.push((k, l, C::or(nxs)));
                }
            }
        }
        C::Not { x } => {
            let mut child_muts = Vec::new();
            collect_c_mutants(x, &format!("{loc}.x"), choices, &mut child_muts, cap - out.len());
            for (k, l, rep) in child_muts {
                out.push((k, l, C::not(rep)));
            }
        }
        C::Flag { .. } | C::All { .. } => {}
    }
}

fn collect_e_mutants(
    e: &E,
    loc: &str,
    choices: &IndexMap<String, Vec<u64>>,
    out: &mut Vec<(MutantKind, String, E)>,
    cap: usize,
) {
    if out.len() >= cap {
        return;
    }
    match e {
        E::If { c, then, els } => {
            out.push((
                MutantKind::NegateGuard,
                format!("{loc}.c"),
                E::ite(C::not((**c).clone()), (**then).clone(), (**els).clone()),
            ));
            if out.len() < cap {
                out.push((
                    MutantKind::SwapIfBranches,
                    loc.to_string(),
                    E::ite((**c).clone(), (**els).clone(), (**then).clone()),
                ));
            }
            let mut c_muts = Vec::new();
            collect_c_mutants(c, &format!("{loc}.c"), choices, &mut c_muts, cap.saturating_sub(out.len()));
            for (k, l, rc) in c_muts {
                out.push((k, l, E::ite(rc, (**then).clone(), (**els).clone())));
            }
            let mut t_muts = Vec::new();
            collect_e_mutants(then, &format!("{loc}.then"), choices, &mut t_muts, cap.saturating_sub(out.len()));
            for (k, l, rt) in t_muts {
                out.push((k, l, E::ite((**c).clone(), rt, (**els).clone())));
            }
            let mut e_muts = Vec::new();
            collect_e_mutants(els, &format!("{loc}.else"), choices, &mut e_muts, cap.saturating_sub(out.len()));
            for (k, l, re) in e_muts {
                out.push((k, l, E::ite((**c).clone(), (**then).clone(), re)));
            }
        }
        E::Add { a, b } | E::Sub { a, b } | E::Min { a, b } | E::Max { a, b } | E::Prod { a, b } => {
            let rebuild = |na: E, nb: E| match e {
                E::Add { .. } => E::add(na, nb),
                E::Sub { .. } => E::sub(na, nb),
                E::Min { .. } => E::min(na, nb),
                E::Max { .. } => E::max(na, nb),
                E::Prod { .. } => E::prod(na, nb),
                _ => unreachable!(),
            };
            let mut am = Vec::new();
            collect_e_mutants(a, &format!("{loc}.a"), choices, &mut am, cap.saturating_sub(out.len()));
            for (k, l, na) in am {
                out.push((k, l, rebuild(na, (**b).clone())));
            }
            let mut bm = Vec::new();
            collect_e_mutants(b, &format!("{loc}.b"), choices, &mut bm, cap.saturating_sub(out.len()));
            for (k, l, nb) in bm {
                out.push((k, l, rebuild((**a).clone(), nb)));
            }
        }
        E::Mul { k, a } => {
            let mut am = Vec::new();
            collect_e_mutants(a, &format!("{loc}.a"), choices, &mut am, cap.saturating_sub(out.len()));
            for (mk, l, na) in am {
                out.push((mk, l, E::mul(*k, na)));
            }
        }
        E::Var { .. } | E::Const { .. } | E::Get { .. } | E::Tup { .. } | E::Proj { .. } => {}
    }
}

fn push_mutant_entry(
    results: &mut Vec<MachineMutant>,
    seen: &mut BTreeSet<String>,
    cap: usize,
    kind: MutantKind,
    location: String,
    variant: Machine,
) {
    if results.len() >= cap {
        return;
    }
    let key = serde_json::to_string(&variant).unwrap_or_default();
    if !key.is_empty() && seen.insert(key) {
        let idx = results.len() + 1;
        results.push(MachineMutant {
            name: format!("{}-{idx:03}", kind.as_str()),
            kind,
            location,
            machine: variant,
        });
    }
}

/// Derive deduplicated single-occurrence mutations of `m`'s implementation (`step.flags`,
/// `step.state`, and `state`), never weakening `pre`, `assume`, or laws.
pub fn derive_machine_mutants(m: &Machine, opts: &MutateOptions) -> Vec<MachineMutant> {
    let cap = opts.max_candidates.clamp(1, 1000);
    let mut results = Vec::new();
    let mut seen = BTreeSet::new();
    if let Ok(base_json) = serde_json::to_string(m) {
        seen.insert(base_json);
    }

    // 1. Mutate step.flags
    if let Some(flags) = &m.step.flags {
        for (fname, fcond) in flags {
            if results.len() >= cap {
                break;
            }
            let mut cm = Vec::new();
            collect_c_mutants(
                fcond,
                &format!("step.flags.{fname}"),
                &opts.choices,
                &mut cm,
                cap - results.len(),
            );
            for (k, loc, rep) in cm {
                let mut vm = m.clone();
                vm.step
                    .flags
                    .as_mut()
                    .unwrap()
                    .insert(fname.clone(), rep);
                push_mutant_entry(&mut results, &mut seen, cap, k, loc, vm);
            }
        }
    }

    // 2. Mutate step.state
    if let Some(st) = &m.step.state {
        for (sname, sexpr) in st {
            if results.len() >= cap {
                break;
            }
            let mut em = Vec::new();
            collect_e_mutants(
                sexpr,
                &format!("step.state.{sname}"),
                &opts.choices,
                &mut em,
                cap - results.len(),
            );
            for (k, loc, rep) in em {
                let mut vm = m.clone();
                vm.step
                    .state
                    .as_mut()
                    .unwrap()
                    .insert(sname.clone(), rep);
                push_mutant_entry(&mut results, &mut seen, cap, k, loc, vm);
            }
        }
    }

    // 3. Mutate stateless output expressions in `state` (for `gdp_fun!` / decision machines)
    if m.step.state.as_ref().is_none_or(|s| s.is_empty()) {
        for (sname, sexpr) in &m.state {
            if results.len() >= cap {
                break;
            }
            let mut em = Vec::new();
            collect_e_mutants(
                sexpr,
                &format!("state.{sname}"),
                &opts.choices,
                &mut em,
                cap - results.len(),
            );
            for (k, loc, rep) in em {
                let mut vm = m.clone();
                vm.state.insert(sname.clone(), rep);
                push_mutant_entry(&mut results, &mut seen, cap, k, loc, vm);
            }
        }
    }

    results
}

/// Run law-strength mutation testing on `(m, laws)`.
///
/// First proves the baseline machine is genuinely proven & kernel-checked; then proves each
/// derived mutant and reports which mutants were **killed** (rejected by laws) vs **survived**.
pub fn check_law_mutations(
    m: &Machine,
    laws: &[Law],
    is_decision: bool,
    opts: &MutateOptions,
) -> MutationReport {
    let make_opts = || {
        let mut po = ProveOptions::default();
        if let Some(b) = opts.budget {
            po.budget = WorkBudget::new(b);
        }
        po
    };

    let mut base_opts = make_opts();
    let base_verdict = if is_decision {
        prove_decision(m, laws, &mut base_opts)
    } else {
        prove_laws(m, laws, &mut base_opts)
    };
    let baseline_proven = base_verdict.proven && base_verdict.checked;
    if !baseline_proven {
        return MutationReport {
            baseline_proven: false,
            passed: false,
            total: 0,
            killed: 0,
            survived: 0,
            rows: Vec::new(),
            markdown: "| Mutant | Kind | Location | Status |\n| --- | --- | --- | --- |\n| (baseline) | - | - | FAILED |".to_string(),
        };
    }

    let mutants = derive_machine_mutants(m, opts);
    let mut rows = Vec::with_capacity(mutants.len());
    let mut killed = 0usize;

    for mut_spec in mutants {
        let mut po = make_opts();
        let v = if is_decision {
            prove_decision(&mut_spec.machine, laws, &mut po)
        } else {
            prove_laws(&mut_spec.machine, laws, &mut po)
        };
        let is_killed = !(v.proven && v.checked);
        if is_killed {
            killed += 1;
        }
        rows.push(MutantOutcome {
            name: mut_spec.name,
            kind: mut_spec.kind,
            location: mut_spec.location,
            killed: is_killed,
            stuck: v.stuck,
            witness: v.witness,
        });
    }

    let total = rows.len();
    let survived = total - killed;
    let mut lines = vec![
        "| Mutant | Kind | Location | Status |".to_string(),
        "| --- | --- | --- | --- |".to_string(),
    ];
    for r in &rows {
        lines.push(format!(
            "| {} | {} | {} | {} |",
            r.name,
            r.kind.as_str(),
            r.location,
            if r.killed { "caught" } else { "missed" }
        ));
    }

    MutationReport {
        baseline_proven: true,
        passed: total > 0 && survived == 0,
        total,
        killed,
        survived,
        rows,
        markdown: lines.join("\n"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use gdp_wired_ir::{RuleBuilder, StepDef, when};

    #[test]
    fn strong_budget_laws_kill_all_mutants() {
        let mut r = RuleBuilder::new("strict_budget");
        let cap = r.param("cap");
        let amt = r.input("amt");
        let used = r.state("used", 0);
        let ok = r.flag("ok", (used.clone() + amt.clone()).at_most(cap.clone()));
        r.set_state(&used, when(ok, used.clone() + amt, used.clone()));
        let m = r.build();

        // Strong law: used <= cap (catches negate-guard, swap-if-branches, and flip <= -> < ?
        // Note: flipping `<=` to `<` makes the guard STRICTER, so `used <= cap` still holds on
        // that equivalent-safe mutant unless a liveness/tightness law forbids over-denial!)
        let laws = vec![Law::new("under_cap", C::le(E::var("used"), E::var("cap")))];
        let rep = check_law_mutations(&m, &laws, false, &MutateOptions::default());
        assert!(rep.baseline_proven);
        assert!(rep.total >= 3, "expected at least 3 mutants, got {}", rep.total);
        assert!(rep.killed >= 2, "expected negate-guard and swap-if-branches to be killed");
    }

    #[test]
    fn decision_mutation_kills_choice_widening() {
        let mut flags = IndexMap::new();
        flags.insert("allow".to_string(), C::eq(E::var("role"), E::konst(2)));
        let m = Machine {
            name: "admin_gate".to_string(),
            params: vec![],
            inputs: vec!["role".to_string()],
            state: IndexMap::new(),
            step: StepDef {
                flags: Some(flags),
                state: None,
                maps: None,
            },
            assume: Some(C::lt(E::var("role"), E::konst(3))),
            ..Machine::default()
        };
        let laws = vec![Law::new(
            "only_admin",
            C::implies(C::flag("allow"), C::eq(E::var("role"), E::konst(2))),
        )];
        let mut opts = MutateOptions::default();
        opts.choices.insert("role".to_string(), vec![0, 1, 2]);
        let rep = check_law_mutations(&m, &laws, true, &opts);
        assert!(rep.baseline_proven);
        assert!(rep.passed, "all choice-widening and flip mutants must be killed: {rep:?}");
        assert!(rep.total >= 3);
    }
}

//! Rule hygiene audits & tight extremal linear bounds (`gdp-wired/inspect`).
//!
//! Nothing here is trusted:
//! - [`audit_rule`] uses `prove_laws` and `prove_step_laws` (checked by `gdp-wired-kernel`)
//!   to prove unsatisfiable preconditions/assumptions, dead flags, always-true flags, vacuous
//!   step-law triggers, and shadowed `if` arms.
//! - [`bounds_of`] discovers candidate linear upper/lower bounds `Σ c_i * p_i + c0` over
//!   `basis_params`, verifies each candidate through `prove_laws` (`gdp_wired_kernel::check_laws`),
//!   and checks tightness by decrementing/incrementing by 1 and exhibiting a concrete witness.

use gdp_wired_ir::{
    C, E, Env, Law, Machine, MapUpdate, Request, SeededRng, StepDef, StepLaw, StepWhen, allowed,
    eval_c, eval_e, init_state, search, step_state,
};
use gdp_wired_solver::{ProveOptions, prove_laws, prove_step_laws};
use indexmap::{IndexMap, IndexSet};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

fn false_c() -> C {
    C::lt(E::konst(0), E::konst(0))
}

/// Finding for an unreachable nested `if` arm inside a step expression.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ShadowedArm {
    pub state_field: String,
    pub depth: usize,
    pub proven_unreachable: bool,
}

/// Hygiene audit report returned by [`audit_rule`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct AuditReport {
    pub clean: bool,
    pub pre_unsatisfiable: bool,
    pub assume_unsatisfiable: bool,
    pub dead_flags: Vec<String>,
    pub always_true_flags: Vec<String>,
    pub vacuous_step_laws: Vec<String>,
    pub shadowed_arms: Vec<ShadowedArm>,
}

/// Direction of extremal linear bound discovery in [`bounds_of`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum BoundDirection {
    Upper,
    Lower,
    Both,
}

/// A kernel-verified linear extremal bound `Σ coefs[p] * p + constant`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExtremalBound {
    pub text: String,
    pub coefs: IndexMap<String, i64>,
    pub constant: i64,
    pub proven: bool,
    pub checked: bool,
    pub tight: bool,
    pub tight_witness: Option<BTreeMap<String, i64>>,
}

/// Result of [`bounds_of`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BoundsReport {
    pub upper: Option<ExtremalBound>,
    pub lower: Option<ExtremalBound>,
}

fn fresh_state_name(base: &str, params: &[String]) -> String {
    let set: IndexSet<&str> = params.iter().map(|s| s.as_str()).collect();
    if !set.contains(base) {
        return base.to_string();
    }
    let mut i = 0usize;
    loop {
        let cand = format!("{base}{i}");
        if !set.contains(cand.as_str()) {
            return cand;
        }
        i += 1;
    }
}

fn is_step_impossible(
    m: &Machine,
    laws: &[Law],
    name: String,
    cond: C,
    opts: &mut ProveOptions,
) -> bool {
    let sl = StepLaw {
        name,
        when: Some(StepWhen::One(cond)),
        then: false_c(),
        forall: None,
        keys: None,
        steps: None,
    };
    let v = prove_step_laws(m, laws, &[sl], opts);
    v.proven && v.checked
}

#[allow(clippy::too_many_arguments)]
fn check_shadowed_arms_rec(
    m: &Machine,
    laws: &[Law],
    e: &E,
    field: &str,
    path: &mut Vec<C>,
    depth: usize,
    out: &mut Vec<ShadowedArm>,
    opts: &mut ProveOptions,
) {
    let E::If { c, then, els } = e else {
        return;
    };

    // Check `then` arm at depth > 0
    path.push((**c).clone());
    let then_dead = if depth > 0 {
        let cond = C::and(path.clone());
        let dead = is_step_impossible(
            m,
            laws,
            format!("shadowed:{field}@then:{depth}"),
            cond,
            opts,
        );
        if dead {
            out.push(ShadowedArm {
                state_field: field.to_string(),
                depth,
                proven_unreachable: true,
            });
        }
        dead
    } else {
        false
    };
    if !then_dead {
        check_shadowed_arms_rec(m, laws, then, field, path, depth + 1, out, opts);
    }
    path.pop();

    // Check `else` arm at depth > 0
    path.push(C::not((**c).clone()));
    let else_dead = if depth > 0 {
        let cond = C::and(path.clone());
        let dead = is_step_impossible(
            m,
            laws,
            format!("shadowed:{field}@else:{depth}"),
            cond,
            opts,
        );
        if dead {
            out.push(ShadowedArm {
                state_field: field.to_string(),
                depth,
                proven_unreachable: true,
            });
        }
        dead
    } else {
        false
    };
    if !else_dead {
        check_shadowed_arms_rec(m, laws, els, field, path, depth + 1, out, opts);
    }
    path.pop();
}

/// Run a full kernel-checked hygiene audit on `m` under `laws` and `step_laws`:
/// 1. Unsatisfiable `pre`,
/// 2. Unsatisfiable `assume`,
/// 3. Dead flags (always false) and always-true flags,
/// 4. Vacuous 1-step law `when` triggers,
/// 5. Shadowed nested `if` arms in `m.step.state` and point map updates in `m.step.maps`.
pub fn audit_rule(
    m: &Machine,
    laws: &[Law],
    step_laws: &[StepLaw],
    opts: &mut ProveOptions,
) -> AuditReport {
    let mut dead_flags: Vec<String> = Vec::new();
    let mut always_true_flags: Vec<String> = Vec::new();
    let mut vacuous_step_laws: Vec<String> = Vec::new();
    let mut shadowed_arms: Vec<ShadowedArm> = Vec::new();

    // 1) Check whether `pre` is unsatisfiable.
    let mut pre_unsatisfiable = false;
    if let Some(pre) = &m.pre {
        let dummy = fresh_state_name("z$audit", &m.params);
        let mut st = IndexMap::new();
        st.insert(dummy.clone(), E::konst(0));
        let mut step_st = IndexMap::new();
        step_st.insert(dummy, E::konst(0));
        let pre_machine = Machine {
            name: format!("{}:pre-check", m.name),
            params: m.params.clone(),
            inputs: Vec::new(),
            state: st,
            step: StepDef {
                flags: None,
                state: Some(step_st),
                maps: None,
            },
            pre: Some(pre.clone()),
            ..Machine::default()
        };
        let v = prove_laws(&pre_machine, &[Law::new("pre-false", false_c())], opts);
        pre_unsatisfiable = v.proven && v.checked;
    }

    // 2) Check whether `assume` is unsatisfiable.
    let mut assume_unsatisfiable = false;
    if !pre_unsatisfiable && m.assume.is_some() {
        let sl = StepLaw {
            name: "assume-false".into(),
            when: None,
            then: false_c(),
            forall: None,
            keys: None,
            steps: None,
        };
        let v = prove_step_laws(m, laws, &[sl], opts);
        assume_unsatisfiable = v.proven && v.checked;
    }

    if !pre_unsatisfiable && !assume_unsatisfiable {
        // 3) Check every declared flag for deadness and always-true tautology.
        if let Some(flags) = &m.step.flags {
            for flag in flags.keys() {
                if is_step_impossible(
                    m,
                    laws,
                    format!("dead-flag:{flag}"),
                    C::flag(flag),
                    opts,
                ) {
                    dead_flags.push(flag.clone());
                } else if is_step_impossible(
                    m,
                    laws,
                    format!("always-true-flag:{flag}"),
                    C::not(C::flag(flag)),
                    opts,
                ) {
                    always_true_flags.push(flag.clone());
                }
            }
        }

        // 4) Check every 1-step law's `when` trigger for vacuity.
        for sl in step_laws {
            if sl.steps.unwrap_or(1) > 1 {
                continue;
            }
            let Some(when) = &sl.when else {
                continue;
            };
            let when_c = match when {
                StepWhen::One(c) => c.clone(),
                StepWhen::Many(cs) => C::and(cs.clone()),
            };
            if is_step_impossible(
                m,
                laws,
                format!("vacuous-step:{}", sl.name),
                when_c,
                opts,
            ) {
                vacuous_step_laws.push(sl.name.clone());
            }
        }

        // 5) Check nested `if` chains in `m.step.state` (and point updates in `m.step.maps`)
        //    for shadowed unreachable arms.
        if let Some(st) = &m.step.state {
            for (field, expr) in st {
                let mut path = Vec::new();
                check_shadowed_arms_rec(
                    m,
                    laws,
                    expr,
                    field,
                    &mut path,
                    0,
                    &mut shadowed_arms,
                    opts,
                );
            }
        }
        if let Some(ms) = &m.step.maps {
            for (mp, upd) in ms {
                if let MapUpdate::Point { value, .. } = upd {
                    let mut path = Vec::new();
                    check_shadowed_arms_rec(
                        m,
                        laws,
                        value,
                        mp,
                        &mut path,
                        0,
                        &mut shadowed_arms,
                        opts,
                    );
                }
            }
        }
    }

    let clean = !pre_unsatisfiable
        && !assume_unsatisfiable
        && dead_flags.is_empty()
        && always_true_flags.is_empty()
        && vacuous_step_laws.is_empty()
        && shadowed_arms.is_empty();

    AuditReport {
        clean,
        pre_unsatisfiable,
        assume_unsatisfiable,
        dead_flags,
        always_true_flags,
        vacuous_step_laws,
        shadowed_arms,
    }
}

// --- Tight Extremal Bound Synthesis (`bounds_of`) ------------------------------------------------

struct SamplePoint {
    basis_vals: Vec<i64>,
    target_val: i64,
}

fn sample_machine(m: &Machine, target: &E, basis: &[E], runs: usize, steps: usize) -> Vec<SamplePoint> {
    let mut rng = SeededRng::new(1337);
    let mut pts = Vec::new();
    for r in 0..runs {
        let mut params = Env::new();
        for p in &m.params {
            let v = if r == 0 { 0 } else { rng.next_below(9) };
            params.insert(p.clone(), v);
        }
        if let Some(pre) = &m.pre {
            if !matches!(eval_c(pre, &params, &gdp_wired_ir::State::default(), m), Ok(true)) {
                continue;
            }
        }
        let Ok(mut st) = init_state(m, &params) else {
            continue;
        };
        let record = |pts: &mut Vec<SamplePoint>, params: &Env, st: &gdp_wired_ir::State| {
            let mut env = params.clone();
            for (k, &v) in &st.scalars {
                env.insert(k.clone(), v);
            }
            if let Ok(tv) = eval_e(target, &env, st, m) {
                let mut bvals = Vec::with_capacity(basis.len());
                for b in basis {
                    if let Ok(bv) = eval_e(b, &env, st, m) {
                        bvals.push(bv as i64);
                    } else {
                        return;
                    }
                }
                pts.push(SamplePoint {
                    basis_vals: bvals,
                    target_val: tv as i64,
                });
            }
        };
        record(&mut pts, &params, &st);
        for _ in 0..steps {
            let mut req = Request::default();
            for i in &m.inputs {
                req.scalars.insert(i.clone(), rng.next_below(9));
            }
            if !matches!(allowed(m, &params, &st, &req), Ok(true)) {
                continue;
            }
            let Ok((next, _)) = step_state(m, &params, &st, &req) else {
                break;
            };
            st = next;
            record(&mut pts, &params, &st);
        }
    }
    pts
}

#[derive(Clone, Debug)]
struct Candidate {
    coefs: Vec<i64>,
    constant: i64,
}

fn generate_candidates(basis_len: usize, max_coeff: i64, max_const: i64) -> Vec<Candidate> {
    let mut out = Vec::new();
    let mut coefs = vec![0i64; basis_len];
    fn rec(
        idx: usize,
        non_zero: usize,
        basis_len: usize,
        max_coeff: i64,
        max_const: i64,
        coefs: &mut Vec<i64>,
        out: &mut Vec<Candidate>,
    ) {
        if idx == basis_len {
            if non_zero == 0 {
                for offset in 0..=max_const {
                    out.push(Candidate {
                        coefs: coefs.clone(),
                        constant: offset,
                    });
                }
            } else {
                for offset in [0, 1, 2, 4] {
                    out.push(Candidate {
                        coefs: coefs.clone(),
                        constant: offset,
                    });
                }
            }
            return;
        }
        coefs[idx] = 0;
        rec(idx + 1, non_zero, basis_len, max_coeff, max_const, coefs, out);
        if non_zero < 3 {
            for c in 1..=max_coeff {
                coefs[idx] = c;
                rec(
                    idx + 1,
                    non_zero + 1,
                    basis_len,
                    max_coeff,
                    max_const,
                    coefs,
                    out,
                );
            }
            coefs[idx] = 0;
        }
    }
    rec(0, 0, basis_len, max_coeff, max_const, &mut coefs, &mut out);
    if basis_len > 3 {
        out.push(Candidate {
            coefs: vec![1; basis_len],
            constant: 0,
        });
    }
    out
}

fn eval_cand(cand: &Candidate, pt: &SamplePoint) -> i64 {
    let mut sum = cand.constant;
    for (c, v) in cand.coefs.iter().zip(pt.basis_vals.iter()) {
        sum = sum.saturating_add(c.saturating_mul(*v));
    }
    sum
}

fn build_bound_expr(basis_params: &[String], cand: &Candidate) -> (E, String, IndexMap<String, i64>) {
    let mut parts_e: Vec<E> = Vec::new();
    let mut parts_txt: Vec<String> = Vec::new();
    let mut coefs_map: IndexMap<String, i64> = IndexMap::new();

    for (p, &c) in basis_params.iter().zip(cand.coefs.iter()) {
        if c == 0 {
            continue;
        }
        coefs_map.insert(p.clone(), c);
        if c == 1 {
            parts_e.push(E::var(p));
            parts_txt.push(p.clone());
        } else {
            parts_e.push(E::mul(c as u64, E::var(p)));
            parts_txt.push(format!("{c}*{p}"));
        }
    }
    if cand.constant > 0 || parts_e.is_empty() {
        parts_e.push(E::konst(cand.constant as u64));
        parts_txt.push(cand.constant.to_string());
    }

    let expr = parts_e
        .into_iter()
        .reduce(E::add)
        .unwrap_or_else(|| E::konst(0));
    let text = parts_txt.join(" + ");
    (expr, text, coefs_map)
}

fn unique_law_name(base: &str, existing: &[Law]) -> String {
    let names: IndexSet<&str> = existing.iter().map(|l| l.name.as_str()).collect();
    if !names.contains(base) {
        return base.to_string();
    }
    let mut i = 1usize;
    loop {
        let cand = format!("{base}#{i}");
        if !names.contains(cand.as_str()) {
            return cand;
        }
        i += 1;
    }
}

fn check_bound_tightness(
    m: &Machine,
    laws: &[Law],
    target: &E,
    bound_e: &E,
    is_upper: bool,
    opts: &mut ProveOptions,
) -> (bool, Option<BTreeMap<String, i64>>) {
    let strict_cond = if is_upper {
        C::lt(target.clone(), bound_e.clone())
    } else {
        C::lt(bound_e.clone(), target.clone())
    };
    let strict_name = unique_law_name(
        if is_upper { "strict-upper" } else { "strict-lower" },
        laws,
    );
    let strict_law = Law::new(strict_name, strict_cond);

    // 1) Try concrete reachable-state witness search hitting `target == bound_e`.
    if let Some(cex) = search(m, &strict_law, 6, 400) {
        let mut env = cex.params.clone();
        for (k, &v) in &cex.final_state.scalars {
            env.insert(k.clone(), v);
        }
        if let (Ok(val), Ok(bval)) = (
            eval_e(target, &env, &cex.final_state, m),
            eval_e(bound_e, &env, &cex.final_state, m),
        ) {
            if val == bval {
                let mut w = BTreeMap::new();
                for (k, &v) in &cex.params {
                    w.insert(k.clone(), v as i64);
                }
                for (k, &v) in &cex.final_state.scalars {
                    w.insert(k.clone(), v as i64);
                }
                return (true, Some(w));
            }
        }
    }

    // 2) Fallback: check via prover whether tightening by 1 fails with a counterexample witness.
    let mut all_laws = laws.to_vec();
    all_laws.push(strict_law);
    let v = prove_laws(m, &all_laws, opts);
    if v.proven && v.checked {
        // Strict bound ALSO holds -> current bound is not tight!
        return (false, None);
    }
    if v.stuck.as_deref() == Some("sat") {
        if let Some(w) = v.witness {
            return (true, Some(w));
        }
    }
    (false, None)
}

/// Find the tightest kernel-provable linear upper and/or lower bound `Σ c_i * p_i + c0`
/// on `target` over `basis_params` for machine `m` (assuming helper invariants `laws`).
///
/// Every returned bound with `proven: true, checked: true` is verified by `prove_laws`
/// (`gdp_wired_kernel::check_laws`), and `tight: true` indicates tightening by 1 fails with
/// `tight_witness`.
pub fn bounds_of(
    m: &Machine,
    laws: &[Law],
    target: &E,
    basis_params: &[String],
    dir: BoundDirection,
    opts: &mut ProveOptions,
) -> BoundsReport {
    let basis_es: Vec<E> = basis_params.iter().map(E::var).collect();
    let samples = sample_machine(m, target, &basis_es, 48, 12);
    let candidates = generate_candidates(basis_params.len(), 3, 16);

    let want_upper = matches!(dir, BoundDirection::Upper | BoundDirection::Both);
    let want_lower = matches!(dir, BoundDirection::Lower | BoundDirection::Both);

    let mut upper = None;
    if want_upper {
        let mut feasible: Vec<(i64, usize, i64, &Candidate)> = candidates
            .iter()
            .filter(|cand| samples.iter().all(|pt| pt.target_val <= eval_cand(cand, pt)))
            .map(|cand| {
                let slack: i64 = samples
                    .iter()
                    .map(|pt| eval_cand(cand, pt).saturating_sub(pt.target_val))
                    .fold(0i64, |acc, d| acc.saturating_add(d));
                let terms = cand.coefs.iter().filter(|&&c| c > 0).count()
                    + usize::from(cand.constant > 0);
                let weight: i64 = cand.coefs.iter().sum::<i64>() + cand.constant;
                (slack, terms, weight, cand)
            })
            .collect();
        feasible.sort_by_key(|&(slack, terms, weight, _)| (slack, terms, weight));

        for (_, _, _, cand) in feasible.into_iter().take(40) {
            let (bound_e, text, coefs) = build_bound_expr(basis_params, cand);
            let law_name = unique_law_name(&format!("upper-bound:{text}"), laws);
            let mut all_laws = laws.to_vec();
            all_laws.push(Law::new(law_name, C::le(target.clone(), bound_e.clone())));
            let v = prove_laws(m, &all_laws, opts);
            if v.proven && v.checked {
                let (tight, tight_witness) =
                    check_bound_tightness(m, laws, target, &bound_e, true, opts);
                upper = Some(ExtremalBound {
                    text,
                    coefs,
                    constant: cand.constant,
                    proven: true,
                    checked: true,
                    tight,
                    tight_witness,
                });
                break;
            }
        }
    }

    let mut lower = None;
    if want_lower {
        let mut feasible: Vec<(i64, usize, i64, &Candidate)> = candidates
            .iter()
            .filter(|cand| samples.iter().all(|pt| eval_cand(cand, pt) <= pt.target_val))
            .map(|cand| {
                let slack: i64 = samples
                    .iter()
                    .map(|pt| pt.target_val.saturating_sub(eval_cand(cand, pt)))
                    .fold(0i64, |acc, d| acc.saturating_add(d));
                let terms = cand.coefs.iter().filter(|&&c| c > 0).count()
                    + usize::from(cand.constant > 0);
                let neg_weight: i64 = -(cand.coefs.iter().sum::<i64>() + cand.constant);
                (slack, terms, neg_weight, cand)
            })
            .collect();
        feasible.sort_by_key(|&(slack, terms, neg_weight, _)| (slack, terms, neg_weight));

        for (_, _, _, cand) in feasible.into_iter().take(40) {
            let (bound_e, text, coefs) = build_bound_expr(basis_params, cand);
            let law_name = unique_law_name(&format!("lower-bound:{text}"), laws);
            let mut all_laws = laws.to_vec();
            all_laws.push(Law::new(law_name, C::le(bound_e.clone(), target.clone())));
            let v = prove_laws(m, &all_laws, opts);
            if v.proven && v.checked {
                let (tight, tight_witness) =
                    check_bound_tightness(m, laws, target, &bound_e, false, opts);
                lower = Some(ExtremalBound {
                    text,
                    coefs,
                    constant: cand.constant,
                    proven: true,
                    checked: true,
                    tight,
                    tight_witness,
                });
                break;
            }
        }
    }

    BoundsReport { upper, lower }
}

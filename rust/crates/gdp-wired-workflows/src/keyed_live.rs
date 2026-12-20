//! Parameterized per-key liveness (`gdp-wired/keyed-live`).
//!
//! Proves `∀ k: from(k) ~> to(k)` under weak or strong per-key fairness by introducing a
//! fresh arbitrary symbolic observer parameter `k$live` into the machine and discharging the
//! resulting liveness obligation through `gdp_wired_solver::prove_liveness` (verified by
//! `gdp_wired_kernel::check_step_laws`). Zero new trusted code.

use gdp_wired_ir::{C, E, Fairness, Helpful, Law, Liveness, Machine, Verdict};
use gdp_wired_solver::{ProveOptions, prove_liveness};
use indexmap::{IndexMap, IndexSet};
use serde::{Deserialize, Serialize};

/// Universally quantified per-key liveness specification `∀ key_var: from ~> to`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct KeyedLivenessSpec {
    pub name: String,
    pub key_var: String,
    pub from: C,
    pub to: C,
    pub rank: Vec<E>,
    pub helpful: Vec<Helpful>,
    pub fairness: Fairness,
}

fn fresh_observer_param(m: &Machine, laws: &[Law]) -> String {
    let mut used: IndexSet<String> = IndexSet::new();
    for p in &m.params {
        used.insert(p.clone());
    }
    for i in &m.inputs {
        used.insert(i.clone());
    }
    for s in m.state.keys() {
        used.insert(s.clone());
    }
    if let Some(ms) = &m.maps {
        for mp in ms.keys() {
            used.insert(mp.clone());
        }
    }
    if let Some(im) = &m.input_maps {
        for mp in im {
            used.insert(mp.clone());
        }
    }
    if let Some(fs) = &m.step.flags {
        for f in fs.keys() {
            used.insert(f.clone());
        }
    }
    if let Some(fns) = &m.fns {
        for f in fns.keys() {
            used.insert(f.clone());
        }
    }
    if let Some(sums) = &m.sums {
        for s in sums.keys() {
            used.insert(s.clone());
        }
    }
    if let Some(counts) = &m.counts {
        for c in counts.keys() {
            used.insert(c.clone());
        }
    }
    for law in laws {
        if let Some(f) = &law.forall {
            used.insert(f.clone());
        }
        if let Some(ks) = &law.keys {
            for k in ks {
                used.insert(k.clone());
            }
        }
    }

    if !used.contains("k$live") {
        return "k$live".to_string();
    }
    let mut i = 1usize;
    loop {
        let cand = format!("k$live{i}");
        if !used.contains(&cand) {
            return cand;
        }
        i += 1;
    }
}

fn subst_var_e(e: &E, from: &str, to: &E) -> E {
    match e {
        E::Const { .. } => e.clone(),
        E::Var { name } => {
            if name == from {
                to.clone()
            } else {
                e.clone()
            }
        }
        E::Add { a, b } => E::add(subst_var_e(a, from, to), subst_var_e(b, from, to)),
        E::Sub { a, b } => E::sub(subst_var_e(a, from, to), subst_var_e(b, from, to)),
        E::Min { a, b } => E::min(subst_var_e(a, from, to), subst_var_e(b, from, to)),
        E::Max { a, b } => E::max(subst_var_e(a, from, to), subst_var_e(b, from, to)),
        E::Prod { a, b } => E::prod(subst_var_e(a, from, to), subst_var_e(b, from, to)),
        E::Mul { k, a } => E::mul(*k, subst_var_e(a, from, to)),
        E::If { c, then, els } => E::ite(
            subst_var_c(c, from, to),
            subst_var_e(then, from, to),
            subst_var_e(els, from, to),
        ),
        E::Get { map, key } => E::get(map.clone(), subst_var_e(key, from, to)),
        E::Tup { a, b } => E::tup(subst_var_e(a, from, to), subst_var_e(b, from, to)),
        E::Proj { k, a } => E::proj(*k, subst_var_e(a, from, to)),
    }
}

fn subst_var_c(c: &C, from: &str, to: &E) -> C {
    match c {
        C::Flag { .. } => c.clone(),
        C::Not { x } => C::not(subst_var_c(x, from, to)),
        C::And { xs } => C::and(xs.iter().map(|y| subst_var_c(y, from, to)).collect()),
        C::Or { xs } => C::or(xs.iter().map(|y| subst_var_c(y, from, to)).collect()),
        C::Lt { a, b } => C::lt(subst_var_e(a, from, to), subst_var_e(b, from, to)),
        C::Le { a, b } => C::le(subst_var_e(a, from, to), subst_var_e(b, from, to)),
        C::Eq { a, b } => C::eq(subst_var_e(a, from, to), subst_var_e(b, from, to)),
        C::All {
            key,
            keys,
            c: body,
            witness,
            finite,
        } => {
            if c.bound_keys().iter().any(|b| b == from) {
                c.clone()
            } else {
                C::All {
                    key: key.clone(),
                    keys: keys.clone(),
                    c: Box::new(subst_var_c(body, from, to)),
                    witness: witness.as_ref().map(|w| Box::new(subst_var_e(w, from, to))),
                    finite: finite.clone(),
                }
            }
        }
    }
}

/// Prove `∀ key_var: from(key_var) ~> to(key_var)` on `m` under invariants `laws`.
///
/// Instantiates `spec.key_var` with a fresh arbitrary parameter `k$live` on a copy of `m`
/// and verifies the resulting liveness proof through `gdp_wired_solver::prove_liveness`
/// (gated on `gdp_wired_kernel::check_step_laws`). Because `k$live` is completely
/// unconstrained, proving liveness for `k$live` proves it universally for all keys.
pub fn prove_leads_to_for_all(
    m: &Machine,
    laws: &[Law],
    spec: &KeyedLivenessSpec,
    opts: &mut ProveOptions,
) -> Verdict {
    if spec.key_var.is_empty() {
        return Verdict::failed(
            Some(spec.name.clone()),
            "refused",
            Some("key_var cannot be empty".into()),
            None,
        );
    }
    if spec.helpful.is_empty() {
        return Verdict::failed(
            Some(spec.name.clone()),
            "refused",
            Some("helpful requests cannot be empty".into()),
            None,
        );
    }

    let obs_param = fresh_observer_param(m, laws);
    let obs_e = E::var(&obs_param);

    let mut parameterized = m.clone();
    parameterized.params.push(obs_param);

    let from = subst_var_c(&spec.from, &spec.key_var, &obs_e);
    let to = subst_var_c(&spec.to, &spec.key_var, &obs_e);
    let rank: Vec<E> = spec
        .rank
        .iter()
        .map(|e| subst_var_e(e, &spec.key_var, &obs_e))
        .collect();
    let helpful: Vec<Helpful> = spec
        .helpful
        .iter()
        .map(|h| {
            let mut req = IndexMap::new();
            for (k, v) in &h.request {
                req.insert(k.clone(), subst_var_e(v, &spec.key_var, &obs_e));
            }
            Helpful {
                when: h.when.as_ref().map(|w| subst_var_c(w, &spec.key_var, &obs_e)),
                request: req,
            }
        })
        .collect();

    let liveness = Liveness {
        name: spec.name.clone(),
        from,
        to,
        rank,
        request: None,
        helpful: Some(helpful),
        fairness: Some(spec.fairness),
        levels: None,
    };

    prove_liveness(&parameterized, laws, &liveness, opts)
}

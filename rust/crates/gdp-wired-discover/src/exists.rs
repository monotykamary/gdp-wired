//! Existential law proving (`prove_some`) via witness terms or ghost state.
//!
//! Nothing here is trusted: every witnessed instantiation is verified via
//! `gdp_wired_kernel::some_of_ghosts_ok` and `gdp_wired_kernel::check_laws` / `check_ghosted_laws`.

use crate::util::{
    collect_vars_e, declared_names, fresh_name, machine_constants, sample_machine_states,
    simp_e_const,
};
use gdp_wired_ir::{C, E, GhostDef, Law, Machine, Verdict, eval_law};
use gdp_wired_kernel::{
    Ghosted, Subst, check_ghosted_laws, check_laws, ghosted_machine, ghosted_ok,
    some_of_ghosts_ok, subst_c, subst_e,
};
use gdp_wired_solver::{ProveOptions, prove_laws};
use indexmap::IndexMap;
use std::collections::{BTreeSet, HashSet};

fn strip_existential(law: &Law, new_holds: C) -> Law {
    Law {
        name: law.name.clone(),
        holds: new_holds,
        forall: law.forall.clone(),
        keys: law.keys.clone(),
        finite: law.finite.clone(),
        stated: law.stated.clone(),
        some: None,
        witness: None,
        ex: None,
    }
}

/// Extracts candidate witness terms directly solved from equations/inequalities in `law.holds`
/// such as `x == rhs`, `x + a == b`, `x <= rhs`, `rhs <= x`, `k * x == rhs`.
fn solve_witness_hints(c: &C, target_var: &str, m: &Machine, out: &mut Vec<E>) {
    let mentions_target = |e: &E| -> bool {
        let mut vs = BTreeSet::new();
        collect_vars_e(e, &mut vs);
        vs.contains(target_var)
    };
    match c {
        C::And { xs } | C::Or { xs } => {
            for x in xs {
                solve_witness_hints(x, target_var, m, out);
            }
        }
        C::Not { x } => solve_witness_hints(x, target_var, m, out),
        C::Eq { a, b } | C::Le { a, b } | C::Lt { a, b } => {
            for (lhs, rhs) in [(a.as_ref(), b.as_ref()), (b.as_ref(), a.as_ref())] {
                if mentions_target(rhs) {
                    continue;
                }
                match lhs {
                    E::Var { name } if name == target_var => {
                        out.push(rhs.clone());
                        out.push(E::add(rhs.clone(), E::konst(1)));
                        out.push(E::sub(rhs.clone(), E::konst(1)));
                    }
                    E::Add { a: x, b: y } => {
                        if matches!(x.as_ref(), E::Var { name } if name == target_var)
                            && !mentions_target(y)
                        {
                            out.push(E::sub(rhs.clone(), (**y).clone()));
                        } else if matches!(y.as_ref(), E::Var { name } if name == target_var)
                            && !mentions_target(x)
                        {
                            out.push(E::sub(rhs.clone(), (**x).clone()));
                        }
                    }
                    E::Sub { a: x, b: y } => {
                        if matches!(x.as_ref(), E::Var { name } if name == target_var)
                            && !mentions_target(y)
                        {
                            out.push(E::add(rhs.clone(), (**y).clone()));
                        }
                    }
                    E::Mul { k, a: x } if *k >= 1 => {
                        if matches!(x.as_ref(), E::Var { name } if name == target_var) {
                            let div_name = format!("div${k}");
                            if m.fns.as_ref().is_some_and(|fs| fs.contains_key(&div_name)) {
                                out.push(E::get(div_name, rhs.clone()));
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        C::Flag { .. } | C::All { .. } => {}
    }
}

fn verify_terms_witness(
    m: &Machine,
    law: &Law,
    terms: &IndexMap<String, E>,
    opts: &mut ProveOptions,
) -> Option<Verdict> {
    let empty_g = Ghosted {
        orig: m.clone(),
        vars: IndexMap::new(),
        maps: IndexMap::new(),
    };
    let sub_holds = subst_c(&law.holds, &Subst::vars_only(terms.clone()));
    let plain = strip_existential(law, sub_holds);
    if !some_of_ghosts_ok(&empty_g, law, &plain, terms) {
        return None;
    }
    let v = prove_laws(m, std::slice::from_ref(&plain), opts);
    if v.proven && v.checked {
        let ok = v
            .proof
            .as_ref()
            .is_none_or(|p| check_laws(m, std::slice::from_ref(&plain), p));
        if ok {
            return Some(v);
        }
    }
    None
}

fn verify_ghost_witness(
    m: &Machine,
    law: &Law,
    ghost_defs: &IndexMap<String, GhostDef>,
    opts: &mut ProveOptions,
) -> Option<Verdict> {
    let some_vars = law.some.as_deref().unwrap_or(&[]);
    let mut used = declared_names(m);
    for sv in some_vars {
        used.insert(sv.clone());
    }

    // Rename ghost variables if any share a name with `some_vars` so `some_of_ghosts_ok` holds cleanly
    let mut rename_map: IndexMap<String, E> = IndexMap::new();
    let mut renamed_names: IndexMap<String, String> = IndexMap::new();
    for gname in ghost_defs.keys() {
        let fresh = if used.contains(gname) {
            fresh_name(&format!("ghost${gname}"), &used)
        } else {
            gname.clone()
        };
        used.insert(fresh.clone());
        rename_map.insert(gname.clone(), E::var(fresh.clone()));
        renamed_names.insert(gname.clone(), fresh);
    }

    let rsub = Subst::vars_only(rename_map.clone());
    let mut vars: IndexMap<String, GhostDef> = IndexMap::new();
    for (gname, gdef) in ghost_defs {
        let fresh = &renamed_names[gname];
        vars.insert(
            fresh.clone(),
            GhostDef {
                start: subst_e(&gdef.start, &rsub),
                step: subst_e(&gdef.step, &rsub),
            },
        );
    }

    let mut wit_sub: IndexMap<String, E> = IndexMap::new();
    for sv in some_vars {
        let term = rename_map.get(sv)?.clone();
        wit_sub.insert(sv.clone(), term);
    }

    let g = Ghosted {
        orig: m.clone(),
        vars,
        maps: IndexMap::new(),
    };
    if !ghosted_ok(&g) {
        return None;
    }
    let plain_holds = subst_c(&law.holds, &Subst::vars_only(wit_sub.clone()));
    let plain = strip_existential(law, plain_holds);
    if !some_of_ghosts_ok(&g, law, &plain, &wit_sub) {
        return None;
    }

    let gm = ghosted_machine(&g);
    let v = prove_laws(&gm, std::slice::from_ref(&plain), opts);
    if v.proven && v.checked {
        let ok = v
            .proof
            .as_ref()
            .is_none_or(|p| check_ghosted_laws(&g, std::slice::from_ref(&plain), p));
        if ok {
            return Some(v);
        }
    }
    None
}

/// Proves an existential `Law` (`law.some`) by instantiating its existential variables from
/// `law.witness` (witness terms or ghost variables), or by searching candidate witness terms
/// (solved hints, state vars, params, constants, simple arithmetic combinations, and ghosts),
/// verifying the witnessed machine in `gdp_wired_kernel::check_laws` / `check_ghosted_laws`.
pub fn prove_some(m: &Machine, law: &Law, opts: &mut ProveOptions) -> Verdict {
    let some_vars = match &law.some {
        Some(vs) if !vs.is_empty() => vs,
        _ => return prove_laws(m, std::slice::from_ref(law), opts),
    };

    // 1. Explicit witness supplied on `law.witness`
    if let Some(wit) = &law.witness {
        if let Some(terms) = &wit.terms {
            if let Some(v) = verify_terms_witness(m, law, terms, opts) {
                return v;
            }
            return Verdict::failed(
                Some(law.name.clone()),
                "unknown",
                Some("provided witness terms did not verify in kernel".into()),
                None,
            );
        }
        if let Some(ghosts) = &wit.ghost {
            if let Some(v) = verify_ghost_witness(m, law, ghosts, opts) {
                return v;
            }
            return Verdict::failed(
                Some(law.name.clone()),
                "unknown",
                Some("provided ghost witness did not verify in kernel".into()),
                None,
            );
        }
    }

    // 2. Search candidate witness terms among solved hints, state, params, constants, and simple combos
    let consts = machine_constants(m, std::slice::from_ref(law));
    let state_vars: Vec<String> = m.state.keys().cloned().collect();
    let samples = sample_machine_states(m, &[], 30, 16, 17);

    let mut per_var_cands: Vec<Vec<E>> = Vec::with_capacity(some_vars.len());
    for sv in some_vars {
        let mut raw: Vec<E> = Vec::new();
        solve_witness_hints(&law.holds, sv, m, &mut raw);
        for s in &state_vars {
            raw.push(E::var(s.clone()));
        }
        for p in &m.params {
            raw.push(E::var(p.clone()));
        }
        if let Some(fk) = &law.forall {
            raw.push(E::var(fk.clone()));
            if let Some(ms) = &m.maps {
                for mp in ms.keys() {
                    raw.push(E::get(mp.clone(), E::var(fk.clone())));
                }
            }
        }
        for &c in &consts {
            if c <= 100 {
                raw.push(E::konst(c));
            }
        }
        for p in &m.params {
            for s in &state_vars {
                raw.push(E::sub(E::var(p.clone()), E::var(s.clone())));
                raw.push(E::sub(E::var(s.clone()), E::var(p.clone())));
                raw.push(E::add(E::var(p.clone()), E::var(s.clone())));
            }
        }
        for i in 0..state_vars.len() {
            for j in (i + 1)..state_vars.len() {
                raw.push(E::add(
                    E::var(state_vars[i].clone()),
                    E::var(state_vars[j].clone()),
                ));
                raw.push(E::sub(
                    E::var(state_vars[i].clone()),
                    E::var(state_vars[j].clone()),
                ));
                raw.push(E::sub(
                    E::var(state_vars[j].clone()),
                    E::var(state_vars[i].clone()),
                ));
            }
        }
        let mut dedup = Vec::new();
        let mut seen = HashSet::new();
        for e in raw {
            let e = simp_e_const(&e);
            let k = serde_json::to_string(&e).unwrap_or_default();
            if seen.insert(k) {
                dedup.push(e);
            }
        }
        per_var_cands.push(dedup);
    }

    // Enumerate candidate tuples (capped for multi-variable existentials)
    let mut tried = 0usize;
    let max_tries = 128usize;

    #[allow(clippy::too_many_arguments)]
    fn search_tuples(
        idx: usize,
        some_vars: &[String],
        per_var_cands: &[Vec<E>],
        cur: &mut IndexMap<String, E>,
        m: &Machine,
        law: &Law,
        samples: &[(gdp_wired_ir::Env, gdp_wired_ir::State)],
        tried: &mut usize,
        max_tries: usize,
        opts: &mut ProveOptions,
    ) -> Option<Verdict> {
        if *tried >= max_tries || opts.budget.exhausted() {
            return None;
        }
        if idx == some_vars.len() {
            let plain_holds = subst_c(&law.holds, &Subst::vars_only(cur.clone()));
            let plain = strip_existential(law, plain_holds);
            let ok_samples = samples
                .iter()
                .all(|(ps, st)| matches!(eval_law(&plain, ps, st, m), Ok(true)));
            if !ok_samples {
                return None;
            }
            *tried += 1;
            return verify_terms_witness(m, law, cur, opts);
        }
        let limit = if some_vars.len() == 1 { 64 } else { 12 };
        for cand in per_var_cands[idx].iter().take(limit) {
            cur.insert(some_vars[idx].clone(), cand.clone());
            if let Some(v) = search_tuples(
                idx + 1,
                some_vars,
                per_var_cands,
                cur,
                m,
                law,
                samples,
                tried,
                max_tries,
                opts,
            ) {
                return Some(v);
            }
        }
        cur.shift_remove(&some_vars[idx]);
        None
    }

    let mut cur = IndexMap::new();
    if let Some(v) = search_tuples(
        0,
        some_vars,
        &per_var_cands,
        &mut cur,
        m,
        law,
        &samples,
        &mut tried,
        max_tries,
        opts,
    ) {
        return v;
    }

    // 3. Simple ghost counter / accumulator fallback for single unquantified existential
    if some_vars.len() == 1 && law.forall.is_none() {
        let sv = &some_vars[0];
        let mut ghost_trials: Vec<GhostDef> = vec![GhostDef {
            start: E::konst(0),
            step: E::add(E::var(sv.clone()), E::konst(1)),
        }];
        for inp in &m.inputs {
            ghost_trials.push(GhostDef {
                start: E::konst(0),
                step: E::add(E::var(sv.clone()), E::var(inp.clone())),
            });
        }
        for s in &state_vars {
            ghost_trials.push(GhostDef {
                start: m.state[s].clone(),
                step: E::max(E::var(sv.clone()), E::var(s.clone())),
            });
        }
        for gd in ghost_trials {
            let mut map = IndexMap::new();
            map.insert(sv.clone(), gd);
            if let Some(v) = verify_ghost_witness(m, law, &map, opts) {
                return v;
            }
        }
    }

    Verdict::failed(
        Some(law.name.clone()),
        "unknown",
        Some("no witness term or ghost found for existential law".into()),
        None,
    )
}

//! Parameter-indexed grouped sums with fresh observer-key elimination
//! (1:1 port of `kernel/grouped-sum.ts`).

use gdp_wired_ir::{C, E, Goal, Law, LawsProof, Machine, MapUpdate, SAFE_MAX, StepDef};
use gdp_wired_kernel::{
    MapSubst, Subst, bound_of, check, check_laws, map_arities, obligations, subst_c, subst_e,
    sum_parts, witnesses_of,
};
use indexmap::{IndexMap, IndexSet};
use serde::{Deserialize, Serialize};
use std::collections::HashSet;

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct GroupedSumDecl {
    pub key: String,
    pub term: E,
    pub params: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub covers: Option<Vec<E>>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct GroupedSumCertificate {
    pub kind: String, // "grouped-sum"
    pub observer: String,
    pub group: E,
    pub sums: IndexMap<String, GroupedSumDecl>,
    pub laws: Vec<Law>,
    pub proof: LawsProof,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedGroupedSumDecl {
    pub name: String,
    pub key: String,
    pub params: Vec<String>,
    pub term: E,
    pub covers: Vec<E>,
    pub flag: String,
    pub x: String,
    pub read: Vec<String>,
}

#[derive(Clone, Debug)]
pub struct GroupedSumTheory {
    pub plain: Machine,
    pub observer: String,
    pub group: E,
    pub decls: Vec<CheckedGroupedSumDecl>,
    pub init_goals: Vec<Goal>,
    pub cover_goals: Vec<Goal>,
    pub guard_index: usize,
}

fn plain_id(name: &str) -> bool {
    !name.is_empty()
        && name != "1"
        && !name.chars().any(|ch| {
            matches!(
                ch,
                '*' | '[' | ']' | ',' | ':' | '#' | '?' | '~' | '\'' | '⟦' | '⟧' | '⟨' | '⟩' | '|'
            )
        })
}

fn safe_nat(v: u64) -> bool {
    v <= SAFE_MAX as u64
}

fn true_c() -> C {
    C::le(E::konst(0), E::konst(0))
}

fn d_term(g: &dyn Fn(&E) -> E, cs: &[E]) -> E {
    if cs.is_empty() {
        return E::konst(0);
    }
    let first = &cs[0];
    let rest_g = |t: &E| -> E {
        E::ite(C::eq(t.clone(), first.clone()), E::konst(0), g(t))
    };
    E::add(g(first), d_term(&rest_g, &cs[1..]))
}

fn param_sum_term_ok(e: &E, key: &str, params: &[String]) -> bool {
    match e {
        E::Var { name } => params.iter().any(|p| p == name),
        E::Const { .. } => true,
        E::Get { key: k, .. } => matches!(k.as_ref(), E::Var { name } if name == key),
        E::Mul { a, .. } => param_sum_term_ok(a, key, params),
        E::If { c, then, els } => {
            param_sum_cond_ok(c, key, params)
                && param_sum_term_ok(then, key, params)
                && param_sum_term_ok(els, key, params)
        }
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b } => {
            param_sum_term_ok(a, key, params) && param_sum_term_ok(b, key, params)
        }
        E::Tup { .. } | E::Proj { .. } => false,
    }
}

fn param_sum_cond_ok(c: &C, key: &str, params: &[String]) -> bool {
    match c {
        C::Flag { .. } | C::All { .. } => false,
        C::Not { x } => param_sum_cond_ok(x, key, params),
        C::And { xs } | C::Or { xs } => xs.iter().all(|y| param_sum_cond_ok(y, key, params)),
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            param_sum_term_ok(a, key, params) && param_sum_term_ok(b, key, params)
        }
    }
}

fn has_var_e(e: &E, name: &str) -> bool {
    match e {
        E::Var { name: n } => n == name,
        E::Const { .. } => false,
        E::Mul { a, .. } | E::Proj { a, .. } => has_var_e(a, name),
        E::Get { key, .. } => has_var_e(key, name),
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => has_var_e(a, name) || has_var_e(b, name),
        E::If { c, then, els } => {
            has_var_c(c, name) || has_var_e(then, name) || has_var_e(els, name)
        }
    }
}

fn has_var_c(c: &C, name: &str) -> bool {
    match c {
        C::Flag { .. } => false,
        C::All { c: inner, .. } => has_var_c(inner, name),
        C::Not { x } => has_var_c(x, name),
        C::And { xs } | C::Or { xs } => xs.iter().any(|y| has_var_c(y, name)),
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            has_var_e(a, name) || has_var_e(b, name)
        }
    }
}

fn has_flag_or_all_e(e: &E) -> bool {
    match e {
        E::Var { .. } | E::Const { .. } => false,
        E::Mul { a, .. } | E::Proj { a, .. } => has_flag_or_all_e(a),
        E::Get { key, .. } => has_flag_or_all_e(key),
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => has_flag_or_all_e(a) || has_flag_or_all_e(b),
        E::If { c, then, els } => {
            has_flag_or_all_c(c) || has_flag_or_all_e(then) || has_flag_or_all_e(els)
        }
    }
}

fn has_flag_or_all_c(c: &C) -> bool {
    match c {
        C::Flag { .. } | C::All { .. } => true,
        C::Not { x } => has_flag_or_all_c(x),
        C::And { xs } | C::Or { xs } => xs.iter().any(has_flag_or_all_c),
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            has_flag_or_all_e(a) || has_flag_or_all_e(b)
        }
    }
}

fn maps_in_e(e: &E, out: &mut IndexSet<String>) {
    match e {
        E::Var { .. } | E::Const { .. } => {}
        E::Get { map, key } => {
            out.insert(map.clone());
            maps_in_e(key, out);
        }
        E::Mul { a, .. } | E::Proj { a, .. } => maps_in_e(a, out),
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => {
            maps_in_e(a, out);
            maps_in_e(b, out);
        }
        E::If { c, then, els } => {
            maps_in_c(c, out);
            maps_in_e(then, out);
            maps_in_e(els, out);
        }
    }
}

fn maps_in_c(c: &C, out: &mut IndexSet<String>) {
    match c {
        C::Flag { .. } => {}
        C::All { c: inner, .. } => maps_in_c(inner, out),
        C::Not { x } => maps_in_c(x, out),
        C::And { xs } | C::Or { xs } => {
            for y in xs {
                maps_in_c(y, out);
            }
        }
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            maps_in_e(a, out);
            maps_in_e(b, out);
        }
    }
}

fn has_unsupported_e(e: &E) -> bool {
    match e {
        E::Var { .. } => false,
        E::Const { value } => !safe_nat(*value),
        E::Mul { k, a } => !safe_nat(*k) || has_unsupported_e(a),
        E::Get { map, key } => map.starts_with("worddiv$") || has_unsupported_e(key),
        E::Proj { a, .. } => has_unsupported_e(a),
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => has_unsupported_e(a) || has_unsupported_e(b),
        E::If { c, then, els } => {
            has_unsupported_c(c) || has_unsupported_e(then) || has_unsupported_e(els)
        }
    }
}

fn has_unsupported_c(c: &C) -> bool {
    match c {
        C::Flag { .. } => false,
        C::All { c: inner, .. } => has_unsupported_c(inner),
        C::Not { x } => has_unsupported_c(x),
        C::And { xs } | C::Or { xs } => xs.iter().any(has_unsupported_c),
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            has_unsupported_e(a) || has_unsupported_e(b)
        }
    }
}

fn compared_keys_e(e: &E, key: &str, out: &mut IndexSet<E>) {
    match e {
        E::Var { .. } | E::Const { .. } => {}
        E::Mul { a, .. } | E::Proj { a, .. } => compared_keys_e(a, key, out),
        E::Get { key: k, .. } => compared_keys_e(k, key, out),
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => {
            compared_keys_e(a, key, out);
            compared_keys_e(b, key, out);
        }
        E::If { c, then, els } => {
            compared_keys_c(c, key, out);
            compared_keys_e(then, key, out);
            compared_keys_e(els, key, out);
        }
    }
}

fn compared_keys_c(c: &C, key: &str, out: &mut IndexSet<E>) {
    match c {
        C::Eq { a, b } => {
            if matches!(a.as_ref(), E::Var { name } if name == key) && !has_var_e(b, key) {
                out.insert((**b).clone());
            } else if matches!(b.as_ref(), E::Var { name } if name == key) && !has_var_e(a, key) {
                out.insert((**a).clone());
            }
            compared_keys_e(a, key, out);
            compared_keys_e(b, key, out);
        }
        C::Lt { a, b } | C::Le { a, b } => {
            compared_keys_e(a, key, out);
            compared_keys_e(b, key, out);
        }
        C::Not { x } => compared_keys_c(x, key, out),
        C::And { xs } | C::Or { xs } => {
            for y in xs {
                compared_keys_c(y, key, out);
            }
        }
        C::All { c: inner, .. } => compared_keys_c(inner, key, out),
        C::Flag { .. } => {}
    }
}

/// Default finite write-cover terms for a grouped sum over `term` on `m`.
pub fn default_grouped_covers(m: &Machine, term: &E) -> Vec<E> {
    let mut maps = IndexSet::new();
    maps_in_e(term, &mut maps);
    let mut out = IndexSet::new();
    if let Some(step_maps) = &m.step.maps {
        for mp in maps {
            if let Some(w) = step_maps.get(&mp) {
                match w {
                    MapUpdate::Each { each, value } => compared_keys_e(value, each, &mut out),
                    MapUpdate::Point { key, .. } => {
                        out.insert(key.clone());
                    }
                }
            }
        }
    }
    out.into_iter().collect()
}

fn pcell_laws(laws: &[Law], read: &[String], x_term: &E, ps: &[String]) -> Vec<C> {
    let mut out = Vec::new();
    for l in laws {
        let Some(ref forall) = l.forall else {
            continue;
        };
        if l.keys.as_ref().is_some_and(|ks| !ks.is_empty())
            || ps.iter().any(|p| p == forall)
            || !param_sum_cond_ok(&l.holds, forall, ps)
        {
            continue;
        }
        let mut ms = IndexSet::new();
        maps_in_c(&l.holds, &mut ms);
        if ms.iter().all(|mp| read.iter().any(|r| r == mp)) {
            let mut vars = IndexMap::new();
            vars.insert(forall.clone(), x_term.clone());
            out.push(subst_c(&l.holds, &Subst::vars_only(vars)));
        }
    }
    out
}

/// Validates a grouped-sum certificate structure and builds the plain machine + side goals.
pub fn grouped_sum_theory(
    source: &Machine,
    law: &Law,
    cert: &GroupedSumCertificate,
) -> Option<GroupedSumTheory> {
    if cert.kind != "grouped-sum" || !plain_id(&cert.observer) {
        return None;
    }
    if cert.sums.is_empty() || cert.laws.is_empty() {
        return None;
    }
    if source.history.is_some()
        || source.primitive_failure.is_some()
        || source.counts.as_ref().is_some_and(|c| !c.is_empty())
        || source.sums.as_ref().is_some_and(|s| !s.is_empty())
        || source.leasts.as_ref().is_some_and(|l| !l.is_empty())
        || source.fns.as_ref().is_some_and(|f| !f.is_empty())
        || source.facts.as_ref().is_some_and(|f| !f.is_empty())
    {
        return None;
    }
    if law.keys.as_ref().is_some_and(|ks| !ks.is_empty())
        || law.some.as_ref().is_some_and(|s| !s.is_empty())
        || law.ex.is_some()
        || law.finite.is_some()
    {
        return None;
    }
    if cert.laws.iter().any(|l| {
        l.some.as_ref().is_some_and(|s| !s.is_empty()) || l.ex.is_some() || l.finite.is_some()
    }) {
        return None;
    }

    // Check safe naturals & absence of worddiv$ intrinsics
    let unsupported = source.state.values().any(has_unsupported_e)
        || source.pre.as_ref().is_some_and(has_unsupported_c)
        || source.assume.as_ref().is_some_and(has_unsupported_c)
        || source
            .step
            .state
            .as_ref()
            .is_some_and(|st| st.values().any(has_unsupported_e))
        || source
            .step
            .flags
            .as_ref()
            .is_some_and(|fs| fs.values().any(has_unsupported_c))
        || source.step.maps.as_ref().is_some_and(|ms| {
            ms.values().any(|w| match w {
                MapUpdate::Each { value, .. } => has_unsupported_e(value),
                MapUpdate::Point { key, value } => {
                    has_unsupported_e(key) || has_unsupported_e(value)
                }
            })
        })
        || has_unsupported_c(&law.holds)
        || has_unsupported_e(&cert.group)
        || cert.laws.iter().any(|l| has_unsupported_c(&l.holds))
        || cert.sums.values().any(|s| {
            has_unsupported_e(&s.term)
                || s.covers
                    .as_ref()
                    .is_some_and(|cs| cs.iter().any(has_unsupported_e))
        })
        || cert.proof.instances.values().any(|inst| {
            inst.values()
                .any(|es| es.iter().any(has_unsupported_e))
        })
        || source
            .maps
            .as_ref()
            .is_some_and(|ms| ms.values().any(|&v| !safe_nat(v)));
    if unsupported {
        return None;
    }

    // Scope & arity check via trusted kernel
    obligations(source, std::slice::from_ref(law), &IndexMap::new(), None).ok()?;
    let arities = map_arities(source, std::slice::from_ref(law)).ok()?;
    if arities.values().any(|&a| a != 1) {
        return None;
    }

    let obs = &cert.observer;
    let flags = source.step.flags.clone().unwrap_or_default();
    let mut source_names: HashSet<String> = HashSet::new();
    for p in &source.params {
        source_names.insert(p.clone());
    }
    for i in &source.inputs {
        source_names.insert(i.clone());
    }
    for s in source.state.keys() {
        source_names.insert(s.clone());
    }
    if let Some(ms) = &source.maps {
        for m in ms.keys() {
            source_names.insert(m.clone());
        }
    }
    if let Some(ims) = &source.input_maps {
        for m in ims {
            source_names.insert(m.clone());
        }
    }
    for (f, c) in &flags {
        source_names.insert(f.clone());
        source_names.insert(format!("?{f}"));
        if matches!(c, C::All { .. }) {
            for w in witnesses_of(f, c) {
                source_names.insert(w);
            }
            for b in bound_of(c) {
                source_names.insert(b);
            }
        }
    }
    if let Some(sms) = &source.step.maps {
        for w in sms.values() {
            if let MapUpdate::Each { each, .. } = w {
                source_names.insert(each.clone());
            }
        }
    }

    if source_names.contains(obs)
        || law.forall.as_deref() == Some(obs.as_str())
        || has_var_e(&cert.group, obs)
        || has_var_c(&law.holds, obs)
        || has_flag_or_all_e(&cert.group)
    {
        return None;
    }

    let mut same_flags: IndexMap<String, C> = IndexMap::new();
    let mut inlined_flags: IndexMap<String, C> = IndexMap::new();
    for (f, c) in &flags {
        same_flags.insert(f.clone(), C::flag(f.clone()));
        let inlined = if matches!(c, C::All { .. }) {
            C::eq(E::var(format!("?{f}")), E::konst(1))
        } else {
            subst_c(
                c,
                &Subst {
                    vars: IndexMap::new(),
                    maps: IndexMap::new(),
                    flags: inlined_flags.clone(),
                },
            )
        };
        inlined_flags.insert(f.clone(), inlined);
    }
    let mut lean_flags: IndexMap<String, C> = IndexMap::new();
    for (f, c) in &inlined_flags {
        let orig = &flags[f];
        let v = if matches!(orig, C::All { .. }) {
            c.clone()
        } else {
            C::eq(E::ite(c.clone(), E::konst(1), E::konst(0)), E::konst(1))
        };
        lean_flags.insert(f.clone(), v);
    }
    let lean_subst = Subst {
        vars: IndexMap::new(),
        maps: IndexMap::new(),
        flags: lean_flags,
    };

    let mut taken = source_names;
    taken.insert(obs.clone());
    let mut ghost_vars: Vec<String> = Vec::new();
    for s in cert.sums.keys() {
        if !plain_id(s) {
            return None;
        }
        let sp = sum_parts(s);
        let owned = [
            s.clone(),
            sp.flag.clone(),
            sp.x.clone(),
            format!("?{}", sp.flag),
            format!("w?{}", sp.flag),
        ];
        if owned.iter().any(|nm| taken.contains(nm)) {
            return None;
        }
        for nm in owned {
            taken.insert(nm);
        }
        ghost_vars.push(s.clone());
        ghost_vars.push(format!("?{}", sp.flag));
    }

    let mut steps: IndexMap<String, E> = IndexMap::new();
    let mut qflags: IndexMap<String, C> = IndexMap::new();
    let mut zero_sums: IndexMap<String, E> = IndexMap::new();
    let mut facts: Vec<C> = Vec::new();
    let mut init_goals: Vec<Goal> = Vec::new();
    let mut cover_goals: Vec<Goal> = Vec::new();
    let mut decls: Vec<CheckedGroupedSumDecl> = Vec::new();

    for (s, sum) in &cert.sums {
        if !plain_id(&sum.key) {
            return None;
        }
        let uniq_params: HashSet<&String> = sum.params.iter().collect();
        if uniq_params.len() != sum.params.len() {
            return None;
        }
        let sp = sum_parts(s);
        if taken.contains(&sum.key) {
            return None;
        }
        for p in &sum.params {
            if p != obs && !source.params.iter().any(|sp_p| sp_p == p) {
                return None;
            }
        }
        if !param_sum_term_ok(&sum.term, &sum.key, &sum.params) {
            return None;
        }
        let mut read_set = IndexSet::new();
        maps_in_e(&sum.term, &mut read_set);
        let read: Vec<String> = read_set.into_iter().collect();
        let src_maps = source.maps.as_ref();
        if !read
            .iter()
            .all(|mp| src_maps.is_some_and(|ms| ms.contains_key(mp)))
        {
            return None;
        }

        let cs = sum
            .covers
            .clone()
            .unwrap_or_else(|| default_grouped_covers(source, &sum.term));
        if cs.iter().any(|c| {
            has_flag_or_all_e(c)
                || has_var_e(c, &sum.key)
                || has_var_e(c, &sp.x)
                || ghost_vars.iter().any(|v| has_var_e(c, v))
        }) {
            return None;
        }
        if let Some(sms) = &source.step.maps {
            for mp in &read {
                if let Some(MapUpdate::Point { key, .. }) = sms.get(mp) {
                    if !cs.iter().any(|c| c == key) {
                        return None;
                    }
                }
            }
        }

        // S @init goal
        let mut start_maps: IndexMap<String, MapSubst> = IndexMap::new();
        for mp in &read {
            let init_val = source.maps.as_ref().unwrap()[mp];
            start_maps.insert(mp.clone(), MapSubst::const_val(init_val));
        }
        let at_start = subst_e(
            &sum.term,
            &Subst {
                vars: IndexMap::new(),
                maps: start_maps,
                flags: same_flags.clone(),
            },
        );
        init_goals.push(Goal::new(
            format!("{s} @init"),
            vec![
                source.pre.clone().unwrap_or_else(true_c),
                C::not(C::eq(at_start, E::konst(0))),
            ],
        ));

        // Plain machine definitions
        let here = |t: &E| -> E {
            let mut vars = IndexMap::new();
            vars.insert(sum.key.clone(), t.clone());
            subst_e(
                &sum.term,
                &Subst {
                    vars,
                    maps: IndexMap::new(),
                    flags: same_flags.clone(),
                },
            )
        };
        let mut post_maps: IndexMap<String, MapSubst> = IndexMap::new();
        for mp in &read {
            let mp_name = mp.clone();
            let w_opt = source
                .step
                .maps
                .as_ref()
                .and_then(|sms| sms.get(mp))
                .cloned();
            let sf = same_flags.clone();
            post_maps.insert(
                mp.clone(),
                MapSubst::new(move |k2| match &w_opt {
                    None => E::get(mp_name.clone(), k2),
                    Some(MapUpdate::Each { each, value }) => {
                        let mut vars = IndexMap::new();
                        vars.insert(each.clone(), k2);
                        subst_e(
                            value,
                            &Subst {
                                vars,
                                maps: IndexMap::new(),
                                flags: sf.clone(),
                            },
                        )
                    }
                    Some(MapUpdate::Point { key, value }) => E::ite(
                        C::eq(k2.clone(), key.clone()),
                        value.clone(),
                        E::get(mp_name.clone(), k2),
                    ),
                }),
            );
        }
        let after = |t: &E| -> E {
            let mut vars = IndexMap::new();
            vars.insert(sum.key.clone(), t.clone());
            subst_e(
                &sum.term,
                &Subst {
                    vars,
                    maps: post_maps.clone(),
                    flags: same_flags.clone(),
                },
            )
        };

        let s_var = E::var(s.clone());
        zero_sums.insert(s.clone(), E::konst(0));
        steps.insert(
            s.clone(),
            E::sub(E::add(s_var.clone(), d_term(&after, &cs)), d_term(&here, &cs)),
        );
        let mut with_key = vec![E::var(sum.key.clone())];
        with_key.extend(cs.iter().cloned());
        qflags.insert(
            sp.flag.clone(),
            C::all(sum.key.clone(), C::le(d_term(&here, &with_key), s_var.clone())),
        );
        facts.push(C::and(vec![
            C::le(d_term(&here, &cs), s_var),
            C::flag(sp.flag.clone()),
        ]));

        // Cover goals for each `each` map update reading this sum
        let x_term = E::var(sp.x.clone());
        if let Some(sms) = &source.step.maps {
            for (mp, w) in sms {
                if let MapUpdate::Each { each, value } = w {
                    if !read.iter().any(|r| r == mp) {
                        continue;
                    }
                    let mut hyps = Vec::new();
                    hyps.push(subst_c(
                        &source.assume.clone().unwrap_or_else(true_c),
                        &lean_subst,
                    ));
                    hyps.extend(pcell_laws(&cert.laws, &read, &x_term, &sum.params));
                    for c in &cs {
                        hyps.push(C::not(C::eq(x_term.clone(), c.clone())));
                    }
                    let v1 = subst_e(value, &lean_subst);
                    let mut xv = IndexMap::new();
                    xv.insert(each.clone(), x_term.clone());
                    let v2 = subst_e(&v1, &Subst::vars_only(xv));
                    hyps.push(C::not(C::eq(v2, E::get(mp.clone(), x_term.clone()))));
                    cover_goals.push(Goal::new(format!("{s} @cover {mp}"), hyps));
                }
            }
        }

        decls.push(CheckedGroupedSumDecl {
            name: s.clone(),
            key: sum.key.clone(),
            params: sum.params.clone(),
            term: sum.term.clone(),
            covers: cs,
            flag: sp.flag,
            x: sp.x,
            read,
        });
    }

    if ghost_vars.iter().any(|v| has_var_e(&cert.group, v)) {
        return None;
    }

    let expected_guard = Law {
        name: law.name.clone(),
        holds: C::or(vec![
            C::not(C::eq(cert.group.clone(), E::var(obs.clone()))),
            law.holds.clone(),
        ]),
        forall: law.forall.clone(),
        keys: None,
        finite: None,
        stated: None,
        some: None,
        witness: None,
        ex: None,
    };
    let guard_index = cert.laws.iter().position(|l| l == &expected_guard)?;

    let assumed_c = facts
        .into_iter()
        .rev()
        .fold(true_c(), |acc, f| C::and(vec![f, acc]));

    let mut plain_params = source.params.clone();
    plain_params.push(obs.clone());

    let mut plain_state = source.state.clone();
    plain_state.extend(zero_sums);

    let mut plain_flags = flags;
    plain_flags.extend(qflags);

    let mut plain_step_state = source.step.state.clone().unwrap_or_default();
    plain_step_state.extend(steps);

    let plain = Machine {
        params: plain_params,
        state: plain_state,
        step: StepDef {
            flags: Some(plain_flags),
            state: Some(plain_step_state),
            maps: source.step.maps.clone(),
        },
        assume: Some(C::and(vec![
            source.assume.clone().unwrap_or_else(true_c),
            assumed_c,
        ])),
        ..source.clone()
    };

    Some(GroupedSumTheory {
        plain,
        observer: obs.clone(),
        group: cert.group.clone(),
        decls,
        init_goals,
        cover_goals,
        guard_index,
    })
}

/// Verifies a grouped-sum certificate through the trusted kernel (`check_laws` + `check`).
pub fn check_grouped_sum(source: &Machine, law: &Law, cert: &GroupedSumCertificate) -> bool {
    let Some(t) = grouped_sum_theory(source, law, cert) else {
        return false;
    };
    if !check_laws(&t.plain, &cert.laws, &cert.proof) {
        return false;
    }
    for g in t.init_goals.iter().chain(t.cover_goals.iter()) {
        let Some(tree) = cert.proof.trees.get(&g.name) else {
            return false;
        };
        if !check(g, tree) {
            return false;
        }
    }
    true
}

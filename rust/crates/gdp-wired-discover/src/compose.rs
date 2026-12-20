//! Machine composition combinators (`product`, `interleave`, `refinement`, `ghost`, `steps_machine`).
//!
//! Every combinator produces a plain `Machine` (and optional `Law`s) that can be verified directly
//! by the trusted kernel (`gdp_wired_kernel::check_laws`).

use crate::util::inline_flag_map;
use gdp_wired_ir::{C, E, Law, Machine, MapUpdate, StepDef};
use gdp_wired_kernel::{MapSubst, Subst, subst_c, subst_e};
use indexmap::IndexMap;
use std::collections::HashSet;

pub(crate) fn prefix_e(
    e: &E,
    prefix: &str,
    m: &Machine,
    shared_vars: &HashSet<String>,
    shared_maps: &HashSet<String>,
    prefix_inputs: bool,
    bound_keys: &HashSet<String>,
) -> E {
    let fn_names: HashSet<&str> = m
        .fns
        .as_ref()
        .map(|fs| fs.keys().map(|s| s.as_str()).collect())
        .unwrap_or_default();
    let is_param = |n: &str| m.params.iter().any(|p| p == n);
    let is_input = |n: &str| m.inputs.iter().any(|i| i == n);
    let is_state = |n: &str| m.state.contains_key(n);

    match e {
        E::Var { name } => {
            if bound_keys.contains(name) || shared_vars.contains(name) || is_param(name) {
                e.clone()
            } else if is_input(name) {
                if prefix_inputs {
                    E::var(format!("{prefix}{name}"))
                } else {
                    e.clone()
                }
            } else if is_state(name) {
                E::var(format!("{prefix}{name}"))
            } else {
                e.clone()
            }
        }
        E::Const { .. } => e.clone(),
        E::Add { a, b } => E::add(
            prefix_e(a, prefix, m, shared_vars, shared_maps, prefix_inputs, bound_keys),
            prefix_e(b, prefix, m, shared_vars, shared_maps, prefix_inputs, bound_keys),
        ),
        E::Sub { a, b } => E::sub(
            prefix_e(a, prefix, m, shared_vars, shared_maps, prefix_inputs, bound_keys),
            prefix_e(b, prefix, m, shared_vars, shared_maps, prefix_inputs, bound_keys),
        ),
        E::Min { a, b } => E::min(
            prefix_e(a, prefix, m, shared_vars, shared_maps, prefix_inputs, bound_keys),
            prefix_e(b, prefix, m, shared_vars, shared_maps, prefix_inputs, bound_keys),
        ),
        E::Max { a, b } => E::max(
            prefix_e(a, prefix, m, shared_vars, shared_maps, prefix_inputs, bound_keys),
            prefix_e(b, prefix, m, shared_vars, shared_maps, prefix_inputs, bound_keys),
        ),
        E::Prod { a, b } => E::prod(
            prefix_e(a, prefix, m, shared_vars, shared_maps, prefix_inputs, bound_keys),
            prefix_e(b, prefix, m, shared_vars, shared_maps, prefix_inputs, bound_keys),
        ),
        E::Tup { a, b } => E::tup(
            prefix_e(a, prefix, m, shared_vars, shared_maps, prefix_inputs, bound_keys),
            prefix_e(b, prefix, m, shared_vars, shared_maps, prefix_inputs, bound_keys),
        ),
        E::Mul { k, a } => E::mul(
            *k,
            prefix_e(a, prefix, m, shared_vars, shared_maps, prefix_inputs, bound_keys),
        ),
        E::Proj { k, a } => E::proj(
            *k,
            prefix_e(a, prefix, m, shared_vars, shared_maps, prefix_inputs, bound_keys),
        ),
        E::If { c, then, els } => E::ite(
            prefix_c(c, prefix, m, shared_vars, shared_maps, prefix_inputs, bound_keys),
            prefix_e(then, prefix, m, shared_vars, shared_maps, prefix_inputs, bound_keys),
            prefix_e(els, prefix, m, shared_vars, shared_maps, prefix_inputs, bound_keys),
        ),
        E::Get { map, key } => {
            let k2 = prefix_e(key, prefix, m, shared_vars, shared_maps, prefix_inputs, bound_keys);
            let is_builtin = map.starts_with("div$") || map.starts_with("mod$") || map.starts_with("worddiv$");
            let is_input_map = m
                .input_maps
                .as_ref()
                .is_some_and(|im| im.iter().any(|x| x == map));
            let new_map = if is_builtin
                || fn_names.contains(map.as_str())
                || shared_maps.contains(map)
                || (is_input_map && !prefix_inputs)
            {
                map.clone()
            } else {
                format!("{prefix}{map}")
            };
            E::get(new_map, k2)
        }
    }
}

pub(crate) fn prefix_c(
    c: &C,
    prefix: &str,
    m: &Machine,
    shared_vars: &HashSet<String>,
    shared_maps: &HashSet<String>,
    prefix_inputs: bool,
    bound_keys: &HashSet<String>,
) -> C {
    match c {
        C::Lt { a, b } => C::lt(
            prefix_e(a, prefix, m, shared_vars, shared_maps, prefix_inputs, bound_keys),
            prefix_e(b, prefix, m, shared_vars, shared_maps, prefix_inputs, bound_keys),
        ),
        C::Le { a, b } => C::le(
            prefix_e(a, prefix, m, shared_vars, shared_maps, prefix_inputs, bound_keys),
            prefix_e(b, prefix, m, shared_vars, shared_maps, prefix_inputs, bound_keys),
        ),
        C::Eq { a, b } => C::eq(
            prefix_e(a, prefix, m, shared_vars, shared_maps, prefix_inputs, bound_keys),
            prefix_e(b, prefix, m, shared_vars, shared_maps, prefix_inputs, bound_keys),
        ),
        C::And { xs } => C::and(
            xs.iter()
                .map(|x| prefix_c(x, prefix, m, shared_vars, shared_maps, prefix_inputs, bound_keys))
                .collect(),
        ),
        C::Or { xs } => C::or(
            xs.iter()
                .map(|x| prefix_c(x, prefix, m, shared_vars, shared_maps, prefix_inputs, bound_keys))
                .collect(),
        ),
        C::Not { x } => C::not(prefix_c(
            x,
            prefix,
            m,
            shared_vars,
            shared_maps,
            prefix_inputs,
            bound_keys,
        )),
        C::Flag { name } => C::flag(format!("{prefix}{name}")),
        C::All {
            key,
            keys,
            c: body,
            witness,
            finite,
        } => {
            let mut inner_bound = bound_keys.clone();
            inner_bound.insert(key.clone());
            if let Some(ks) = keys {
                for k in ks {
                    inner_bound.insert(k.clone());
                }
            }
            C::All {
                key: format!("{prefix}{key}"),
                keys: keys
                    .as_ref()
                    .map(|ks| ks.iter().map(|k| format!("{prefix}{k}")).collect()),
                c: Box::new(prefix_c(
                    body,
                    prefix,
                    m,
                    shared_vars,
                    shared_maps,
                    prefix_inputs,
                    &inner_bound,
                )),
                witness: witness.as_ref().map(|w| {
                    Box::new(prefix_e(
                        w,
                        prefix,
                        m,
                        shared_vars,
                        shared_maps,
                        prefix_inputs,
                        &inner_bound,
                    ))
                }),
                finite: finite.clone(),
            }
        }
    }
}

fn conj_opt(xs: Vec<Option<C>>) -> Option<C> {
    let cs: Vec<C> = xs.into_iter().flatten().collect();
    match cs.len() {
        0 => None,
        1 => cs.into_iter().next(),
        _ => Some(C::and(cs)),
    }
}

fn merge_vec_unique(a: &[String], b: &[String]) -> Vec<String> {
    let mut out = a.to_vec();
    for x in b {
        if !out.contains(x) {
            out.push(x.clone());
        }
    }
    out
}

fn merge_fns(a: &Machine, b: &Machine) -> Option<IndexMap<String, gdp_wired_ir::FnDef>> {
    let mut out = IndexMap::new();
    if let Some(fa) = &a.fns {
        for (k, v) in fa {
            out.insert(k.clone(), v.clone());
        }
    }
    if let Some(fb) = &b.fns {
        for (k, v) in fb {
            out.entry(k.clone()).or_insert_with(|| v.clone());
        }
    }
    (!out.is_empty()).then_some(out)
}

fn merge_facts(a: &Machine, b: &Machine) -> Option<Vec<Law>> {
    let mut out = Vec::new();
    let mut seen = HashSet::new();
    for fl in a
        .facts
        .as_deref()
        .unwrap_or(&[])
        .iter()
        .chain(b.facts.as_deref().unwrap_or(&[]).iter())
    {
        if seen.insert(fl.name.clone()) {
            out.push(fl.clone());
        }
    }
    (!out.is_empty()).then_some(out)
}

/// Lockstep product of `a` and `b` with namespaced state (`a_*`, `b_*`), inputs (`a_*`, `b_*`),
/// maps (`a_*`, `b_*`), and flags (`a_*`, `b_*`). Parameters are shared by name.
pub fn product(a: &Machine, b: &Machine) -> Machine {
    let empty = HashSet::new();
    let params = merge_vec_unique(&a.params, &b.params);

    let mut inputs = Vec::new();
    for i in &a.inputs {
        inputs.push(format!("a_{i}"));
    }
    for i in &b.inputs {
        inputs.push(format!("b_{i}"));
    }

    let mut state = IndexMap::new();
    for (s, e) in &a.state {
        state.insert(
            format!("a_{s}"),
            prefix_e(e, "a_", a, &empty, &empty, true, &empty),
        );
    }
    for (s, e) in &b.state {
        state.insert(
            format!("b_{s}"),
            prefix_e(e, "b_", b, &empty, &empty, true, &empty),
        );
    }

    let mut maps = IndexMap::new();
    if let Some(am) = &a.maps {
        for (mp, &v) in am {
            maps.insert(format!("a_{mp}"), v);
        }
    }
    if let Some(bm) = &b.maps {
        for (mp, &v) in bm {
            maps.insert(format!("b_{mp}"), v);
        }
    }

    let mut input_maps = Vec::new();
    if let Some(aim) = &a.input_maps {
        for im in aim {
            input_maps.push(format!("a_{im}"));
        }
    }
    if let Some(bim) = &b.input_maps {
        for im in bim {
            input_maps.push(format!("b_{im}"));
        }
    }

    let mut step_flags = IndexMap::new();
    if let Some(af) = &a.step.flags {
        for (f, c) in af {
            step_flags.insert(
                format!("a_{f}"),
                prefix_c(c, "a_", a, &empty, &empty, true, &empty),
            );
        }
    }
    if let Some(bf) = &b.step.flags {
        for (f, c) in bf {
            step_flags.insert(
                format!("b_{f}"),
                prefix_c(c, "b_", b, &empty, &empty, true, &empty),
            );
        }
    }

    let mut step_state = IndexMap::new();
    for s in a.state.keys() {
        let upd = a
            .step
            .state
            .as_ref()
            .and_then(|st| st.get(s))
            .map(|e| prefix_e(e, "a_", a, &empty, &empty, true, &empty))
            .unwrap_or_else(|| E::var(format!("a_{s}")));
        step_state.insert(format!("a_{s}"), upd);
    }
    for s in b.state.keys() {
        let upd = b
            .step
            .state
            .as_ref()
            .and_then(|st| st.get(s))
            .map(|e| prefix_e(e, "b_", b, &empty, &empty, true, &empty))
            .unwrap_or_else(|| E::var(format!("b_{s}")));
        step_state.insert(format!("b_{s}"), upd);
    }

    let mut step_maps = IndexMap::new();
    for (m_side, pfx) in [(a, "a_"), (b, "b_")] {
        if let Some(sm) = &m_side.step.maps {
            for (mp, w) in sm {
                let renamed = match w {
                    MapUpdate::Point { key, value } => MapUpdate::Point {
                        key: prefix_e(key, pfx, m_side, &empty, &empty, true, &empty),
                        value: prefix_e(value, pfx, m_side, &empty, &empty, true, &empty),
                    },
                    MapUpdate::Each { each, value } => {
                        let new_each = format!("{pfx}{each}");
                        let mut bnd = HashSet::new();
                        bnd.insert(each.clone());
                        let val_pref = prefix_e(value, pfx, m_side, &empty, &empty, true, &bnd);
                        let mut sub = IndexMap::new();
                        sub.insert(each.clone(), E::var(new_each.clone()));
                        MapUpdate::Each {
                            each: new_each,
                            value: subst_e(&val_pref, &Subst::vars_only(sub)),
                        }
                    }
                };
                step_maps.insert(format!("{pfx}{mp}"), renamed);
            }
        }
    }

    let assume = conj_opt(vec![
        a.assume
            .as_ref()
            .map(|c| prefix_c(c, "a_", a, &empty, &empty, true, &empty)),
        b.assume
            .as_ref()
            .map(|c| prefix_c(c, "b_", b, &empty, &empty, true, &empty)),
    ]);
    let pre = conj_opt(vec![a.pre.clone(), b.pre.clone()]);

    Machine {
        name: format!("{} | {}", a.name, b.name),
        params,
        inputs,
        state,
        maps: (!maps.is_empty()).then_some(maps),
        input_maps: (!input_maps.is_empty()).then_some(input_maps),
        step: StepDef {
            flags: (!step_flags.is_empty()).then_some(step_flags),
            state: (!step_state.is_empty()).then_some(step_state),
            maps: (!step_maps.is_empty()).then_some(step_maps),
        },
        pre,
        assume,
        fns: merge_fns(a, b),
        facts: merge_facts(a, b),
        ..Machine::default()
    }
}

/// Interleaving composition of `a` and `b` with selector input `$which` (`0` => `a` steps,
/// `1` => `b` steps). State variables or maps listed in `shared_state` are shared by name;
/// all other state/maps/inputs/flags are namespaced `a_*` and `b_*`.
pub fn interleave(a: &Machine, b: &Machine, shared_state: &[&str]) -> Machine {
    let shared_set: HashSet<String> = shared_state.iter().map(|s| (*s).to_string()).collect();
    let empty = HashSet::new();
    let params = merge_vec_unique(&a.params, &b.params);

    let selector = "$which";
    let is_a = C::eq(E::var(selector), E::konst(0));
    let is_b = C::eq(E::var(selector), E::konst(1));

    let mut inputs = vec![selector.to_string()];
    for i in &a.inputs {
        inputs.push(format!("a_{i}"));
    }
    for i in &b.inputs {
        inputs.push(format!("b_{i}"));
    }

    // State initialization
    let mut state = IndexMap::new();
    for (s, e) in &a.state {
        if shared_set.contains(s) {
            state.insert(
                s.clone(),
                prefix_e(e, "a_", a, &shared_set, &shared_set, true, &empty),
            );
        } else {
            state.insert(
                format!("a_{s}"),
                prefix_e(e, "a_", a, &shared_set, &shared_set, true, &empty),
            );
        }
    }
    for (s, e) in &b.state {
        if shared_set.contains(s) {
            state.entry(s.clone()).or_insert_with(|| {
                prefix_e(e, "b_", b, &shared_set, &shared_set, true, &empty)
            });
        } else {
            state.insert(
                format!("b_{s}"),
                prefix_e(e, "b_", b, &shared_set, &shared_set, true, &empty),
            );
        }
    }

    // Maps initialization
    let mut maps = IndexMap::new();
    if let Some(am) = &a.maps {
        for (mp, &v) in am {
            if shared_set.contains(mp) {
                maps.insert(mp.clone(), v);
            } else {
                maps.insert(format!("a_{mp}"), v);
            }
        }
    }
    if let Some(bm) = &b.maps {
        for (mp, &v) in bm {
            if shared_set.contains(mp) {
                maps.entry(mp.clone()).or_insert(v);
            } else {
                maps.insert(format!("b_{mp}"), v);
            }
        }
    }

    // Flags
    let mut step_flags = IndexMap::new();
    if let Some(af) = &a.step.flags {
        for (f, c) in af {
            step_flags.insert(
                format!("a_{f}"),
                prefix_c(c, "a_", a, &shared_set, &shared_set, true, &empty),
            );
        }
    }
    if let Some(bf) = &b.step.flags {
        for (f, c) in bf {
            step_flags.insert(
                format!("b_{f}"),
                prefix_c(c, "b_", b, &shared_set, &shared_set, true, &empty),
            );
        }
    }

    // Step state updates
    let mut step_state = IndexMap::new();
    for s in state.keys() {
        if shared_set.contains(s) {
            let next_a = a
                .step
                .state
                .as_ref()
                .and_then(|st| st.get(s))
                .map(|e| prefix_e(e, "a_", a, &shared_set, &shared_set, true, &empty))
                .unwrap_or_else(|| E::var(s.clone()));
            let next_b = b
                .step
                .state
                .as_ref()
                .and_then(|st| st.get(s))
                .map(|e| prefix_e(e, "b_", b, &shared_set, &shared_set, true, &empty))
                .unwrap_or_else(|| E::var(s.clone()));
            step_state.insert(s.clone(), E::ite(is_a.clone(), next_a, next_b));
        } else if let Some(orig) = s.strip_prefix("a_") {
            let next_a = a
                .step
                .state
                .as_ref()
                .and_then(|st| st.get(orig))
                .map(|e| prefix_e(e, "a_", a, &shared_set, &shared_set, true, &empty))
                .unwrap_or_else(|| E::var(s.clone()));
            step_state.insert(s.clone(), E::ite(is_a.clone(), next_a, E::var(s.clone())));
        } else if let Some(orig) = s.strip_prefix("b_") {
            let next_b = b
                .step
                .state
                .as_ref()
                .and_then(|st| st.get(orig))
                .map(|e| prefix_e(e, "b_", b, &shared_set, &shared_set, true, &empty))
                .unwrap_or_else(|| E::var(s.clone()));
            step_state.insert(s.clone(), E::ite(is_b.clone(), next_b, E::var(s.clone())));
        }
    }

    // Step map updates
    let mut step_maps = IndexMap::new();
    for mp in maps.keys() {
        if shared_set.contains(mp) {
            let wa = a.step.maps.as_ref().and_then(|sm| sm.get(mp));
            let wb = b.step.maps.as_ref().and_then(|sm| sm.get(mp));
            if wa.is_none() && wb.is_none() {
                continue;
            }
            let k_each = format!("k${mp}");
            let vk = E::var(k_each.clone());
            let cell = E::get(mp.clone(), vk.clone());
            let eval_w = |w_opt: Option<&MapUpdate>, m_side: &Machine, pfx: &str| -> E {
                match w_opt {
                    None => cell.clone(),
                    Some(MapUpdate::Point { key, value }) => {
                        let pk = prefix_e(key, pfx, m_side, &shared_set, &shared_set, true, &empty);
                        let pv = prefix_e(value, pfx, m_side, &shared_set, &shared_set, true, &empty);
                        E::ite(C::eq(vk.clone(), pk), pv, cell.clone())
                    }
                    Some(MapUpdate::Each { each, value }) => {
                        let mut bnd = HashSet::new();
                        bnd.insert(each.clone());
                        let pv = prefix_e(value, pfx, m_side, &shared_set, &shared_set, true, &bnd);
                        let mut sub = IndexMap::new();
                        sub.insert(each.clone(), vk.clone());
                        subst_e(&pv, &Subst::vars_only(sub))
                    }
                }
            };
            let va = eval_w(wa, a, "a_");
            let vb = eval_w(wb, b, "b_");
            step_maps.insert(
                mp.clone(),
                MapUpdate::Each {
                    each: k_each,
                    value: E::ite(is_a.clone(), va, vb),
                },
            );
        } else if let Some(orig) = mp.strip_prefix("a_") {
            if let Some(w) = a.step.maps.as_ref().and_then(|sm| sm.get(orig)) {
                let upd = match w {
                    MapUpdate::Point { key, value } => {
                        let pk = prefix_e(key, "a_", a, &shared_set, &shared_set, true, &empty);
                        let pv = prefix_e(value, "a_", a, &shared_set, &shared_set, true, &empty);
                        MapUpdate::Point {
                            key: pk.clone(),
                            value: E::ite(is_a.clone(), pv, E::get(mp.clone(), pk)),
                        }
                    }
                    MapUpdate::Each { each, value } => {
                        let new_each = format!("a_{each}");
                        let mut bnd = HashSet::new();
                        bnd.insert(each.clone());
                        let pv = prefix_e(value, "a_", a, &shared_set, &shared_set, true, &bnd);
                        let mut sub = IndexMap::new();
                        sub.insert(each.clone(), E::var(new_each.clone()));
                        let body = subst_e(&pv, &Subst::vars_only(sub));
                        MapUpdate::Each {
                            each: new_each.clone(),
                            value: E::ite(is_a.clone(), body, E::get(mp.clone(), E::var(new_each))),
                        }
                    }
                };
                step_maps.insert(mp.clone(), upd);
            }
        } else if let Some(orig) = mp.strip_prefix("b_") {
            if let Some(w) = b.step.maps.as_ref().and_then(|sm| sm.get(orig)) {
                let upd = match w {
                    MapUpdate::Point { key, value } => {
                        let pk = prefix_e(key, "b_", b, &shared_set, &shared_set, true, &empty);
                        let pv = prefix_e(value, "b_", b, &shared_set, &shared_set, true, &empty);
                        MapUpdate::Point {
                            key: pk.clone(),
                            value: E::ite(is_b.clone(), pv, E::get(mp.clone(), pk)),
                        }
                    }
                    MapUpdate::Each { each, value } => {
                        let new_each = format!("b_{each}");
                        let mut bnd = HashSet::new();
                        bnd.insert(each.clone());
                        let pv = prefix_e(value, "b_", b, &shared_set, &shared_set, true, &bnd);
                        let mut sub = IndexMap::new();
                        sub.insert(each.clone(), E::var(new_each.clone()));
                        let body = subst_e(&pv, &Subst::vars_only(sub));
                        MapUpdate::Each {
                            each: new_each.clone(),
                            value: E::ite(is_b.clone(), body, E::get(mp.clone(), E::var(new_each))),
                        }
                    }
                };
                step_maps.insert(mp.clone(), upd);
            }
        }
    }

    let mut assume_parts = vec![C::le(E::var(selector), E::konst(1))];
    if let Some(ca) = &a.assume {
        assume_parts.push(C::implies(
            is_a,
            prefix_c(ca, "a_", a, &shared_set, &shared_set, true, &empty),
        ));
    }
    if let Some(cb) = &b.assume {
        assume_parts.push(C::implies(
            is_b,
            prefix_c(cb, "b_", b, &shared_set, &shared_set, true, &empty),
        ));
    }
    let pre = conj_opt(vec![a.pre.clone(), b.pre.clone()]);

    Machine {
        name: format!("{} || {}", a.name, b.name),
        params,
        inputs,
        state,
        maps: (!maps.is_empty()).then_some(maps),
        step: StepDef {
            flags: (!step_flags.is_empty()).then_some(step_flags),
            state: (!step_state.is_empty()).then_some(step_state),
            maps: (!step_maps.is_empty()).then_some(step_maps),
        },
        pre,
        assume: Some(C::and(assume_parts)),
        fns: merge_fns(a, b),
        facts: merge_facts(a, b),
        ..Machine::default()
    }
}

/// Forward simulation refinement composition: couples `impl_m` (prefixed `a_`) and `spec_m`
/// (prefixed `b_`) on shared inputs/params and emits simulation laws `b_<spec_var> == a_<impl_expr>`
/// for each entry in `state_map`.
pub fn refinement(
    impl_m: &Machine,
    spec_m: &Machine,
    state_map: &IndexMap<String, E>,
) -> (Machine, Vec<Law>) {
    let empty = HashSet::new();
    let params = merge_vec_unique(&impl_m.params, &spec_m.params);
    let inputs = merge_vec_unique(&impl_m.inputs, &spec_m.inputs);

    let mut state = IndexMap::new();
    for (s, e) in &impl_m.state {
        state.insert(
            format!("a_{s}"),
            prefix_e(e, "a_", impl_m, &empty, &empty, false, &empty),
        );
    }
    for (s, e) in &spec_m.state {
        state.insert(
            format!("b_{s}"),
            prefix_e(e, "b_", spec_m, &empty, &empty, false, &empty),
        );
    }

    let mut maps = IndexMap::new();
    if let Some(am) = &impl_m.maps {
        for (mp, &v) in am {
            maps.insert(format!("a_{mp}"), v);
        }
    }
    if let Some(bm) = &spec_m.maps {
        for (mp, &v) in bm {
            maps.insert(format!("b_{mp}"), v);
        }
    }

    let mut step_flags = IndexMap::new();
    if let Some(af) = &impl_m.step.flags {
        for (f, c) in af {
            step_flags.insert(
                format!("a_{f}"),
                prefix_c(c, "a_", impl_m, &empty, &empty, false, &empty),
            );
        }
    }
    if let Some(bf) = &spec_m.step.flags {
        for (f, c) in bf {
            step_flags.insert(
                format!("b_{f}"),
                prefix_c(c, "b_", spec_m, &empty, &empty, false, &empty),
            );
        }
    }

    let mut step_state = IndexMap::new();
    for s in impl_m.state.keys() {
        let upd = impl_m
            .step
            .state
            .as_ref()
            .and_then(|st| st.get(s))
            .map(|e| prefix_e(e, "a_", impl_m, &empty, &empty, false, &empty))
            .unwrap_or_else(|| E::var(format!("a_{s}")));
        step_state.insert(format!("a_{s}"), upd);
    }
    for s in spec_m.state.keys() {
        let upd = spec_m
            .step
            .state
            .as_ref()
            .and_then(|st| st.get(s))
            .map(|e| prefix_e(e, "b_", spec_m, &empty, &empty, false, &empty))
            .unwrap_or_else(|| E::var(format!("b_{s}")));
        step_state.insert(format!("b_{s}"), upd);
    }

    let mut step_maps = IndexMap::new();
    for (m_side, pfx) in [(impl_m, "a_"), (spec_m, "b_")] {
        if let Some(sm) = &m_side.step.maps {
            for (mp, w) in sm {
                let renamed = match w {
                    MapUpdate::Point { key, value } => MapUpdate::Point {
                        key: prefix_e(key, pfx, m_side, &empty, &empty, false, &empty),
                        value: prefix_e(value, pfx, m_side, &empty, &empty, false, &empty),
                    },
                    MapUpdate::Each { each, value } => {
                        let new_each = format!("{pfx}{each}");
                        let mut bnd = HashSet::new();
                        bnd.insert(each.clone());
                        let pv = prefix_e(value, pfx, m_side, &empty, &empty, false, &bnd);
                        let mut sub = IndexMap::new();
                        sub.insert(each.clone(), E::var(new_each.clone()));
                        MapUpdate::Each {
                            each: new_each,
                            value: subst_e(&pv, &Subst::vars_only(sub)),
                        }
                    }
                };
                step_maps.insert(format!("{pfx}{mp}"), renamed);
            }
        }
    }

    let assume = conj_opt(vec![
        impl_m
            .assume
            .as_ref()
            .map(|c| prefix_c(c, "a_", impl_m, &empty, &empty, false, &empty)),
        spec_m
            .assume
            .as_ref()
            .map(|c| prefix_c(c, "b_", spec_m, &empty, &empty, false, &empty)),
    ]);

    let machine = Machine {
        name: format!("{} refines {}", impl_m.name, spec_m.name),
        params,
        inputs,
        state,
        maps: (!maps.is_empty()).then_some(maps),
        input_maps: match (&impl_m.input_maps, &spec_m.input_maps) {
            (None, None) => None,
            (a, b) => Some(merge_vec_unique(
                a.as_deref().unwrap_or(&[]),
                b.as_deref().unwrap_or(&[]),
            )),
        },
        step: StepDef {
            flags: (!step_flags.is_empty()).then_some(step_flags),
            state: (!step_state.is_empty()).then_some(step_state),
            maps: (!step_maps.is_empty()).then_some(step_maps),
        },
        pre: impl_m.pre.clone(),
        assume,
        fns: merge_fns(impl_m, spec_m),
        facts: merge_facts(impl_m, spec_m),
        ..Machine::default()
    };

    let mut laws = Vec::new();
    for (spec_var, impl_expr) in state_map {
        let lhs = if spec_var.starts_with("b_") {
            E::var(spec_var.clone())
        } else {
            E::var(format!("b_{spec_var}"))
        };
        let rhs = prefix_e(impl_expr, "a_", impl_m, &empty, &empty, false, &empty);
        laws.push(Law::new(format!("sim_{spec_var}"), C::eq(lhs, rhs)));
    }
    if let Some(sp) = &spec_m.pre {
        laws.push(Law::new(format!("{}_pre", spec_m.name), sp.clone()));
    }

    (machine, laws)
}

/// Attaches a ghost state variable `name` (initialized to `init`, updated by `step`) that observes
/// `m` without modifying its behavior.
pub fn ghost(m: &Machine, name: &str, init: E, step: E) -> Machine {
    let mut out = m.clone();
    out.state.insert(name.to_string(), init);
    out.step
        .state
        .get_or_insert_with(IndexMap::new)
        .insert(name.to_string(), step);
    out
}

/// k-step self-composition of `m`: one step of the returned machine executes `k` consecutive
/// steps of `m` with inputs `<inp>@s1 .. <inp>@sk`.
pub fn steps_machine(m: &Machine, k: usize) -> Machine {
    if k <= 1 {
        return m.clone();
    }

    let flag_map = inline_flag_map(m);
    let mut cur_vars: IndexMap<String, E> = m
        .state
        .keys()
        .map(|s| (s.clone(), E::var(s.clone())))
        .collect();
    let mut cur_maps: IndexMap<String, MapSubst> = m
        .maps
        .as_ref()
        .map(|ms| {
            ms.keys()
                .map(|mp| (mp.clone(), MapSubst::rename(mp.clone())))
                .collect()
        })
        .unwrap_or_default();

    let mut inputs = Vec::new();
    let mut assume_parts = Vec::new();
    let mut written_maps: HashSet<String> = HashSet::new();

    for j in 1..=k {
        let mut step_vars = cur_vars.clone();
        for inp in &m.inputs {
            let in_j = format!("{inp}@s{j}");
            inputs.push(in_j.clone());
            step_vars.insert(inp.clone(), E::var(in_j));
        }
        let sub_no_flags = Subst {
            vars: step_vars.clone(),
            maps: cur_maps.clone(),
            flags: IndexMap::new(),
        };
        let inlined_flags: IndexMap<String, C> = flag_map
            .iter()
            .map(|(f, c)| (f.clone(), subst_c(c, &sub_no_flags)))
            .collect();
        let sub = Subst {
            vars: step_vars,
            maps: cur_maps.clone(),
            flags: inlined_flags,
        };
        if let Some(a) = &m.assume {
            assume_parts.push(subst_c(a, &sub));
        }

        let mut next_vars = cur_vars.clone();
        if let Some(st_upd) = &m.step.state {
            for (s, expr) in st_upd {
                next_vars.insert(s.clone(), subst_e(expr, &sub));
            }
        }
        let mut next_maps = cur_maps.clone();
        if let Some(mp_upd) = &m.step.maps {
            for (mp, w) in mp_upd {
                written_maps.insert(mp.clone());
                let prev = cur_maps.get(mp).cloned();
                let mp_name = mp.clone();
                let ms = match w {
                    MapUpdate::Point { key, value } => {
                        let wk = subst_e(key, &sub);
                        let wv = subst_e(value, &sub);
                        MapSubst::new(move |qk: E| {
                            let old = match &prev {
                                Some(f) => f.apply(qk.clone()),
                                None => E::get(mp_name.clone(), qk.clone()),
                            };
                            E::ite(C::eq(qk, wk.clone()), wv.clone(), old)
                        })
                    }
                    MapUpdate::Each { each, value } => {
                        let sub_c = sub.clone();
                        let each_c = each.clone();
                        let val_c = value.clone();
                        MapSubst::new(move |qk: E| {
                            let mut s2 = sub_c.clone();
                            s2.vars.insert(each_c.clone(), qk);
                            subst_e(&val_c, &s2)
                        })
                    }
                };
                next_maps.insert(mp.clone(), ms);
            }
        }
        cur_vars = next_vars;
        cur_maps = next_maps;
    }

    let step_state: IndexMap<String, E> = m
        .state
        .keys()
        .map(|s| (s.clone(), cur_vars[s].clone()))
        .collect();
    let each_key = "k$steps";
    let step_maps: IndexMap<String, MapUpdate> = written_maps
        .into_iter()
        .map(|mp| {
            let expr = cur_maps[&mp].apply(E::var(each_key));
            (
                mp,
                MapUpdate::Each {
                    each: each_key.to_string(),
                    value: expr,
                },
            )
        })
        .collect();

    Machine {
        name: format!("{}, {k} steps", m.name),
        params: m.params.clone(),
        inputs,
        state: m.state.clone(),
        maps: m.maps.clone(),
        step: StepDef {
            flags: None,
            state: (!step_state.is_empty()).then_some(step_state),
            maps: (!step_maps.is_empty()).then_some(step_maps),
        },
        pre: m.pre.clone(),
        assume: if assume_parts.is_empty() {
            None
        } else if assume_parts.len() == 1 {
            assume_parts.into_iter().next()
        } else {
            Some(C::and(assume_parts))
        },
        fns: m.fns.clone(),
        facts: m.facts.clone(),
        ..Machine::default()
    }
}

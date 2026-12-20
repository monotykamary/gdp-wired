//! Relational two-run properties (`noninterference`, `isolation`, `agreement`, `prove_two_runs`).
//!
//! Nothing here is trusted: relational properties are compiled into a plain two-run `Machine`
//! (`a_*` and `b_*`) and verified through `gdp_wired_kernel::check_laws`.

use crate::compose::{prefix_c, prefix_e};
use crate::util::{declared_names, fresh_name};
use gdp_wired_ir::{C, E, Law, Machine, MapUpdate, StepDef, Verdict};
use gdp_wired_kernel::{Subst, check_laws, subst_e};
use gdp_wired_solver::{ProveOptions, prove_laws};
use indexmap::IndexMap;
use std::collections::HashSet;

/// Specification of a two-run relational property over a composed machine.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TwoRunSpec {
    pub name: String,
    pub machine: Machine,
    pub laws: Vec<Law>,
    pub helpers: Vec<Law>,
}

fn conj_opt(xs: Vec<Option<C>>) -> Option<C> {
    let cs: Vec<C> = xs.into_iter().flatten().collect();
    match cs.len() {
        0 => None,
        1 => cs.into_iter().next(),
        _ => Some(C::and(cs)),
    }
}

/// Builds a two-run machine from `(a, b)` where inputs in `shared_inputs` (and all params) are
/// shared by name, non-shared inputs are split (`a_*`, `b_*`), and if `b_stays` is provided,
/// run `b` leaves its state and maps unchanged whenever `b_stays` holds.
fn build_two_run_machine(
    name: String,
    a: &Machine,
    b: &Machine,
    shared_inputs: &HashSet<String>,
    extra_params: &[String],
    b_stays: Option<C>,
) -> Machine {
    let empty = HashSet::new();

    let mut params = a.params.clone();
    for p in b.params.iter().chain(extra_params.iter()) {
        if !params.contains(p) {
            params.push(p.clone());
        }
    }

    let mut inputs = Vec::new();
    for i in &a.inputs {
        if shared_inputs.contains(i) {
            if !inputs.contains(i) {
                inputs.push(i.clone());
            }
        } else {
            inputs.push(format!("a_{i}"));
        }
    }
    for i in &b.inputs {
        if shared_inputs.contains(i) {
            if !inputs.contains(i) {
                inputs.push(i.clone());
            }
        } else {
            inputs.push(format!("b_{i}"));
        }
    }

    let mut state = IndexMap::new();
    for (s, e) in &a.state {
        state.insert(
            format!("a_{s}"),
            prefix_e(e, "a_", a, shared_inputs, &empty, true, &empty),
        );
    }
    for (s, e) in &b.state {
        state.insert(
            format!("b_{s}"),
            prefix_e(e, "b_", b, shared_inputs, &empty, true, &empty),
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

    let mut step_flags = IndexMap::new();
    if let Some(af) = &a.step.flags {
        for (f, c) in af {
            step_flags.insert(
                format!("a_{f}"),
                prefix_c(c, "a_", a, shared_inputs, &empty, true, &empty),
            );
        }
    }
    if let Some(bf) = &b.step.flags {
        for (f, c) in bf {
            step_flags.insert(
                format!("b_{f}"),
                prefix_c(c, "b_", b, shared_inputs, &empty, true, &empty),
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
            .map(|e| prefix_e(e, "a_", a, shared_inputs, &empty, true, &empty))
            .unwrap_or_else(|| E::var(format!("a_{s}")));
        step_state.insert(format!("a_{s}"), upd);
    }
    for s in b.state.keys() {
        let b_name = format!("b_{s}");
        let raw = b
            .step
            .state
            .as_ref()
            .and_then(|st| st.get(s))
            .map(|e| prefix_e(e, "b_", b, shared_inputs, &empty, true, &empty))
            .unwrap_or_else(|| E::var(b_name.clone()));
        let upd = match &b_stays {
            Some(stays) => E::ite(stays.clone(), E::var(b_name.clone()), raw),
            None => raw,
        };
        step_state.insert(b_name, upd);
    }

    let mut step_maps = IndexMap::new();
    if let Some(asm) = &a.step.maps {
        for (mp, w) in asm {
            let renamed = match w {
                MapUpdate::Point { key, value } => MapUpdate::Point {
                    key: prefix_e(key, "a_", a, shared_inputs, &empty, true, &empty),
                    value: prefix_e(value, "a_", a, shared_inputs, &empty, true, &empty),
                },
                MapUpdate::Each { each, value } => {
                    let new_each = format!("a_{each}");
                    let mut bnd = HashSet::new();
                    bnd.insert(each.clone());
                    let pv = prefix_e(value, "a_", a, shared_inputs, &empty, true, &bnd);
                    let mut sub = IndexMap::new();
                    sub.insert(each.clone(), E::var(new_each.clone()));
                    MapUpdate::Each {
                        each: new_each,
                        value: subst_e(&pv, &Subst::vars_only(sub)),
                    }
                }
            };
            step_maps.insert(format!("a_{mp}"), renamed);
        }
    }
    if let Some(bsm) = &b.step.maps {
        for (mp, w) in bsm {
            let b_mp = format!("b_{mp}");
            let renamed = match w {
                MapUpdate::Point { key, value } => {
                    let pk = prefix_e(key, "b_", b, shared_inputs, &empty, true, &empty);
                    let pv = prefix_e(value, "b_", b, shared_inputs, &empty, true, &empty);
                    let val = match &b_stays {
                        Some(stays) => E::ite(stays.clone(), E::get(b_mp.clone(), pk.clone()), pv),
                        None => pv,
                    };
                    MapUpdate::Point {
                        key: pk,
                        value: val,
                    }
                }
                MapUpdate::Each { each, value } => {
                    let new_each = format!("b_{each}");
                    let mut bnd = HashSet::new();
                    bnd.insert(each.clone());
                    let pv = prefix_e(value, "b_", b, shared_inputs, &empty, true, &bnd);
                    let mut sub = IndexMap::new();
                    sub.insert(each.clone(), E::var(new_each.clone()));
                    let body = subst_e(&pv, &Subst::vars_only(sub));
                    let val = match &b_stays {
                        Some(stays) => E::ite(
                            stays.clone(),
                            E::get(b_mp.clone(), E::var(new_each.clone())),
                            body,
                        ),
                        None => body,
                    };
                    MapUpdate::Each {
                        each: new_each,
                        value: val,
                    }
                }
            };
            step_maps.insert(b_mp, renamed);
        }
    }

    let a_assume = a
        .assume
        .as_ref()
        .map(|c| prefix_c(c, "a_", a, shared_inputs, &empty, true, &empty));
    let b_assume = b.assume.as_ref().map(|c| {
        let renamed = prefix_c(c, "b_", b, shared_inputs, &empty, true, &empty);
        match &b_stays {
            Some(stays) => C::or(vec![stays.clone(), renamed]),
            None => renamed,
        }
    });

    let mut fns = IndexMap::new();
    if let Some(fa) = &a.fns {
        for (k, v) in fa {
            fns.insert(k.clone(), v.clone());
        }
    }
    if let Some(fb) = &b.fns {
        for (k, v) in fb {
            fns.entry(k.clone()).or_insert_with(|| v.clone());
        }
    }
    let mut facts = Vec::new();
    let mut seen_facts = HashSet::new();
    for fl in a
        .facts
        .as_deref()
        .unwrap_or(&[])
        .iter()
        .chain(b.facts.as_deref().unwrap_or(&[]).iter())
    {
        if seen_facts.insert(fl.name.clone()) {
            facts.push(fl.clone());
        }
    }

    Machine {
        name,
        params,
        inputs,
        state,
        maps: (!maps.is_empty()).then_some(maps),
        step: StepDef {
            flags: (!step_flags.is_empty()).then_some(step_flags),
            state: (!step_state.is_empty()).then_some(step_state),
            maps: (!step_maps.is_empty()).then_some(step_maps),
        },
        pre: conj_opt(vec![a.pre.clone(), b.pre.clone()]),
        assume: conj_opt(vec![a_assume, b_assume]),
        fns: (!fns.is_empty()).then_some(fns),
        facts: (!facts.is_empty()).then_some(facts),
        ..Machine::default()
    }
}

/// Noninterference: two runs of `m` sharing `public_inputs` (and all params) while all other
/// inputs vary independently (`a_*`, `b_*`) must agree on every expression in `observable`.
pub fn noninterference(
    m: &Machine,
    public_inputs: &[&str],
    observable: &[E],
) -> (Machine, Vec<Law>) {
    let shared: HashSet<String> = public_inputs.iter().map(|s| (*s).to_string()).collect();
    let empty = HashSet::new();
    let two = build_two_run_machine(
        format!("{}: noninterference", m.name),
        m,
        m,
        &shared,
        &[],
        None,
    );

    let mut laws = Vec::new();
    if observable.is_empty() {
        for s in m.state.keys() {
            laws.push(Law::new(
                format!("ni_{s}"),
                C::eq(E::var(format!("a_{s}")), E::var(format!("b_{s}"))),
            ));
        }
    } else {
        for (i, obs) in observable.iter().enumerate() {
            let lhs = prefix_e(obs, "a_", m, &shared, &empty, true, &empty);
            let rhs = prefix_e(obs, "b_", m, &shared, &empty, true, &empty);
            laws.push(Law::new(format!("noninterference_{i}"), C::eq(lhs, rhs)));
        }
    }

    (two, laws)
}

/// Tenant isolation: run `a` processes every request while run `b` processes only requests
/// targeting the fixed tenant key; the tenant's cell in `map_name` must match across both runs.
///
/// Supports `key_param` being either the request's owner input (in which case a fresh tenant
/// parameter is introduced), an existing parameter of `m`, or a new tenant parameter name.
pub fn isolation(m: &Machine, key_param: &str, map_name: &str) -> (Machine, Vec<Law>) {
    let all_inputs: HashSet<String> = m.inputs.iter().cloned().collect();
    let used = declared_names(m);

    let (tenant_param, req_key_expr, extra_params) = if all_inputs.contains(key_param) {
        let tp = fresh_name("tenant$", &used);
        (tp.clone(), E::var(key_param), vec![tp])
    } else {
        let wk = m
            .step
            .maps
            .as_ref()
            .and_then(|sm| sm.get(map_name))
            .and_then(|w| match w {
                MapUpdate::Point { key, .. } => Some(key.clone()),
                MapUpdate::Each { .. } => None,
            })
            .or_else(|| m.inputs.first().map(|i| E::var(i.clone())))
            .unwrap_or_else(|| E::konst(0));
        let extra = if m.params.iter().any(|p| p == key_param) {
            Vec::new()
        } else {
            vec![key_param.to_string()]
        };
        (key_param.to_string(), wk, extra)
    };

    let stays = C::not(C::eq(req_key_expr, E::var(tenant_param.clone())));
    let two = build_two_run_machine(
        format!("{}: isolation of {map_name}", m.name),
        m,
        m,
        &all_inputs,
        &extra_params,
        Some(stays),
    );

    let law = Law::new(
        format!("isolation_{map_name}"),
        C::eq(
            E::get(format!("a_{map_name}"), E::var(tenant_param.clone())),
            E::get(format!("b_{map_name}"), E::var(tenant_param)),
        ),
    );
    (two, vec![law])
}

/// Equivalence / migration agreement between `a` and `b`: both execute in lockstep on shared
/// inputs and params, and must agree on every output state variable or map listed in `outputs`.
pub fn agreement(a: &Machine, b: &Machine, outputs: &[&str]) -> (Machine, Vec<Law>) {
    let mut shared: HashSet<String> = a.inputs.iter().cloned().collect();
    for i in &b.inputs {
        shared.insert(i.clone());
    }
    let two = build_two_run_machine(
        format!("{} agrees with {}", b.name, a.name),
        a,
        b,
        &shared,
        &[],
        None,
    );

    let mut laws = Vec::new();
    let targets: Vec<String> = if outputs.is_empty() {
        let mut t = Vec::new();
        for s in a.state.keys() {
            if b.state.contains_key(s) {
                t.push(s.clone());
            }
        }
        if let (Some(am), Some(bm)) = (&a.maps, &b.maps) {
            for mp in am.keys() {
                if bm.contains_key(mp) {
                    t.push(mp.clone());
                }
            }
        }
        t
    } else {
        outputs.iter().map(|s| (*s).to_string()).collect()
    };

    let used = declared_names(&two);
    let fk = fresh_name("k$agree", &used);

    for out in targets {
        if a.state.contains_key(&out) && b.state.contains_key(&out) {
            laws.push(Law::new(
                format!("agree_{out}"),
                C::eq(E::var(format!("a_{out}")), E::var(format!("b_{out}"))),
            ));
        } else if a.maps.as_ref().is_some_and(|m| m.contains_key(&out))
            && b.maps.as_ref().is_some_and(|m| m.contains_key(&out))
        {
            laws.push(Law::forall(
                format!("agree_{out}"),
                fk.clone(),
                C::eq(
                    E::get(format!("a_{out}"), E::var(fk.clone())),
                    E::get(format!("b_{out}"), E::var(fk.clone())),
                ),
            ));
        }
    }

    (two, laws)
}

/// Proves relational laws on a two-run machine `m`. If direct induction fails, automatically
/// tries Houdini over hidden `a_x == b_x` / `a_M[k] == b_M[k]` agreement helpers and verifies
/// the resulting proof in `gdp_wired_kernel::check_laws`.
pub fn prove_two_runs(m: &Machine, laws: &[Law], opts: &mut ProveOptions) -> Verdict {
    let direct = prove_laws(m, laws, opts);
    if direct.proven
        && direct.checked
        && direct
            .proof
            .as_ref()
            .is_none_or(|p| check_laws(m, laws, p))
    {
        return direct;
    }

    // Collect hidden `(a_x, b_x)` scalar & map pairs as Houdini equality helpers
    let existing_names: HashSet<String> = laws.iter().map(|l| l.name.clone()).collect();
    let existing_conds: HashSet<String> = laws
        .iter()
        .map(|l| serde_json::to_string(&l.holds).unwrap_or_default())
        .collect();
    let mut helpers: Vec<Law> = Vec::new();

    for s in m.state.keys() {
        if let Some(base) = s.strip_prefix("a_") {
            let b_name = format!("b_{base}");
            if m.state.contains_key(&b_name) {
                let cond = C::eq(E::var(s.clone()), E::var(b_name));
                let key = serde_json::to_string(&cond).unwrap_or_default();
                let lname = format!("helper_eq_{base}");
                if !existing_conds.contains(&key) && !existing_names.contains(&lname) {
                    helpers.push(Law::new(lname, cond));
                }
            }
        }
    }
    if let Some(ms) = &m.maps {
        let used = declared_names(m);
        let fk = fresh_name("k$rel", &used);
        for mp in ms.keys() {
            if let Some(base) = mp.strip_prefix("a_") {
                let b_mp = format!("b_{base}");
                if ms.contains_key(&b_mp) {
                    let cond = C::eq(
                        E::get(mp.clone(), E::var(fk.clone())),
                        E::get(b_mp, E::var(fk.clone())),
                    );
                    let key = serde_json::to_string(&cond).unwrap_or_default();
                    let lname = format!("helper_map_eq_{base}");
                    if !existing_conds.contains(&key) && !existing_names.contains(&lname) {
                        helpers.push(Law::forall(lname, fk.clone(), cond));
                    }
                }
            }
        }
    }

    let max_rounds = helpers.len() + 1;
    for _ in 0..max_rounds {
        if helpers.is_empty() {
            break;
        }
        let mut combined = helpers.clone();
        combined.extend(laws.iter().cloned());
        let v = prove_laws(m, &combined, opts);
        if v.proven
            && v.checked
            && v.proof
                .as_ref()
                .is_none_or(|p| check_laws(m, &combined, p))
        {
            return v;
        }
        let failing = v.goal.as_deref().and_then(|g| {
            g.strip_suffix(" @start")
                .or_else(|| g.strip_suffix(" @step"))
        });
        if let Some(fname) = failing {
            if let Some(pos) = helpers.iter().position(|h| h.name == fname) {
                helpers.remove(pos);
                continue;
            }
        }
        break;
    }

    direct
}

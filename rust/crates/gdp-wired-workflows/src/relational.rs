//! Relational / hyperproperty verification (`two_runs`, `noninterference`, `isolation`,
//! `agreement`, `prove_two_runs`) — 1:1 Rust port of `core/relational.ts`.
//!
//! Nothing here is trusted: two runs of one machine (or two machines) are placed side by side
//! into a single plain `gdp_wired_ir::Machine` (prefixes `a_` and `b_`), and the relational
//! hyperproperty is proven and checked by `gdp-wired-solver` + `gdp-wired-kernel`.

use crate::compose::side_law;
use gdp_wired_ir::{C, E, Law, Machine, MapUpdate, StepDef, StepLaw, Verdict};
use gdp_wired_solver::{ProveOptions, prove_laws, prove_step_laws};
use indexmap::IndexMap;
use std::collections::BTreeSet;

/// How refusals (requests violating a machine's `assume`) are compared between the two runs.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum RefusalPolicy {
    /// Default: a request allowed by one run and refused by the other sets `split$ = 1`
    /// (caught by the relational invariant `split$ == 0`).
    #[default]
    Same,
    /// Only consider requests allowed by both runs (or allowed by `a` when `b` stays).
    Assumed,
}

/// Configuration for [`two_runs`].
#[derive(Clone, Debug, Default)]
pub struct TwoRunsOptions {
    pub name: Option<String>,
    /// Params and inputs shared by both runs (kept unprefixed). Defaults to all common params/inputs.
    pub shared: Option<Vec<String>>,
    /// Condition over the composite machine's names where run `b` does not take the step.
    pub stays: Option<C>,
    /// Extra relational assumption relating `a_` and `b_` inputs/params on every step.
    pub given: Option<C>,
    pub refusals: RefusalPolicy,
}

/// A compiled two-run hyperproperty machine plus its relational laws and optional step laws.
#[derive(Clone, Debug)]
pub struct TwoRunSpec {
    pub name: String,
    pub machine: Machine,
    pub laws: Vec<Law>,
    pub step_laws: Vec<StepLaw>,
}

fn rename_rel_e(e: &E, prefix: &str, m: &Machine, shared: &BTreeSet<String>) -> E {
    match e {
        E::Var { name } => {
            if shared.contains(name) {
                e.clone()
            } else {
                E::var(format!("{prefix}{name}"))
            }
        }
        E::Const { .. } => e.clone(),
        E::Mul { k, a } => E::mul(*k, rename_rel_e(a, prefix, m, shared)),
        E::Add { a, b } => E::add(
            rename_rel_e(a, prefix, m, shared),
            rename_rel_e(b, prefix, m, shared),
        ),
        E::Sub { a, b } => E::sub(
            rename_rel_e(a, prefix, m, shared),
            rename_rel_e(b, prefix, m, shared),
        ),
        E::Min { a, b } => E::min(
            rename_rel_e(a, prefix, m, shared),
            rename_rel_e(b, prefix, m, shared),
        ),
        E::Max { a, b } => E::max(
            rename_rel_e(a, prefix, m, shared),
            rename_rel_e(b, prefix, m, shared),
        ),
        E::Prod { a, b } => E::prod(
            rename_rel_e(a, prefix, m, shared),
            rename_rel_e(b, prefix, m, shared),
        ),
        E::Tup { a, b } => E::tup(
            rename_rel_e(a, prefix, m, shared),
            rename_rel_e(b, prefix, m, shared),
        ),
        E::Proj { k, a } => E::proj(*k, rename_rel_e(a, prefix, m, shared)),
        E::If { c, then, els } => E::ite(
            rename_rel_c(c, prefix, m, shared),
            rename_rel_e(then, prefix, m, shared),
            rename_rel_e(els, prefix, m, shared),
        ),
        E::Get { map, key } => {
            let is_input_map = m
                .input_maps
                .as_ref()
                .is_some_and(|ims| ims.contains(map))
                && shared.contains(map);
            let is_fn = m.fns.as_ref().is_some_and(|fs| fs.contains_key(map));
            let target = if is_input_map || is_fn {
                map.clone()
            } else {
                format!("{prefix}{map}")
            };
            E::get(target, rename_rel_e(key, prefix, m, shared))
        }
    }
}

fn rename_rel_c(c: &C, prefix: &str, m: &Machine, shared: &BTreeSet<String>) -> C {
    match c {
        C::Flag { name } => C::flag(format!("{prefix}{name}")),
        C::Not { x } => C::not(rename_rel_c(x, prefix, m, shared)),
        C::And { xs } => C::and(xs.iter().map(|y| rename_rel_c(y, prefix, m, shared)).collect()),
        C::Or { xs } => C::or(xs.iter().map(|y| rename_rel_c(y, prefix, m, shared)).collect()),
        C::All {
            key,
            keys,
            c: body,
            witness,
            finite,
        } => C::All {
            key: format!("{prefix}{key}"),
            keys: keys
                .as_ref()
                .map(|ks| ks.iter().map(|k| format!("{prefix}{k}")).collect()),
            c: Box::new(rename_rel_c(body, prefix, m, shared)),
            witness: witness
                .as_ref()
                .map(|w| Box::new(rename_rel_e(w, prefix, m, shared))),
            finite: finite.clone(),
        },
        C::Lt { a, b } => C::lt(
            rename_rel_e(a, prefix, m, shared),
            rename_rel_e(b, prefix, m, shared),
        ),
        C::Le { a, b } => C::le(
            rename_rel_e(a, prefix, m, shared),
            rename_rel_e(b, prefix, m, shared),
        ),
        C::Eq { a, b } => C::eq(
            rename_rel_e(a, prefix, m, shared),
            rename_rel_e(b, prefix, m, shared),
        ),
    }
}

fn dedup(items: impl IntoIterator<Item = String>) -> Vec<String> {
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    for s in items {
        if seen.insert(s.clone()) {
            out.push(s);
        }
    }
    out
}

fn cond_iff(a: C, b: C) -> C {
    C::or(vec![
        C::and(vec![a.clone(), b.clone()]),
        C::and(vec![C::not(a), C::not(b)]),
    ])
}

/// Build the two-run product machine `a` and `b` side by side (`a_*` and `b_*`).
pub fn two_runs(a: &Machine, b: &Machine, opts: &TwoRunsOptions) -> Result<TwoRunSpec, String> {
    for m in [a, b] {
        if m.history.is_some()
            || m.sums.as_ref().is_some_and(|s| !s.is_empty())
            || m.counts.as_ref().is_some_and(|c| !c.is_empty())
        {
            return Err(format!(
                "two_runs: `{}` uses history/sums/counts which are not yet supported in relational products",
                m.name
            ));
        }
        for n in m
            .params
            .iter()
            .chain(m.inputs.iter())
            .chain(m.state.keys())
            .chain(m.maps.iter().flat_map(|ms| ms.keys()))
        {
            if n.starts_with("a_") || n.starts_with("b_") {
                return Err(format!(
                    "two_runs: `{}` declares `{n}` starting with reserved `a_`/`b_` prefix",
                    m.name
                ));
            }
        }
    }

    let a_pi: BTreeSet<&str> = a
        .params
        .iter()
        .chain(a.inputs.iter())
        .map(String::as_str)
        .collect();
    let b_pi: BTreeSet<&str> = b
        .params
        .iter()
        .chain(b.inputs.iter())
        .map(String::as_str)
        .collect();

    let shared: BTreeSet<String> = match &opts.shared {
        Some(list) => {
            for s in list {
                if !a_pi.contains(s.as_str()) || !b_pi.contains(s.as_str()) {
                    return Err(format!(
                        "two_runs: shared name `{s}` must exist as a param or input in both `{}` and `{}`",
                        a.name, b.name
                    ));
                }
                if a.params.contains(s) != b.params.contains(s) {
                    return Err(format!(
                        "two_runs: shared name `{s}` is a param in one machine and an input in the other"
                    ));
                }
            }
            list.iter().cloned().collect()
        }
        None => a_pi
            .intersection(&b_pi)
            .filter(|&&n| a.params.iter().any(|x| x == n) == b.params.iter().any(|x| x == n))
            .map(|&s| s.to_string())
            .collect(),
    };

    let rn = |p: &str, n: &str| {
        if shared.contains(n) {
            n.to_string()
        } else {
            format!("{p}{n}")
        }
    };

    let params = dedup(
        a.params
            .iter()
            .map(|n| rn("a_", n))
            .chain(b.params.iter().map(|n| rn("b_", n))),
    );
    let inputs = dedup(
        a.inputs
            .iter()
            .map(|n| rn("a_", n))
            .chain(b.inputs.iter().map(|n| rn("b_", n))),
    );

    let mut state = IndexMap::new();
    for (n, e) in &a.state {
        state.insert(format!("a_{n}"), rename_rel_e(e, "a_", a, &shared));
    }
    for (n, e) in &b.state {
        state.insert(format!("b_{n}"), rename_rel_e(e, "b_", b, &shared));
    }
    if opts.refusals == RefusalPolicy::Same {
        state.insert("split$".to_string(), E::konst(0));
    }

    let mut maps = IndexMap::new();
    if let Some(am) = &a.maps {
        for (n, &v) in am {
            maps.insert(format!("a_{n}"), v);
        }
    }
    if let Some(bm) = &b.maps {
        for (n, &v) in bm {
            maps.insert(format!("b_{n}"), v);
        }
    }

    let mut flags = IndexMap::new();
    if let Some(af) = &a.step.flags {
        for (n, c) in af {
            flags.insert(format!("a_{n}"), rename_rel_c(c, "a_", a, &shared));
        }
    }
    if let Some(bf) = &b.step.flags {
        for (n, c) in bf {
            flags.insert(format!("b_{n}"), rename_rel_c(c, "b_", b, &shared));
        }
    }

    let a_ok_c = a
        .assume
        .as_ref()
        .map(|c| rename_rel_c(c, "a_", a, &shared))
        .unwrap_or_else(C::true_c);
    let b_ok_c = b
        .assume
        .as_ref()
        .map(|c| rename_rel_c(c, "b_", b, &shared))
        .unwrap_or_else(C::true_c);
    let stays_c = opts.stays.clone().unwrap_or_else(C::false_c);

    if opts.refusals == RefusalPolicy::Same {
        flags.insert("a$ok".to_string(), a_ok_c.clone());
        flags.insert("b$ok".to_string(), b_ok_c.clone());
    }

    let go_a = match opts.refusals {
        RefusalPolicy::Same => C::and(vec![
            C::flag("a$ok"),
            C::or(vec![stays_c.clone(), C::flag("b$ok")]),
        ]),
        RefusalPolicy::Assumed => C::true_c(),
    };
    let go_b = match opts.refusals {
        RefusalPolicy::Same => C::and(vec![
            C::not(stays_c.clone()),
            C::flag("a$ok"),
            C::flag("b$ok"),
        ]),
        RefusalPolicy::Assumed => C::not(stays_c.clone()),
    };

    let mut step_state = IndexMap::new();
    if let Some(as_st) = &a.step.state {
        for (n, e) in as_st {
            let k = format!("a_{n}");
            let nv = rename_rel_e(e, "a_", a, &shared);
            let guarded = if opts.refusals == RefusalPolicy::Assumed {
                nv
            } else {
                E::ite(go_a.clone(), nv, E::var(k.clone()))
            };
            step_state.insert(k, guarded);
        }
    }
    if let Some(bs_st) = &b.step.state {
        for (n, e) in bs_st {
            let k = format!("b_{n}");
            let nv = rename_rel_e(e, "b_", b, &shared);
            let guarded = if opts.refusals == RefusalPolicy::Assumed && opts.stays.is_none() {
                nv
            } else {
                E::ite(go_b.clone(), nv, E::var(k.clone()))
            };
            step_state.insert(k, guarded);
        }
    }
    if opts.refusals == RefusalPolicy::Same {
        let disagreed = C::and(vec![
            C::not(stays_c.clone()),
            C::not(cond_iff(C::flag("a$ok"), C::flag("b$ok"))),
        ]);
        step_state.insert(
            "split$".to_string(),
            E::ite(disagreed, E::konst(1), E::var("split$")),
        );
    }

    let mut step_maps = IndexMap::new();
    let mut add_map_updates = |m: &Machine, prefix: &str, go: &C, always_go: bool| {
        if let Some(sm) = &m.step.maps {
            for (n, w) in sm {
                let pm = format!("{prefix}{n}");
                let upd = match w {
                    MapUpdate::Each { each, value } => {
                        let pe = format!("{prefix}{each}");
                        let nv = rename_rel_e(value, prefix, m, &shared);
                        let val = if always_go {
                            nv
                        } else {
                            E::ite(go.clone(), nv, E::get(pm.clone(), E::var(pe.clone())))
                        };
                        MapUpdate::Each {
                            each: pe,
                            value: val,
                        }
                    }
                    MapUpdate::Point { key, value } => {
                        let nk = rename_rel_e(key, prefix, m, &shared);
                        let nv = rename_rel_e(value, prefix, m, &shared);
                        let val = if always_go {
                            nv
                        } else {
                            E::ite(go.clone(), nv, E::get(pm.clone(), nk.clone()))
                        };
                        MapUpdate::Point {
                            key: nk,
                            value: val,
                        }
                    }
                };
                step_maps.insert(pm, upd);
            }
        }
    };
    add_map_updates(a, "a_", &go_a, opts.refusals == RefusalPolicy::Assumed);
    add_map_updates(
        b,
        "b_",
        &go_b,
        opts.refusals == RefusalPolicy::Assumed && opts.stays.is_none(),
    );

    let mut pre_parts = Vec::new();
    if let Some(pa) = &a.pre {
        pre_parts.push(rename_rel_c(pa, "a_", a, &shared));
    }
    if let Some(pb) = &b.pre {
        pre_parts.push(rename_rel_c(pb, "b_", b, &shared));
    }
    let pre = match pre_parts.len() {
        0 => None,
        1 => Some(pre_parts.pop().unwrap()),
        _ => Some(C::and(pre_parts)),
    };

    let mut assume_parts = Vec::new();
    if opts.refusals == RefusalPolicy::Assumed {
        assume_parts.push(C::and(vec![a_ok_c, C::or(vec![stays_c, b_ok_c])]));
    }
    if let Some(g) = &opts.given {
        assume_parts.push(g.clone());
    }
    let assume = match assume_parts.len() {
        0 => None,
        1 => Some(assume_parts.pop().unwrap()),
        _ => Some(C::and(assume_parts)),
    };

    let mut fns = IndexMap::new();
    if let Some(af) = &a.fns {
        for (k, v) in af {
            fns.insert(k.clone(), v.clone());
        }
    }
    if let Some(bf) = &b.fns {
        for (k, v) in bf {
            fns.entry(k.clone()).or_insert_with(|| v.clone());
        }
    }

    let name = opts.name.clone().unwrap_or_else(|| {
        if a.name == b.name {
            format!("{}, two runs", a.name)
        } else {
            format!("{} | {}", a.name, b.name)
        }
    });

    let machine = Machine {
        name: name.clone(),
        params,
        inputs,
        state,
        maps: if maps.is_empty() { None } else { Some(maps) },
        step: StepDef {
            flags: if flags.is_empty() { None } else { Some(flags) },
            state: if step_state.is_empty() {
                None
            } else {
                Some(step_state)
            },
            maps: if step_maps.is_empty() {
                None
            } else {
                Some(step_maps)
            },
        },
        pre,
        assume,
        fns: if fns.is_empty() { None } else { Some(fns) },
        ..Machine::default()
    };

    let mut laws = Vec::new();
    if opts.refusals == RefusalPolicy::Same {
        laws.push(Law::new(
            "the two runs refuse the same requests",
            C::eq(E::var("split$"), E::konst(0)),
        ));
    }

    Ok(TwoRunSpec {
        name,
        machine,
        laws,
        step_laws: Vec::new(),
    })
}

/// Noninterference: two runs whose params and inputs differ ONLY in `secret` always produce the
/// exact same values for every state variable / map in `visible` (and refuse the same requests).
pub fn noninterference(
    m: &Machine,
    secret: &[&str],
    visible: &[&str],
    refusals: RefusalPolicy,
) -> Result<TwoRunSpec, String> {
    let sec: BTreeSet<&str> = secret.iter().copied().collect();
    let shared: Vec<String> = m
        .params
        .iter()
        .chain(m.inputs.iter())
        .filter(|n| !sec.contains(n.as_str()))
        .cloned()
        .collect();
    let mut spec = two_runs(
        m,
        m,
        &TwoRunsOptions {
            name: Some(format!("{}: noninterference", m.name)),
            shared: Some(shared),
            stays: None,
            given: None,
            refusals,
        },
    )?;

    for &v in visible {
        if m.state.contains_key(v) {
            spec.laws.push(Law::new(
                format!("visible scalar `{v}` independent of secret"),
                C::eq(E::var(format!("a_{v}")), E::var(format!("b_{v}"))),
            ));
        } else if m.maps.as_ref().is_some_and(|ms| ms.contains_key(v)) {
            spec.laws.push(Law::forall(
                format!("visible map `{v}` independent of secret"),
                "k",
                C::eq(
                    E::get(format!("a_{v}"), E::var("k")),
                    E::get(format!("b_{v}"), E::var("k")),
                ),
            ));
        } else {
            return Err(format!(
                "noninterference: visible target `{v}` is not a state variable or map of `{}`",
                m.name
            ));
        }
    }
    Ok(spec)
}

/// Tenant isolation: what tenant `tenant$` sees in `sees` is identical whether or not any other
/// tenant acts (run `a` executes all requests; run `b` only executes requests where `owner_input == tenant$`).
pub fn isolation(
    m: &Machine,
    owner_input: &str,
    sees: &[&str],
    refusals: RefusalPolicy,
) -> Result<TwoRunSpec, String> {
    if !m.inputs.iter().any(|x| x == owner_input) {
        return Err(format!(
            "isolation: owner input `{owner_input}` is not an input of `{}`",
            m.name
        ));
    }
    let stays = C::not(C::eq(E::var(owner_input), E::var("tenant$")));
    let mut spec = two_runs(
        m,
        m,
        &TwoRunsOptions {
            name: Some(format!("{}: tenant isolation", m.name)),
            shared: None,
            stays: Some(stays),
            given: None,
            refusals,
        },
    )?;
    spec.machine.params.push("tenant$".to_string());

    for &v in sees {
        if m.state.contains_key(v) {
            spec.laws.push(Law::new(
                format!("tenant sees same `{v}`"),
                C::eq(E::var(format!("a_{v}")), E::var(format!("b_{v}"))),
            ));
        } else if m.maps.as_ref().is_some_and(|ms| ms.contains_key(v)) {
            spec.laws.push(Law::new(
                format!("tenant sees same `{v}[tenant$]`"),
                C::eq(
                    E::get(format!("a_{v}"), E::var("tenant$")),
                    E::get(format!("b_{v}"), E::var("tenant$")),
                ),
            ));
        } else {
            return Err(format!(
                "isolation: observed target `{v}` is not a state variable or map of `{}`",
                m.name
            ));
        }
    }
    Ok(spec)
}

/// Observational agreement: two versions of a machine (`old_m` and `new_m`) produce identical
/// values on every shared state variable / map and refuse the same requests across all histories.
pub fn agreement(
    old_m: &Machine,
    new_m: &Machine,
    refusals: RefusalPolicy,
) -> Result<TwoRunSpec, String> {
    let mut spec = two_runs(
        old_m,
        new_m,
        &TwoRunsOptions {
            name: Some(format!("{} == {}", old_m.name, new_m.name)),
            shared: None,
            stays: None,
            given: None,
            refusals,
        },
    )?;
    for n in old_m.state.keys() {
        if new_m.state.contains_key(n) {
            spec.laws.push(Law::new(
                format!("agree on `{n}`"),
                C::eq(E::var(format!("a_{n}")), E::var(format!("b_{n}"))),
            ));
        }
    }
    if let (Some(am), Some(bm)) = (&old_m.maps, &new_m.maps) {
        for n in am.keys() {
            if bm.contains_key(n) {
                spec.laws.push(Law::forall(
                    format!("agree on map `{n}[k]`"),
                    "k",
                    C::eq(
                        E::get(format!("a_{n}"), E::var("k")),
                        E::get(format!("b_{n}"), E::var("k")),
                    ),
                ));
            }
        }
    }
    Ok(spec)
}

/// Prove and kernel-verify a [`TwoRunSpec`], optionally lifting single-machine helper invariants
/// `(m_a, laws_a)` and `(m_b, laws_b)` onto each side.
pub fn prove_two_runs(
    spec: &TwoRunSpec,
    side_a_helpers: Option<(&Machine, &[Law])>,
    side_b_helpers: Option<(&Machine, &[Law])>,
    opts: &mut ProveOptions,
) -> Verdict {
    let mut all_laws = spec.laws.clone();
    if let Some((ma, la)) = side_a_helpers {
        for l in la {
            all_laws.push(side_law(ma, "a_", l));
        }
    }
    if let Some((mb, lb)) = side_b_helpers {
        for l in lb {
            all_laws.push(side_law(mb, "b_", l));
        }
    }
    if spec.step_laws.is_empty() {
        prove_laws(&spec.machine, &all_laws, opts)
    } else {
        prove_step_laws(&spec.machine, &all_laws, &spec.step_laws, opts)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use gdp_wired_ir::{RuleBuilder, when};

    #[test]
    fn noninterference_proves_clean_and_refutes_leak() {
        // Clean machine: secret `note` never flows into `pub_count`
        let mut r = RuleBuilder::new("clean_service");
        let cap = r.param("cap");
        let amt = r.input("amt");
        let _secret = r.input("secret_tag");
        let pub_count = r.state("pub_count", 0);
        let ok = r.flag("ok", (pub_count.clone() + amt.clone()).at_most(cap));
        r.set_state(&pub_count, when(ok, pub_count.clone() + amt, pub_count.clone()));
        let clean = r.build();

        let ni = noninterference(&clean, &["secret_tag"], &["pub_count"], RefusalPolicy::Same)
            .unwrap();
        let mut opts = ProveOptions::default();
        let v = prove_two_runs(&ni, None, None, &mut opts);
        assert!(v.proven && v.checked, "clean noninterference failed: {v:?}");

        // Leaky machine: secret flows into `pub_count`
        let mut rl = RuleBuilder::new("leaky_service");
        let cap2 = rl.param("cap");
        let amt2 = rl.input("amt");
        let secret2 = rl.input("secret_tag");
        let pub2 = rl.state("pub_count", 0);
        let ok2 = rl.flag("ok", (pub2.clone() + amt2.clone() + secret2.clone()).at_most(cap2));
        rl.set_state(&pub2, when(ok2, pub2.clone() + amt2 + secret2, pub2.clone()));
        let leaky = rl.build();

        let ni_bad = noninterference(&leaky, &["secret_tag"], &["pub_count"], RefusalPolicy::Same)
            .unwrap();
        let v_bad = prove_two_runs(&ni_bad, None, None, &mut opts);
        assert!(!v_bad.proven, "leaky machine must fail noninterference!");
    }

    #[test]
    fn tenant_isolation_and_agreement_prove_via_kernel() {
        // Per-tenant quota map: tenant B's balance is isolated from tenant A's requests
        let mut r = RuleBuilder::new("tenant_quota");
        let cap = r.param("cap");
        let uid = r.input("uid");
        let cost = r.input("cost");
        let bal = r.map("bal", 0);
        let cur = bal.at(&uid);
        let ok = r.flag("ok", (cur.clone() + cost.clone()).at_most(cap));
        r.set_map(bal.set(uid, when(ok, cur.clone() + cost, cur)));
        let m = r.build();

        let iso = isolation(&m, "uid", &["bal"], RefusalPolicy::Same).unwrap();
        let mut opts = ProveOptions::default();
        let v = prove_two_runs(&iso, None, None, &mut opts);
        assert!(v.proven && v.checked, "tenant isolation failed: {v:?}");

        // Agreement between equivalent rewrites
        let ag = agreement(&m, &m, RefusalPolicy::Same).unwrap();
        let v_ag = prove_two_runs(&ag, None, None, &mut opts);
        assert!(v_ag.proven && v_ag.checked, "self-agreement failed: {v_ag:?}");
    }
}

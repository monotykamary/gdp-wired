//! Multi-machine composition combinators: synchronous [`product`], [`interleave`],
//! forward-simulation [`refinement`], [`agree_laws`], and k-step fusion [`steps`]
//! (1:1 Rust port of `core/compose.ts`).
//!
//! Nothing here is trusted: every combinator builds an ordinary `gdp_wired_ir::Machine` whose
//! laws and step laws are proven and verified independently by `gdp-wired-kernel`.

use gdp_wired_ir::{C, E, Law, Machine, MapUpdate, StepDef, StepLaw, Verdict};
use gdp_wired_kernel::{Subst, subst_c, subst_e};
use gdp_wired_solver::{ProveOptions, prove_laws, prove_step_laws};
use indexmap::IndexMap;
use std::collections::BTreeSet;

/// Rename every non-param, non-input state variable and map reference inside `e` with `prefix`.
pub fn rename_e(e: &E, prefix: &str, m: &Machine, inputs: &IndexMap<String, E>) -> E {
    match e {
        E::Var { name } => {
            if m.params.contains(name) {
                e.clone()
            } else if m.inputs.contains(name) {
                inputs.get(name).cloned().unwrap_or_else(|| e.clone())
            } else {
                E::var(format!("{prefix}{name}"))
            }
        }
        E::Const { .. } => e.clone(),
        E::Mul { k, a } => E::mul(*k, rename_e(a, prefix, m, inputs)),
        E::Add { a, b } => E::add(
            rename_e(a, prefix, m, inputs),
            rename_e(b, prefix, m, inputs),
        ),
        E::Sub { a, b } => E::sub(
            rename_e(a, prefix, m, inputs),
            rename_e(b, prefix, m, inputs),
        ),
        E::Min { a, b } => E::min(
            rename_e(a, prefix, m, inputs),
            rename_e(b, prefix, m, inputs),
        ),
        E::Max { a, b } => E::max(
            rename_e(a, prefix, m, inputs),
            rename_e(b, prefix, m, inputs),
        ),
        E::Prod { a, b } => E::prod(
            rename_e(a, prefix, m, inputs),
            rename_e(b, prefix, m, inputs),
        ),
        E::Tup { a, b } => E::tup(
            rename_e(a, prefix, m, inputs),
            rename_e(b, prefix, m, inputs),
        ),
        E::Proj { k, a } => E::proj(*k, rename_e(a, prefix, m, inputs)),
        E::If { c, then, els } => E::ite(
            rename_c(c, prefix, m, inputs),
            rename_e(then, prefix, m, inputs),
            rename_e(els, prefix, m, inputs),
        ),
        E::Get { map, key } => {
            let is_input_map = m
                .input_maps
                .as_ref()
                .is_some_and(|ims| ims.contains(map));
            let is_fn = m.fns.as_ref().is_some_and(|fs| fs.contains_key(map));
            let target_map = if is_input_map || is_fn {
                map.clone()
            } else {
                format!("{prefix}{map}")
            };
            E::get(target_map, rename_e(key, prefix, m, inputs))
        }
    }
}

/// Rename every state variable, map, flag, and quantifier binder inside `c` with `prefix`.
pub fn rename_c(c: &C, prefix: &str, m: &Machine, inputs: &IndexMap<String, E>) -> C {
    match c {
        C::Flag { name } => C::flag(format!("{prefix}{name}")),
        C::Not { x } => C::not(rename_c(x, prefix, m, inputs)),
        C::And { xs } => C::and(xs.iter().map(|y| rename_c(y, prefix, m, inputs)).collect()),
        C::Or { xs } => C::or(xs.iter().map(|y| rename_c(y, prefix, m, inputs)).collect()),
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
            c: Box::new(rename_c(body, prefix, m, inputs)),
            witness: witness
                .as_ref()
                .map(|w| Box::new(rename_e(w, prefix, m, inputs))),
            finite: finite.clone(),
        },
        C::Lt { a, b } => C::lt(
            rename_e(a, prefix, m, inputs),
            rename_e(b, prefix, m, inputs),
        ),
        C::Le { a, b } => C::le(
            rename_e(a, prefix, m, inputs),
            rename_e(b, prefix, m, inputs),
        ),
        C::Eq { a, b } => C::eq(
            rename_e(a, prefix, m, inputs),
            rename_e(b, prefix, m, inputs),
        ),
    }
}

/// Lift a condition of machine `m` into the `prefix` (`"a_"` or `"b_"`) side of a composite.
pub fn side(m: &Machine, prefix: &str, c: &C) -> C {
    rename_c(c, prefix, m, &IndexMap::new())
}

/// Lift a `Law` of machine `m` into the `prefix` (`"a_"` or `"b_"`) side of a composite.
pub fn side_law(m: &Machine, prefix: &str, law: &Law) -> Law {
    Law {
        name: format!("{prefix}{}", law.name),
        holds: side(m, prefix, &law.holds),
        forall: law.forall.as_ref().map(|k| format!("{prefix}{k}")),
        keys: law
            .keys
            .as_ref()
            .map(|ks| ks.iter().map(|k| format!("{prefix}{k}")).collect()),
        finite: law.finite.clone(),
        stated: law.stated.as_ref().map(|s| side(m, prefix, s)),
        some: law.some.clone(),
        witness: law.witness.clone(),
        ex: law.ex.clone(),
    }
}

struct RenamedSide {
    state: IndexMap<String, E>,
    maps: IndexMap<String, u64>,
    flags: IndexMap<String, C>,
    step_state: IndexMap<String, E>,
    step_maps: IndexMap<String, MapUpdate>,
    assume: Option<C>,
}

fn keep_if(now: E, old: E, stays: Option<&C>) -> E {
    match stays {
        Some(c) => E::ite(c.clone(), old, now),
        None => now,
    }
}

fn rename_side(
    m: &Machine,
    prefix: &str,
    inputs: &IndexMap<String, E>,
    stays: Option<&C>,
) -> Result<RenamedSide, String> {
    if m.history.is_some() {
        return Err(format!(
            "{}: history-log machines must be lowered before composition",
            m.name
        ));
    }
    let empty_inputs = IndexMap::new();
    let state: IndexMap<String, E> = m
        .state
        .iter()
        .map(|(n, e)| (format!("{prefix}{n}"), rename_e(e, prefix, m, &empty_inputs)))
        .collect();
    let maps: IndexMap<String, u64> = m
        .maps
        .as_ref()
        .map(|ms| ms.iter().map(|(n, &v)| (format!("{prefix}{n}"), v)).collect())
        .unwrap_or_default();
    let flags: IndexMap<String, C> = m
        .step
        .flags
        .as_ref()
        .map(|fs| {
            fs.iter()
                .map(|(n, c)| (format!("{prefix}{n}"), rename_c(c, prefix, m, inputs)))
                .collect()
        })
        .unwrap_or_default();
    let step_state: IndexMap<String, E> = m
        .step
        .state
        .as_ref()
        .map(|ss| {
            ss.iter()
                .map(|(n, e)| {
                    let pn = format!("{prefix}{n}");
                    let next = rename_e(e, prefix, m, inputs);
                    (pn.clone(), keep_if(next, E::var(pn), stays))
                })
                .collect()
        })
        .unwrap_or_default();
    let step_maps: IndexMap<String, MapUpdate> = m
        .step
        .maps
        .as_ref()
        .map(|sm| {
            sm.iter()
                .map(|(n, w)| {
                    let pm = format!("{prefix}{n}");
                    let upd = match w {
                        MapUpdate::Each { each, value } => {
                            let pe = format!("{prefix}{each}");
                            let nv = rename_e(value, prefix, m, inputs);
                            let old = E::get(pm.clone(), E::var(pe.clone()));
                            MapUpdate::Each {
                                each: pe,
                                value: keep_if(nv, old, stays),
                            }
                        }
                        MapUpdate::Point { key, value } => {
                            let nk = rename_e(key, prefix, m, inputs);
                            let nv = rename_e(value, prefix, m, inputs);
                            let old = E::get(pm.clone(), nk.clone());
                            MapUpdate::Point {
                                key: nk,
                                value: keep_if(nv, old, stays),
                            }
                        }
                    };
                    (pm, upd)
                })
                .collect()
        })
        .unwrap_or_default();
    let assume = m
        .assume
        .as_ref()
        .map(|c| rename_c(c, prefix, m, inputs));
    Ok(RenamedSide {
        state,
        maps,
        flags,
        step_state,
        step_maps,
        assume,
    })
}

fn dedup_vec(items: impl IntoIterator<Item = String>) -> Vec<String> {
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    for s in items {
        if seen.insert(s.clone()) {
            out.push(s);
        }
    }
    out
}

fn conjoin_opt(cs: impl IntoIterator<Item = Option<C>>) -> Option<C> {
    let xs: Vec<C> = cs.into_iter().flatten().collect();
    match xs.len() {
        0 => None,
        1 => Some(xs.into_iter().next().unwrap()),
        _ => Some(C::and(xs)),
    }
}

fn merge_fns(a: &Machine, b: &Machine) -> Result<Option<IndexMap<String, gdp_wired_ir::FnDef>>, String> {
    let mut fns = IndexMap::new();
    if let Some(af) = &a.fns {
        for (k, v) in af {
            fns.insert(k.clone(), v.clone());
        }
    }
    if let Some(bf) = &b.fns {
        for (k, v) in bf {
            if let Some(existing) = fns.get(k) {
                if existing != v {
                    return Err(format!("compose: conflicting function definitions for `{k}`"));
                }
            } else {
                fns.insert(k.clone(), v.clone());
            }
        }
    }
    Ok(if fns.is_empty() { None } else { Some(fns) })
}

fn assemble_pair(
    name: String,
    params: Vec<String>,
    inputs: Vec<String>,
    a: RenamedSide,
    b: RenamedSide,
    m_a: &Machine,
    m_b: &Machine,
    pre: Option<C>,
    assume: Option<C>,
) -> Result<Machine, String> {
    let mut state = a.state;
    state.extend(b.state);
    let mut maps = a.maps;
    maps.extend(b.maps);
    let mut flags = a.flags;
    flags.extend(b.flags);
    let mut step_state = a.step_state;
    step_state.extend(b.step_state);
    let mut step_maps = a.step_maps;
    step_maps.extend(b.step_maps);
    let input_maps = dedup_vec(
        m_a.input_maps
            .iter()
            .flatten()
            .chain(m_b.input_maps.iter().flatten())
            .cloned(),
    );
    let fns = merge_fns(m_a, m_b)?;
    Ok(Machine {
        name,
        params,
        inputs,
        state,
        maps: if maps.is_empty() { None } else { Some(maps) },
        input_maps: if input_maps.is_empty() {
            None
        } else {
            Some(input_maps)
        },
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
        fns,
        ..Machine::default()
    })
}

/// Options for synchronous [`product`].
#[derive(Clone, Debug, Default)]
pub struct ProductOptions {
    pub name: Option<String>,
    pub extra_params: Vec<String>,
    pub extra_inputs: Vec<String>,
    pub b_inputs: IndexMap<String, E>,
    pub assume: Option<C>,
}

/// Synchronous product `a | b`: both machines step on every request, with `a`'s state/maps/flags
/// prefixed `a_` and `b`'s prefixed `b_`.
pub fn product(a: &Machine, b: &Machine, opts: &ProductOptions) -> Result<Machine, String> {
    let ra = rename_side(a, "a_", &IndexMap::new(), None)?;
    let rb = rename_side(b, "b_", &opts.b_inputs, None)?;
    let assume = conjoin_opt([ra.assume.clone(), rb.assume.clone(), opts.assume.clone()]);
    let pre = conjoin_opt([a.pre.clone(), b.pre.clone()]);
    let params = dedup_vec(
        a.params
            .iter()
            .chain(b.params.iter())
            .chain(opts.extra_params.iter())
            .cloned(),
    );
    let inputs = dedup_vec(
        a.inputs
            .iter()
            .chain(b.inputs.iter())
            .chain(opts.extra_inputs.iter())
            .cloned(),
    );
    let name = opts
        .name
        .clone()
        .unwrap_or_else(|| format!("{} | {}", a.name, b.name));
    assemble_pair(name, params, inputs, ra, rb, a, b, pre, assume)
}

/// Options for [`interleave`].
#[derive(Clone, Debug, Default)]
pub struct InterleaveOptions {
    pub name: Option<String>,
    pub turn_input: Option<String>,
}

/// Interleaved composition `a || b`: `a` steps when `turn == 0`, `b` steps when `turn == 1`, and
/// the idle side keeps its state and maps unchanged.
pub fn interleave(a: &Machine, b: &Machine, opts: &InterleaveOptions) -> Result<Machine, String> {
    let turn = opts.turn_input.as_deref().unwrap_or("turn");
    if a.params.iter().any(|x| x == turn)
        || a.inputs.iter().any(|x| x == turn)
        || b.params.iter().any(|x| x == turn)
        || b.inputs.iter().any(|x| x == turn)
    {
        return Err(format!(
            "interleave: turn variable `{turn}` collides with a param or input of `{}` or `{}`",
            a.name, b.name
        ));
    }
    let is_a = C::eq(E::var(turn), E::konst(0));
    let is_b = C::eq(E::var(turn), E::konst(1));
    let ra = rename_side(a, "a_", &IndexMap::new(), Some(&is_b))?;
    let rb = rename_side(b, "b_", &IndexMap::new(), Some(&is_a))?;
    let mut assume_parts = vec![C::le(E::var(turn), E::konst(1))];
    if let Some(ca) = &ra.assume {
        assume_parts.push(C::implies(is_a, ca.clone()));
    }
    if let Some(cb) = &rb.assume {
        assume_parts.push(C::implies(is_b, cb.clone()));
    }
    let pre = conjoin_opt([a.pre.clone(), b.pre.clone()]);
    let params = dedup_vec(a.params.iter().chain(b.params.iter()).cloned());
    let inputs = dedup_vec(
        a.inputs
            .iter()
            .chain(b.inputs.iter())
            .cloned()
            .chain(std::iter::once(turn.to_string())),
    );
    let name = opts
        .name
        .clone()
        .unwrap_or_else(|| format!("{} || {}", a.name, b.name));
    assemble_pair(
        name,
        params,
        inputs,
        ra,
        rb,
        a,
        b,
        pre,
        Some(C::and(assume_parts)),
    )
}

/// Options for forward-simulation [`refinement`].
#[derive(Clone, Debug, Default)]
pub struct RefinementOptions {
    pub relation: Vec<Law>,
    pub witness: IndexMap<String, E>,
    pub stutter: Option<C>,
    pub name: Option<String>,
}

/// Composite machine and proof obligations establishing `impl` refines `spec`.
#[derive(Clone, Debug)]
pub struct RefinementSpec {
    pub machine: Machine,
    pub laws: Vec<Law>,
    pub step_laws: Vec<StepLaw>,
}

/// Build the forward-simulation composite proving `impl_m` refines `spec`
/// (1:1 Rust port of `core/compose.ts`'s `refinement`).
pub fn refinement(
    impl_m: &Machine,
    spec: &Machine,
    opts: &RefinementOptions,
) -> Result<RefinementSpec, String> {
    for inp in &spec.inputs {
        if !opts.witness.contains_key(inp) {
            return Err(format!(
                "refinement: witness must provide a term for spec input `{inp}` of `{}`",
                spec.name
            ));
        }
    }
    if let Some(sim) = &spec.input_maps {
        let iim = impl_m.input_maps.as_deref().unwrap_or(&[]);
        for mp in sim {
            if !iim.contains(mp) {
                return Err(format!(
                    "refinement: spec input map `{mp}` must also be an input map of `{}`",
                    impl_m.name
                ));
            }
        }
    }
    let ra = rename_side(impl_m, "a_", &IndexMap::new(), None)?;
    let rb = rename_side(spec, "b_", &opts.witness, opts.stutter.as_ref())?;
    let allowed_by = match (&rb.assume, &opts.stutter) {
        (Some(ass), Some(st)) => Some(C::or(vec![st.clone(), ass.clone()])),
        (Some(ass), None) => Some(ass.clone()),
        (None, _) => None,
    };
    let params = dedup_vec(impl_m.params.iter().chain(spec.params.iter()).cloned());
    let inputs = impl_m.inputs.clone();
    let name = opts
        .name
        .clone()
        .unwrap_or_else(|| format!("{} refines {}", impl_m.name, spec.name));
    let a_assume = ra.assume.clone();
    let machine = assemble_pair(
        name,
        params,
        inputs,
        ra,
        rb,
        impl_m,
        spec,
        impl_m.pre.clone(),
        a_assume,
    )?;

    let mut laws = opts.relation.clone();
    if let Some(sp) = &spec.pre {
        laws.push(Law::new(format!("{}'s precondition", spec.name), sp.clone()));
    }
    let mut step_laws = Vec::new();
    if let Some(ab) = allowed_by {
        step_laws.push(StepLaw {
            name: format!("{} allows the request it is sent", spec.name),
            when: None,
            then: ab,
            forall: None,
            keys: None,
            steps: None,
        });
    }
    Ok(RefinementSpec {
        machine,
        laws,
        step_laws,
    })
}

/// Prove and kernel-verify a forward-simulation refinement (`impl_m` refines `spec`).
pub fn prove_refinement(
    impl_m: &Machine,
    spec: &Machine,
    opts: &RefinementOptions,
    prove_opts: &mut ProveOptions,
) -> Result<Verdict, String> {
    let rf = refinement(impl_m, spec, opts)?;
    if rf.step_laws.is_empty() {
        Ok(prove_laws(&rf.machine, &rf.laws, prove_opts))
    } else {
        Ok(prove_step_laws(
            &rf.machine,
            &rf.laws,
            &rf.step_laws,
            prove_opts,
        ))
    }
}

/// Laws asserting that sides `a_` and `b_` agree on every scalar and map of `m`.
pub fn agree_laws(m: &Machine) -> Vec<Law> {
    let mut out = Vec::new();
    for n in m.state.keys() {
        out.push(Law::new(
            format!("a.{n} = b.{n}"),
            C::eq(E::var(format!("a_{n}")), E::var(format!("b_{n}"))),
        ));
    }
    if let Some(maps) = &m.maps {
        for n in maps.keys() {
            out.push(Law::forall(
                format!("a.{n}[k] = b.{n}[k]"),
                "k",
                C::eq(
                    E::get(format!("a_{n}"), E::var("k")),
                    E::get(format!("b_{n}"), E::var("k")),
                ),
            ));
        }
    }
    out
}

/// Fuse `k >= 1` consecutive steps of `m` into a single step, with per-substep inputs
/// `<input>@s1 .. <input>@sk` and skip bits `skip@s1 .. skip@sk` (1:1 port of `core/compose.ts`'s `steps`).
pub fn steps(m: &Machine, k: usize) -> Result<Machine, String> {
    if k < 1 {
        return Err("steps: k must be at least 1".to_string());
    }
    if m.history.is_some() || m.input_maps.as_ref().is_some_and(|im| !im.is_empty()) {
        return Err(format!(
            "steps: `{}` has history or inputMaps (unsupported in k-step fusion)",
            m.name
        ));
    }

    let at = |name: &str, j: usize| format!("{name}@s{j}");
    let mut cur_vars: IndexMap<String, E> = m
        .state
        .keys()
        .map(|n| (n.clone(), E::var(n.clone())))
        .collect();
    let mut cur_maps: IndexMap<String, Box<dyn Fn(E) -> E>> = IndexMap::new();
    if let Some(ms) = &m.maps {
        for mp in ms.keys() {
            let mp_name = mp.clone();
            cur_maps.insert(mp.clone(), Box::new(move |key: E| E::get(mp_name.clone(), key)));
        }
    }

    let mut allowed: Vec<C> = Vec::new();
    let mut written_maps: BTreeSet<String> = BTreeSet::new();
    let mut all_inputs: Vec<String> = Vec::new();

    for j in 1..=k {
        for inp in &m.inputs {
            all_inputs.push(at(inp, j));
        }
        all_inputs.push(at("skip", j));
        let skip = C::eq(E::var(at("skip", j)), E::konst(1));
        allowed.push(C::le(E::var(at("skip", j)), E::konst(1)));

        let mut sub_vars = cur_vars.clone();
        for inp in &m.inputs {
            sub_vars.insert(inp.clone(), E::var(at(inp, j)));
        }
        let mut sub_flags = IndexMap::new();
        // Substitute flags in declaration order using current map closures via dummy map subst
        // For scalar-only or point/each map updates we rebuild Subst with current map functions
        let mut sub = Subst {
            vars: sub_vars,
            maps: IndexMap::new(),
            flags: IndexMap::new(),
        };
        if let Some(fs) = &m.step.flags {
            for (fname, fcond) in fs {
                let sc = subst_c(fcond, &sub);
                sub_flags.insert(fname.clone(), sc.clone());
                sub.flags.insert(fname.clone(), sc);
            }
        }
        if let Some(ass) = &m.assume {
            allowed.push(C::or(vec![skip.clone(), subst_c(ass, &sub)]));
        }
        let mut next_vars = cur_vars.clone();
        if let Some(ss) = &m.step.state {
            for (sname, expr) in ss {
                let nv = subst_e(expr, &sub);
                next_vars.insert(
                    sname.clone(),
                    E::ite(skip.clone(), cur_vars[sname].clone(), nv),
                );
            }
        }
        if let Some(sm) = &m.step.maps {
            for (mp, upd) in sm {
                written_maps.insert(mp.clone());
                let prev_fn = cur_maps.swap_remove(mp).unwrap();
                let skip_c = skip.clone();
                let sub_clone = sub.clone();
                match upd {
                    MapUpdate::Each { each, value } => {
                        let each_name = each.clone();
                        let val_expr = value.clone();
                        cur_maps.insert(
                            mp.clone(),
                            Box::new(move |key: E| {
                                let mut s2 = sub_clone.clone();
                                s2.vars.insert(each_name.clone(), key.clone());
                                let nv = subst_e(&val_expr, &s2);
                                E::ite(skip_c.clone(), prev_fn(key), nv)
                            }),
                        );
                    }
                    MapUpdate::Point { key: wk_e, value } => {
                        let wk = subst_e(wk_e, &sub_clone);
                        let wv = subst_e(value, &sub_clone);
                        cur_maps.insert(
                            mp.clone(),
                            Box::new(move |key: E| {
                                let old = prev_fn(key.clone());
                                let updated = E::ite(C::eq(key, wk.clone()), wv.clone(), old.clone());
                                E::ite(skip_c.clone(), old, updated)
                            }),
                        );
                    }
                }
            }
        }
        cur_vars = next_vars;
    }

    let each_key = "k$steps";
    let mut step_maps = IndexMap::new();
    for mp in &written_maps {
        if let Some(f) = cur_maps.get(mp) {
            step_maps.insert(
                mp.clone(),
                MapUpdate::Each {
                    each: each_key.to_string(),
                    value: f(E::var(each_key)),
                },
            );
        }
    }

    Ok(Machine {
        name: format!("{}, {k} steps at once", m.name),
        params: m.params.clone(),
        inputs: all_inputs,
        state: m.state.clone(),
        maps: m.maps.clone(),
        step: StepDef {
            flags: None,
            state: if cur_vars.is_empty() {
                None
            } else {
                Some(cur_vars)
            },
            maps: if step_maps.is_empty() {
                None
            } else {
                Some(step_maps)
            },
        },
        pre: m.pre.clone(),
        assume: if allowed.is_empty() {
            None
        } else {
            Some(C::and(allowed))
        },
        fns: m.fns.clone(),
        ..Machine::default()
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use gdp_wired_ir::{RuleBuilder, when};

    fn counter_machine(name: &str) -> Machine {
        let mut r = RuleBuilder::new(name);
        let cap = r.param("cap");
        let inc = r.input("inc");
        let n = r.state("n", 0);
        let ok = r.flag("ok", (n.clone() + inc.clone()).at_most(cap));
        r.set_state(&n, when(ok, n.clone() + inc, n.clone()));
        r.build()
    }

    #[test]
    fn product_interleave_and_refinement_prove_via_kernel() {
        let a = counter_machine("c1");
        let b = counter_machine("c2");

        // Synchronous product: both counters stay equal
        let prod = product(&a, &b, &ProductOptions::default()).unwrap();
        let laws = agree_laws(&a);
        let mut opts = ProveOptions::default();
        let v = prove_laws(&prod, &laws, &mut opts);
        assert!(v.proven && v.checked, "product agreement failed: {v:?}");

        // Interleave: sum of both counters <= 2 * cap
        let inter = interleave(&a, &b, &InterleaveOptions::default()).unwrap();
        let inter_laws = vec![
            Law::new("a_le_cap", C::le(E::var("a_n"), E::var("cap"))),
            Law::new("b_le_cap", C::le(E::var("b_n"), E::var("cap"))),
            Law::new(
                "sum_le_2cap",
                C::le(
                    E::add(E::var("a_n"), E::var("b_n")),
                    E::mul(2, E::var("cap")),
                ),
            ),
        ];
        let v2 = prove_laws(&inter, &inter_laws, &mut opts);
        assert!(v2.proven && v2.checked, "interleave bound failed: {v2:?}");

        // Forward-simulation refinement: counter refines itself with identity witness
        let mut witness = IndexMap::new();
        witness.insert("inc".to_string(), E::var("inc"));
        let ref_opts = RefinementOptions {
            relation: vec![Law::new("same_n", C::eq(E::var("a_n"), E::var("b_n")))],
            witness,
            stutter: None,
            name: None,
        };
        let v3 = prove_refinement(&a, &b, &ref_opts, &mut opts).unwrap();
        assert!(v3.proven && v3.checked, "refinement failed: {v3:?}");

        // 2-step fusion still respects n <= cap
        let two_step = steps(&a, 2).unwrap();
        let v4 = prove_laws(
            &two_step,
            &[Law::new("le_cap", C::le(E::var("n"), E::var("cap")))],
            &mut opts,
        );
        assert!(v4.proven && v4.checked, "2-step fusion failed: {v4:?}");
    }
}

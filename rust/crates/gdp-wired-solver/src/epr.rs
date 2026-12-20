//! Untrusted propositional abstraction & unsat-core extractor for EPR-shaped goals
//! (tuple-keyed maps, radix-keyed maps, finite cells, and total orders).
//!
//! Port of `kernel/epr.ts`. Unsat here implies unsat in the kernel (every axiom holds in
//! every model); `grow` proves the returned core subset and widens it into a kernel-checked
//! `Tree`. Every candidate `Sat` model is evaluated against every hypothesis of `goal` before
//! returning.

use crate::simplex::{Simplex, SimplexVerdict};
use crate::solver::{SolverVerdict, solve};
use gdp_wired_ir::{
    C, Constraint, E, Env, Goal, Law, Lin, Machine, MapUpdate, State, WorkBudget, cpair, eval_c,
};
use gdp_wired_kernel::{canon, linear, projected, projected_c};
use indexmap::{IndexMap, IndexSet};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

/// Key patterns per map: `[0, 0, ...]` for tuple keys (`E::Tup`), radix coefficients
/// `[4096, 64, 1]` for composed keys, or `[0]` for unary functions / Skolem maps.
pub type Patterns = BTreeMap<String, Vec<i64>>;

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct DiagramCell {
    pub at: Vec<usize>,
    pub value: i64,
}

#[derive(Clone, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
pub struct Diagram {
    pub elements: usize,
    pub parts: BTreeMap<String, usize>,
    pub scalars: BTreeMap<String, i64>,
    pub cells: BTreeMap<String, Vec<DiagramCell>>,
    pub fns: BTreeMap<String, Vec<(usize, usize)>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EprDecision {
    Unsat {
        core: Vec<usize>,
    },
    Sat {
        witness: BTreeMap<String, i64>,
        diagram: Diagram,
    },
    Unknown {
        why: String,
    },
}

#[derive(Clone, Debug)]
pub struct EprOptions {
    pub conflicts: usize,
    pub exact: bool,
}

impl Default for EprOptions {
    fn default() -> Self {
        Self {
            conflicts: 200_000,
            exact: true,
        }
    }
}

#[derive(Clone, Debug)]
struct TupleKey {
    coefs: Vec<i64>,
    parts: Vec<String>,
    bounds: Vec<Option<i64>>,
}

fn part_name(e: &E, fn_maps: &HashSet<String>) -> Option<String> {
    match e {
        E::Var { name } => Some(name.clone()),
        E::Get { map, key } if fn_maps.contains(map) => {
            let inner = part_name(key, fn_maps)?;
            Some(format!("{map}({inner})"))
        }
        _ => None,
    }
}

fn lin_terms(
    e: &E,
    k: i64,
    fn_maps: &HashSet<String>,
    out: &mut Vec<(String, i64)>,
    d: &mut i64,
) -> bool {
    match e {
        E::Var { .. } | E::Get { .. } => {
            if let Some(n) = part_name(e, fn_maps) {
                out.push((n, k));
                true
            } else {
                false
            }
        }
        E::Const { value } => {
            let Some(v) = i64::try_from(*value).ok() else {
                return false;
            };
            let Some(prod) = k.checked_mul(v) else {
                return false;
            };
            let Some(sum) = d.checked_add(prod) else {
                return false;
            };
            *d = sum;
            true
        }
        E::Mul { k: mk, a } => {
            let Some(mk_i) = i64::try_from(*mk).ok() else {
                return false;
            };
            let Some(nk) = k.checked_mul(mk_i) else {
                return false;
            };
            lin_terms(a, nk, fn_maps, out, d)
        }
        E::Add { a, b } => {
            lin_terms(a, k, fn_maps, out, d) && lin_terms(b, k, fn_maps, out, d)
        }
        _ => false,
    }
}

fn tuple_of(e: &E, fn_maps: &HashSet<String>) -> Option<TupleKey> {
    if matches!(e, E::Tup { .. }) {
        let mut parts = Vec::new();
        for p in e.tuple_parts() {
            parts.push(part_name(&p, fn_maps)?);
        }
        let n = parts.len();
        return Some(TupleKey {
            coefs: vec![0; n],
            parts,
            bounds: vec![None; n],
        });
    }
    let mut ts = Vec::new();
    let mut d = 0i64;
    if !lin_terms(e, 1, fn_maps, &mut ts, &mut d) || d != 0 || ts.is_empty() {
        return None;
    }
    ts.sort_by_key(|b| std::cmp::Reverse(b.1));
    let coefs: Vec<i64> = ts.iter().map(|(_, c)| *c).collect();
    if *coefs.last()? != 1 {
        return None;
    }
    for i in 0..coefs.len().saturating_sub(1) {
        if coefs[i + 1] <= 0 || coefs[i] % coefs[i + 1] != 0 || coefs[i] / coefs[i + 1] < 2 {
            return None;
        }
    }
    let bounds: Vec<Option<i64>> = coefs
        .iter()
        .enumerate()
        .map(|(i, &c)| if i == 0 { None } else { Some(coefs[i - 1] / c) })
        .collect();
    Some(TupleKey {
        coefs,
        parts: ts.into_iter().map(|(n, _)| n).collect(),
        bounds,
    })
}

/// Extracts map key patterns from a machine and its laws (`patternsOf` in `kernel/epr.ts`).
pub fn patterns_of(m: &Machine, laws: &[Law]) -> Patterns {
    let mut out: Patterns = BTreeMap::new();
    let empty_fns: HashSet<String> = HashSet::new();
    let each_vars: HashSet<String> = m
        .step
        .maps
        .as_ref()
        .map(|ms| {
            ms.values()
                .filter_map(|w| match w {
                    MapUpdate::Each { each, .. } => Some(each.clone()),
                    _ => None,
                })
                .collect()
        })
        .unwrap_or_default();
    let fn_names: HashSet<String> = m
        .fns
        .as_ref()
        .map(|fs| fs.keys().cloned().collect())
        .unwrap_or_default();

    fn scan_e(
        e: &E,
        each_vars: &HashSet<String>,
        fn_names: &HashSet<String>,
        empty_fns: &HashSet<String>,
        out: &mut Patterns,
    ) {
        match e {
            E::Var { .. } | E::Const { .. } => {}
            E::Get { map, key } => {
                let is_each = matches!(key.as_ref(), E::Var { name } if each_vars.contains(name));
                if !is_each && !fn_names.contains(map) {
                    if let Some(t) = tuple_of(key, empty_fns) {
                        if t.coefs.len() > out.get(map).map_or(0, Vec::len) {
                            out.insert(map.clone(), t.coefs);
                        }
                    }
                }
                scan_e(key, each_vars, fn_names, empty_fns, out);
            }
            E::Mul { a, .. } | E::Proj { a, .. } => scan_e(a, each_vars, fn_names, empty_fns, out),
            E::Add { a, b }
            | E::Sub { a, b }
            | E::Min { a, b }
            | E::Max { a, b }
            | E::Prod { a, b }
            | E::Tup { a, b } => {
                scan_e(a, each_vars, fn_names, empty_fns, out);
                scan_e(b, each_vars, fn_names, empty_fns, out);
            }
            E::If { c, then, els } => {
                scan_c(c, each_vars, fn_names, empty_fns, out);
                scan_e(then, each_vars, fn_names, empty_fns, out);
                scan_e(els, each_vars, fn_names, empty_fns, out);
            }
        }
    }

    fn scan_c(
        c: &C,
        each_vars: &HashSet<String>,
        fn_names: &HashSet<String>,
        empty_fns: &HashSet<String>,
        out: &mut Patterns,
    ) {
        match c {
            C::Flag { .. } => {}
            C::All { c: inner, .. } => scan_c(inner, each_vars, fn_names, empty_fns, out),
            C::Not { x } => scan_c(x, each_vars, fn_names, empty_fns, out),
            C::And { xs } | C::Or { xs } => {
                for y in xs {
                    scan_c(y, each_vars, fn_names, empty_fns, out);
                }
            }
            C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
                scan_e(a, each_vars, fn_names, empty_fns, out);
                scan_e(b, each_vars, fn_names, empty_fns, out);
            }
        }
    }

    if let Some(fs) = &m.step.flags {
        for c in fs.values() {
            scan_c(c, &each_vars, &fn_names, &empty_fns, &mut out);
        }
    }
    if let Some(st) = &m.step.state {
        for e in st.values() {
            scan_e(e, &each_vars, &fn_names, &empty_fns, &mut out);
        }
    }
    if let Some(ms) = &m.step.maps {
        for w in ms.values() {
            match w {
                MapUpdate::Point { key, value } => {
                    scan_e(key, &each_vars, &fn_names, &empty_fns, &mut out);
                    scan_e(value, &each_vars, &fn_names, &empty_fns, &mut out);
                }
                MapUpdate::Each { value, .. } => {
                    scan_e(value, &each_vars, &fn_names, &empty_fns, &mut out);
                }
            }
        }
    }
    if let Some(a) = &m.assume {
        scan_c(a, &each_vars, &fn_names, &empty_fns, &mut out);
    }
    for f in &fn_names {
        out.insert(f.clone(), vec![0]);
    }
    for l in laws {
        if !(l.name.starts_with("every ") && l.name.ends_with("of its kind")) {
            scan_c(&l.holds, &each_vars, &fn_names, &empty_fns, &mut out);
        }
    }

    // Maps read inside another read's key behave as unary Skolem functions `[0]`
    fn in_key_e(e: &E, under: bool, fn_names: &HashSet<String>, out: &mut Patterns) {
        match e {
            E::Var { .. } | E::Const { .. } => {}
            E::Get { map, key } => {
                if under && !fn_names.contains(map) {
                    out.insert(map.clone(), vec![0]);
                }
                in_key_e(key, true, fn_names, out);
            }
            E::Mul { a, .. } | E::Proj { a, .. } => in_key_e(a, under, fn_names, out),
            E::Add { a, b }
            | E::Sub { a, b }
            | E::Min { a, b }
            | E::Max { a, b }
            | E::Prod { a, b }
            | E::Tup { a, b } => {
                in_key_e(a, under, fn_names, out);
                in_key_e(b, under, fn_names, out);
            }
            E::If { c, then, els } => {
                in_key_c(c, under, fn_names, out);
                in_key_e(then, under, fn_names, out);
                in_key_e(els, under, fn_names, out);
            }
        }
    }
    fn in_key_c(c: &C, under: bool, fn_names: &HashSet<String>, out: &mut Patterns) {
        match c {
            C::Flag { .. } => {}
            C::All { c: inner, .. } => in_key_c(inner, under, fn_names, out),
            C::Not { x } => in_key_c(x, under, fn_names, out),
            C::And { xs } | C::Or { xs } => {
                for y in xs {
                    in_key_c(y, under, fn_names, out);
                }
            }
            C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
                in_key_e(a, under, fn_names, out);
                in_key_e(b, under, fn_names, out);
            }
        }
    }
    if let Some(fs) = &m.step.flags {
        for c in fs.values() {
            in_key_c(c, false, &fn_names, &mut out);
        }
    }
    if let Some(st) = &m.step.state {
        for e in st.values() {
            in_key_e(e, false, &fn_names, &mut out);
        }
    }
    if let Some(ms) = &m.step.maps {
        for w in ms.values() {
            match w {
                MapUpdate::Point { key, value } => {
                    in_key_e(key, false, &fn_names, &mut out);
                    in_key_e(value, false, &fn_names, &mut out);
                }
                MapUpdate::Each { value, .. } => {
                    in_key_e(value, false, &fn_names, &mut out);
                }
            }
        }
    }
    if let Some(a) = &m.assume {
        in_key_c(a, false, &fn_names, &mut out);
    }
    for l in laws {
        in_key_c(&l.holds, false, &fn_names, &mut out);
    }
    out
}

// --- Key lifting (`liftedKeys` in `kernel/epr.ts`) -----------------------------------------------

fn has_if_e(e: &E) -> bool {
    match e {
        E::If { .. } => true,
        E::Var { .. } | E::Const { .. } => false,
        E::Mul { a, .. } | E::Proj { a, .. } => has_if_e(a),
        E::Get { key, .. } => has_if_e(key),
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => has_if_e(a) || has_if_e(b),
    }
}

fn has_if_c(c: &C) -> bool {
    match c {
        C::Flag { .. } => false,
        C::All { c: inner, .. } => has_if_c(inner),
        C::Not { x } => has_if_c(x),
        C::And { xs } | C::Or { xs } => xs.iter().any(has_if_c),
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => has_if_e(a) || has_if_e(b),
    }
}

fn has_get_e(e: &E) -> bool {
    match e {
        E::Get { .. } => true,
        E::Var { .. } | E::Const { .. } => false,
        E::Mul { a, .. } | E::Proj { a, .. } => has_get_e(a),
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => has_get_e(a) || has_get_e(b),
        E::If { c, then, els } => has_get_c(c) || has_get_e(then) || has_get_e(els),
    }
}

fn has_get_c(c: &C) -> bool {
    match c {
        C::Flag { .. } => false,
        C::All { c: inner, .. } => has_get_c(inner),
        C::Not { x } => has_get_c(x),
        C::And { xs } | C::Or { xs } => xs.iter().any(has_get_c),
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => has_get_e(a) || has_get_e(b),
    }
}

fn under_guard_e(e: &E, guard: &C, yes: bool) -> E {
    if !has_if_e(e) {
        return e.clone();
    }
    match e {
        E::If { c, then, els } => {
            if c.as_ref() == guard {
                return under_guard_e(if yes { then } else { els }, guard, yes);
            }
            E::ite(
                under_guard_c(c, guard, yes),
                under_guard_e(then, guard, yes),
                under_guard_e(els, guard, yes),
            )
        }
        E::Mul { k, a } => E::mul(*k, under_guard_e(a, guard, yes)),
        E::Proj { k, a } => E::proj(*k, under_guard_e(a, guard, yes)),
        E::Get { map, key } => E::get(map.clone(), under_guard_e(key, guard, yes)),
        E::Add { a, b } => E::add(under_guard_e(a, guard, yes), under_guard_e(b, guard, yes)),
        E::Sub { a, b } => E::sub(under_guard_e(a, guard, yes), under_guard_e(b, guard, yes)),
        E::Min { a, b } => E::min(under_guard_e(a, guard, yes), under_guard_e(b, guard, yes)),
        E::Max { a, b } => E::max(under_guard_e(a, guard, yes), under_guard_e(b, guard, yes)),
        E::Prod { a, b } => E::prod(under_guard_e(a, guard, yes), under_guard_e(b, guard, yes)),
        E::Tup { a, b } => E::tup(under_guard_e(a, guard, yes), under_guard_e(b, guard, yes)),
        E::Var { .. } | E::Const { .. } => e.clone(),
    }
}

fn under_guard_c(c: &C, guard: &C, yes: bool) -> C {
    if !has_if_c(c) {
        return c.clone();
    }
    match c {
        C::Flag { .. } => c.clone(),
        C::All {
            key,
            keys,
            c: inner,
            witness,
            finite,
        } => C::All {
            key: key.clone(),
            keys: keys.clone(),
            c: Box::new(under_guard_c(inner, guard, yes)),
            witness: witness.clone(),
            finite: finite.clone(),
        },
        C::Not { x } => C::not(under_guard_c(x, guard, yes)),
        C::And { xs } => C::and(xs.iter().map(|y| under_guard_c(y, guard, yes)).collect()),
        C::Or { xs } => C::or(xs.iter().map(|y| under_guard_c(y, guard, yes)).collect()),
        C::Lt { a, b } => C::lt(under_guard_e(a, guard, yes), under_guard_e(b, guard, yes)),
        C::Le { a, b } => C::le(under_guard_e(a, guard, yes), under_guard_e(b, guard, yes)),
        C::Eq { a, b } => C::eq(under_guard_e(a, guard, yes), under_guard_e(b, guard, yes)),
    }
}

fn hoisted(e: &E) -> E {
    match e {
        E::If { c, then, els } => E::ite(
            (**c).clone(),
            hoisted(&under_guard_e(then, c, true)),
            hoisted(&under_guard_e(els, c, false)),
        ),
        E::Add { a, b } | E::Tup { a, b } => {
            let ha = hoisted(a);
            let hb = hoisted(b);
            let make = |x: E, y: E| {
                if matches!(e, E::Add { .. }) {
                    E::add(x, y)
                } else {
                    E::tup(x, y)
                }
            };
            if let E::If { c, then, els } = ha {
                let t = hoisted(&make(*then, under_guard_e(&hb, &c, true)));
                let f = hoisted(&make(*els, under_guard_e(&hb, &c, false)));
                E::ite(*c, t, f)
            } else if let E::If { c, then, els } = hb {
                let t = hoisted(&make(under_guard_e(&ha, &c, true), *then));
                let f = hoisted(&make(under_guard_e(&ha, &c, false), *els));
                E::ite(*c, t, f)
            } else {
                make(ha, hb)
            }
        }
        E::Mul { k, a } => {
            let ha = hoisted(a);
            if let E::If { c, then, els } = ha {
                E::ite(*c, hoisted(&E::mul(*k, *then)), hoisted(&E::mul(*k, *els)))
            } else {
                E::mul(*k, ha)
            }
        }
        E::Proj { k, a } => {
            let ha = hoisted(a);
            if let E::If { c, then, els } = ha {
                E::ite(*c, hoisted(&E::proj(*k, *then)), hoisted(&E::proj(*k, *els)))
            } else {
                E::proj(*k, ha)
            }
        }
        _ => e.clone(),
    }
}

fn keys_of(e: &E) -> usize {
    match e {
        E::If { then, els, .. } => keys_of(then) + keys_of(els),
        _ => 1,
    }
}

fn lift_e(e: &E) -> E {
    if !has_if_e(e) {
        return e.clone();
    }
    match e {
        E::Get { map, key } => {
            let k = hoisted(&lift_e(key));
            if !matches!(k, E::If { .. }) || keys_of(&k) > 8 {
                return E::get(map.clone(), k);
            }
            fn at(map: &str, k: &E) -> E {
                match k {
                    E::If { c, then, els } => E::ite((**c).clone(), at(map, then), at(map, els)),
                    other => E::get(map.to_string(), other.clone()),
                }
            }
            at(map, &k)
        }
        E::If { c, then, els } => E::ite(lift_c(c), lift_e(then), lift_e(els)),
        E::Mul { k, a } => E::mul(*k, lift_e(a)),
        E::Proj { k, a } => E::proj(*k, lift_e(a)),
        E::Add { a, b } => E::add(lift_e(a), lift_e(b)),
        E::Sub { a, b } => E::sub(lift_e(a), lift_e(b)),
        E::Min { a, b } => E::min(lift_e(a), lift_e(b)),
        E::Max { a, b } => E::max(lift_e(a), lift_e(b)),
        E::Prod { a, b } => E::prod(lift_e(a), lift_e(b)),
        E::Tup { a, b } => E::tup(lift_e(a), lift_e(b)),
        E::Var { .. } | E::Const { .. } => e.clone(),
    }
}

fn count_guards_e(e: &E, guards: &mut HashSet<C>) {
    if guards.len() > 3 || !has_if_e(e) {
        return;
    }
    match e {
        E::If { c, then, els } => {
            guards.insert((**c).clone());
            count_guards_c(c, guards);
            count_guards_e(then, guards);
            count_guards_e(els, guards);
        }
        E::Mul { a, .. } | E::Proj { a, .. } => count_guards_e(a, guards),
        E::Get { key, .. } => count_guards_e(key, guards),
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => {
            count_guards_e(a, guards);
            count_guards_e(b, guards);
        }
        E::Var { .. } | E::Const { .. } => {}
    }
}

fn count_guards_c(c: &C, guards: &mut HashSet<C>) {
    if guards.len() > 3 || !has_if_c(c) {
        return;
    }
    match c {
        C::Flag { .. } => {}
        C::All { c: inner, .. } => count_guards_c(inner, guards),
        C::Not { x } => count_guards_c(x, guards),
        C::And { xs } | C::Or { xs } => {
            for y in xs {
                count_guards_c(y, guards);
            }
        }
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            count_guards_e(a, guards);
            count_guards_e(b, guards);
        }
    }
}

fn lift_c(c: &C) -> C {
    if !has_if_c(c) {
        return c.clone();
    }
    match c {
        C::Flag { .. } => c.clone(),
        C::All {
            key,
            keys,
            c: inner,
            witness,
            finite,
        } => C::All {
            key: key.clone(),
            keys: keys.clone(),
            c: Box::new(lift_c(inner)),
            witness: witness.clone(),
            finite: finite.clone(),
        },
        C::Not { x } => C::not(lift_c(x)),
        C::And { xs } => C::and(xs.iter().map(lift_c).collect()),
        C::Or { xs } => C::or(xs.iter().map(lift_c).collect()),
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            let la = lift_e(a);
            let lb = lift_e(b);
            let mut guards = HashSet::new();
            count_guards_e(&la, &mut guards);
            count_guards_e(&lb, &mut guards);
            let few = !guards.is_empty() && guards.len() <= 3;
            let ha = if few { hoisted(&la) } else { la.clone() };
            let hb = if few { hoisted(&lb) } else { lb.clone() };
            if few
                && ((matches!(ha, E::If { .. }) && has_get_e(&ha))
                    || (matches!(hb, E::If { .. }) && has_get_e(&hb)))
                && keys_of(&ha) * keys_of(&hb) <= 8
            {
                fn split_cmp(kind: u8, x: &E, y: &E) -> C {
                    if let E::If { c: gc, then, els } = x {
                        C::or(vec![
                            C::and(vec![(**gc).clone(), split_cmp(kind, then, y)]),
                            C::and(vec![C::not((**gc).clone()), split_cmp(kind, els, y)]),
                        ])
                    } else if let E::If { c: gc, then, els } = y {
                        C::or(vec![
                            C::and(vec![(**gc).clone(), split_cmp(kind, x, then)]),
                            C::and(vec![C::not((**gc).clone()), split_cmp(kind, x, els)]),
                        ])
                    } else {
                        match kind {
                            0 => C::lt(x.clone(), y.clone()),
                            1 => C::le(x.clone(), y.clone()),
                            _ => C::eq(x.clone(), y.clone()),
                        }
                    }
                }
                let kind = match c {
                    C::Lt { .. } => 0,
                    C::Le { .. } => 1,
                    _ => 2,
                };
                return lift_c(&split_cmp(kind, &ha, &hb));
            }
            match c {
                C::Lt { .. } => C::lt(la, lb),
                C::Le { .. } => C::le(la, lb),
                _ => C::eq(la, lb),
            }
        }
    }
}

// --- Propositional Formula IR --------------------------------------------------------------------

#[derive(Clone, Debug)]
enum F {
    Var(i32),
    And(Vec<F>),
    Or(Vec<F>),
    Not(Box<F>),
    Const(bool),
}

fn f_and(xs: Vec<F>) -> F {
    let mut ys = Vec::new();
    for x in xs {
        match x {
            F::Const(false) => return F::Const(false),
            F::Const(true) => {}
            other => ys.push(other),
        }
    }
    if ys.is_empty() {
        F::Const(true)
    } else if ys.len() == 1 {
        ys.pop().unwrap()
    } else {
        F::And(ys)
    }
}

fn f_or(xs: Vec<F>) -> F {
    let mut ys = Vec::new();
    for x in xs {
        match x {
            F::Const(true) => return F::Const(true),
            F::Const(false) => {}
            other => ys.push(other),
        }
    }
    if ys.is_empty() {
        F::Const(false)
    } else if ys.len() == 1 {
        ys.pop().unwrap()
    } else {
        F::Or(ys)
    }
}

fn f_not(x: F) -> F {
    match x {
        F::Const(b) => F::Const(!b),
        F::Not(inner) => *inner,
        other => F::Not(Box::new(other)),
    }
}

fn f_lit(f: &F) -> Option<i32> {
    match f {
        F::Var(v) => Some(*v),
        F::Not(inner) => match inner.as_ref() {
            F::Var(v) => Some(-*v),
            _ => None,
        },
        _ => None,
    }
}

// --- Incremental Propositional CDCL Solver with Origin / Unsat-Core Tracking ---------------------

#[derive(Clone)]
struct PropClause {
    lits: Vec<i32>,
    from: BTreeSet<i32>,
}

enum PropCdclOut {
    Sat(Vec<bool>),
    Unsat(BTreeSet<i32>),
    Unknown,
}

struct PropCdcl {
    ext_to_int: HashMap<i32, usize>,
    int_to_ext: Vec<i32>, // 1-indexed (index 0 unused)
    val: Vec<i8>,         // 0 = open, 1 = true, -1 = false
    level: Vec<usize>,
    act: Vec<f64>,
    phase: Vec<i8>,
    reason: Vec<Option<usize>>,
    clauses: Vec<PropClause>,
    watches: HashMap<i32, Vec<usize>>,
    trail: Vec<i32>,
    lim: Vec<usize>,
    qhead: usize,
    inc: f64,
    fixed_core: Option<BTreeSet<i32>>,
    true_first: HashSet<i32>,
    keep_phase: HashSet<i32>,
}

impl PropCdcl {
    fn new() -> Self {
        Self {
            ext_to_int: HashMap::new(),
            int_to_ext: vec![0],
            val: vec![0],
            level: vec![0],
            act: vec![0.0],
            phase: vec![0],
            reason: vec![None],
            clauses: Vec::new(),
            watches: HashMap::new(),
            trail: Vec::new(),
            lim: Vec::new(),
            qhead: 0,
            inc: 1.0,
            fixed_core: None,
            true_first: HashSet::new(),
            keep_phase: HashSet::new(),
        }
    }

    fn vid(&mut self, ext_lit: i32) -> i32 {
        let a = ext_lit.abs();
        let i = if let Some(&idx) = self.ext_to_int.get(&a) {
            idx
        } else {
            let idx = self.int_to_ext.len();
            self.ext_to_int.insert(a, idx);
            self.int_to_ext.push(a);
            self.val.push(0);
            self.level.push(0);
            self.act.push(0.0);
            self.phase.push(0);
            self.reason.push(None);
            idx
        };
        if ext_lit > 0 { i as i32 } else { -(i as i32) }
    }

    #[inline]
    fn val_of(&self, lit: i32) -> i8 {
        let v = self.val[lit.unsigned_abs() as usize];
        if v == 0 {
            0
        } else if (v > 0) == (lit > 0) {
            1
        } else {
            -1
        }
    }

    fn assign(&mut self, lit: i32, r: Option<usize>) {
        let x = lit.unsigned_abs() as usize;
        self.val[x] = if lit > 0 { 1 } else { -1 };
        self.level[x] = self.lim.len();
        self.reason[x] = r;
        self.trail.push(lit);
    }

    fn backjump(&mut self, bt: usize) {
        while self.lim.len() > bt {
            let to = self.lim.pop().unwrap();
            while self.trail.len() > to {
                let x = self.trail.pop().unwrap().unsigned_abs() as usize;
                self.val[x] = 0;
                self.reason[x] = None;
            }
        }
        if self.qhead > self.trail.len() {
            self.qhead = self.trail.len();
        }
    }

    fn core_of(&self, lits: &[i32], mut out: BTreeSet<i32>) -> BTreeSet<i32> {
        let mut seen: HashSet<usize> = HashSet::new();
        let mut todo: Vec<usize> = lits.iter().map(|l| l.unsigned_abs() as usize).collect();
        while let Some(x) = todo.pop() {
            if !seen.insert(x) {
                continue;
            }
            if let Some(ci) = self.reason[x] {
                let cl = &self.clauses[ci];
                for &o in &cl.from {
                    if o >= 0 {
                        out.insert(o);
                    }
                }
                for &l in &cl.lits {
                    todo.push(l.unsigned_abs() as usize);
                }
            }
        }
        out
    }

    fn add_clause(&mut self, ext_lits: &[i32], from: i32) {
        if self.fixed_core.is_some() {
            return;
        }
        self.backjump(0);
        // Deduplicate & check tautology
        let mut dedup: Vec<i32> = Vec::with_capacity(ext_lits.len());
        for &l in ext_lits {
            if dedup.contains(&-l) {
                return;
            }
            if !dedup.contains(&l) {
                dedup.push(l);
            }
        }
        let lits: Vec<i32> = dedup.into_iter().map(|l| self.vid(l)).collect();
        if lits.iter().any(|&l| self.val_of(l) > 0) {
            return;
        }
        let open: Vec<i32> = lits.iter().copied().filter(|&l| self.val_of(l) == 0).collect();
        let closed: Vec<i32> = lits.iter().copied().filter(|&l| self.val_of(l) < 0).collect();
        let mut from_set = BTreeSet::new();
        if from >= 0 {
            from_set.insert(from);
        }
        if open.is_empty() {
            self.fixed_core = Some(self.core_of(&lits, from_set));
            return;
        }
        let mut ordered = open;
        let open_len = ordered.len();
        ordered.extend(closed);
        let ci = self.clauses.len();
        let l0 = ordered[0];
        let l1 = ordered.get(1).copied();
        self.clauses.push(PropClause {
            lits: ordered,
            from: from_set,
        });
        if open_len == 1 {
            self.assign(l0, Some(ci));
        } else if let Some(l1) = l1 {
            self.watches.entry(-l0).or_default().push(ci);
            self.watches.entry(-l1).or_default().push(ci);
        }
    }

    fn propagate(&mut self, budget: &mut WorkBudget) -> Option<usize> {
        while self.qhead < self.trail.len() {
            if !budget.charge(1) {
                return None;
            }
            let l = self.trail[self.qhead];
            self.qhead += 1;
            let Some(mut ws) = self.watches.remove(&l) else {
                continue;
            };
            let mut i = 0usize;
            while i < ws.len() {
                let ci = ws[i];
                if self.clauses[ci].lits[0] == -l {
                    self.clauses[ci].lits.swap(0, 1);
                }
                let l0 = self.clauses[ci].lits[0];
                if self.val_of(l0) > 0 {
                    i += 1;
                    continue;
                }
                let len = self.clauses[ci].lits.len();
                let mut moved = false;
                for k in 2..len {
                    let lk = self.clauses[ci].lits[k];
                    if self.val_of(lk) >= 0 {
                        self.clauses[ci].lits.swap(1, k);
                        let new_w = -self.clauses[ci].lits[1];
                        self.watches.entry(new_w).or_default().push(ci);
                        ws.swap_remove(i);
                        moved = true;
                        break;
                    }
                }
                if moved {
                    continue;
                }
                if self.val_of(l0) < 0 {
                    self.watches.insert(l, ws);
                    self.qhead = self.trail.len();
                    return Some(ci);
                }
                self.assign(l0, Some(ci));
                i += 1;
            }
            self.watches.insert(l, ws);
        }
        None
    }

    fn solve(
        &mut self,
        conflict_limit: usize,
        assume_ext: &[i32],
        budget: &mut WorkBudget,
    ) -> PropCdclOut {
        if let Some(ref c) = self.fixed_core {
            return PropCdclOut::Unsat(c.clone());
        }
        self.backjump(0);
        let assume: Vec<i32> = assume_ext.iter().map(|&l| self.vid(l)).collect();
        let mut conflicts = 0usize;
        let mut seen: Vec<bool> = vec![false; self.int_to_ext.len()];

        loop {
            if budget.exhausted() {
                return PropCdclOut::Unknown;
            }
            if let Some(confl_ci) = self.propagate(budget) {
                conflicts += 1;
                if conflicts > conflict_limit {
                    return PropCdclOut::Unknown;
                }
                if self.lim.is_empty() {
                    let cl_lits = self.clauses[confl_ci].lits.clone();
                    let cl_from = self.clauses[confl_ci].from.clone();
                    let core = self.core_of(&cl_lits, cl_from);
                    self.fixed_core = Some(core.clone());
                    return PropCdclOut::Unsat(core);
                }
                if seen.len() < self.int_to_ext.len() {
                    seen.resize(self.int_to_ext.len(), false);
                }
                let mut learnt: Vec<i32> = Vec::new();
                let mut from = self.clauses[confl_ci].from.clone();
                let mut marked: Vec<usize> = Vec::new();
                let mut p: i32 = 0;
                let mut cnt: usize = 0;
                let mut cur_ci: Option<usize> = Some(confl_ci);
                let mut ti = self.trail.len();

                loop {
                    if let Some(ci) = cur_ci {
                        let cl_lits = self.clauses[ci].lits.clone();
                        for q in cl_lits {
                            if q == p {
                                continue;
                            }
                            let x = q.unsigned_abs() as usize;
                            if !seen[x] {
                                seen[x] = true;
                                marked.push(x);
                                if self.level[x] > 0 {
                                    self.act[x] += self.inc;
                                    if self.act[x] > 1e100 {
                                        for a in &mut self.act {
                                            *a *= 1e-100;
                                        }
                                        self.inc *= 1e-100;
                                    }
                                    if self.level[x] == self.lim.len() {
                                        cnt += 1;
                                    } else {
                                        learnt.push(q);
                                    }
                                } else if self.reason[x].is_some() {
                                    from = self.core_of(&[q], from);
                                }
                            }
                        }
                    }
                    while ti > 0 {
                        ti -= 1;
                        let cand = self.trail[ti];
                        if seen[cand.unsigned_abs() as usize] {
                            p = cand;
                            break;
                        }
                    }
                    cur_ci = self.reason[p.unsigned_abs() as usize];
                    if let Some(ci) = cur_ci {
                        for &o in &self.clauses[ci].from {
                            from.insert(o);
                        }
                    }
                    cnt = cnt.saturating_sub(1);
                    if cnt == 0 {
                        break;
                    }
                }
                for x in marked {
                    seen[x] = false;
                }
                learnt.insert(0, -p);
                self.inc *= 1.05;

                let mut bt = 0usize;
                let mut bi = 1usize;
                for (i, &lit) in learnt.iter().enumerate().skip(1) {
                    let lv = self.level[lit.unsigned_abs() as usize];
                    if lv > bt {
                        bt = lv;
                        bi = i;
                    }
                }
                if learnt.len() > 1 {
                    learnt.swap(1, bi);
                }
                self.backjump(bt);
                self.qhead = self.trail.len();
                let nc_idx = self.clauses.len();
                let l0 = learnt[0];
                let l1 = learnt.get(1).copied();
                self.clauses.push(PropClause { lits: learnt, from });
                if let Some(l1) = l1 {
                    self.watches.entry(-l0).or_default().push(nc_idx);
                    self.watches.entry(-l1).or_default().push(nc_idx);
                }
                self.assign(l0, Some(nc_idx));
                continue;
            }
            if budget.exhausted() {
                return PropCdclOut::Unknown;
            }
            // Enforce assumptions in order
            if self.lim.len() < assume.len() {
                let l = assume[self.lim.len()];
                let s = self.val_of(l);
                if s < 0 {
                    let core = self.core_of(&[l], BTreeSet::new());
                    return PropCdclOut::Unsat(core);
                }
                self.lim.push(self.trail.len());
                if s == 0 {
                    self.assign(l, None);
                }
                continue;
            }
            // Pick highest-activity unassigned variable
            let mut best = 0usize;
            let mut best_act = -1.0f64;
            for x in 1..self.int_to_ext.len() {
                if self.val[x] == 0 && self.act[x] > best_act {
                    best_act = self.act[x];
                    best = x;
                }
            }
            if best == 0 {
                let max_ext = self.int_to_ext.iter().copied().max().unwrap_or(0) as usize;
                let mut model = vec![false; max_ext + 1];
                for x in 1..self.int_to_ext.len() {
                    let ext = self.int_to_ext[x];
                    model[ext as usize] = self.val[x] > 0;
                    if self.keep_phase.contains(&ext) {
                        self.phase[x] = self.val[x];
                    }
                }
                return PropCdclOut::Sat(model);
            }
            let ext = self.int_to_ext[best];
            let lit = if self.phase[best] != 0 {
                (self.phase[best] as i32) * (best as i32)
            } else if self.true_first.contains(&ext) {
                best as i32
            } else {
                -(best as i32)
            };
            self.lim.push(self.trail.len());
            self.assign(lit, None);
        }
    }
}

// --- Per-goal EPR encoder & solver ---------------------------------------------------------------

#[derive(Clone, Debug)]
struct HypFacts {
    h: C,
    reads: Vec<(String, E)>,
    comps: Vec<C>,
    bounds: Vec<(E, i64)>,
}

fn gather_facts(h0: &C) -> HypFacts {
    let h = lift_c(h0);
    let mut reads = Vec::new();
    let mut comps = Vec::new();
    let mut bounds = Vec::new();

    fn gather_e(e: &E, reads: &mut Vec<(String, E)>, comps: &mut Vec<C>) {
        match e {
            E::Var { .. } | E::Const { .. } => {}
            E::Get { map, key } => {
                reads.push((map.clone(), (**key).clone()));
                gather_e(key, reads, comps);
            }
            E::Mul { a, .. } | E::Proj { a, .. } => gather_e(a, reads, comps),
            E::Add { a, b }
            | E::Sub { a, b }
            | E::Min { a, b }
            | E::Max { a, b }
            | E::Prod { a, b }
            | E::Tup { a, b } => {
                gather_e(a, reads, comps);
                gather_e(b, reads, comps);
            }
            E::If { c, then, els } => {
                gather_c(c, reads, comps);
                gather_e(then, reads, comps);
                gather_e(els, reads, comps);
            }
        }
    }
    fn gather_c(c: &C, reads: &mut Vec<(String, E)>, comps: &mut Vec<C>) {
        match c {
            C::Flag { .. } => {}
            C::All { c: inner, .. } => gather_c(inner, reads, comps),
            C::Not { x } => gather_c(x, reads, comps),
            C::And { xs } | C::Or { xs } => {
                for y in xs {
                    gather_c(y, reads, comps);
                }
            }
            C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
                comps.push(c.clone());
                gather_e(a, reads, comps);
                gather_e(b, reads, comps);
            }
        }
    }
    fn unit_walk(c: &C, bounds: &mut Vec<(E, i64)>) {
        match c {
            C::And { xs } => {
                for y in xs {
                    unit_walk(y, bounds);
                }
            }
            C::Le { a, b } | C::Lt { a, b } => {
                if let E::Const { value } = b.as_ref() {
                    if matches!(a.as_ref(), E::Get { .. } | E::Var { .. }) {
                        if let Ok(v) = i64::try_from(*value) {
                            let bnd = v - if matches!(c, C::Lt { .. }) { 1 } else { 0 };
                            if bnd >= 0 {
                                bounds.push(((**a).clone(), bnd));
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }

    gather_c(&h, &mut reads, &mut comps);
    unit_walk(&h, &mut bounds);
    HypFacts {
        h,
        reads,
        comps,
        bounds,
    }
}

fn leaves_of(e: &E, k: i64, out: &mut Vec<(E, i64)>) {
    match e {
        E::Add { a, b } => {
            leaves_of(a, k, out);
            leaves_of(b, k, out);
        }
        E::Mul { k: mk, a } => {
            if let Ok(mki) = i64::try_from(*mk) {
                if let Some(nk) = k.checked_mul(mki) {
                    leaves_of(a, nk, out);
                }
            }
        }
        E::If { then, els, .. } => {
            leaves_of(then, k, out);
            leaves_of(els, k, out);
        }
        E::Const { .. } => {}
        _ => out.push((e.clone(), k)),
    }
}

fn max_const_in(e: &E) -> i64 {
    match e {
        E::Const { value } => i64::try_from(*value).unwrap_or(1).abs(),
        E::Add { a, b } => max_const_in(a).max(max_const_in(b)),
        E::Mul { a, .. } => max_const_in(a),
        E::If { then, els, .. } => max_const_in(then).max(max_const_in(els)),
        _ => 0,
    }
}

#[derive(Clone, Debug)]
struct FinVar {
    id: String,
    cap: i64,
    exact: bool,
    map: Option<String>,
    parts: Option<Vec<String>>,
    key: Option<E>,
}

#[derive(Clone, Debug)]
struct TheoryRow {
    x: i32,
    op: u8, // 0: <, 1: <=, 2: =
    d: Lin,
}

#[derive(Clone, Debug)]
struct OpqInfo {
    foreign: bool,
    tied: bool,
    row: Option<TheoryRow>,
}

#[derive(Clone, Debug)]
struct SuccInfo {
    s: i32,
    lo: String,
    hi: String,
}

#[derive(Clone, Debug)]
struct OrdCellInfo {
    map: String,
    parts: Option<Vec<String>>,
    key: Option<E>,
}

/// Decides an EPR-shaped goal via propositional abstraction (`decide` in `kernel/epr.ts`).
pub fn decide_epr(goal: &Goal, patterns: &Patterns, budget: &mut WorkBudget) -> EprDecision {
    decide_epr_with_opts(goal, patterns, budget, &EprOptions::default())
}

/// Decides an EPR-shaped goal with explicit conflict limit and exactness mode.
pub fn decide_epr_with_opts(
    goal0: &Goal,
    patterns: &Patterns,
    budget: &mut WorkBudget,
    opts: &EprOptions,
) -> EprDecision {
    let goal = Goal {
        name: goal0.name.clone(),
        hyps: goal0.hyps.iter().map(projected_c).collect(),
        word_division: goal0.word_division,
    };
    let d1 = decide_once(&goal, patterns, budget, opts, false);
    if matches!(&d1, EprDecision::Unknown { why } if why == "no values for the model's order") {
        return decide_once(&goal, patterns, budget, opts, true);
    }
    d1
}

fn decide_once(
    goal: &Goal,
    patterns: &Patterns,
    budget: &mut WorkBudget,
    opts: &EprOptions,
    fill_constants: bool,
) -> EprDecision {
    let fn_maps: HashSet<String> = patterns
        .iter()
        .filter(|(_, c)| c.len() == 1 && c[0] == 0)
        .map(|(f, _)| f.clone())
        .collect();

    let fs: Vec<HypFacts> = goal.hyps.iter().map(gather_facts).collect();

    let fits = |map: &str, key: &E| -> Option<TupleKey> {
        let t = tuple_of(key, &fn_maps)?;
        let p = patterns.get(map)?;
        if t.coefs == *p { Some(t) } else { None }
    };

    // Check conclusion EPR shape
    if let Some(last) = fs.last() {
        let shaped = last.reads.iter().all(|(mp, key)| {
            if fn_maps.contains(mp) {
                part_name(&E::get(mp.clone(), key.clone()), &fn_maps).is_some()
            } else {
                fits(mp, key).is_some()
            }
        });
        if !shaped
            && last
                .reads
                .iter()
                .any(|(mp, key)| !fn_maps.contains(mp) && tuple_of(key, &fn_maps).is_none())
        {
            return EprDecision::Unknown {
                why: "the conclusion is not EPR-shaped".into(),
            };
        }
    }

    // Gather parts, function parts, bounds, caps, ordered maps/scalars
    let mut parts: IndexSet<String> = IndexSet::new();
    let mut fn_parts: Vec<(String, String, String)> = Vec::new();
    let mut fn_seen: HashSet<String> = HashSet::new();
    let mut all_reads: Vec<(String, E)> = Vec::new();

    for f in &fs {
        for (mp, key) in &f.reads {
            all_reads.push((mp.clone(), key.clone()));
            if fn_maps.contains(mp) {
                let get_e = E::get(mp.clone(), key.clone());
                if let (Some(n), Some(a)) = (part_name(&get_e, &fn_maps), part_name(key, &fn_maps))
                {
                    if fn_seen.insert(n.clone()) {
                        fn_parts.push((mp.clone(), n.clone(), a.clone()));
                    }
                    parts.insert(n);
                    parts.insert(a);
                }
            } else if let Some(t) = fits(mp, key) {
                for p in t.parts {
                    parts.insert(p);
                }
            }
        }
    }

    // Propagate parts across equalities of same-shaped tuples
    let mut eq_tuples: Vec<(TupleKey, TupleKey)> = Vec::new();
    for f in &fs {
        for c in &f.comps {
            if let C::Eq { a, b } = c {
                if let (Some(ta), Some(tb)) = (tuple_of(a, &fn_maps), tuple_of(b, &fn_maps)) {
                    if ta.coefs == tb.coefs {
                        eq_tuples.push((ta, tb));
                    }
                }
            }
        }
    }
    loop {
        let mut grew = false;
        for (ta, tb) in &eq_tuples {
            if ta.parts.len() > 1
                || ta.parts.iter().chain(tb.parts.iter()).any(|x| parts.contains(x))
            {
                for x in ta.parts.iter().chain(tb.parts.iter()) {
                    if parts.insert(x.clone()) {
                        grew = true;
                    }
                }
            }
        }
        if !grew {
            break;
        }
    }

    let mut bounded: HashMap<E, i64> = HashMap::new();
    for f in &fs {
        for (e, b) in &f.bounds {
            bounded
                .entry(e.clone())
                .and_modify(|prev| {
                    if *b < *prev {
                        *prev = *b;
                    }
                })
                .or_insert(*b);
        }
    }

    let mut ord_maps: HashSet<String> = HashSet::new();
    let mut ord_scalars: HashSet<String> = HashSet::new();

    let exact_of = |e: &E, om: &HashSet<String>, os: &HashSet<String>| -> Option<i64> {
        match e {
            E::Get { map, .. } if !om.contains(map) => bounded.get(e).copied(),
            E::Var { name } if !parts.contains(name) && !os.contains(name) => {
                bounded.get(e).copied()
            }
            _ => None,
        }
    };

    let mut caps: HashMap<String, i64> = HashMap::new();
    let mut ord_comps: Vec<Vec<(E, i64)>> = Vec::new();
    for f in &fs {
        for c in &f.comps {
            let (a, b) = match c {
                C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => (a, b),
                _ => continue,
            };
            let mut ts = Vec::new();
            leaves_of(a, 1, &mut ts);
            leaves_of(b, -1, &mut ts);
            let mut top = max_const_in(a).max(max_const_in(b)).max(1);
            let mut ex = 0i64;
            for (e, k) in &ts {
                if let Some(x) = exact_of(e, &ord_maps, &ord_scalars) {
                    ex = ex.saturating_add(k.abs().saturating_mul(x));
                }
            }
            top = top.saturating_add(ex).saturating_add(1).min(64);
            for (e, _) in &ts {
                let tk = match e {
                    E::Var { name } if !parts.contains(name) => Some(format!("s:{name}")),
                    E::Get { map, .. } => Some(format!("c:{map}")),
                    _ => None,
                };
                if let Some(k) = tk {
                    let cur = caps.get(&k).copied().unwrap_or(1);
                    caps.insert(k, cur.max(top));
                }
            }
            let ta = tuple_of(a, &fn_maps);
            let tb = tuple_of(b, &fn_maps);
            let both_parts = ta.as_ref().is_some_and(|t| t.parts.iter().all(|x| parts.contains(x)))
                && tb.as_ref().is_some_and(|t| t.parts.iter().all(|x| parts.contains(x)));
            if !both_parts {
                ord_comps.push(ts);
            }
        }
    }

    loop {
        let mut grew = false;
        for ts in &ord_comps {
            let has_part = ts
                .iter()
                .any(|(e, _)| part_name(e, &fn_maps).is_some_and(|n| parts.contains(&n)));
            let non_part: Vec<&E> = ts
                .iter()
                .filter(|(e, _)| {
                    (has_part || exact_of(e, &ord_maps, &ord_scalars).is_none())
                        && (matches!(e, E::Get { map, .. } if !fn_maps.contains(map))
                            || matches!(e, E::Var { name } if !parts.contains(name)))
                })
                .map(|(e, _)| e)
                .collect();
            let tn: Vec<(usize, i64)> = ts
                .iter()
                .enumerate()
                .filter(|(_, (e, _))| has_part || exact_of(e, &ord_maps, &ord_scalars).is_none())
                .map(|(i, (_, k))| (i, *k))
                .collect();
            let mixed = !non_part.is_empty()
                && tn.len() > 1
                && tn.iter().any(|&(_, k)| k > 0)
                && tn.iter().any(|&(_, k)| k < 0);
            let beside = non_part.iter().any(|e| match e {
                E::Get { map, .. } => ord_maps.contains(map),
                E::Var { name } => ord_scalars.contains(name),
                _ => false,
            });
            if mixed || beside {
                for e in non_part {
                    match e {
                        E::Get { map, .. } => grew |= ord_maps.insert(map.clone()),
                        E::Var { name } => grew |= ord_scalars.insert(name.clone()),
                        _ => {}
                    }
                }
            }
        }
        if !grew {
            break;
        }
    }

    type FinCase = (F, Option<i64>, Option<FinVar>);

    // --- Encoder state ---
    struct Enc<'a> {
        patterns: &'a Patterns,
        fn_maps: &'a HashSet<String>,
        parts: &'a IndexSet<String>,
        bounded: &'a HashMap<E, i64>,
        caps: &'a HashMap<String, i64>,
        ord_maps: &'a HashSet<String>,
        ord_scalars: &'a HashSet<String>,

        ids: HashMap<String, i32>,
        names: Vec<String>,
        fresh_tseitin: i32,
        ords: IndexSet<String>,
        ord_info: HashMap<String, OrdCellInfo>,
        fins: IndexMap<String, FinVar>,
        succs: Vec<SuccInfo>,
        succ_at: HashMap<i32, usize>,
        opqs: HashMap<i32, OpqInfo>,
        solver: PropCdcl,
    }

    impl<'a> Enc<'a> {
        fn atom(&mut self, key: &str) -> i32 {
            if let Some(&v) = self.ids.get(key) {
                return v;
            }
            let v = self.names.len() as i32;
            self.ids.insert(key.to_string(), v);
            self.names.push(key.to_string());
            v
        }

        fn eq_atom(&mut self, x: &str, y: &str) -> F {
            if x == y {
                return F::Const(true);
            }
            let (a, b) = if x < y { (x, y) } else { (y, x) };
            F::Var(self.atom(&format!("eq {a} {b}")))
        }

        fn le_atom(&mut self, a: &str, b: &str) -> F {
            if a == b {
                return F::Const(true);
            }
            let v = self.atom(&format!("le {a} {b}"));
            self.solver.keep_phase.insert(v);
            F::Var(v)
        }

        fn touch_ord(&mut self, id: &str) {
            self.ords.insert(id.to_string());
        }

        fn lt_at(&mut self, x: &str, c: i64) -> F {
            if c <= 0 {
                return F::Const(false);
            }
            let kc = format!("k:{c}");
            self.touch_ord(&kc);
            f_not(self.le_atom(&kc, &format!("p:{x}")))
        }

        fn fin_at(&mut self, f: &FinVar, val: i64) -> F {
            F::Var(self.atom(&format!("val {} {val}", f.id)))
        }

        fn fits(&self, map: &str, key: &E) -> Option<TupleKey> {
            let t = tuple_of(key, self.fn_maps)?;
            let p = self.patterns.get(map)?;
            if t.coefs == *p { Some(t) } else { None }
        }

        fn exact_of(&self, e: &E) -> Option<i64> {
            match e {
                E::Get { map, .. } if !self.ord_maps.contains(map) => self.bounded.get(e).copied(),
                E::Var { name }
                    if !self.parts.contains(name) && !self.ord_scalars.contains(name) =>
                {
                    self.bounded.get(e).copied()
                }
                _ => None,
            }
        }

        fn fin_of(&mut self, e: &E) -> Option<FinVar> {
            match e {
                E::Get { map, .. }
                    if self.ord_maps.contains(map) || self.fn_maps.contains(map) =>
                {
                    return None;
                }
                E::Var { name } if self.ord_scalars.contains(name) => return None,
                _ => {}
            }
            let ex = self.exact_of(e);
            match e {
                E::Var { name } if !self.parts.contains(name) => {
                    let id = format!("s:{name}");
                    if let Some(f) = self.fins.get(&id) {
                        return Some(f.clone());
                    }
                    let cap = ex.unwrap_or_else(|| self.caps.get(&id).copied().unwrap_or(1));
                    let fv = FinVar {
                        id: id.clone(),
                        cap,
                        exact: ex.is_some(),
                        map: None,
                        parts: None,
                        key: None,
                    };
                    self.register_fin(fv.clone());
                    Some(fv)
                }
                E::Get { map, key } => {
                    if let Some(t) = self.fits(map, key) {
                        let id = format!("c:{map}({})", t.parts.join(","));
                        if let Some(f) = self.fins.get(&id) {
                            return Some(f.clone());
                        }
                        let cap = ex.unwrap_or_else(|| {
                            self.caps.get(&format!("c:{map}")).copied().unwrap_or(1)
                        });
                        let fv = FinVar {
                            id: id.clone(),
                            cap,
                            exact: ex.is_some(),
                            map: Some(map.clone()),
                            parts: Some(t.parts),
                            key: None,
                        };
                        self.register_fin(fv.clone());
                        Some(fv)
                    } else {
                        let ktxt = serde_json::to_string(key).unwrap_or_default();
                        let id = format!("c:{map}#{ktxt}");
                        if let Some(f) = self.fins.get(&id) {
                            return Some(f.clone());
                        }
                        let cap = ex.unwrap_or_else(|| {
                            self.caps.get(&format!("c:{map}")).copied().unwrap_or(1)
                        });
                        let fv = FinVar {
                            id: id.clone(),
                            cap,
                            exact: ex.is_some(),
                            map: Some(map.clone()),
                            parts: None,
                            key: Some((**key).clone()),
                        };
                        self.register_fin(fv.clone());
                        Some(fv)
                    }
                }
                _ => None,
            }
        }

        fn register_fin(&mut self, fv: FinVar) {
            let ls: Vec<i32> = (0..=fv.cap)
                .map(|val| f_lit(&self.fin_at(&fv, val)).unwrap())
                .collect();
            if let Some(&first_l) = ls.first() {
                self.solver.true_first.insert(first_l);
            }
            // At-least-one value (if exact, note: bounded hypothesis enforces <= cap; adding at-least-one for non-exact or exact in 0..=cap when exact_of comes from hypothesis)
            // Wait: if exact came from hypothesis h, we must guard it by h or encode conservatively; simpler & 100% sound: only emit unguarded at-least-one when !fv.exact, and for exact emit at-least-one using the full cap (or guarded by the bounding hypotheses).
            // Actually, if we always use `caps` (which is >= any constant in any comparison) for `fv.cap` when `!exact`, and for `exact` guard by bounding hyp below!
            // Here we record `fv` in `self.fins`; the bounding-hyp loop emits the guarded at-least-one for exact vars!
            if !fv.exact {
                self.solver.add_clause(&ls, -1);
            }
            for i in 0..ls.len() {
                for j in (i + 1)..ls.len() {
                    self.solver.add_clause(&[-ls[i], -ls[j]], -1);
                }
            }
            self.fins.insert(fv.id.clone(), fv);
        }

        fn ord_of(&mut self, e: &E) -> Option<String> {
            match e {
                E::Const { value } => {
                    let id = format!("k:{value}");
                    self.touch_ord(&id);
                    Some(id)
                }
                _ => {
                    if let Some(pn) = part_name(e, self.fn_maps) {
                        if self.parts.contains(&pn) {
                            let id = format!("p:{pn}");
                            self.touch_ord(&id);
                            return Some(id);
                        }
                    }
                    match e {
                        E::Var { name } if self.ord_scalars.contains(name) => {
                            let id = format!("s:{name}");
                            self.touch_ord(&id);
                            Some(id)
                        }
                        E::Get { map, key } if self.fn_maps.contains(map) => {
                            let ktxt = serde_json::to_string(key).unwrap_or_default();
                            let id = format!("c:{map}#{ktxt}");
                            self.touch_ord(&id);
                            Some(id)
                        }
                        E::Get { map, key } if self.ord_maps.contains(map) => {
                            let (id, info) = if let Some(t) = self.fits(map, key) {
                                (
                                    format!("c:{map}({})", t.parts.join(",")),
                                    OrdCellInfo {
                                        map: map.clone(),
                                        parts: Some(t.parts),
                                        key: None,
                                    },
                                )
                            } else {
                                let ktxt = serde_json::to_string(key).unwrap_or_default();
                                (
                                    format!("c:{map}#{ktxt}"),
                                    OrdCellInfo {
                                        map: map.clone(),
                                        parts: None,
                                        key: Some((**key).clone()),
                                    },
                                )
                            };
                            self.ord_info.entry(id.clone()).or_insert(info);
                            self.touch_ord(&id);
                            Some(id)
                        }
                        _ => None,
                    }
                }
            }
        }

        fn ord_cases(&mut self, e: &E) -> Option<Vec<(F, String, i64)>> {
            match e {
                E::If { c, then, els } => {
                    let cv = self.encode_c(c);
                    let ca = self.ord_cases(then)?;
                    let cb = self.ord_cases(els)?;
                    let mut out = Vec::with_capacity(ca.len() + cb.len());
                    for (g, t, o) in ca {
                        out.push((f_and(vec![cv.clone(), g]), t, o));
                    }
                    for (g, t, o) in cb {
                        out.push((f_and(vec![f_not(cv.clone()), g]), t, o));
                    }
                    Some(out)
                }
                E::Add { a, b } if matches!(b.as_ref(), E::Const { .. }) => {
                    let E::Const { value } = b.as_ref() else {
                        unreachable!()
                    };
                    let v = i64::try_from(*value).ok()?;
                    let ca = self.ord_cases(a)?;
                    Some(ca.into_iter().map(|(g, t, o)| (g, t, o + v)).collect())
                }
                E::Add { a, b } if matches!(a.as_ref(), E::Const { .. }) => {
                    let E::Const { value } = a.as_ref() else {
                        unreachable!()
                    };
                    let v = i64::try_from(*value).ok()?;
                    let cb = self.ord_cases(b)?;
                    Some(cb.into_iter().map(|(g, t, o)| (g, t, o + v)).collect())
                }
                _ => {
                    let t = self.ord_of(e)?;
                    Some(vec![(F::Const(true), t, 0)])
                }
            }
        }

        fn ord_atom(&mut self, t1: &str, t2: &str, d: i64, op: u8) -> Option<F> {
            let num = |s: &str| s.strip_prefix("k:").and_then(|x| x.parse::<i64>().ok());
            if let (Some(n1), Some(n2)) = (num(t1), num(t2)) {
                let x = n1 - n2 + d;
                let b = match op {
                    0 => x < 0,
                    1 => x <= 0,
                    _ => x == 0,
                };
                return Some(F::Const(b));
            }
            if let Some(n2) = num(t2) {
                if d != 0 {
                    let c = n2 - d;
                    if c < 0 {
                        return Some(F::Const(false));
                    }
                    let kc = format!("k:{c}");
                    self.touch_ord(&kc);
                    return self.ord_atom(t1, &kc, 0, op);
                }
            }
            if let Some(n1) = num(t1) {
                if d != 0 {
                    let c = n1 + d;
                    if c < 0 {
                        return Some(F::Const(op != 2));
                    }
                    let kc = format!("k:{c}");
                    self.touch_ord(&kc);
                    return self.ord_atom(&kc, t2, 0, op);
                }
            }
            let dd = if op == 0 { d + 1 } else { d };
            if op == 2 {
                if d == 0 {
                    let a = self.le_atom(t1, t2);
                    let b = self.le_atom(t2, t1);
                    return Some(f_and(vec![a, b]));
                }
                if d.abs() != 1 {
                    return None;
                }
                let (lo, hi) = if d == -1 { (t2, t1) } else { (t1, t2) };
                let s = self.atom(&format!("succ {lo} {hi}"));
                if !self.succ_at.contains_key(&s) {
                    let idx = self.succs.len();
                    self.succ_at.insert(s, idx);
                    self.succs.push(SuccInfo {
                        s,
                        lo: lo.to_string(),
                        hi: hi.to_string(),
                    });
                }
                return Some(F::Var(s));
            }
            if dd == 0 {
                Some(self.le_atom(t1, t2))
            } else if dd == 1 {
                Some(f_not(self.le_atom(t2, t1)))
            } else {
                None
            }
        }

        fn ordered_cmp(&mut self, ts: &[(E, i64)], d: i64, op: u8) -> Option<F> {
            let (a, b, dd) = if ts.len() == 2 && ts[0].1 == 1 && ts[1].1 == -1 {
                (ts[0].0.clone(), ts[1].0.clone(), d)
            } else if ts.len() == 2 && ts[0].1 == -1 && ts[1].1 == 1 {
                (ts[1].0.clone(), ts[0].0.clone(), d)
            } else if ts.len() == 1 && ts[0].1 == 1 {
                if -d < 0 {
                    return Some(F::Const(false));
                }
                (ts[0].0.clone(), E::konst((-d) as u64), 0)
            } else if ts.len() == 1 && ts[0].1 == -1 {
                if d < 0 {
                    return Some(F::Const(op != 2));
                }
                (E::konst(d as u64), ts[0].0.clone(), 0)
            } else {
                return None;
            };
            let ca = self.ord_cases(&a)?;
            let cb = self.ord_cases(&b)?;
            if ca.len() * cb.len() > 256 {
                return None;
            }
            let mut out = Vec::new();
            for (ga, ta, oa) in &ca {
                for (gb, tb, ob) in &cb {
                    let at = self.ord_atom(ta, tb, dd + oa - ob, op)?;
                    out.push(f_and(vec![ga.clone(), gb.clone(), at]));
                }
            }
            Some(f_or(out))
        }

        fn fin_cases(&mut self, e: &E) -> Option<Vec<FinCase>> {
            match e {
                E::Const { value } => {
                    let v = i64::try_from(*value).ok()?;
                    Some(vec![(F::Const(true), Some(v), None)])
                }
                E::If { c, then, els } => {
                    let cv = self.encode_c(c);
                    let ca = self.fin_cases(then)?;
                    let cb = self.fin_cases(els)?;
                    let mut out = Vec::with_capacity(ca.len() + cb.len());
                    for (g, n, f) in ca {
                        out.push((f_and(vec![cv.clone(), g]), n, f));
                    }
                    for (g, n, f) in cb {
                        out.push((f_and(vec![f_not(cv.clone()), g]), n, f));
                    }
                    Some(out)
                }
                _ => {
                    let f = self.fin_of(e)?;
                    Some(vec![(F::Const(true), None, Some(f))])
                }
            }
        }

        fn tlin(&mut self, e: &E) -> Option<Lin> {
            match e {
                E::Const { value } => i64::try_from(*value).ok().map(Lin::k),
                E::Add { a, b } => {
                    let la = self.tlin(a)?;
                    let lb = self.tlin(b)?;
                    la.checked_add(&lb)
                }
                E::Mul { k, a } => {
                    let ki = i64::try_from(*k).ok()?;
                    let la = self.tlin(a)?;
                    la.checked_scale(ki)
                }
                _ => {
                    let t = self.ord_of(e)?;
                    if let Some(rest) = t.strip_prefix("k:") {
                        rest.parse::<i64>().ok().map(Lin::k)
                    } else {
                        Some(Lin::v(t))
                    }
                }
            }
        }

        fn opaque(&mut self, c: &C, tied: bool) -> i32 {
            let txt = serde_json::to_string(c).unwrap_or_default();
            let v = self.atom(&format!("op {txt}"));
            if self.opqs.contains_key(&v) {
                return v;
            }
            let key_only = self.is_key_only_c(c);
            let mut row = None;
            if key_only {
                let (op, a, b) = match c {
                    C::Lt { a, b } => (Some(0), Some(a), Some(b)),
                    C::Le { a, b } => (Some(1), Some(a), Some(b)),
                    C::Eq { a, b } => (Some(2), Some(a), Some(b)),
                    _ => (None, None, None),
                };
                if let (Some(op), Some(a), Some(b)) = (op, a, b) {
                    if let (Some(ta), Some(tb)) = (self.tlin(a), self.tlin(b)) {
                        if let Some(d) = ta.checked_sub(&tb) {
                            row = Some(TheoryRow { x: v, op, d });
                            self.solver.keep_phase.insert(v);
                        }
                    }
                }
            }
            self.opqs.insert(
                v,
                OpqInfo {
                    foreign: !key_only,
                    tied,
                    row,
                },
            );
            v
        }

        fn is_key_only_e(&self, e: &E) -> bool {
            match e {
                E::Const { .. } => true,
                E::Var { name } => self.parts.contains(name) || self.ord_scalars.contains(name),
                E::Get { map, key } => {
                    (self.fn_maps.contains(map) || self.ord_maps.contains(map))
                        && self.is_key_only_e(key)
                }
                E::Mul { a, .. } | E::Proj { a, .. } => self.is_key_only_e(a),
                E::Add { a, b }
                | E::Sub { a, b }
                | E::Min { a, b }
                | E::Max { a, b }
                | E::Prod { a, b }
                | E::Tup { a, b } => self.is_key_only_e(a) && self.is_key_only_e(b),
                E::If { c, then, els } => {
                    self.is_key_only_c(c) && self.is_key_only_e(then) && self.is_key_only_e(els)
                }
            }
        }

        fn is_key_only_c(&self, c: &C) -> bool {
            match c {
                C::Flag { .. } => false,
                C::All { c: inner, .. } => self.is_key_only_c(inner),
                C::Not { x } => self.is_key_only_c(x),
                C::And { xs } | C::Or { xs } => xs.iter().all(|y| self.is_key_only_c(y)),
                C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
                    self.is_key_only_e(a) && self.is_key_only_e(b)
                }
            }
        }

        fn sum_e(&self, e: &E, k: i64, ts: &mut Vec<(E, i64)>, d: &mut i64) {
            match e {
                E::Const { value } => {
                    if let Ok(v) = i64::try_from(*value) {
                        *d = d.saturating_add(k.saturating_mul(v));
                    }
                }
                E::Add { a, b } => {
                    self.sum_e(a, k, ts, d);
                    self.sum_e(b, k, ts, d);
                }
                E::Mul { k: mk, a } => {
                    if let Ok(mki) = i64::try_from(*mk) {
                        self.sum_e(a, k.saturating_mul(mki), ts, d);
                    }
                }
                _ => ts.push((e.clone(), k)),
            }
        }

        fn encode_cmp(&mut self, c: &C) -> F {
            let (op, a, b) = match c {
                C::Lt { a, b } => (0u8, a, b),
                C::Le { a, b } => (1u8, a, b),
                C::Eq { a, b } => (2u8, a, b),
                _ => return F::Var(self.opaque(c, false)),
            };

            // Key equality between same-shaped tuples
            if op == 2 {
                if let (Some(ta), Some(tb)) =
                    (tuple_of(a, self.fn_maps), tuple_of(b, self.fn_maps))
                {
                    if ta.coefs == tb.coefs
                        && ta
                            .parts
                            .iter()
                            .chain(tb.parts.iter())
                            .all(|p| self.parts.contains(p))
                    {
                        let pv = self.opaque(c, true);
                        let es: Vec<F> = ta
                            .parts
                            .iter()
                            .zip(tb.parts.iter())
                            .map(|(x, y)| self.eq_atom(x, y))
                            .collect();
                        let mut cl: Vec<i32> = es
                            .iter()
                            .filter_map(|e| f_lit(e).map(|l| -l))
                            .collect();
                        cl.push(pv);
                        self.solver.add_clause(&cl, -1);
                        let mut bd: Vec<i32> = Vec::new();
                        for (i, &bnd) in ta.bounds.iter().enumerate() {
                            if let Some(bv) = bnd {
                                if let Some(l1) = f_lit(&self.lt_at(&ta.parts[i], bv)) {
                                    bd.push(-l1);
                                }
                                if let Some(l2) = f_lit(&self.lt_at(&tb.parts[i], bv)) {
                                    bd.push(-l2);
                                }
                            }
                        }
                        for e in &es {
                            if let Some(el) = f_lit(e) {
                                let mut c2 = vec![-pv];
                                c2.extend(bd.iter().copied());
                                c2.push(el);
                                self.solver.add_clause(&c2, -1);
                            }
                        }
                        return F::Var(pv);
                    }
                }
            }

            let mut ts = Vec::new();
            let mut d = 0i64;
            self.sum_e(a, 1, &mut ts, &mut d);
            self.sum_e(b, -1, &mut ts, &mut d);

            // Part under a constant bound: x < k, x <= k
            if ts.len() == 1 && op != 2 && ts[0].1.abs() == 1 {
                if let E::Var { ref name } = ts[0].0 {
                    if self.parts.contains(name) {
                        let s = ts[0].1;
                        let k = -d * s;
                        let strict = op == 0;
                        return if s == 1 {
                            self.lt_at(name, if strict { k } else { k + 1 })
                        } else {
                            f_not(self.lt_at(name, if strict { k + 1 } else { k }))
                        };
                    }
                }
            }

            // Ordered comparison
            let reads_ord = |e: &E| -> bool {
                fn go(
                    e: &E,
                    ord_maps: &HashSet<String>,
                    fn_maps: &HashSet<String>,
                    ord_scalars: &HashSet<String>,
                    parts: &IndexSet<String>,
                ) -> bool {
                    match e {
                        E::Get { map, .. } => ord_maps.contains(map) || fn_maps.contains(map),
                        E::Var { name } => ord_scalars.contains(name) || parts.contains(name),
                        E::If { then, els, .. } => {
                            go(then, ord_maps, fn_maps, ord_scalars, parts)
                                || go(els, ord_maps, fn_maps, ord_scalars, parts)
                        }
                        E::Add { a, b } => {
                            go(a, ord_maps, fn_maps, ord_scalars, parts)
                                || go(b, ord_maps, fn_maps, ord_scalars, parts)
                        }
                        _ => false,
                    }
                }
                go(e, self.ord_maps, self.fn_maps, self.ord_scalars, self.parts)
            };
            if ts.iter().any(|(e, _)| reads_ord(e)) {
                if let Some(f) = self.ordered_cmp(&ts, d, op) {
                    return f;
                }
            }

            // Finite comparison: every term finite, non-exact terms of one sign
            if !ts.is_empty() {
                let mut cs_opt = Vec::with_capacity(ts.len());
                let mut all_fin = true;
                for (e, _) in &ts {
                    if let Some(c_list) = self.fin_cases(e) {
                        cs_opt.push(c_list);
                    } else {
                        all_fin = false;
                        break;
                    }
                }
                if all_fin {
                    let loose_signs: Vec<i64> = ts
                        .iter()
                        .enumerate()
                        .filter(|(i, _)| {
                            !cs_opt[*i]
                                .iter()
                                .all(|(_, n, f)| n.is_some() || f.as_ref().is_some_and(|x| x.exact))
                        })
                        .map(|(_, (_, k))| *k)
                        .collect();
                    let one_sign = loose_signs.iter().all(|&k| k > 0)
                        || loose_signs.iter().all(|&k| k < 0);
                    if one_sign {
                        let mut out = Vec::new();
                        let mut combos = 0usize;
                        #[allow(clippy::too_many_arguments)]
                        fn go_fin(
                            enc: &mut Enc<'_>,
                            i: usize,
                            acc: i64,
                            d: i64,
                            op: u8,
                            ts: &[(E, i64)],
                            cs: &[Vec<FinCase>],
                            g: &mut Vec<F>,
                            out: &mut Vec<F>,
                            combos: &mut usize,
                        ) -> bool {
                            *combos += 1;
                            if *combos > 4096 {
                                return false;
                            }
                            if i == ts.len() {
                                let v = acc + d;
                                let holds = match op {
                                    0 => v < 0,
                                    1 => v <= 0,
                                    _ => v == 0,
                                };
                                if holds {
                                    out.push(f_and(g.clone()));
                                }
                                return true;
                            }
                            let coef = ts[i].1;
                            for (cg, n, fv) in &cs[i] {
                                if let Some(nv) = *n {
                                    g.push(cg.clone());
                                    if !go_fin(enc, i + 1, acc + coef * nv, d, op, ts, cs, g, out, combos) {
                                        return false;
                                    }
                                    g.pop();
                                } else if let Some(f) = fv {
                                    for val in 0..=f.cap {
                                        let fl = enc.fin_at(f, val);
                                        g.push(cg.clone());
                                        g.push(fl);
                                        if !go_fin(enc, i + 1, acc + coef * val, d, op, ts, cs, g, out, combos) {
                                            return false;
                                        }
                                        g.pop();
                                        g.pop();
                                    }
                                }
                            }
                            true
                        }
                        let mut g = Vec::new();
                        if go_fin(self, 0, 0, d, op, &ts, &cs_opt, &mut g, &mut out, &mut combos) {
                            return f_or(out);
                        }
                    }
                }
            } else {
                let holds = match op {
                    0 => d < 0,
                    1 => d <= 0,
                    _ => d == 0,
                };
                return F::Const(holds);
            }

            F::Var(self.opaque(c, false))
        }

        fn encode_c(&mut self, c: &C) -> F {
            match c {
                C::And { xs } => f_and(xs.iter().map(|y| self.encode_c(y)).collect()),
                C::Or { xs } => f_or(xs.iter().map(|y| self.encode_c(y)).collect()),
                C::Not { x } => f_not(self.encode_c(x)),
                C::Lt { .. } | C::Le { .. } | C::Eq { .. } => self.encode_cmp(c),
                C::All { .. } | C::Flag { .. } => F::Var(self.opaque(c, false)),
            }
        }

        fn tseitin(&mut self, f: &F) -> i32 {
            match f {
                F::Var(v) => *v,
                F::Not(x) => -self.tseitin(x),
                F::Const(b) => {
                    self.fresh_tseitin += 1;
                    let g = 1_000_000 + self.fresh_tseitin;
                    self.solver.add_clause(&[if *b { g } else { -g }], -1);
                    g
                }
                F::And(xs) => {
                    let ls: Vec<i32> = xs.iter().map(|x| self.tseitin(x)).collect();
                    self.fresh_tseitin += 1;
                    let g = 1_000_000 + self.fresh_tseitin;
                    for &l in &ls {
                        self.solver.add_clause(&[-g, l], -1);
                    }
                    let mut cl = vec![g];
                    cl.extend(ls.iter().map(|&l| -l));
                    self.solver.add_clause(&cl, -1);
                    g
                }
                F::Or(xs) => {
                    let ls: Vec<i32> = xs.iter().map(|x| self.tseitin(x)).collect();
                    self.fresh_tseitin += 1;
                    let g = 1_000_000 + self.fresh_tseitin;
                    let mut cl = vec![-g];
                    cl.extend(ls.iter().copied());
                    self.solver.add_clause(&cl, -1);
                    for &l in &ls {
                        self.solver.add_clause(&[g, -l], -1);
                    }
                    g
                }
            }
        }

        fn emit_top(&mut self, f: &F, from: i32, ng: i32) {
            match f {
                F::And(xs) => {
                    for x in xs {
                        self.emit_top(x, from, ng);
                    }
                }
                F::Const(false) => {
                    self.solver.add_clause(&[ng], from);
                }
                F::Const(true) => {}
                F::Or(xs) if xs.iter().all(|x| f_lit(x).is_some()) => {
                    let mut cl = vec![ng];
                    for x in xs {
                        cl.push(f_lit(x).unwrap());
                    }
                    self.solver.add_clause(&cl, from);
                }
                _ => {
                    let l = self.tseitin(f);
                    self.solver.add_clause(&[ng, l], from);
                }
            }
        }
    }

    let mut init_ords = IndexSet::new();
    init_ords.insert("k:0".to_string());
    for p in &parts {
        init_ords.insert(format!("p:{p}"));
    }

    let mut enc = Enc {
        patterns,
        fn_maps: &fn_maps,
        parts: &parts,
        bounded: &bounded,
        caps: &caps,
        ord_maps: &ord_maps,
        ord_scalars: &ord_scalars,
        ids: HashMap::new(),
        names: vec![String::new()],
        fresh_tseitin: 0,
        ords: init_ords,
        ord_info: HashMap::new(),
        fins: IndexMap::new(),
        succs: Vec::new(),
        succ_at: HashMap::new(),
        opqs: HashMap::new(),
        solver: PropCdcl::new(),
    };

    // Encode each hypothesis guarded by an activation literal
    let mut act_lits: Vec<i32> = Vec::with_capacity(fs.len());
    let mut bound_hyps: HashMap<E, Vec<(i32, i32, i64)>> = HashMap::new();
    for (hi, f) in fs.iter().enumerate() {
        if !budget.charge(1) {
            return EprDecision::Unknown {
                why: "budget exhausted".into(),
            };
        }
        enc.fresh_tseitin += 1;
        let a = 1_000_000 + enc.fresh_tseitin;
        act_lits.push(a);
        for (be, bval) in &f.bounds {
            bound_hyps
                .entry(be.clone())
                .or_default()
                .push((a, hi as i32, *bval));
        }
        let formula = enc.encode_c(&f.h);
        enc.emit_top(&formula, hi as i32, -a);
    }

    // Emit guarded at-least-one value clauses for exact finite variables
    let fin_vals: Vec<FinVar> = enc.fins.values().cloned().collect();
    for fv in &fin_vals {
        if fv.exact {
            // Find matching bounding hypothesis (or emit unguarded if somehow absent)
            let key_e = if let Some(rest) = fv.id.strip_prefix("s:") {
                Some(E::var(rest))
            } else if let Some(ref k) = fv.key {
                fv.map.as_ref().map(|mp| E::get(mp.clone(), k.clone()))
            } else {
                None
            };
            let ls: Vec<i32> = (0..=fv.cap)
                .map(|val| f_lit(&enc.fin_at(fv, val)).unwrap())
                .collect();
            let mut guarded_any = false;
            if let Some(ref ke) = key_e {
                if let Some(bhs) = bound_hyps.get(ke) {
                    for &(a, gid, bval) in bhs {
                        if bval == fv.cap {
                            let mut cl = vec![-a];
                            cl.extend(ls.iter().copied());
                            enc.solver.add_clause(&cl, gid);
                            guarded_any = true;
                        }
                    }
                }
            }
            // Also check tuple-keyed exact cells by matching map + parts
            if !guarded_any {
                if let (Some(ref mp), Some(ref ps)) = (&fv.map, &fv.parts) {
                    for (be, bhs) in &bound_hyps {
                        if let E::Get { map, key } = be {
                            if map == mp {
                                if let Some(t) = enc.fits(map, key) {
                                    if t.parts == *ps {
                                        for &(a, gid, bval) in bhs {
                                            if bval == fv.cap {
                                                let mut cl = vec![-a];
                                                cl.extend(ls.iter().copied());
                                                enc.solver.add_clause(&cl, gid);
                                                guarded_any = true;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            if !guarded_any {
                enc.solver.add_clause(&ls, -1);
            }
        }
    }

    if fill_constants {
        let mut cs: Vec<i64> = enc
            .ords
            .iter()
            .filter_map(|x| x.strip_prefix("k:").and_then(|n| n.parse::<i64>().ok()))
            .collect();
        cs.sort_unstable();
        cs.dedup();
        for w in cs.windows(2) {
            if w[1] - w[0] <= 4 {
                for c in (w[0] + 1)..w[1] {
                    enc.ords.insert(format!("k:{c}"));
                }
            }
        }
    }

    if enc.ords.len() > 512 {
        return EprDecision::Unknown {
            why: format!("{} ordered terms", enc.ords.len()),
        };
    }

    // --- Emit theory axioms (all with origin = -1) ---
    // 1. Finite cell congruence
    let mut cells_by_map: HashMap<String, Vec<FinVar>> = HashMap::new();
    for fv in &fin_vals {
        if let (Some(ref mp), Some(_)) = (&fv.map, &fv.parts) {
            cells_by_map.entry(mp.clone()).or_default().push(fv.clone());
        }
    }
    for cells in cells_by_map.values() {
        for j in 1..cells.len() {
            for i in 0..j {
                let a = &cells[i];
                let b = &cells[j];
                let pa = a.parts.as_ref().unwrap();
                let pb = b.parts.as_ref().unwrap();
                let pre: Vec<i32> = pa
                    .iter()
                    .zip(pb.iter())
                    .filter_map(|(x, y)| f_lit(&enc.eq_atom(x, y)).map(|l| -l))
                    .collect();
                let cap = a.cap.max(b.cap);
                for val in 0..=cap {
                    let la = (val <= a.cap).then(|| f_lit(&enc.fin_at(a, val)).unwrap());
                    let lb = (val <= b.cap).then(|| f_lit(&enc.fin_at(b, val)).unwrap());
                    if let Some(la_l) = la {
                        let mut cl = pre.clone();
                        cl.push(-la_l);
                        if let Some(lb_l) = lb {
                            cl.push(lb_l);
                        }
                        enc.solver.add_clause(&cl, -1);
                    }
                    if let Some(lb_l) = lb {
                        let mut cl = pre.clone();
                        cl.push(-lb_l);
                        if let Some(la_l) = la {
                            cl.push(la_l);
                        }
                        enc.solver.add_clause(&cl, -1);
                    }
                }
            }
        }
    }

    // 2. Total order axioms
    let os: Vec<String> = enc.ords.iter().cloned().collect();
    let lazy_trans = os.len() > 64;
    let parse_k = |s: &str| s.strip_prefix("k:").and_then(|x| x.parse::<i64>().ok());

    for j in 1..os.len() {
        for i in 0..j {
            let a = &os[i];
            let b = &os[j];
            let lab = f_lit(&enc.le_atom(a, b)).unwrap();
            let lba = f_lit(&enc.le_atom(b, a)).unwrap();
            enc.solver.add_clause(&[lab, lba], -1);
            if let (Some(na), Some(nb)) = (parse_k(a), parse_k(b)) {
                enc.solver.add_clause(&[if na <= nb { lab } else { -lab }], -1);
                enc.solver.add_clause(&[if nb <= na { lba } else { -lba }], -1);
            }
            if let (Some(pa), Some(pb)) = (a.strip_prefix("p:"), b.strip_prefix("p:")) {
                if let Some(e) = f_lit(&enc.eq_atom(pa, pb)) {
                    enc.solver.add_clause(&[-e, lab], -1);
                    enc.solver.add_clause(&[-e, lba], -1);
                    enc.solver.add_clause(&[e, -lab, -lba], -1);
                }
            }
        }
    }
    for x in &os {
        if x != "k:0" {
            let l = f_lit(&enc.le_atom("k:0", x)).unwrap();
            enc.solver.add_clause(&[l], -1);
        }
    }
    // Discreteness between consecutive constants
    let ord_set: HashSet<String> = os.iter().cloned().collect();
    for x in &os {
        if let Some(c) = parse_k(x) {
            let next_k = format!("k:{}", c + 1);
            if ord_set.contains(&next_k) {
                for y in &os {
                    if !y.starts_with("k:") {
                        let l1 = f_lit(&enc.le_atom(y, x)).unwrap();
                        let l2 = f_lit(&enc.le_atom(&next_k, y)).unwrap();
                        enc.solver.add_clause(&[l1, l2], -1);
                    }
                }
            }
        }
    }
    // Eager transitivity for <= 64 ordered terms
    if !lazy_trans {
        for m in 0..os.len() {
            for x in 0..m {
                for y in 0..m {
                    if x == y {
                        continue;
                    }
                    let t = &os[m];
                    let p = &os[x];
                    let q = &os[y];
                    let l_tp = f_lit(&enc.le_atom(t, p)).unwrap();
                    let l_pq = f_lit(&enc.le_atom(p, q)).unwrap();
                    let l_tq = f_lit(&enc.le_atom(t, q)).unwrap();
                    let l_pt = f_lit(&enc.le_atom(p, t)).unwrap();
                    let l_qt = f_lit(&enc.le_atom(q, t)).unwrap();
                    enc.solver.add_clause(&[-l_tp, -l_pq, l_tq], -1);
                    enc.solver.add_clause(&[-l_pt, -l_tq, l_pq], -1);
                    enc.solver.add_clause(&[-l_pq, -l_qt, l_pt], -1);
                }
            }
        }
    }
    // Function Ackermann axioms
    for j in 1..fn_parts.len() {
        for i in 0..j {
            let (ref fx, ref nx, ref ax) = fn_parts[i];
            let (ref fy, ref ny, ref ay) = fn_parts[j];
            if fx == fy && nx != ny {
                if let (Some(ea), Some(eb)) =
                    (f_lit(&enc.eq_atom(ax, ay)), f_lit(&enc.eq_atom(nx, ny)))
                {
                    enc.solver.add_clause(&[-ea, eb], -1);
                }
            }
        }
    }
    // Successor axioms
    let succs = enc.succs.clone();
    for sc in &succs {
        let l_hl = f_lit(&enc.le_atom(&sc.hi, &sc.lo)).unwrap();
        enc.solver.add_clause(&[-sc.s, -l_hl], -1);
        for z in &os {
            if z != &sc.lo && z != &sc.hi {
                let l1 = f_lit(&enc.le_atom(z, &sc.lo)).unwrap();
                let l2 = f_lit(&enc.le_atom(&sc.hi, z)).unwrap();
                enc.solver.add_clause(&[-sc.s, l1, l2], -1);
            }
        }
    }
    // Ordered cell congruence
    let mut ord_cells_by_map: HashMap<String, Vec<String>> = HashMap::new();
    for id in &os {
        if let Some(inf) = enc.ord_info.get(id) {
            if inf.parts.is_some() {
                ord_cells_by_map
                    .entry(inf.map.clone())
                    .or_default()
                    .push(id.clone());
            }
        }
    }
    for cells in ord_cells_by_map.values() {
        for j in 1..cells.len() {
            for i in 0..j {
                let a = &cells[i];
                let b = &cells[j];
                let pa = enc.ord_info[a].parts.as_ref().unwrap().clone();
                let pb = enc.ord_info[b].parts.as_ref().unwrap().clone();
                let pre: Vec<i32> = pa
                    .iter()
                    .zip(pb.iter())
                    .filter_map(|(x, y)| f_lit(&enc.eq_atom(x, y)).map(|l| -l))
                    .collect();
                let lab = f_lit(&enc.le_atom(a, b)).unwrap();
                let lba = f_lit(&enc.le_atom(b, a)).unwrap();
                let mut c1 = pre.clone();
                c1.push(lab);
                enc.solver.add_clause(&c1, -1);
                let mut c2 = pre;
                c2.push(lba);
                enc.solver.add_clause(&c2, -1);
            }
        }
    }

    let theory: Vec<TheoryRow> = enc
        .opqs
        .values()
        .filter_map(|o| if !o.foreign { o.row.clone() } else { None })
        .collect();
    let loose_count = if opts.exact {
        enc.opqs
            .values()
            .filter(|o| o.foreign && !o.tied)
            .count()
    } else {
        0
    };

    // --- Solve + lazy transitivity + theory check loop ---
    let solve_with_trans = |enc: &mut Enc<'_>, budget: &mut WorkBudget| -> Result<Vec<bool>, Box<EprDecision>> {
        let mut out = enc.solver.solve(opts.conflicts, &act_lits, budget);
        for round in 0..=16 {
            match out {
                PropCdclOut::Unsat(core) => {
                    let core_idx: Vec<usize> = core
                        .into_iter()
                        .filter(|&i| i >= 0 && (i as usize) < goal.hyps.len())
                        .map(|i| i as usize)
                        .collect();
                    return Err(Box::new(EprDecision::Unsat { core: core_idx }));
                }
                PropCdclOut::Unknown => {
                    return Err(Box::new(EprDecision::Unknown {
                        why: "the conflict budget ran out, or budget exhausted".into(),
                    }));
                }
                PropCdclOut::Sat(model) => {
                    if !lazy_trans {
                        return Ok(model);
                    }
                    let mut broken = Vec::new();
                    let at = |a: &str, b: &str, ids: &HashMap<String, i32>| -> bool {
                        if a == b {
                            return true;
                        }
                        ids.get(&format!("le {a} {b}"))
                            .and_then(|&v| model.get(v as usize).copied())
                            .unwrap_or(false)
                    };
                    'outer: for a in &os {
                        for b in &os {
                            if a == b || !at(a, b, &enc.ids) {
                                continue;
                            }
                            for c in &os {
                                if c == a || c == b {
                                    continue;
                                }
                                if at(b, c, &enc.ids) && !at(a, c, &enc.ids) {
                                    let lab = enc.ids[&format!("le {a} {b}")];
                                    let lbc = enc.ids[&format!("le {b} {c}")];
                                    let lac = enc.ids[&format!("le {a} {c}")];
                                    broken.push(vec![-lab, -lbc, lac]);
                                    if broken.len() >= 4096 {
                                        break 'outer;
                                    }
                                }
                            }
                        }
                    }
                    if broken.is_empty() {
                        return Ok(model);
                    }
                    if round == 16 {
                        return Err(Box::new(EprDecision::Unknown {
                            why: "the order's transitivity, lazily, did not settle".into(),
                        }));
                    }
                    for cl in broken {
                        enc.solver.add_clause(&cl, -1);
                    }
                    out = enc.solver.solve(opts.conflicts, &act_lits, budget);
                }
            }
        }
        Err(Box::new(EprDecision::Unknown {
            why: "transitivity rounds exceeded".into(),
        }))
    };

    let groups_of = |model: &[bool], ids: &HashMap<String, i32>| -> Vec<Vec<String>> {
        let leq = |a: &str, b: &str| -> bool {
            a == b
                || ids
                    .get(&format!("le {a} {b}"))
                    .and_then(|&v| model.get(v as usize).copied())
                    .unwrap_or(false)
        };
        let mut sorted = os.clone();
        sorted.sort_by(|a, b| {
            let ab = leq(a, b);
            let ba = leq(b, a);
            if ab && !ba {
                std::cmp::Ordering::Less
            } else if ba && !ab {
                std::cmp::Ordering::Greater
            } else {
                std::cmp::Ordering::Equal
            }
        });
        let mut groups = Vec::new();
        let mut i = 0;
        while i < sorted.len() {
            let mut j = i;
            while j < sorted.len() && leq(&sorted[j], &sorted[i]) && leq(&sorted[i], &sorted[j]) {
                j += 1;
            }
            groups.push(sorted[i..j].to_vec());
            i = j;
        }
        groups
    };

    let finish_model = |model: &[bool],
                        theory_val: Option<&HashMap<String, i64>>,
                        enc: &Enc<'_>|
     -> EprDecision {
        if loose_count > 0 {
            return EprDecision::Unknown {
                why: format!("{loose_count} comparisons outside the EPR shape"),
            };
        }
        let val_lit = |v: i32| model.get(v as usize).copied().unwrap_or(false);
        let mut w: BTreeMap<String, i64> = BTreeMap::new();
        for f in &fin_vals {
            let mut x = 0i64;
            for v2 in 0..=f.cap {
                if let Some(&id) = enc.ids.get(&format!("val {} {v2}", f.id)) {
                    if val_lit(id) {
                        x = v2;
                    }
                }
            }
            if let Some(s) = f.id.strip_prefix("s:") {
                w.insert(s.to_string(), x);
            }
        }

        let mut ord_val: HashMap<String, i64> = if let Some(tv) = theory_val {
            tv.clone()
        } else {
            let mut ov = HashMap::new();
            let groups = groups_of(model, &enc.ids);
            let const_of = |g: &[String]| -> Result<Option<i64>, ()> {
                let mut found: Option<i64> = None;
                for x in g {
                    if let Some(c) = parse_k(x) {
                        if let Some(prev) = found {
                            if prev != c {
                                return Err(());
                            }
                        } else {
                            found = Some(c);
                        }
                    }
                }
                Ok(found)
            };
            let mut group_of: HashMap<&str, usize> = HashMap::new();
            for (gi, g) in groups.iter().enumerate() {
                for t in g {
                    group_of.insert(t.as_str(), gi);
                }
            }
            let mut tight: HashSet<(usize, usize)> = HashSet::new();
            for sc in &succs {
                if val_lit(sc.s) {
                    if let (Some(&g1), Some(&g2)) =
                        (group_of.get(sc.lo.as_str()), group_of.get(sc.hi.as_str()))
                    {
                        tight.insert((g1, g2));
                    }
                }
            }
            let tupled = patterns.values().any(|c| c.len() > 1 && c[0] == 0);
            let mut prev: i64 = -1;
            let mut far: i64 = 0;
            for (gi, g) in groups.iter().enumerate() {
                let Ok(c_opt) = const_of(g) else {
                    return EprDecision::Unknown {
                        why: "the model's order equates two constants".into(),
                    };
                };
                let mut next: Option<i64> = None;
                for h in &groups[(gi + 1)..] {
                    if let Ok(Some(d)) = const_of(h) {
                        next = Some(d);
                        break;
                    }
                }
                let mut x = if let Some(c) = c_opt {
                    c
                } else if next.is_none() && prev > 0 {
                    far += 1;
                    let step = if tupled { 64 } else { 1 << 24 };
                    let off = if tupled { 7 } else { 997 };
                    step * far + off * far + prev + 13
                } else {
                    prev + 1
                };
                if c_opt.is_none() {
                    if let Some(nx) = next {
                        if x % 2 == 0 && x + 1 < nx {
                            x += 1;
                        }
                    }
                    if gi > 0 && tight.contains(&(gi - 1, gi)) {
                        x = prev + 1;
                    } else {
                        let mut k = gi;
                        while tight.contains(&(k, k + 1))
                            && k + 1 < groups.len()
                            && matches!(const_of(&groups[k + 1]), Ok(None))
                        {
                            k += 1;
                        }
                        if tight.contains(&(k, k + 1)) && k + 1 < groups.len() {
                            if let Ok(Some(d)) = const_of(&groups[k + 1]) {
                                x = d - ((k + 1 - gi) as i64);
                            }
                        }
                    }
                }
                if x <= prev
                    || next.is_some_and(|nx| x >= nx)
                    || (gi > 0 && tight.contains(&(gi - 1, gi)) && x != prev + 1)
                {
                    return EprDecision::Unknown {
                        why: "no values for the model's order".into(),
                    };
                }
                for t in g {
                    ov.insert(t.clone(), x);
                }
                prev = x;
            }
            ov
        };

        for (t, &x) in &ord_val {
            if let Some(nm) = t.strip_prefix("p:").or_else(|| t.strip_prefix("s:")) {
                w.insert(nm.to_string(), x);
            }
        }

        let mut cell_val: HashMap<String, i64> = HashMap::new();
        let mut cells2: BTreeMap<String, Vec<(String, Vec<String>)>> = BTreeMap::new();
        let mut odd2: Vec<(String, String, E)> = Vec::new();
        for f in &fin_vals {
            if f.id.starts_with("c:") {
                let mut x = 0i64;
                for v2 in 0..=f.cap {
                    if let Some(&id) = enc.ids.get(&format!("val {} {v2}", f.id)) {
                        if val_lit(id) {
                            x = v2;
                        }
                    }
                }
                cell_val.insert(f.id.clone(), x);
                if let (Some(ref mp), Some(ref ps)) = (&f.map, &f.parts) {
                    cells2
                        .entry(mp.clone())
                        .or_default()
                        .push((f.id.clone(), ps.clone()));
                } else if let (Some(ref mp), Some(ref k)) = (&f.map, &f.key) {
                    odd2.push((f.id.clone(), mp.clone(), k.clone()));
                }
            }
        }
        for id in &os {
            if let Some(inf) = enc.ord_info.get(id) {
                cell_val.insert(id.clone(), ord_val.get(id).copied().unwrap_or(0));
                if let Some(ref ps) = inf.parts {
                    cells2
                        .entry(inf.map.clone())
                        .or_default()
                        .push((id.clone(), ps.clone()));
                } else if let Some(ref k) = inf.key {
                    odd2.push((id.clone(), inf.map.clone(), k.clone()));
                }
            }
        }

        let key_val = |e: &E, w: &BTreeMap<String, i64>| -> Option<u64> {
            fn go(e: &E, w: &BTreeMap<String, i64>, fn_maps: &HashSet<String>) -> Option<u64> {
                if matches!(e, E::Tup { .. }) {
                    let mut ps = Vec::new();
                    for p in e.tuple_parts() {
                        ps.push(go(&p, w, fn_maps)?);
                    }
                    let mut acc = *ps.last()?;
                    for &a in ps[..ps.len() - 1].iter().rev() {
                        acc = cpair(a, acc).ok()?;
                    }
                    return Some(acc);
                }
                let mut ts = Vec::new();
                let mut d = 0i64;
                if !lin_terms(e, 1, fn_maps, &mut ts, &mut d) {
                    return None;
                }
                let mut s = d as i128;
                for (x, c) in ts {
                    let &v = w.get(&x)?;
                    s += (c as i128) * (v as i128);
                }
                u64::try_from(s).ok()
            }
            go(e, w, &fn_maps)
        };

        let mut maps: IndexMap<String, BTreeMap<u64, u64>> = IndexMap::new();
        for (f, n, a) in &fn_parts {
            if let (Some(&av), Some(&nv)) = (w.get(a), w.get(n)) {
                if av >= 0 && nv >= 0 {
                    maps.entry(f.clone())
                        .or_default()
                        .insert(av as u64, nv as u64);
                }
            }
        }
        let mut fresh2 = w.values().copied().max().unwrap_or(0).max(0);
        for t in maps.values() {
            for &v in t.values() {
                fresh2 = fresh2.max(v as i64);
            }
        }
        for (mp, key) in all_reads.iter().rev() {
            let get_e = E::get(mp.clone(), key.clone());
            if !fn_maps.contains(mp) || part_name(&get_e, &fn_maps).is_some() {
                continue;
            }
            if let Some(kv) = key_val(key, &w) {
                let t = maps.entry(mp.clone()).or_default();
                if let std::collections::btree_map::Entry::Vacant(ent) = t.entry(kv) {
                    let ktxt = serde_json::to_string(key).unwrap_or_default();
                    let v = ord_val
                        .entry(format!("c:{mp}#{ktxt}"))
                        .or_insert_with(|| {
                            fresh2 += 1;
                            fresh2
                        });
                    ent.insert((*v).max(0) as u64);
                }
            }
        }
        for (mp, cs) in &cells2 {
            let pat = &patterns[mp];
            for (cid, ps) in cs {
                let k_opt: Option<u64> = if pat.first() == Some(&0) {
                    (|| -> Option<u64> {
                        let mut vals = Vec::with_capacity(ps.len());
                        for p in ps {
                            vals.push(u64::try_from(w.get(p).copied().unwrap_or(0)).ok()?);
                        }
                        let mut acc = *vals.last()?;
                        for &a in vals[..vals.len() - 1].iter().rev() {
                            acc = cpair(a, acc).ok()?;
                        }
                        Some(acc)
                    })()
                } else {
                    let mut s: i128 = 0;
                    for (i, p) in ps.iter().enumerate() {
                        s += (w.get(p).copied().unwrap_or(0) as i128)
                            * (pat.get(i).copied().unwrap_or(1) as i128);
                    }
                    u64::try_from(s).ok()
                };
                let Some(kv) = k_opt else {
                    return EprDecision::Unknown {
                        why: "a tuple key of the model past 2^53".into(),
                    };
                };
                let cv = cell_val.get(cid).copied().unwrap_or(0).max(0) as u64;
                maps.entry(mp.clone()).or_default().insert(kv, cv);
            }
        }
        for (cid, mp, key) in &odd2 {
            if let Some(kv) = key_val(key, &w) {
                let cv = cell_val.get(cid).copied().unwrap_or(0).max(0) as u64;
                maps.entry(mp.clone()).or_default().entry(kv).or_insert(cv);
            }
        }

        // Verify EVERY hypothesis via eval_c
        let mut all_maps: BTreeSet<String> = BTreeSet::new();
        for (mp, _) in &all_reads {
            all_maps.insert(mp.clone());
        }
        let mut st = State::default();
        let mut mm = Machine::default();
        let mut m_maps = IndexMap::new();
        for mp in &all_maps {
            st.maps
                .insert(mp.clone(), maps.get(mp).cloned().unwrap_or_default());
            m_maps.insert(mp.clone(), 0u64);
        }
        mm.maps = Some(m_maps);

        let mut env = Env::new();
        for (k, &v) in &w {
            if v >= 0 {
                env.insert(k.clone(), v as u64);
            }
        }
        // Default any mentioned var not in w to 0
        fn fill_vars_e(e: &E, env: &mut Env) {
            match e {
                E::Var { name } => {
                    env.entry(name.clone()).or_insert(0);
                }
                E::Const { .. } => {}
                E::Mul { a, .. } | E::Proj { a, .. } => fill_vars_e(a, env),
                E::Get { key, .. } => fill_vars_e(key, env),
                E::Add { a, b }
                | E::Sub { a, b }
                | E::Min { a, b }
                | E::Max { a, b }
                | E::Prod { a, b }
                | E::Tup { a, b } => {
                    fill_vars_e(a, env);
                    fill_vars_e(b, env);
                }
                E::If { c, then, els } => {
                    fill_vars_c(c, env);
                    fill_vars_e(then, env);
                    fill_vars_e(els, env);
                }
            }
        }
        fn fill_vars_c(c: &C, env: &mut Env) {
            match c {
                C::Flag { .. } => {}
                C::All { c: inner, .. } => fill_vars_c(inner, env),
                C::Not { x } => fill_vars_c(x, env),
                C::And { xs } | C::Or { xs } => {
                    for y in xs {
                        fill_vars_c(y, env);
                    }
                }
                C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
                    fill_vars_e(a, env);
                    fill_vars_e(b, env);
                }
            }
        }
        for f in &fs {
            fill_vars_c(&f.h, &mut env);
        }

        for (i, f) in fs.iter().enumerate() {
            match eval_c(&f.h, &env, &st, &mm) {
                Ok(true) => {}
                Ok(false) => {
                    return EprDecision::Unknown {
                        why: format!("the abstraction's model breaks hypothesis {i}"),
                    };
                }
                Err(_) => {
                    return EprDecision::Unknown {
                        why: "the model could not be read".into(),
                    };
                }
            }
        }

        // Build kernel witness & diagram
        let mut witness = w.clone();
        let empty_path = gdp_wired_kernel::Path::new();
        for (mp, key0) in &all_reads {
            let key = if matches!(key0, E::Tup { .. } | E::Proj { .. }) {
                projected(key0)
            } else {
                key0.clone()
            };
            let Some(kv) = key_val(&key, &w) else {
                continue;
            };
            let val = st
                .maps
                .get(mp)
                .and_then(|m| m.get(&kv))
                .copied()
                .unwrap_or(0) as i64;
            if matches!(key, E::Tup { .. }) {
                if let Some(cell) = linear(&E::get(mp.clone(), key), &empty_path) {
                    if let Some(col) = cell.terms.keys().next() {
                        witness.insert(col.clone(), val);
                    }
                }
            } else if let Some(l) = linear(&key, &empty_path) {
                witness.insert(format!("{mp}[{}]", canon(&l)), val);
            }
        }

        let mut vals_set: BTreeSet<i64> = BTreeSet::new();
        for x in &parts {
            if let Some(&v) = w.get(x) {
                vals_set.insert(v);
            }
        }
        for (t, &v) in &ord_val {
            if !t.starts_with("k:") && !t.contains('#') {
                vals_set.insert(v);
            }
        }
        let elem: HashMap<i64, usize> = vals_set
            .iter()
            .enumerate()
            .map(|(i, &v)| (v, i))
            .collect();
        let mut diagram = Diagram {
            elements: vals_set.len(),
            ..Diagram::default()
        };
        for x in parts.iter().chain(ord_scalars.iter()) {
            if let Some(&v) = w.get(x) {
                if let Some(&ei) = elem.get(&v) {
                    diagram.parts.insert(x.clone(), ei);
                }
            }
        }
        for f in &fin_vals {
            if let Some(s) = f.id.strip_prefix("s:") {
                diagram
                    .scalars
                    .insert(s.to_string(), w.get(s).copied().unwrap_or(0));
            }
        }
        for (mp, cs) in &cells2 {
            let mut seen_at: HashSet<Vec<usize>> = HashSet::new();
            let mut out_cells = Vec::new();
            for (cid, ps) in cs {
                let at: Vec<usize> = ps
                    .iter()
                    .map(|x| elem.get(&w.get(x).copied().unwrap_or(0)).copied().unwrap_or(0))
                    .collect();
                if seen_at.insert(at.clone()) {
                    let raw_v = cell_val.get(cid).copied().unwrap_or(0);
                    let value = if ord_maps.contains(mp) {
                        elem.get(&raw_v).map(|&i| i as i64).unwrap_or(raw_v)
                    } else {
                        raw_v
                    };
                    out_cells.push(DiagramCell { at, value });
                }
            }
            out_cells.sort_by(|a, b| a.at.cmp(&b.at));
            diagram.cells.insert(mp.clone(), out_cells);
        }
        for (f, n, a) in &fn_parts {
            let entry = diagram.fns.entry(f.clone()).or_default();
            let ax = elem.get(&w.get(a).copied().unwrap_or(0)).copied().unwrap_or(0);
            let nx = elem.get(&w.get(n).copied().unwrap_or(0)).copied().unwrap_or(0);
            if !entry.iter().any(|&(k, _)| k == ax) {
                entry.push((ax, nx));
            }
        }
        for tbl in diagram.fns.values_mut() {
            tbl.sort_by_key(|&(k, _)| k);
        }

        EprDecision::Sat { witness, diagram }
    };

    let mut model = match solve_with_trans(&mut enc, budget) {
        Ok(m) => m,
        Err(d) => return *d,
    };
    let mut done = finish_model(&model, None, &enc);

    // DPLL(T) theory refinement loop if opaque linear theory rows exist
    for _round in 0..256 {
        if theory.is_empty() || !matches!(done, EprDecision::Unknown { .. }) || budget.exhausted() {
            break;
        }
        let mut rows: Vec<Constraint> = Vec::new();
        let mut lits_of: Vec<Vec<i32>> = Vec::new();
        let mut push_row = |lin: Lin, ls: Vec<i32>| {
            rows.push(Constraint::new(lin, ""));
            lits_of.push(ls);
        };
        let t_lin = |t: &str| -> Lin {
            if let Some(rest) = t.strip_prefix("k:") {
                Lin::k(rest.parse::<i64>().unwrap_or(0))
            } else {
                Lin::v(t.to_string())
            }
        };
        let groups = groups_of(&model, &enc.ids);
        for t in &os {
            if !t.starts_with("k:") {
                push_row(Lin::v(t.clone()).scale(-1), Vec::new());
            }
        }
        for (gi, g) in groups.iter().enumerate() {
            for t in &g[1..] {
                let l1 = enc.ids[&format!("le {t} {}", g[0])];
                let l2 = enc.ids[&format!("le {} {t}", g[0])];
                push_row(t_lin(t).sub(&t_lin(&g[0])), vec![l1]);
                push_row(t_lin(&g[0]).sub(&t_lin(t)), vec![l2]);
            }
            if let Some(h) = groups.get(gi + 1) {
                let l = enc.ids[&format!("le {} {}", h[0], g[0])];
                push_row(t_lin(&g[0]).add(&Lin::k(1)).sub(&t_lin(&h[0])), vec![-l]);
            }
        }
        for sc in &succs {
            if model.get(sc.s as usize).copied().unwrap_or(false) {
                push_row(
                    t_lin(&sc.hi).sub(&t_lin(&sc.lo).add(&Lin::k(1))),
                    vec![sc.s],
                );
            }
        }
        for tr in &theory {
            let holds = model.get(tr.x as usize).copied().unwrap_or(false);
            match tr.op {
                2 => {
                    if holds {
                        push_row(tr.d.clone(), vec![tr.x]);
                        push_row(tr.d.scale(-1), vec![tr.x]);
                    }
                }
                0 => {
                    if holds {
                        push_row(tr.d.add(&Lin::k(1)), vec![tr.x]);
                    } else {
                        push_row(tr.d.scale(-1), vec![-tr.x]);
                    }
                }
                _ => {
                    if holds {
                        push_row(tr.d.clone(), vec![tr.x]);
                    } else {
                        push_row(tr.d.scale(-1).add(&Lin::k(1)), vec![-tr.x]);
                    }
                }
            }
        }

        let mut sx = Simplex::new(true);
        let lp_res = match sx.load(&rows) {
            SimplexVerdict::Sat => sx.check(5_000),
            other => other,
        };
        let lemma_from = |r: SolverVerdict, ls: &[Vec<i32>]| -> Option<Vec<i32>> {
            let SolverVerdict::Refuted { steps } = r else {
                return None;
            };
            let mut used = BTreeSet::new();
            for s in steps {
                if let gdp_wired_ir::Step::Input { index } = s {
                    for &l in &ls[index] {
                        used.insert(-l);
                    }
                }
            }
            (!used.is_empty()).then(|| used.into_iter().collect())
        };

        let mut learned: Option<Vec<i32>> = None;
        if let SimplexVerdict::Conflict { rows: c_rows } = lp_res {
            let sub_rows: Vec<Constraint> = c_rows.iter().map(|&i| rows[i].clone()).collect();
            let sub_lits: Vec<Vec<i32>> = c_rows.iter().map(|&i| lits_of[i].clone()).collect();
            learned = lemma_from(solve(&sub_rows, true, budget), &sub_lits);
        }
        if learned.is_none() {
            match solve(&rows, true, budget) {
                SolverVerdict::Sat { witness, .. } => {
                    let mut tv = HashMap::new();
                    for t in &os {
                        let v = if let Some(c) = parse_k(t) {
                            c
                        } else {
                            witness.get(t).copied().unwrap_or(0)
                        };
                        tv.insert(t.clone(), v);
                    }
                    done = finish_model(&model, Some(&tv), &enc);
                    break;
                }
                refuted @ SolverVerdict::Refuted { .. } => {
                    learned = lemma_from(refuted, &lits_of);
                }
                SolverVerdict::Unknown { .. } => break,
            }
        }
        if let Some(lem) = learned {
            enc.solver.add_clause(&lem, -1);
            model = match solve_with_trans(&mut enc, budget) {
                Ok(m) => m,
                Err(d) => return *d,
            };
            done = finish_model(&model, None, &enc);
        } else {
            break;
        }
    }

    done
}

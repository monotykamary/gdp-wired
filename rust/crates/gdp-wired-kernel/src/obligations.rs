//! Machine scoping, symbolic run algebra, and proof obligation builders
//! (1:1 port of `kernel/kernel.ts` lines 801-1925).

use crate::counts_ghost::{counts_scope, state_counts};
use crate::kernel::{Path, check, key_parts};
use crate::word_division::{
    has_word_division_fold, has_word_division_instances, has_word_division_law,
    has_word_division_machine, has_word_division_progress, has_word_division_step_law,
    parse_word_division_name, word_division_args, word_division_facts,
};
use gdp_wired_ir::{
    BigInt, C, E, Fairness, Fold, Goal, Instances, KInduction, Law, LawsProof, Liveness, Loop,
    Machine, MapUpdate, Progress, Recur, SAFE_MAX, StepDef, StepLaw, StepProof, StepWhen, Tree,
};
use indexmap::{IndexMap, IndexSet};
use serde::{Deserialize, Serialize};
use std::collections::HashSet;
use std::fmt;
use std::sync::Arc;

/// Kernel `0 <= 0` truth constant (matches `kernel.ts`'s `trueC` / `TRUE_C`).
pub fn kernel_true_c() -> C {
    C::le(E::konst(0), E::konst(0))
}

/// Kernel `0 < 0` falsity constant (matches `kernel.ts`'s `falseC`).
pub fn kernel_false_c() -> C {
    C::lt(E::konst(0), E::konst(0))
}

// --- Naturality checks ---------------------------------------------------------------------------

/// Every constant and factor is a natural integer and every projection index is 0 or 1.
pub fn natural(e: &E) -> bool {
    match e {
        E::Var { .. } | E::Const { .. } => true,
        E::Mul { a, .. } => natural(a),
        E::Prod { a, b }
        | E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Tup { a, b } => natural(a) && natural(b),
        E::If { c, then, els } => natural_c(c) && natural(then) && natural(els),
        E::Get { key, .. } => natural(key),
        E::Proj { k, a } => (*k == 0 || *k == 1) && natural(a),
    }
}

pub fn natural_c(c: &C) -> bool {
    match c {
        C::Flag { .. } => true,
        C::All { c, .. } => natural_c(c),
        C::Not { x } => natural_c(x),
        C::And { xs } | C::Or { xs } => xs.iter().all(natural_c),
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => natural(a) && natural(b),
    }
}

// --- Substitutions -------------------------------------------------------------------------------

/// Callable map substitution (`key -> E`).
#[derive(Clone)]
pub struct MapSubst(pub Arc<dyn Fn(E) -> E + Send + Sync>);

impl MapSubst {
    pub fn new<F>(f: F) -> Self
    where
        F: Fn(E) -> E + Send + Sync + 'static,
    {
        Self(Arc::new(f))
    }

    pub fn const_val(c: u64) -> Self {
        Self::new(move |_| E::konst(c))
    }

    pub fn rename(name: String) -> Self {
        Self::new(move |key| E::get(name.clone(), key))
    }

    pub fn apply(&self, key: E) -> E {
        (self.0)(key)
    }
}

impl fmt::Debug for MapSubst {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("MapSubst(<fn>)")
    }
}

/// Simultaneous substitution for variables, map reads, and flags.
#[derive(Clone, Default, Debug)]
pub struct Subst {
    pub vars: IndexMap<String, E>,
    pub maps: IndexMap<String, MapSubst>,
    pub flags: IndexMap<String, C>,
}

impl Subst {
    pub fn empty() -> Self {
        Self::default()
    }

    pub fn vars_only(vars: IndexMap<String, E>) -> Self {
        Self {
            vars,
            maps: IndexMap::new(),
            flags: IndexMap::new(),
        }
    }
}

pub fn bound_of(c: &C) -> Vec<String> {
    c.bound_keys()
}

pub fn witnesses_of(f: &str, q: &C) -> Vec<String> {
    bound_of(q)
        .into_iter()
        .enumerate()
        .map(|(i, _)| {
            if i == 0 {
                format!("w?{f}")
            } else {
                format!("w{}?{f}", i + 1)
            }
        })
        .collect()
}

pub fn try_subst_e(e: &E, s: &Subst) -> Result<E, String> {
    match e {
        E::Var { name } => Ok(s.vars.get(name).cloned().unwrap_or_else(|| e.clone())),
        E::Const { .. } => Ok(e.clone()),
        E::Mul { k, a } => Ok(E::mul(*k, try_subst_e(a, s)?)),
        E::Proj { k, a } => Ok(E::Proj {
            k: *k,
            a: Box::new(try_subst_e(a, s)?),
        }),
        E::If { c, then, els } => Ok(E::ite(
            try_subst_c(c, s)?,
            try_subst_e(then, s)?,
            try_subst_e(els, s)?,
        )),
        E::Get { map, key } => {
            let k = try_subst_e(key, s)?;
            if let Some(f) = s.maps.get(map) {
                Ok(f.apply(k))
            } else {
                Ok(E::get(map.clone(), k))
            }
        }
        E::Add { a, b } => Ok(E::add(try_subst_e(a, s)?, try_subst_e(b, s)?)),
        E::Sub { a, b } => Ok(E::sub(try_subst_e(a, s)?, try_subst_e(b, s)?)),
        E::Min { a, b } => Ok(E::min(try_subst_e(a, s)?, try_subst_e(b, s)?)),
        E::Max { a, b } => Ok(E::max(try_subst_e(a, s)?, try_subst_e(b, s)?)),
        E::Prod { a, b } => Ok(E::prod(try_subst_e(a, s)?, try_subst_e(b, s)?)),
        E::Tup { a, b } => Ok(E::tup(try_subst_e(a, s)?, try_subst_e(b, s)?)),
    }
}

pub fn try_subst_c(c: &C, s: &Subst) -> Result<C, String> {
    match c {
        C::Flag { name } => s
            .flags
            .get(name)
            .cloned()
            .ok_or_else(|| format!("unknown flag {name}")),
        C::Not { x } => Ok(C::not(try_subst_c(x, s)?)),
        C::All {
            key,
            keys,
            c: body,
            witness,
            finite,
        } => {
            let bound = bound_of(c);
            let mut inner_vars = IndexMap::new();
            for (k, v) in &s.vars {
                if !bound.iter().any(|b| b == k) {
                    inner_vars.insert(k.clone(), v.clone());
                }
            }
            let inner = Subst {
                vars: inner_vars,
                maps: s.maps.clone(),
                flags: s.flags.clone(),
            };
            Ok(C::All {
                key: key.clone(),
                keys: keys.clone(),
                c: Box::new(try_subst_c(body, &inner)?),
                witness: witness.clone(),
                finite: finite.clone(),
            })
        }
        C::And { xs } => {
            let mut out = Vec::with_capacity(xs.len());
            for y in xs {
                out.push(try_subst_c(y, s)?);
            }
            Ok(C::and(out))
        }
        C::Or { xs } => {
            let mut out = Vec::with_capacity(xs.len());
            for y in xs {
                out.push(try_subst_c(y, s)?);
            }
            Ok(C::or(out))
        }
        C::Lt { a, b } => Ok(C::lt(try_subst_e(a, s)?, try_subst_e(b, s)?)),
        C::Le { a, b } => Ok(C::le(try_subst_e(a, s)?, try_subst_e(b, s)?)),
        C::Eq { a, b } => Ok(C::eq(try_subst_e(a, s)?, try_subst_e(b, s)?)),
    }
}

pub fn subst_e(e: &E, s: &Subst) -> E {
    try_subst_e(e, s).expect("substitution encountered an unknown flag")
}

pub fn subst_c(c: &C, s: &Subst) -> C {
    try_subst_c(c, s).expect("substitution encountered an unknown flag")
}

// --- AST inspection helpers ----------------------------------------------------------------------

pub(crate) fn mentions_e(e: &E, names: &[String]) -> bool {
    match e {
        E::Var { name } => names.iter().any(|n| n == name),
        E::Const { .. } => false,
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => mentions_e(a, names) || mentions_e(b, names),
        E::Mul { a, .. } | E::Proj { a, .. } => mentions_e(a, names),
        E::If { c, then, els } => {
            mentions(c, names) || mentions_e(then, names) || mentions_e(els, names)
        }
        E::Get { key, .. } => mentions_e(key, names),
    }
}

pub(crate) fn mentions(c: &C, names: &[String]) -> bool {
    match c {
        C::Flag { name } => names.iter().any(|n| n == name),
        C::All { c, witness, .. } => {
            mentions(c, names) || witness.as_deref().is_some_and(|w| mentions_e(w, names))
        }
        C::Not { x } => mentions(x, names),
        C::And { xs } | C::Or { xs } => xs.iter().any(|y| mentions(y, names)),
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            mentions_e(a, names) || mentions_e(b, names)
        }
    }
}

pub(crate) fn reads_key_e(e: &E, key: &str) -> bool {
    match e {
        E::Var { name } => name == key,
        E::Const { .. } => false,
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => reads_key_e(a, key) || reads_key_e(b, key),
        E::Mul { a, .. } | E::Proj { a, .. } => reads_key_e(a, key),
        E::If { c, then, els } => {
            reads_key_c(c, key) || reads_key_e(then, key) || reads_key_e(els, key)
        }
        E::Get { key: k, .. } => reads_key_e(k, key),
    }
}

pub(crate) fn reads_key_c(c: &C, key: &str) -> bool {
    match c {
        C::Flag { .. } => false,
        C::All { c, witness, .. } => {
            reads_key_c(c, key) || witness.as_deref().is_some_and(|w| reads_key_e(w, key))
        }
        C::Not { x } => reads_key_c(x, key),
        C::And { xs } | C::Or { xs } => xs.iter().any(|y| reads_key_c(y, key)),
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            reads_key_e(a, key) || reads_key_e(b, key)
        }
    }
}

pub(crate) fn has_get_e(e: &E) -> bool {
    match e {
        E::Var { .. } | E::Const { .. } => false,
        E::Get { .. } => true,
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => has_get_e(a) || has_get_e(b),
        E::Mul { a, .. } | E::Proj { a, .. } => has_get_e(a),
        E::If { c, then, els } => has_get_c(c) || has_get_e(then) || has_get_e(els),
    }
}

pub(crate) fn has_get_c(c: &C) -> bool {
    match c {
        C::Flag { .. } => false,
        C::All { c, witness, .. } => {
            has_get_c(c) || witness.as_deref().is_some_and(has_get_e)
        }
        C::Not { x } => has_get_c(x),
        C::And { xs } | C::Or { xs } => xs.iter().any(has_get_c),
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => has_get_e(a) || has_get_e(b),
    }
}

pub(crate) fn has_flag_e(e: &E) -> bool {
    match e {
        E::Var { .. } | E::Const { .. } => false,
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => has_flag_e(a) || has_flag_e(b),
        E::Mul { a, .. } | E::Proj { a, .. } | E::Get { key: a, .. } => has_flag_e(a),
        E::If { c, then, els } => has_flag_c(c) || has_flag_e(then) || has_flag_e(els),
    }
}

pub(crate) fn has_flag_c(c: &C) -> bool {
    match c {
        C::Flag { .. } => true,
        C::All { c, witness, .. } => {
            has_flag_c(c) || witness.as_deref().is_some_and(has_flag_e)
        }
        C::Not { x } => has_flag_c(x),
        C::And { xs } | C::Or { xs } => xs.iter().any(has_flag_c),
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => has_flag_e(a) || has_flag_e(b),
    }
}

pub(crate) fn has_all_e(e: &E) -> bool {
    match e {
        E::Var { .. } | E::Const { .. } => false,
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => has_all_e(a) || has_all_e(b),
        E::Mul { a, .. } | E::Proj { a, .. } | E::Get { key: a, .. } => has_all_e(a),
        E::If { c, then, els } => has_all_c(c) || has_all_e(then) || has_all_e(els),
    }
}

pub(crate) fn has_all_c(c: &C) -> bool {
    match c {
        C::All { .. } => true,
        C::Flag { .. } => false,
        C::Not { x } => has_all_c(x),
        C::And { xs } | C::Or { xs } => xs.iter().any(has_all_c),
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => has_all_e(a) || has_all_e(b),
    }
}

fn reads_only_e(e: &E, names: &[String]) -> bool {
    match e {
        E::Var { name } => names.iter().any(|n| n == name),
        E::Const { .. } => true,
        E::Get { .. } => false,
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => reads_only_e(a, names) && reads_only_e(b, names),
        E::Mul { a, .. } | E::Proj { a, .. } => reads_only_e(a, names),
        E::If { c, then, els } => {
            reads_only_c(c, names) && reads_only_e(then, names) && reads_only_e(els, names)
        }
    }
}

fn reads_only_c(c: &C, names: &[String]) -> bool {
    match c {
        C::Flag { .. } => false,
        C::All { c, witness, .. } => {
            reads_only_c(c, names) && witness.as_deref().is_none_or(|w| reads_only_e(w, names))
        }
        C::Not { x } => reads_only_c(x, names),
        C::And { xs } | C::Or { xs } => xs.iter().all(|y| reads_only_c(y, names)),
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            reads_only_e(a, names) && reads_only_e(b, names)
        }
    }
}

fn about_params(c: &C, params: &[String]) -> bool {
    reads_only_c(c, params)
}

pub(crate) fn pre_of(params: &[String], pre: Option<&C>) -> Result<Vec<C>, String> {
    if let Some(p) = pre {
        if !(about_params(p, params) && natural_c(p)) {
            return Err("a precondition reads only the params".into());
        }
        Ok(vec![p.clone()])
    } else {
        Ok(Vec::new())
    }
}

#[derive(Default, Clone, Debug)]
pub(crate) struct Reads {
    pub vars: HashSet<String>,
    pub maps: HashSet<String>,
    pub flags: HashSet<String>,
}

pub(crate) fn reads_e(e: &E, out: &mut Reads) -> Result<(), String> {
    match e {
        E::Var { name } => {
            out.vars.insert(name.clone());
        }
        E::Const { .. } => {}
        E::Get { map, key } => {
            if let Some(builtin) = parse_word_division_name(map) {
                if word_division_args(key, builtin.width).is_none() {
                    return Err("invalid compact word-division argument tuple".into());
                }
            } else {
                out.maps.insert(map.clone());
            }
            reads_e(key, out)?;
        }
        E::Mul { a, .. } | E::Proj { a, .. } => reads_e(a, out)?,
        E::If { c, then, els } => {
            reads_c(c, out)?;
            reads_e(then, out)?;
            reads_e(els, out)?;
        }
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => {
            reads_e(a, out)?;
            reads_e(b, out)?;
        }
    }
    Ok(())
}

pub(crate) fn reads_c(c: &C, out: &mut Reads) -> Result<(), String> {
    match c {
        C::Flag { name } => {
            out.flags.insert(name.clone());
        }
        C::All { c: body, .. } => {
            let mut inner = Reads::default();
            reads_c(body, &mut inner)?;
            for key in bound_of(c) {
                inner.vars.remove(&key);
            }
            out.vars.extend(inner.vars);
            out.maps.extend(inner.maps);
            out.flags.extend(inner.flags);
        }
        C::Not { x } => reads_c(x, out)?,
        C::And { xs } | C::Or { xs } => {
            for y in xs {
                reads_c(y, out)?;
            }
        }
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            reads_e(a, out)?;
            reads_e(b, out)?;
        }
    }
    Ok(())
}

pub(crate) fn check_reads_in_scope(
    what: &str,
    r: &Reads,
    vars: &[String],
    maps: &[String],
    flags: &[String],
) -> Result<(), String> {
    for name in &r.vars {
        if !vars.iter().any(|v| v == name) {
            return Err(format!("{what} reads {name}, which it doesn't declare"));
        }
    }
    for map in &r.maps {
        if !maps.iter().any(|m| m == map) {
            return Err(format!("{what} reads the map {map}, which it doesn't declare"));
        }
    }
    for flag in &r.flags {
        if !flags.iter().any(|f| f == flag) {
            return Err(format!("{what} reads the flag {flag}, which it doesn't declare"));
        }
    }
    Ok(())
}

pub(crate) fn in_scope_es<'a>(
    what: &str,
    ts: impl IntoIterator<Item = &'a E>,
    vars: &[String],
    maps: &[String],
    flags: &[String],
) -> Result<(), String> {
    for t in ts {
        let mut r = Reads::default();
        reads_e(t, &mut r)?;
        check_reads_in_scope(what, &r, vars, maps, flags)?;
    }
    Ok(())
}

pub(crate) fn in_scope_cs<'a>(
    what: &str,
    ts: impl IntoIterator<Item = &'a C>,
    vars: &[String],
    maps: &[String],
    flags: &[String],
) -> Result<(), String> {
    for t in ts {
        let mut r = Reads::default();
        reads_c(t, &mut r)?;
        check_reads_in_scope(what, &r, vars, maps, flags)?;
    }
    Ok(())
}

pub(crate) fn plain_name(what: &str, name: &str) -> Result<(), String> {
    if name == "1"
        || name.chars().any(|ch| {
            matches!(
                ch,
                '*' | '[' | ']' | ',' | ':' | '#' | '?' | '~' | '\'' | '⟦' | '⟧' | '⟨' | '⟩' | '|'
            )
        })
    {
        return Err(format!(
            "{what}: the name {name} is reserved (1, or * [ ] , : # ? ~ ' ⟦ ⟧ ⟨ ⟩ |)"
        ));
    }
    Ok(())
}

pub(crate) fn distinct(what: &str, names: &[String]) -> Result<(), String> {
    let mut seen = HashSet::new();
    for name in names {
        if !seen.insert(name.as_str()) {
            return Err(format!("{what} declares {name} twice"));
        }
    }
    Ok(())
}

pub(crate) fn unquantified_e(what: &str, e: &E) -> Result<(), String> {
    if has_all_e(e) {
        return Err(format!(
            "{what}: a condition at every key is a flag of its own (flags: {{name: all(...)}})"
        ));
    }
    Ok(())
}

pub(crate) fn unquantified_c(what: &str, c: &C) -> Result<(), String> {
    if has_all_c(c) {
        return Err(format!(
            "{what}: a condition at every key is a flag of its own (flags: {{name: all(...)}})"
        ));
    }
    Ok(())
}

// --- Symbolic run algebra ------------------------------------------------------------------------

#[derive(Clone)]
pub(crate) struct Run {
    pub hyps: Vec<C>,
    pub at: Subst,
}

pub(crate) struct Update {
    pub vars: IndexMap<String, E>,
    pub maps: IndexMap<String, MapUpdate>,
}

pub(crate) fn run_from(at: Subst) -> Run {
    Run {
        hyps: Vec::new(),
        at,
    }
}

pub(crate) fn run_holds(r: Run, cs: &[C]) -> Result<Run, String> {
    let mut hyps = r.hyps;
    for c in cs {
        hyps.push(try_subst_c(c, &r.at)?);
    }
    Ok(Run { hyps, at: r.at })
}

pub(crate) fn run_reading(
    r: Run,
    vars: IndexMap<String, E>,
    maps: IndexMap<String, String>,
) -> Run {
    let mut new_vars = r.at.vars;
    for (k, v) in vars {
        new_vars.insert(k, v);
    }
    let mut new_maps = r.at.maps;
    for (map, name) in maps {
        new_maps.insert(map, MapSubst::rename(name));
    }
    Run {
        hyps: r.hyps,
        at: Subst {
            vars: new_vars,
            maps: new_maps,
            flags: r.at.flags,
        },
    }
}

pub(crate) fn run_step(r: Run, u: &Update) -> Result<Run, String> {
    let at = r.at;
    let mut new_vars = at.vars.clone();
    for (n, e) in &u.vars {
        new_vars.insert(n.clone(), try_subst_e(e, &at)?);
    }
    let mut new_maps = at.maps.clone();
    for (map, w) in &u.maps {
        let subst_fn = match w {
            MapUpdate::Each { each, value } => {
                let at_clone = at.clone();
                let each_name = each.clone();
                let val_clone = value.clone();
                MapSubst::new(move |key: E| {
                    let mut s = at_clone.clone();
                    s.vars.insert(each_name.clone(), key);
                    subst_e(&val_clone, &s)
                })
            }
            MapUpdate::Point { key: wk, value: wv } => {
                let wk_at = try_subst_e(wk, &at)?;
                let wv_at = try_subst_e(wv, &at)?;
                let prev_map = at.maps.get(map).cloned();
                let map_name = map.clone();
                MapSubst::new(move |key: E| {
                    let prev_val = match &prev_map {
                        Some(f) => f.apply(key.clone()),
                        None => E::get(map_name.clone(), key.clone()),
                    };
                    E::ite(C::eq(key, wk_at.clone()), wv_at.clone(), prev_val)
                })
            }
        };
        new_maps.insert(map.clone(), subst_fn);
    }
    Ok(Run {
        hyps: r.hyps,
        at: Subst {
            vars: new_vars,
            maps: new_maps,
            flags: at.flags,
        },
    })
}

pub fn state_name(n: &str, j: usize) -> String {
    format!("{n}~{j}")
}

fn name_state(r: Run, state: &[String], j: usize) -> Run {
    let mut hyps = r.hyps;
    let mut new_vars = r.at.vars;
    for n in state {
        let sn = state_name(n, j);
        let cur = new_vars
            .get(n)
            .cloned()
            .unwrap_or_else(|| E::var(n.clone()));
        hyps.push(C::eq(E::var(sn.clone()), cur));
        new_vars.insert(n.clone(), E::var(sn));
    }
    Run {
        hyps,
        at: Subst {
            vars: new_vars,
            maps: r.at.maps,
            flags: r.at.flags,
        },
    }
}

pub(crate) fn at_end(r: &Run, c: &C) -> Result<C, String> {
    try_subst_c(c, &r.at)
}

fn across(
    r: &Run,
    c: &C,
    state: &[String],
    maps: &[String],
    first_inputs: &IndexMap<String, E>,
    first_flags: &IndexMap<String, C>,
) -> Result<C, String> {
    let mut vars = first_inputs.clone();
    for n in state {
        let val = r
            .at
            .vars
            .get(n)
            .cloned()
            .unwrap_or_else(|| E::var(n.clone()));
        vars.insert(format!("{n}'"), val);
    }
    let mut map_substs = IndexMap::new();
    for map in maps {
        let prev = r.at.maps.get(map).cloned();
        let map_name = map.clone();
        map_substs.insert(
            format!("{map}'"),
            MapSubst::new(move |key: E| match &prev {
                Some(f) => f.apply(key),
                None => E::get(map_name.clone(), key),
            }),
        );
    }
    try_subst_c(
        c,
        &Subst {
            vars,
            maps: map_substs,
            flags: first_flags.clone(),
        },
    )
}

fn division_arithmetic_e(e: &E) -> bool {
    match e {
        E::Get { map, key } => {
            if parse_word_division_name(map).is_some() {
                return false;
            }
            division_arithmetic_e(key)
        }
        E::Prod { .. } | E::Add { .. } | E::Sub { .. } | E::Mul { .. } => true,
        E::Var { .. } | E::Const { .. } => false,
        E::Min { a, b } | E::Max { a, b } | E::Tup { a, b } => {
            division_arithmetic_e(a) || division_arithmetic_e(b)
        }
        E::Proj { a, .. } => division_arithmetic_e(a),
        E::If { c, then, els } => {
            division_arithmetic_c(c) || division_arithmetic_e(then) || division_arithmetic_e(els)
        }
    }
}

fn division_arithmetic_c(c: &C) -> bool {
    match c {
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            division_arithmetic_e(a) || division_arithmetic_e(b)
        }
        C::And { xs } | C::Or { xs } => xs.iter().any(division_arithmetic_c),
        C::Not { x } => division_arithmetic_c(x),
        C::Flag { .. } => false,
        C::All { c, witness, .. } => {
            division_arithmetic_c(c) || witness.as_deref().is_some_and(division_arithmetic_e)
        }
    }
}

pub(crate) fn make_goal(name: String, r: &Run, conclusion: C, check_word: bool) -> Goal {
    let mut hyps = r.hyps.clone();
    hyps.push(C::not(conclusion.clone()));
    if !check_word {
        return Goal {
            name,
            hyps,
            word_division: None,
        };
    }
    let facts = word_division_facts(&hyps);
    if facts.is_empty() {
        return Goal {
            name,
            hyps,
            word_division: None,
        };
    }
    let arithmetic = division_arithmetic_c(&conclusion);
    let theory: Vec<C> = facts
        .into_iter()
        .filter(|c| arithmetic || !division_arithmetic_c(c))
        .collect();
    let mut final_hyps = r.hyps.clone();
    final_hyps.extend(theory);
    final_hyps.push(C::not(conclusion));
    Goal {
        name,
        hyps: final_hyps,
        word_division: Some(true),
    }
}

pub(crate) fn flags_of(m: &Machine) -> Result<IndexMap<String, C>, String> {
    let mut out: IndexMap<String, C> = IndexMap::new();
    if let Some(flags) = &m.step.flags {
        for (f, c) in flags {
            let val = if matches!(c, C::All { .. }) {
                C::eq(E::var(format!("?{f}")), E::konst(1))
            } else {
                try_subst_c(
                    c,
                    &Subst {
                        vars: IndexMap::new(),
                        maps: IndexMap::new(),
                        flags: out.clone(),
                    },
                )?
            };
            out.insert(f.clone(), val);
        }
    }
    Ok(out)
}

pub(crate) fn quantified(m: &Machine) -> Vec<(&String, &C)> {
    m.step
        .flags
        .as_ref()
        .map(|fs| {
            fs.iter()
                .filter(|(_, c)| matches!(c, C::All { .. }))
                .collect()
        })
        .unwrap_or_default()
}

fn crossing(c: &C, keys: &[String]) -> bool {
    match c {
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            if let (E::Var { name: na }, E::Var { name: nb }) = (a.as_ref(), b.as_ref()) {
                na != nb && keys.iter().any(|k| k == na) && keys.iter().any(|k| k == nb)
            } else {
                false
            }
        }
        _ => false,
    }
}

/// Replaces plain comparisons between distinct bound keys with `0 <= 0`.
pub fn cross_free(c: &C, keys: &[String]) -> C {
    fn cf_e(t: &E, keys: &[String]) -> E {
        match t {
            E::If { c, then, els } => E::ite(
                cross_free(c, keys),
                cf_e(then, keys),
                cf_e(els, keys),
            ),
            E::Get { map, key } => E::get(map.clone(), cf_e(key, keys)),
            E::Mul { k, a } => E::mul(*k, cf_e(a, keys)),
            E::Proj { k, a } => E::Proj {
                k: *k,
                a: Box::new(cf_e(a, keys)),
            },
            E::Add { a, b } => E::add(cf_e(a, keys), cf_e(b, keys)),
            E::Sub { a, b } => E::sub(cf_e(a, keys), cf_e(b, keys)),
            E::Min { a, b } => E::min(cf_e(a, keys), cf_e(b, keys)),
            E::Max { a, b } => E::max(cf_e(a, keys), cf_e(b, keys)),
            E::Prod { a, b } => E::prod(cf_e(a, keys), cf_e(b, keys)),
            E::Tup { a, b } => E::tup(cf_e(a, keys), cf_e(b, keys)),
            E::Var { .. } | E::Const { .. } => t.clone(),
        }
    }

    if crossing(c, keys) {
        return kernel_true_c();
    }
    match c {
        C::Not { x } => C::not(cross_free(x, keys)),
        C::And { xs } => C::and(xs.iter().map(|y| cross_free(y, keys)).collect()),
        C::Or { xs } => C::or(xs.iter().map(|y| cross_free(y, keys)).collect()),
        C::All {
            key,
            keys: ks,
            c: body,
            witness,
            finite,
        } => C::All {
            key: key.clone(),
            keys: ks.clone(),
            c: Box::new(cross_free(body, keys)),
            witness: witness.clone(),
            finite: finite.clone(),
        },
        C::Flag { .. } => c.clone(),
        C::Lt { a, b } => C::lt(cf_e(a, keys), cf_e(b, keys)),
        C::Le { a, b } => C::le(cf_e(a, keys), cf_e(b, keys)),
        C::Eq { a, b } => C::eq(cf_e(a, keys), cf_e(b, keys)),
    }
}

pub(crate) fn update_of(m: &Machine) -> Result<Update, String> {
    let flags_sub = Subst {
        vars: IndexMap::new(),
        maps: IndexMap::new(),
        flags: flags_of(m)?,
    };
    let mut vars = IndexMap::new();
    if let Some(st) = &m.step.state {
        for (n, e) in st {
            vars.insert(n.clone(), try_subst_e(e, &flags_sub)?);
        }
    }
    let mut maps = IndexMap::new();
    if let Some(ms) = &m.step.maps {
        for (map, w) in ms {
            let mw = match w {
                MapUpdate::Each { each, value } => MapUpdate::Each {
                    each: each.clone(),
                    value: try_subst_e(value, &flags_sub)?,
                },
                MapUpdate::Point { key, value } => MapUpdate::Point {
                    key: try_subst_e(key, &flags_sub)?,
                    value: try_subst_e(value, &flags_sub)?,
                },
            };
            maps.insert(map.clone(), mw);
        }
    }
    Ok(Update { vars, maps })
}

pub(crate) fn inline_flags(m: &Machine, c: &C) -> Result<C, String> {
    try_subst_c(
        c,
        &Subst {
            vars: IndexMap::new(),
            maps: IndexMap::new(),
            flags: flags_of(m)?,
        },
    )
}

pub(crate) fn closing(m: &Machine, instances: &Instances) -> Result<Vec<C>, String> {
    let flags = flags_of(m)?;
    let mut out = Vec::new();
    for (f, q) in quantified(m) {
        let C::All { c: q_body, .. } = q else {
            continue;
        };
        let v = E::var(format!("?{f}"));
        let zero = E::konst(0);
        let one = E::konst(1);
        let names = bound_of(q);
        let n = names.len();
        let body = |keys: &[E]| -> Result<C, String> {
            let mut vars = IndexMap::new();
            for (name, val) in names.iter().zip(keys.iter()) {
                vars.insert(name.clone(), val.clone());
            }
            try_subst_c(
                q_body,
                &Subst {
                    vars,
                    maps: IndexMap::new(),
                    flags: flags.clone(),
                },
            )
        };
        out.push(C::le(v.clone(), one.clone()));
        let inst = instances
            .get(&format!("?{f}"))
            .map(|v| v.as_slice())
            .unwrap_or(&[]);
        for t in 0..(inst.len() / n) {
            out.push(C::or(vec![
                C::eq(v.clone(), zero.clone()),
                body(&inst[t * n..(t + 1) * n])?,
            ]));
        }
        let wits: Vec<E> = witnesses_of(f, q).into_iter().map(E::var).collect();
        out.push(C::or(vec![C::eq(v, one), C::not(body(&wits)?)]));
    }
    Ok(out)
}

fn later_names(m: &Machine, j: usize) -> (IndexMap<String, E>, IndexMap<String, String>) {
    let mut vars = IndexMap::new();
    for name in &m.inputs {
        vars.insert(name.clone(), E::var(format!("{name}@{j}")));
    }
    for (f, q) in quantified(m) {
        let qf = format!("?{f}");
        vars.insert(qf.clone(), E::var(format!("{qf}@{j}")));
        for w in witnesses_of(f, q) {
            vars.insert(w.clone(), E::var(format!("{w}@{j}")));
        }
    }
    let mut maps = IndexMap::new();
    if let Some(im) = &m.input_maps {
        for map in im {
            maps.insert(map.clone(), format!("{map}@{j}"));
        }
    }
    (vars, maps)
}

/// Laws assumed at the current frame: plain laws as-is, universal laws instantiated at `instances`.
pub fn assumed(laws: &[Law], instances: &Instances) -> Vec<C> {
    let mut out = Vec::new();
    for l in laws {
        let keys = instances
            .get(&l.name)
            .map(|v| v.as_slice())
            .unwrap_or(&[]);
        if let Some(extra) = &l.keys {
            if !extra.is_empty() {
                let Some(first) = &l.forall else {
                    continue;
                };
                let mut names = vec![first.clone()];
                names.extend(extra.iter().cloned());
                let n = names.len();
                for t in 0..(keys.len() / n) {
                    let mut vars = IndexMap::new();
                    for (i, name) in names.iter().enumerate() {
                        vars.insert(name.clone(), keys[t * n + i].clone());
                    }
                    out.push(subst_c(&l.holds, &Subst::vars_only(vars)));
                }
                continue;
            }
        }
        if let Some(forall) = &l.forall {
            for key in keys {
                let mut vars = IndexMap::new();
                vars.insert(forall.clone(), key.clone());
                out.push(subst_c(&l.holds, &Subst::vars_only(vars)));
            }
        } else {
            out.push(l.holds.clone());
        }
    }
    out
}

pub(crate) fn given(m: &Machine, mut r: Run, instances: &Instances) -> Run {
    if let Some(facts) = &m.facts {
        r.hyps.extend(assumed(facts, instances));
    }
    r
}

pub(crate) fn start_of(m: &Machine) -> Subst {
    let mut maps = IndexMap::new();
    if let Some(ms) = &m.maps {
        for (map, &c) in ms {
            maps.insert(map.clone(), MapSubst::const_val(c));
        }
    }
    Subst {
        vars: m.state.clone(),
        maps,
        flags: IndexMap::new(),
    }
}

// --- Scope, arities, tuple projections, finite bounds, key terms ---------------------------------

/// Validates every declaration, reserved name, scope, quantifier, map arity, finite bound, and count scope.
pub fn scope(m: &Machine, laws: &[Law]) -> Result<(), String> {
    let state: Vec<String> = m.state.keys().cloned().collect();
    let maps: Vec<String> = m
        .maps
        .as_ref()
        .map(|ms| ms.keys().cloned().collect())
        .unwrap_or_default();
    let flags: Vec<String> = m
        .step
        .flags
        .as_ref()
        .map(|fs| fs.keys().cloned().collect())
        .unwrap_or_default();
    let fns: Vec<String> = m
        .fns
        .as_ref()
        .map(|fs| fs.keys().cloned().collect())
        .unwrap_or_default();
    let counts: Vec<String> = m
        .counts
        .as_ref()
        .map(|cs| cs.keys().cloned().collect())
        .unwrap_or_default();
    let mut carried: Vec<String> = m.input_maps.clone().unwrap_or_default();
    carried.extend(counts.iter().cloned());

    let mut names: Vec<String> = Vec::new();
    names.extend(m.params.iter().cloned());
    names.extend(m.inputs.iter().cloned());
    names.extend(state.iter().cloned());

    for name in maps.iter().chain(carried.iter()).chain(fns.iter()) {
        if name.starts_with("worddiv$") {
            return Err("worddiv$ is reserved for compact integer-division helpers".into());
        }
    }
    let mut all_decl = Vec::new();
    all_decl.extend(names.iter().cloned());
    all_decl.extend(maps.iter().cloned());
    all_decl.extend(carried.iter().cloned());
    all_decl.extend(fns.iter().cloned());
    distinct(&m.name, &all_decl)?;

    for name in all_decl.iter().chain(flags.iter()) {
        plain_name(&m.name, name)?;
    }

    if let Some(st) = &m.step.state {
        for name in st.keys() {
            if !state.iter().any(|s| s == name) {
                return Err(format!(
                    "{}'s step sets {name}, which isn't in its state",
                    m.name
                ));
            }
        }
    }
    if let Some(ms) = &m.step.maps {
        for map in ms.keys() {
            if !maps.iter().any(|mp| mp == map) {
                return Err(format!(
                    "{}'s step writes the map {map}, which it doesn't declare",
                    m.name
                ));
            }
        }
    }

    let mut readable = Vec::new();
    readable.extend(maps.iter().cloned());
    readable.extend(carried.iter().cloned());
    readable.extend(fns.iter().cloned());

    let mut fns_and_counts = fns.clone();
    fns_and_counts.extend(counts.iter().cloned());

    let mut all_machine_names = names.clone();
    all_machine_names.extend(readable.iter().cloned());
    all_machine_names.extend(flags.iter().cloned());

    let bound_c = |what: &str, key: &str, t: &C, finite: bool| -> Result<(), String> {
        plain_name(what, key)?;
        if all_machine_names.iter().any(|n| n == key) {
            return Err(format!(
                "{what}: the key {key} is already a name of {}",
                m.name
            ));
        }
        if !finite {
            key_only_c(what, t, key, &fns_and_counts)?;
        }
        Ok(())
    };
    let bound_e = |what: &str, key: &str, t: &E, finite: bool| -> Result<(), String> {
        plain_name(what, key)?;
        if all_machine_names.iter().any(|n| n == key) {
            return Err(format!(
                "{what}: the key {key} is already a name of {}",
                m.name
            ));
        }
        if !finite {
            key_only_e(what, t, key, &fns_and_counts)?;
        }
        Ok(())
    };

    in_scope_es(
        &format!("{}'s start", m.name),
        m.state.values(),
        &m.params,
        &[],
        &[],
    )?;

    if let Some(step_flags) = &m.step.flags {
        for (i, (f, c)) in step_flags.iter().enumerate() {
            let what = format!("{}'s flag {f}", m.name);
            if let C::All { c: inner_c, .. } = c {
                let finite = finite_bound(c)?;
                let keys = bound_of(c);
                let body = cross_free(inner_c, &keys);
                if let Some(fin) = &finite {
                    in_scope_es(&format!("{what}'s finite size"), [fin], &m.params, &[], &[])?;
                }
                distinct(&what, &keys)?;
                for key in &keys {
                    bound_c(&what, key, &body, finite.is_some())?;
                    if finite.is_none() {
                        apart(&what, &body, key, &keys)?;
                    }
                }
                unquantified_c(&what, inner_c)?;
                let mut scope_vars = names.clone();
                scope_vars.extend(keys);
                in_scope_cs(&what, [inner_c.as_ref()], &scope_vars, &readable, &[])?;
            } else {
                unquantified_c(&what, c)?;
                in_scope_cs(&what, [c], &names, &readable, &flags[..i])?;
            }
        }
    }

    let arity = map_arities(m, laws)?;
    if let Some(step_maps) = &m.step.maps {
        for (map, w) in step_maps {
            let what = format!("{}'s write to {map}", m.name);
            match w {
                MapUpdate::Each { each, value } => {
                    let n = arity.get(map).copied().unwrap_or(1);
                    if n > 1 {
                        let t = each_parts(each, value, n);
                        plain_name(&what, each)?;
                        if reads_key_e(&t.value, each) {
                            return Err(format!(
                                "{what}: the key {each} is read as its {n} parts (or whole, as the key of a map of {n}), nothing else"
                            ));
                        }
                        let eq_zero = C::eq(t.value.clone(), E::konst(0));
                        let cf = cross_free(&eq_zero, &t.names);
                        for key in &t.names {
                            bound_e(&what, key, &t.value, false)?;
                            apart(&what, &cf, key, &t.names)?;
                        }
                        unquantified_e(&what, value)?;
                        let mut scope_vars = names.clone();
                        scope_vars.extend(t.names);
                        in_scope_es(&what, [&t.value], &scope_vars, &readable, &flags)?;
                    } else {
                        bound_e(&what, each, value, false)?;
                        unquantified_e(&what, value)?;
                        let mut scope_vars = names.clone();
                        scope_vars.push(each.clone());
                        in_scope_es(&what, [value], &scope_vars, &readable, &flags)?;
                    }
                }
                MapUpdate::Point { key, value } => {
                    unquantified_e(&what, key)?;
                    unquantified_e(&what, value)?;
                    in_scope_es(&what, [key, value], &names, &readable, &flags)?;
                }
            }
        }
    }

    if let Some(st) = &m.step.state {
        for e in st.values() {
            unquantified_e(&format!("{}'s step", m.name), e)?;
        }
        in_scope_es(
            &format!("{}'s step", m.name),
            st.values(),
            &names,
            &readable,
            &flags,
        )?;
    }
    if let Some(assume) = &m.assume {
        unquantified_c(&format!("{}'s assumption", m.name), assume)?;
        in_scope_cs(
            &format!("{}'s assumption", m.name),
            [assume],
            &names,
            &readable,
            &flags,
        )?;
    }
    if let Some(pre) = &m.pre {
        in_scope_cs(&format!("{}'s precondition", m.name), [pre], &m.params, &[], &[])?;
    }

    let facts = m.facts.as_deref().unwrap_or(&[]);
    let law_and_fact_names: Vec<String> = laws
        .iter()
        .chain(facts.iter())
        .map(|l| l.name.clone())
        .collect();
    distinct(
        &format!("{}'s laws and facts", m.name),
        &law_and_fact_names,
    )?;

    let check_law_meta = |law: &Law, is_fact: bool| -> Result<(), String> {
        let what = if is_fact {
            format!("fact {}", law.name)
        } else {
            format!("law {}", law.name)
        };
        let mut keys = Vec::new();
        if let Some(f) = &law.forall {
            keys.push(f.clone());
        }
        if let Some(ks) = &law.keys {
            keys.extend(ks.iter().cloned());
        }
        for key in &keys {
            plain_name(&what, key)?;
            if all_decl.iter().any(|n| n == key) {
                return Err(format!(
                    "{what}'s key {key} is already a name of {}",
                    m.name
                ));
            }
        }
        if let Some(extra) = &law.keys {
            if !extra.is_empty() {
                let mut uniq = HashSet::new();
                let ok_first = law.forall.as_ref().is_some_and(|f| {
                    uniq.insert(f.as_str());
                    extra.iter().all(|k| uniq.insert(k.as_str()))
                });
                if !ok_first || uniq.len() != extra.len() + 1 {
                    return Err(format!(
                        "{what}: further keys come with a first, each a different name"
                    ));
                }
            }
        }
        if law.name.starts_with('?') {
            return Err(format!(
                "{what}: a name starting with ? is a flag's (its instances)"
            ));
        }
        if let Some(fin) = finite_law_bound(law)? {
            in_scope_es(&format!("{what}'s finite size"), [&fin], &m.params, &[], &[])?;
        }
        unquantified_c(&what, &law.holds)?;
        Ok(())
    };

    for law in laws {
        check_law_meta(law, false)?;
    }
    for fact in facts {
        check_law_meta(fact, true)?;
    }

    let keys_of = |l: &Law| -> Vec<String> {
        let mut ks = Vec::new();
        if let Some(f) = &l.forall {
            ks.push(f.clone());
        }
        if let Some(extra) = &l.keys {
            ks.extend(extra.iter().cloned());
        }
        ks
    };

    let mut law_maps = maps.clone();
    law_maps.extend(fns.iter().cloned());
    law_maps.extend(state_counts(m));

    for law in laws {
        let mut vars = m.params.clone();
        vars.extend(state.iter().cloned());
        vars.extend(keys_of(law));
        in_scope_cs(
            &format!("law {}", law.name),
            [&law.holds],
            &vars,
            &law_maps,
            &[],
        )?;
    }

    counts_scope(m, laws)?;

    for fact in facts {
        let mut vars = m.params.clone();
        vars.extend(keys_of(fact));
        in_scope_cs(
            &format!("fact {}", fact.name),
            [&fact.holds],
            &vars,
            &fns,
            &[],
        )?;
    }

    Ok(())
}

fn key_arity(key: &E) -> usize {
    key_parts(key, &Path::new())
        .map(|ps| ps.len())
        .unwrap_or_else(|| key.tuple_parts().len())
}

fn walk_gets_e<F: FnMut(&str, &E) -> Result<(), String>>(e: &E, f: &mut F) -> Result<(), String> {
    match e {
        E::Var { .. } | E::Const { .. } => Ok(()),
        E::Get { map, key } => {
            f(map, key)?;
            walk_gets_e(key, f)
        }
        E::Mul { a, .. } | E::Proj { a, .. } => walk_gets_e(a, f),
        E::If { c, then, els } => {
            walk_gets_c(c, f)?;
            walk_gets_e(then, f)?;
            walk_gets_e(els, f)
        }
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => {
            walk_gets_e(a, f)?;
            walk_gets_e(b, f)
        }
    }
}

fn walk_gets_c<F: FnMut(&str, &E) -> Result<(), String>>(c: &C, f: &mut F) -> Result<(), String> {
    match c {
        C::Flag { .. } => Ok(()),
        C::All { c, witness, .. } => {
            walk_gets_c(c, f)?;
            if let Some(w) = witness {
                walk_gets_e(w, f)?;
            }
            Ok(())
        }
        C::Not { x } => walk_gets_c(x, f),
        C::And { xs } | C::Or { xs } => {
            for x in xs {
                walk_gets_c(x, f)?;
            }
            Ok(())
        }
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            walk_gets_e(a, f)?;
            walk_gets_e(b, f)
        }
    }
}

/// Checks and returns every map's key tuple arity (1 for plain scalar keys).
pub fn map_arities(m: &Machine, laws: &[Law]) -> Result<IndexMap<String, usize>, String> {
    let mut out: IndexMap<String, usize> = IndexMap::new();
    let mut plain_only: HashSet<&str> = HashSet::new();
    if let Some(fns) = &m.fns {
        for k in fns.keys() {
            plain_only.insert(k.as_str());
        }
    }
    if let Some(counts) = &m.counts {
        for k in counts.keys() {
            plain_only.insert(k.as_str());
        }
    }
    if let Some(im) = &m.input_maps {
        for k in im {
            plain_only.insert(k.as_str());
        }
    }

    let m_name = &m.name;
    let mut note = |map: &str, key: &E| -> Result<(), String> {
        let n = key_arity(key);
        if let Some(&had) = out.get(map) {
            if had != n {
                return Err(format!(
                    "{m_name}: the map {map} is read at keys of {had} and of {n} parts"
                ));
            }
        }
        if n > 1 && plain_only.contains(map) {
            return Err(format!(
                "{m_name}: {map} is a function, a count or a carried map, read at plain keys only"
            ));
        }
        out.insert(map.to_string(), n);
        Ok(())
    };

    for e in m.state.values() {
        walk_gets_e(e, &mut note)?;
    }
    if let Some(fs) = &m.step.flags {
        for c in fs.values() {
            walk_gets_c(c, &mut note)?;
        }
    }
    if let Some(st) = &m.step.state {
        for e in st.values() {
            walk_gets_e(e, &mut note)?;
        }
    }
    if let Some(ms) = &m.step.maps {
        for w in ms.values() {
            match w {
                MapUpdate::Point { key, value } => {
                    walk_gets_e(key, &mut note)?;
                    walk_gets_e(value, &mut note)?;
                }
                MapUpdate::Each { value, .. } => walk_gets_e(value, &mut note)?,
            }
        }
    }
    if let Some(pre) = &m.pre {
        walk_gets_c(pre, &mut note)?;
    }
    if let Some(assume) = &m.assume {
        walk_gets_c(assume, &mut note)?;
    }
    if let Some(facts) = &m.facts {
        for f in facts {
            walk_gets_c(&f.holds, &mut note)?;
        }
    }
    if let Some(h) = &m.history {
        walk_gets_c(&h.keep, &mut note)?;
        for e in h.sums.values() {
            walk_gets_e(e, &mut note)?;
        }
        for e in h.queries.values() {
            walk_gets_e(e, &mut note)?;
        }
        if let Some(rels) = &h.relations {
            for r in rels {
                walk_gets_c(&r.when, &mut note)?;
                walk_gets_c(&r.holds, &mut note)?;
            }
        }
        if let Some(p) = &h.prune {
            walk_gets_e(&p.after, &mut note)?;
        }
    }
    if let Some(sums) = &m.sums {
        for s in sums.values() {
            walk_gets_e(&s.term, &mut note)?;
            if let Some(r) = &s.reset {
                walk_gets_c(r, &mut note)?;
            }
        }
    }
    if let Some(counts) = &m.counts {
        for c in counts.values() {
            walk_gets_e(&c.below, &mut note)?;
            walk_gets_e(&c.body, &mut note)?;
        }
    }
    if let Some(leasts) = &m.leasts {
        for l in leasts.values() {
            walk_gets_c(&l.filter, &mut note)?;
            for b in &l.by {
                walk_gets_e(&b.e, &mut note)?;
                if let Some(neg) = &b.neg {
                    walk_gets_e(neg, &mut note)?;
                }
            }
        }
    }
    for law in laws {
        walk_gets_c(&law.holds, &mut note)?;
    }
    if let Some(ms) = &m.step.maps {
        for (map, w) in ms {
            if let MapUpdate::Point { key, .. } = w {
                note(map, key)?;
            }
        }
    }
    Ok(out)
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EachParts {
    pub names: Vec<String>,
    pub value: E,
}

fn collect_flags_e(e: &E, out: &mut IndexMap<String, C>) {
    match e {
        E::Var { .. } | E::Const { .. } => {}
        E::Mul { a, .. } | E::Proj { a, .. } | E::Get { key: a, .. } => collect_flags_e(a, out),
        E::If { c, then, els } => {
            collect_flags_c(c, out);
            collect_flags_e(then, out);
            collect_flags_e(els, out);
        }
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => {
            collect_flags_e(a, out);
            collect_flags_e(b, out);
        }
    }
}

fn collect_flags_c(c: &C, out: &mut IndexMap<String, C>) {
    match c {
        C::Flag { name } => {
            out.insert(name.clone(), C::flag(name.clone()));
        }
        C::All { c, witness, .. } => {
            collect_flags_c(c, out);
            if let Some(w) = witness {
                collect_flags_e(w, out);
            }
        }
        C::Not { x } => collect_flags_c(x, out),
        C::And { xs } | C::Or { xs } => {
            for x in xs {
                collect_flags_c(x, out);
            }
        }
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            collect_flags_e(a, out);
            collect_flags_e(b, out);
        }
    }
}

/// Expands an `each` write on an `n`-part tuple map into `each$1 ... each$n` and reduces `proj(tup)`.
pub fn each_parts(each: &str, value: &E, n: usize) -> EachParts {
    let names: Vec<String> = (1..=n).map(|i| format!("{each}${i}")).collect();
    let mut flags = IndexMap::new();
    collect_flags_e(value, &mut flags);
    let mut vars = IndexMap::new();
    let tuple_expr = E::tuple(&names.iter().cloned().map(E::var).collect::<Vec<_>>());
    vars.insert(each.to_string(), tuple_expr);
    let at = subst_e(
        value,
        &Subst {
            vars,
            maps: IndexMap::new(),
            flags,
        },
    );
    EachParts {
        names,
        value: projected(&at),
    }
}

/// Reduces `proj(0, tup(a, b)) -> a` and `proj(1, tup(a, b)) -> b` throughout a term.
pub fn projected(e: &E) -> E {
    match e {
        E::Var { .. } | E::Const { .. } => e.clone(),
        E::Proj { k, a } => {
            let pa = projected(a);
            match pa {
                E::Tup { a: ta, b: tb } => {
                    if *k == 0 {
                        *ta
                    } else {
                        *tb
                    }
                }
                other => E::Proj {
                    k: *k,
                    a: Box::new(other),
                },
            }
        }
        E::Mul { k, a } => E::mul(*k, projected(a)),
        E::Get { map, key } => E::get(map.clone(), projected(key)),
        E::If { c, then, els } => E::ite(projected_c(c), projected(then), projected(els)),
        E::Add { a, b } => E::add(projected(a), projected(b)),
        E::Sub { a, b } => E::sub(projected(a), projected(b)),
        E::Min { a, b } => E::min(projected(a), projected(b)),
        E::Max { a, b } => E::max(projected(a), projected(b)),
        E::Prod { a, b } => E::prod(projected(a), projected(b)),
        E::Tup { a, b } => E::tup(projected(a), projected(b)),
    }
}

pub fn projected_c(c: &C) -> C {
    match c {
        C::Not { x } => C::not(projected_c(x)),
        C::And { xs } => C::and(xs.iter().map(projected_c).collect()),
        C::Or { xs } => C::or(xs.iter().map(projected_c).collect()),
        C::All {
            key,
            keys,
            c: body,
            witness,
            finite,
        } => C::All {
            key: key.clone(),
            keys: keys.clone(),
            c: Box::new(projected_c(body)),
            witness: witness.clone(),
            finite: finite.clone(),
        },
        C::Flag { .. } => c.clone(),
        C::Lt { a, b } => C::lt(projected(a), projected(b)),
        C::Le { a, b } => C::le(projected(a), projected(b)),
        C::Eq { a, b } => C::eq(projected(a), projected(b)),
    }
}

/// Validates and extracts the upper bound term from a `finite`-marked universal quantifier.
pub fn finite_bound(q: &C) -> Result<Option<E>, String> {
    let C::All {
        key,
        keys,
        c,
        finite,
        ..
    } = q
    else {
        return Err("expected a universal quantifier".into());
    };
    let Some(fin) = finite else {
        return Ok(None);
    };
    let bad = || {
        Err::<Option<E>, String>(
            "a finite quantifier requires one key and the exact guard k < size implies body".into(),
        )
    };
    if fin.is_empty() || keys.as_ref().is_some_and(|ks| !ks.is_empty()) {
        return bad();
    }
    let C::Or { xs } = c.as_ref() else {
        return bad();
    };
    if xs.len() != 2 {
        return bad();
    }
    let C::Not { x: guard } = &xs[0] else {
        return bad();
    };
    let C::Lt { a, b } = guard.as_ref() else {
        return bad();
    };
    let E::Var { name } = a.as_ref() else {
        return bad();
    };
    if name != key || reads_key_e(b, key) {
        return bad();
    }
    Ok(Some((**b).clone()))
}

pub fn finite_law_bound(law: &Law) -> Result<Option<E>, String> {
    if law.finite.is_none() {
        return Ok(None);
    }
    if law.forall.is_none()
        || law.some.as_ref().is_some_and(|s| !s.is_empty())
        || law.ex.is_some()
    {
        return Err(
            "a finite law requires one universal key and no existential witness metadata".into(),
        );
    }
    let q = C::All {
        key: law.forall.clone().unwrap(),
        keys: law.keys.clone(),
        c: Box::new(law.holds.clone()),
        witness: None,
        finite: law.finite.clone(),
    };
    finite_bound(&q)
}

/// Whether `e` is `key`, `key + offset`, `offset + key`, or `key - offset` (offset free of `key`).
pub fn key_term(e: &E, key: &str) -> bool {
    match e {
        E::Var { name } => name == key,
        E::Add { a, b } => {
            (matches!(a.as_ref(), E::Var { name } if name == key) && !reads_key_e(b, key))
                || (matches!(b.as_ref(), E::Var { name } if name == key) && !reads_key_e(a, key))
        }
        E::Sub { a, b } => {
            matches!(a.as_ref(), E::Var { name } if name == key) && !reads_key_e(b, key)
        }
        _ => false,
    }
}

fn tuple_sides(c: &C) -> Option<Vec<(E, E)>> {
    let C::Eq { a, b } = c else {
        return None;
    };
    if !matches!(a.as_ref(), E::Tup { .. }) || !matches!(b.as_ref(), E::Tup { .. }) {
        return None;
    }
    let as_p = a.tuple_parts();
    let bs_p = b.tuple_parts();
    if as_p.len() == bs_p.len() {
        Some(as_p.into_iter().zip(bs_p).collect())
    } else {
        None
    }
}

fn key_only_e(what: &str, u: &E, key: &str, fns: &[String]) -> Result<(), String> {
    let bad = || {
        Err::<(), String>(format!(
            "{what}: the key {key} is read only in a map's key or a comparison, alone or plus or less a term that doesn't read it"
        ))
    };
    match u {
        E::Var { name } => {
            if name == key {
                return bad();
            }
            Ok(())
        }
        E::Get { map, key: k } => {
            let is_fn = fns.iter().any(|f| f == map);
            if matches!(k.as_ref(), E::Tup { .. }) && !is_fn {
                for p in k.tuple_parts() {
                    if !key_term(&p, key) {
                        key_only_e(what, &p, key, fns)?;
                    }
                }
            } else if !(key_term(k, key) && !is_fn) {
                key_only_e(what, k, key, fns)?;
            }
            Ok(())
        }
        E::Const { .. } => Ok(()),
        E::Mul { a, .. } | E::Proj { a, .. } => key_only_e(what, a, key, fns),
        E::If { c, then, els } => {
            key_only_c(what, c, key, fns)?;
            key_only_e(what, then, key, fns)?;
            key_only_e(what, els, key, fns)
        }
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => {
            key_only_e(what, a, key, fns)?;
            key_only_e(what, b, key, fns)
        }
    }
}

fn key_only_c(what: &str, u: &C, key: &str, fns: &[String]) -> Result<(), String> {
    match u {
        C::Flag { .. } => Ok(()),
        C::Not { x } => key_only_c(what, x, key, fns),
        C::All { c, .. } => key_only_c(what, c, key, fns),
        C::And { xs } | C::Or { xs } => {
            for x in xs {
                key_only_c(what, x, key, fns)?;
            }
            Ok(())
        }
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            let side = |a: &E, b: &E| -> Result<(), String> {
                if key_term(a, key) && !reads_key_e(b, key) {
                    key_only_e(what, b, key, fns)
                } else if key_term(b, key) && !reads_key_e(a, key) {
                    key_only_e(what, a, key, fns)
                } else {
                    key_only_e(what, a, key, fns)?;
                    key_only_e(what, b, key, fns)
                }
            };
            if let Some(pairs) = tuple_sides(u) {
                for (pa, pb) in pairs {
                    side(&pa, &pb)?;
                }
                Ok(())
            } else {
                side(a, b)
            }
        }
    }
}

fn apart(what: &str, t: &C, key: &str, keys: &[String]) -> Result<(), String> {
    let others: Vec<&String> = keys.iter().filter(|k| k.as_str() != key).collect();
    let has_other = |e: &E| others.iter().any(|k| reads_key_e(e, k));
    let cmp_bad = |a: &E, b: &E| {
        (key_term(a, key) && (has_other(a) || has_other(b)))
            || (key_term(b, key) && (has_other(a) || has_other(b)))
    };
    let err = || {
        Err::<(), String>(format!(
            "{what}: the keys {} are each read on their own, and compared with one another only plainly (i < j, i <= j, i = j)",
            keys.join(", ")
        ))
    };

    fn walk_e(
        u: &E,
        key: &str,
        has_other: &dyn Fn(&E) -> bool,
        cmp_bad: &dyn Fn(&E, &E) -> bool,
        err: &dyn Fn() -> Result<(), String>,
    ) -> Result<(), String> {
        match u {
            E::Get { key: k, .. } => {
                let bad = if matches!(k.as_ref(), E::Tup { .. }) {
                    k.tuple_parts()
                        .iter()
                        .any(|p| key_term(p, key) && has_other(p))
                } else {
                    key_term(k, key) && has_other(k)
                };
                if bad {
                    return err();
                }
                walk_e(k, key, has_other, cmp_bad, err)
            }
            E::Var { .. } | E::Const { .. } => Ok(()),
            E::Mul { a, .. } | E::Proj { a, .. } => walk_e(a, key, has_other, cmp_bad, err),
            E::If { c, then, els } => {
                walk_c(c, key, has_other, cmp_bad, err)?;
                walk_e(then, key, has_other, cmp_bad, err)?;
                walk_e(els, key, has_other, cmp_bad, err)
            }
            E::Add { a, b }
            | E::Sub { a, b }
            | E::Min { a, b }
            | E::Max { a, b }
            | E::Prod { a, b }
            | E::Tup { a, b } => {
                walk_e(a, key, has_other, cmp_bad, err)?;
                walk_e(b, key, has_other, cmp_bad, err)
            }
        }
    }

    fn walk_c(
        u: &C,
        key: &str,
        has_other: &dyn Fn(&E) -> bool,
        cmp_bad: &dyn Fn(&E, &E) -> bool,
        err: &dyn Fn() -> Result<(), String>,
    ) -> Result<(), String> {
        match u {
            C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
                let bad = match tuple_sides(u) {
                    Some(pairs) => pairs.iter().any(|(pa, pb)| cmp_bad(pa, pb)),
                    None => cmp_bad(a, b),
                };
                if bad {
                    return err();
                }
                walk_e(a, key, has_other, cmp_bad, err)?;
                walk_e(b, key, has_other, cmp_bad, err)
            }
            C::Not { x } => walk_c(x, key, has_other, cmp_bad, err),
            C::All { c, witness, .. } => {
                walk_c(c, key, has_other, cmp_bad, err)?;
                if let Some(w) = witness {
                    walk_e(w, key, has_other, cmp_bad, err)?;
                }
                Ok(())
            }
            C::And { xs } | C::Or { xs } => {
                for x in xs {
                    walk_c(x, key, has_other, cmp_bad, err)?;
                }
                Ok(())
            }
            C::Flag { .. } => Ok(()),
        }
    }

    walk_c(t, key, &has_other, &cmp_bad, &err)
}

/// Whether `key` is read only directly as a map key (`M[key]`) in `e`.
pub fn plain_key_e(e: &E, key: &str) -> bool {
    match e {
        E::Var { name } => name != key,
        E::Get { key: k, .. } => {
            matches!(k.as_ref(), E::Var { name } if name == key) || plain_key_e(k, key)
        }
        E::Const { .. } => true,
        E::Mul { a, .. } | E::Proj { a, .. } => plain_key_e(a, key),
        E::If { c, then, els } => {
            plain_key(c, key) && plain_key_e(then, key) && plain_key_e(els, key)
        }
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => plain_key_e(a, key) && plain_key_e(b, key),
    }
}

/// Whether `key` is read only directly as a map key (`M[key]`) in `c`.
pub fn plain_key(c: &C, key: &str) -> bool {
    match c {
        C::Flag { .. } => true,
        C::Not { x } => plain_key(x, key),
        C::All { c, .. } => plain_key(c, key),
        C::And { xs } | C::Or { xs } => xs.iter().all(|y| plain_key(y, key)),
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            plain_key_e(a, key) && plain_key_e(b, key)
        }
    }
}

// --- Exact BigInt evaluator (for histories/sums/recur) -------------------------------------------

pub(crate) fn nat_e(e: &E, env: &IndexMap<String, BigInt>) -> Result<BigInt, String> {
    match e {
        E::Var { name } => Ok(env.get(name).cloned().unwrap_or_else(BigInt::zero)),
        E::Const { value } => Ok(BigInt::from(*value)),
        E::Add { a, b } => Ok(&nat_e(a, env)? + &nat_e(b, env)?),
        E::Sub { a, b } => {
            let d = &nat_e(a, env)? - &nat_e(b, env)?;
            Ok(if d.is_positive() { d } else { BigInt::zero() })
        }
        E::Mul { k, a } => Ok(&BigInt::from(*k) * &nat_e(a, env)?),
        E::Prod { a, b } => Ok(&nat_e(a, env)? * &nat_e(b, env)?),
        E::Min { a, b } => {
            let va = nat_e(a, env)?;
            let vb = nat_e(b, env)?;
            Ok(if va < vb { va } else { vb })
        }
        E::Max { a, b } => {
            let va = nat_e(a, env)?;
            let vb = nat_e(b, env)?;
            Ok(if va > vb { va } else { vb })
        }
        E::If { c, then, els } => {
            if nat_c(c, env)? {
                nat_e(then, env)
            } else {
                nat_e(els, env)
            }
        }
        E::Get { .. } => Ok(BigInt::zero()),
        E::Tup { .. } | E::Proj { .. } => Err("a loop's run is read over no tuple".into()),
    }
}

pub(crate) fn nat_c(c: &C, env: &IndexMap<String, BigInt>) -> Result<bool, String> {
    match c {
        C::Le { a, b } => Ok(nat_e(a, env)? <= nat_e(b, env)?),
        C::Lt { a, b } => Ok(nat_e(a, env)? < nat_e(b, env)?),
        C::Eq { a, b } => Ok(nat_e(a, env)? == nat_e(b, env)?),
        C::And { xs } => {
            for x in xs {
                if !nat_c(x, env)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        C::Or { xs } => {
            for x in xs {
                if nat_c(x, env)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        C::Not { x } => Ok(!nat_c(x, env)?),
        C::Flag { .. } | C::All { .. } => Err("a loop reads no flag".into()),
    }
}

// --- Histories -----------------------------------------------------------------------------------

fn homogeneous(e: &E, names: &[String]) -> bool {
    match e {
        E::Var { name } => names.iter().any(|n| n == name),
        E::Add { a, b } => homogeneous(a, names) && homogeneous(b, names),
        E::Mul { a, .. } => homogeneous(a, names),
        _ => false,
    }
}

/// Lowers a machine with a history into its plain machine and per-record / prune side goals.
pub fn history_machine(m: &Machine) -> Result<(Machine, Vec<Goal>), String> {
    let Some(h) = &m.history else {
        return Ok((m.clone(), Vec::new()));
    };
    let queries: Vec<String> = h.queries.keys().cloned().collect();
    let sums: Vec<String> = h.sums.keys().cloned().collect();
    let plain_inputs: Vec<String> = m
        .inputs
        .iter()
        .filter(|i| !queries.iter().any(|q| q == *i))
        .cloned()
        .collect();
    let fields: Vec<String> = h.record.iter().map(|f| format!("r.{f}")).collect();
    let mut taken: Vec<String> = Vec::new();
    taken.extend(m.params.iter().cloned());
    taken.extend(m.inputs.iter().cloned());
    taken.extend(m.state.keys().cloned());
    if let Some(st) = &m.step.state {
        taken.extend(st.keys().cloned());
    }

    let mut fields_params = fields.clone();
    fields_params.extend(m.params.iter().cloned());
    let mut fields_params_plain = fields_params.clone();
    fields_params_plain.extend(plain_inputs.iter().cloned());
    let mut params_plain = m.params.clone();
    params_plain.extend(plain_inputs.iter().cloned());
    let mut sums_queries = sums.clone();
    sums_queries.extend(queries.iter().cloned());

    let ok = taken
        .iter()
        .chain(sums.iter())
        .all(|name| !name.starts_with("r."))
        && queries.iter().all(|q| m.inputs.iter().any(|i| i == q))
        && h.record
            .iter()
            .all(|f| plain_inputs.iter().any(|i| i == f))
        && sums.iter().all(|s| !taken.iter().any(|t| t == s))
        && h.sums
            .values()
            .all(|g| natural(g) && reads_only_e(g, &fields_params))
        && h.queries
            .values()
            .all(|g| natural(g) && reads_only_e(g, &fields_params_plain))
        && natural_c(&h.keep)
        && h.relations.as_deref().unwrap_or(&[]).iter().all(|r| {
            natural_c(&r.when)
                && reads_only_c(&r.when, &params_plain)
                && matches!(&r.holds, C::Le { a, b } if homogeneous(a, &sums_queries) && homogeneous(b, &sums_queries))
        });

    if !ok {
        return Err("a history: sums read the record and params, queries also the request's other inputs, relations are homogeneous a <= b under a condition on the params and the request".into());
    }

    let mut keep_vars = m.params.clone();
    keep_vars.extend(m.inputs.iter().cloned());
    keep_vars.extend(m.state.keys().cloned());
    keep_vars.extend(sums.iter().cloned());
    let maps: Vec<String> = m
        .maps
        .as_ref()
        .map(|ms| ms.keys().cloned().collect())
        .unwrap_or_default();
    let flags: Vec<String> = m
        .step
        .flags
        .as_ref()
        .map(|fs| fs.keys().cloned().collect())
        .unwrap_or_default();
    in_scope_cs(
        &format!("{}'s keep", m.name),
        [&h.keep],
        &keep_vars,
        &maps,
        &flags,
    )?;

    if let Some(p) = &h.prune {
        if !(h.record.iter().any(|f| f == &p.order)
            && natural(&p.after)
            && reads_only_e(&p.after, &m.params))
        {
            return Err(
                "a history is pruned by a recorded input and a term over the params".into(),
            );
        }
    }

    let mut at_request_vars = IndexMap::new();
    for f in &h.record {
        at_request_vars.insert(format!("r.{f}"), E::var(f.clone()));
    }
    let at_request = Subst::vars_only(at_request_vars);

    let true_c = kernel_true_c();
    let rels = h.relations.as_deref().unwrap_or(&[]);
    let relations_cond = rels.iter().rev().fold(true_c.clone(), |acc, r| {
        C::and(vec![C::or(vec![C::not(r.when.clone()), r.holds.clone()]), acc])
    });

    let mut new_state = m.state.clone();
    for s in &sums {
        new_state.insert(s.clone(), E::konst(0));
    }
    let mut new_step_state = m.step.state.clone().unwrap_or_default();
    for s in &sums {
        let sum_e = h.sums.get(s).unwrap();
        let next = E::add(
            E::var(s.clone()),
            E::ite(
                h.keep.clone(),
                try_subst_e(sum_e, &at_request)?,
                E::konst(0),
            ),
        );
        new_step_state.insert(s.clone(), next);
    }

    let mut machine = m.clone();
    machine.history = None;
    machine.state = new_state;
    machine.step = StepDef {
        flags: m.step.flags.clone(),
        state: Some(new_step_state),
        maps: m.step.maps.clone(),
    };
    machine.assume = Some(C::and(vec![
        m.assume.clone().unwrap_or(true_c),
        relations_cond,
    ]));

    let mut per_record_vars = h.sums.clone();
    for (k, v) in &h.queries {
        per_record_vars.insert(k.clone(), v.clone());
    }
    let per_record = Subst::vars_only(per_record_vars);
    let pre = pre_of(&m.params, m.pre.as_ref())?;

    let mut goals = Vec::new();
    for (i, r) in rels.iter().enumerate() {
        let mut hyps = pre.clone();
        hyps.push(r.when.clone());
        hyps.push(C::not(try_subst_c(&r.holds, &per_record)?));
        goals.push(Goal::new(format!("relation {} @record", i + 1), hyps));
    }
    if let Some(p) = &h.prune {
        let gone = C::le(
            E::add(E::var(format!("r.{}", p.order)), p.after.clone()),
            E::var(p.order.clone()),
        );
        for (q, g) in &h.queries {
            let mut hyps = pre.clone();
            hyps.push(gone.clone());
            hyps.push(C::not(C::le(g.clone(), E::konst(0))));
            goals.push(Goal::new(format!("prune @query {q}"), hyps));
        }
    }

    Ok((machine, goals))
}

// --- Sums over a map's keys (Sums.lean) ----------------------------------------------------------

fn try_d_term(g: &dyn Fn(E) -> Result<E, String>, cs: &[E]) -> Result<E, String> {
    if cs.is_empty() {
        Ok(E::konst(0))
    } else {
        let c0 = cs[0].clone();
        let head = g(c0.clone())?;
        let tail = try_d_term(
            &move |t: E| {
                Ok(E::ite(
                    C::eq(t.clone(), c0.clone()),
                    E::konst(0),
                    g(t)?,
                ))
            },
            &cs[1..],
        )?;
        Ok(E::add(head, tail))
    }
}

fn sum_term_ok(e: &E, key: &str) -> bool {
    match e {
        E::Var { .. } | E::Tup { .. } | E::Proj { .. } => false,
        E::Const { .. } => true,
        E::Get { key: k, .. } => matches!(k.as_ref(), E::Var { name } if name == key),
        E::Mul { a, .. } => sum_term_ok(a, key),
        E::If { c, then, els } => {
            sum_cond_ok(c, key) && sum_term_ok(then, key) && sum_term_ok(els, key)
        }
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b } => sum_term_ok(a, key) && sum_term_ok(b, key),
    }
}

fn sum_cond_ok(c: &C, key: &str) -> bool {
    match c {
        C::Flag { .. } | C::All { .. } => false,
        C::Not { x } => sum_cond_ok(x, key),
        C::And { xs } | C::Or { xs } => xs.iter().all(|y| sum_cond_ok(y, key)),
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            sum_term_ok(a, key) && sum_term_ok(b, key)
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SumParts {
    pub flag: String,
    pub x: String,
}

pub fn sum_parts(s: &str) -> SumParts {
    SumParts {
        flag: format!("cells${s}"),
        x: format!("x${s}"),
    }
}

fn collect_get_maps_e(e: &E, out: &mut IndexSet<String>) {
    match e {
        E::Var { .. } | E::Const { .. } => {}
        E::Get { map, key } => {
            out.insert(map.clone());
            collect_get_maps_e(key, out);
        }
        E::Mul { a, .. } | E::Proj { a, .. } => collect_get_maps_e(a, out),
        E::If { c, then, els } => {
            collect_get_maps_c(c, out);
            collect_get_maps_e(then, out);
            collect_get_maps_e(els, out);
        }
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => {
            collect_get_maps_e(a, out);
            collect_get_maps_e(b, out);
        }
    }
}

fn collect_get_maps_c(c: &C, out: &mut IndexSet<String>) {
    match c {
        C::Flag { .. } => {}
        C::All { c, witness, .. } => {
            collect_get_maps_c(c, out);
            if let Some(w) = witness {
                collect_get_maps_e(w, out);
            }
        }
        C::Not { x } => collect_get_maps_c(x, out),
        C::And { xs } | C::Or { xs } => {
            for x in xs {
                collect_get_maps_c(x, out);
            }
        }
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            collect_get_maps_e(a, out);
            collect_get_maps_e(b, out);
        }
    }
}

fn compared_keys_e(t: &E, key: &str, out: &mut IndexSet<E>) {
    match t {
        E::Var { .. } | E::Const { .. } => {}
        E::Mul { a, .. } | E::Proj { a, .. } | E::Get { key: a, .. } => {
            compared_keys_e(a, key, out)
        }
        E::If { c, then, els } => {
            compared_keys_c(c, key, out);
            compared_keys_e(then, key, out);
            compared_keys_e(els, key, out);
        }
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => {
            compared_keys_e(a, key, out);
            compared_keys_e(b, key, out);
        }
    }
}

fn compared_keys_c(t: &C, key: &str, out: &mut IndexSet<E>) {
    if let C::Eq { a, b } = t {
        if matches!(a.as_ref(), E::Var { name } if name == key) && !reads_key_e(b, key) {
            out.insert((**b).clone());
        } else if matches!(b.as_ref(), E::Var { name } if name == key) && !reads_key_e(a, key) {
            out.insert((**a).clone());
        }
    }
    match t {
        C::Flag { .. } => {}
        C::All { c, witness, .. } => {
            compared_keys_c(c, key, out);
            if let Some(w) = witness {
                compared_keys_e(w, key, out);
            }
        }
        C::Not { x } => compared_keys_c(x, key, out),
        C::And { xs } | C::Or { xs } => {
            for x in xs {
                compared_keys_c(x, key, out);
            }
        }
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            compared_keys_e(a, key, out);
            compared_keys_e(b, key, out);
        }
    }
}

pub fn sum_covers(m: &Machine) -> IndexMap<String, Vec<E>> {
    let mut result = IndexMap::new();
    let Some(sums) = &m.sums else {
        return result;
    };
    let step_maps = m.step.maps.as_ref();
    for (s, sum) in sums {
        let mut out: IndexSet<E> = IndexSet::new();
        let mut read = IndexSet::new();
        collect_get_maps_e(&sum.term, &mut read);
        for map in read {
            let Some(w) = step_maps.and_then(|ms| ms.get(&map)) else {
                continue;
            };
            match w {
                MapUpdate::Each { each, value } => compared_keys_e(value, each, &mut out),
                MapUpdate::Point { key, .. } => {
                    out.insert(key.clone());
                }
            }
        }
        result.insert(s.clone(), out.into_iter().collect());
    }
    result
}

fn cell_laws(laws: &[Law], read: &[String], x: &E) -> Vec<C> {
    let mut out = Vec::new();
    for l in laws {
        let Some(forall) = &l.forall else {
            continue;
        };
        if l.keys.as_ref().is_some_and(|ks| !ks.is_empty()) {
            continue;
        }
        if !sum_cond_ok(&l.holds, forall) {
            continue;
        }
        let mut used_maps = IndexSet::new();
        collect_get_maps_c(&l.holds, &mut used_maps);
        if used_maps
            .iter()
            .all(|mp| read.iter().any(|r| r == mp))
        {
            let mut vars = IndexMap::new();
            vars.insert(forall.clone(), x.clone());
            out.push(subst_c(&l.holds, &Subst::vars_only(vars)));
        }
    }
    out
}

/// Lowers a machine with map sums into its plain machine and cover/reset goals.
pub fn sum_machine(
    m: &Machine,
    given_covers: Option<&IndexMap<String, Vec<E>>>,
    laws: &[Law],
) -> Result<(Machine, Vec<Goal>), String> {
    let Some(sums_map) = &m.sums else {
        return Ok((m.clone(), Vec::new()));
    };
    if sums_map.is_empty() {
        return Ok((m.clone(), Vec::new()));
    }
    if m.history.is_some() {
        return Err(format!(
            "{}: sums over a map's keys go on a machine without a history",
            m.name
        ));
    }

    let computed_covers;
    let covers = match given_covers {
        Some(c) => c,
        None => {
            computed_covers = sum_covers(m);
            &computed_covers
        }
    };
    let flags = m.step.flags.clone().unwrap_or_default();
    let mut same_flags = IndexMap::new();
    for f in flags.keys() {
        same_flags.insert(f.clone(), C::flag(f.clone()));
    }

    for s in sums_map.keys() {
        if m.state.get(s).is_some_and(|v| *v != E::konst(0))
            || m.step
                .state
                .as_ref()
                .is_some_and(|st| st.contains_key(s))
        {
            return Err(format!(
                "{}: the sum {s} starts at 0 and no step sets it",
                m.name
            ));
        }
    }

    let mut names: Vec<String> = Vec::new();
    names.extend(m.params.iter().cloned());
    names.extend(m.inputs.iter().cloned());
    for n in m.state.keys() {
        if !sums_map.contains_key(n) {
            names.push(n.clone());
        }
    }
    if let Some(ms) = &m.maps {
        names.extend(ms.keys().cloned());
    }
    if let Some(im) = &m.input_maps {
        names.extend(im.iter().cloned());
    }
    if let Some(fns) = &m.fns {
        names.extend(fns.keys().cloned());
    }
    for f in flags.keys() {
        names.push(f.clone());
        names.push(format!("?{f}"));
    }
    for (f, c) in &flags {
        if matches!(c, C::All { .. }) {
            names.extend(witnesses_of(f, c));
            names.extend(bound_of(c));
        }
    }
    if let Some(ms) = &m.step.maps {
        for w in ms.values() {
            if let MapUpdate::Each { each, .. } = w {
                names.push(each.clone());
            }
        }
    }

    let lean = Subst {
        vars: IndexMap::new(),
        maps: IndexMap::new(),
        flags: flags_of(m)?,
    };

    let mut steps: IndexMap<String, E> = IndexMap::new();
    let mut qflags: IndexMap<String, C> = IndexMap::new();
    let mut facts: Vec<C> = Vec::new();
    let mut goals: Vec<Goal> = Vec::new();

    for (s, sum) in sums_map {
        let SumParts { flag, x } = sum_parts(s);
        let cs = covers
            .get(s)
            .ok_or_else(|| format!("{}: the sum {s}: missing cover keys", m.name))?;
        let mut read_set = IndexSet::new();
        collect_get_maps_e(&sum.term, &mut read_set);
        let read: Vec<String> = read_set.into_iter().collect();

        let bad = |why: &str| -> String { format!("{}: the sum {s}: {why}", m.name) };

        for name in [s.as_str(), sum.key.as_str(), flag.as_str(), x.as_str()] {
            plain_name(&m.name, name)?;
            if names.iter().any(|n| n == name) || (sums_map.contains_key(name) && name != s) {
                return Err(bad(&format!("{name} is already a name of the machine")));
            }
        }
        let qf = format!("?{flag}");
        let wf = format!("w?{flag}");
        let mut six = HashSet::new();
        for name in [
            s.as_str(),
            sum.key.as_str(),
            flag.as_str(),
            x.as_str(),
            qf.as_str(),
            wf.as_str(),
        ] {
            six.insert(name);
        }
        if six.len() != 6
            || names.iter().any(|n| n == &qf)
            || names.iter().any(|n| n == &wf)
        {
            return Err(bad("its names collide"));
        }
        if !natural(&sum.term) || !sum_term_ok(&sum.term, &sum.key) {
            return Err(bad(&format!(
                "its term reads the maps at {} alone, and no other name",
                sum.key
            )));
        }
        for map in &read {
            if m.input_maps
                .as_ref()
                .is_some_and(|im| im.iter().any(|i| i == map))
                || m.fns.as_ref().is_some_and(|fs| fs.contains_key(map))
                || !m.maps.as_ref().is_some_and(|ms| ms.contains_key(map))
            {
                return Err(bad(&format!("{map} is not a map of the machine's state")));
            }
        }

        let mut start_maps = IndexMap::new();
        for map in &read {
            let init_val = m.maps.as_ref().unwrap()[map];
            start_maps.insert(map.clone(), MapSubst::const_val(init_val));
        }
        let at_start = try_subst_e(
            &sum.term,
            &Subst {
                vars: IndexMap::new(),
                maps: start_maps,
                flags: same_flags.clone(),
            },
        )?;
        if !nat_e(&at_start, &IndexMap::new())?.is_zero() {
            return Err(bad("its term is not 0 at the start"));
        }

        for c in cs {
            if has_flag_e(c) || reads_key_e(c, &sum.key) || reads_key_e(c, &x) {
                return Err(bad("a key a step writes it at reads a flag"));
            }
        }
        for map in &read {
            if let Some(MapUpdate::Point { key: wk, .. }) =
                m.step.maps.as_ref().and_then(|ms| ms.get(map))
            {
                if !cs.iter().any(|c| c == wk) {
                    return Err(bad(&format!(
                        "the key {map} is written at is no cover key"
                    )));
                }
            }
        }

        let mut reset_inlined: Option<C> = None;
        if let Some(reset) = &sum.reset {
            if !natural_c(reset) {
                return Err(bad("its reset guard has a negative constant or factor"));
            }
            unquantified_c(&format!("{}: the sum {s}'s reset", m.name), reset)?;
            let mut raw_reset = Reads::default();
            reads_c(reset, &mut raw_reset)?;
            for f in &raw_reset.flags {
                if !flags.contains_key(f) {
                    return Err(bad(&format!("its reset guard reads undeclared flag {f}")));
                }
            }
            if reads_key_c(reset, &sum.key) || reads_key_c(reset, &x) {
                return Err(bad("its reset guard reads a key variable"));
            }
            let ri = try_subst_c(reset, &lean)?;
            if reads_key_c(&ri, &sum.key) || reads_key_c(&ri, &x) {
                return Err(bad("its reset guard reads a key variable"));
            }
            if let Some(ms) = &m.step.maps {
                for w in ms.values() {
                    if let MapUpdate::Each { each, .. } = w {
                        if reads_key_c(reset, each) || reads_key_c(&ri, each) {
                            return Err(bad("its reset guard reads a write key"));
                        }
                    }
                }
            }
            let mut ri_reads = Reads::default();
            reads_c(&ri, &mut ri_reads)?;
            if read.iter().any(|mp| ri_reads.maps.contains(mp)) {
                return Err(bad("its reset guard reads a summed map"));
            }
            for map in &read {
                if let Some(MapUpdate::Point { key: wk, value: wv }) =
                    m.step.maps.as_ref().and_then(|ms| ms.get(map))
                {
                    if reads_key_e(&try_subst_e(wk, &lean)?, &x)
                        || reads_key_e(&try_subst_e(wv, &lean)?, &x)
                    {
                        return Err(bad(&format!("the write to {map} reads {x}")));
                    }
                }
            }
            reset_inlined = Some(ri);
        }

        let term_cl = sum.term.clone();
        let key_cl = sum.key.clone();
        let same_cl = same_flags.clone();
        let here = |t: E| -> Result<E, String> {
            let mut vars = IndexMap::new();
            vars.insert(key_cl.clone(), t);
            try_subst_e(
                &term_cl,
                &Subst {
                    vars,
                    maps: IndexMap::new(),
                    flags: same_cl.clone(),
                },
            )
        };

        // Ensure map writes read by this sum only reference declared flags before building closures.
        for map in &read {
            if let Some(w) = m.step.maps.as_ref().and_then(|ms| ms.get(map)) {
                let mut r = Reads::default();
                match w {
                    MapUpdate::Each { value, .. } => reads_e(value, &mut r)?,
                    MapUpdate::Point { key: wk, value: wv } => {
                        reads_e(wk, &mut r)?;
                        reads_e(wv, &mut r)?;
                    }
                }
                for f in &r.flags {
                    if !same_flags.contains_key(f) {
                        return Err(format!("unknown flag {f}"));
                    }
                }
            }
        }

        let mut post_maps: IndexMap<String, MapSubst> = IndexMap::new();
        for map in &read {
            let w_opt = m.step.maps.as_ref().and_then(|ms| ms.get(map)).cloned();
            let map_name = map.clone();
            let sf = same_flags.clone();
            post_maps.insert(
                map.clone(),
                MapSubst::new(move |k2: E| match &w_opt {
                    None => E::get(map_name.clone(), k2),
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
                    Some(MapUpdate::Point { key: wk, value: wv }) => E::ite(
                        C::eq(k2.clone(), wk.clone()),
                        wv.clone(),
                        E::get(map_name.clone(), k2),
                    ),
                }),
            );
        }

        let term_cl2 = sum.term.clone();
        let key_cl2 = sum.key.clone();
        let same_cl2 = same_flags.clone();
        let after = |t: E| -> Result<E, String> {
            let mut vars = IndexMap::new();
            vars.insert(key_cl2.clone(), t);
            try_subst_e(
                &term_cl2,
                &Subst {
                    vars,
                    maps: post_maps.clone(),
                    flags: same_cl2.clone(),
                },
            )
        };

        let s_var = E::var(s.clone());
        let delta = E::sub(
            E::add(s_var.clone(), try_d_term(&after, cs)?),
            try_d_term(&here, cs)?,
        );
        let step_e = match &sum.reset {
            Some(reset) => E::ite(reset.clone(), E::konst(0), delta),
            None => delta,
        };
        steps.insert(s.clone(), step_e);

        let mut all_keys = vec![E::var(sum.key.clone())];
        all_keys.extend(cs.iter().cloned());
        qflags.insert(
            flag.clone(),
            C::all(
                sum.key.clone(),
                C::le(try_d_term(&here, &all_keys)?, s_var.clone()),
            ),
        );
        facts.push(C::and(vec![
            C::le(try_d_term(&here, cs)?, s_var),
            C::flag(flag.clone()),
        ]));

        let x_var = E::var(x.clone());
        let assume_inlined = try_subst_c(&m.assume.clone().unwrap_or_else(kernel_true_c), &lean)?;

        if let Some(step_maps) = &m.step.maps {
            for (map, w) in step_maps {
                let MapUpdate::Each { each, value } = w else {
                    continue;
                };
                if !read.iter().any(|r| r == map) {
                    continue;
                }
                let mut hyps = vec![assume_inlined.clone()];
                if let Some(ri) = &reset_inlined {
                    hyps.push(C::not(ri.clone()));
                }
                hyps.extend(cell_laws(laws, &read, &x_var));
                for c in cs {
                    hyps.push(C::not(C::eq(x_var.clone(), c.clone())));
                }
                let w_inlined = try_subst_e(value, &lean)?;
                let mut x_sub = IndexMap::new();
                x_sub.insert(each.clone(), x_var.clone());
                let w_at_x = try_subst_e(&w_inlined, &Subst::vars_only(x_sub))?;
                hyps.push(C::not(C::eq(w_at_x, E::get(map.clone(), x_var.clone()))));
                goals.push(Goal::new(format!("{s} @cover {map}"), hyps));
            }
        }

        if let Some(ri) = &reset_inlined {
            let mut post_inlined_maps: IndexMap<String, MapSubst> = IndexMap::new();
            for map in &read {
                let w_opt = m.step.maps.as_ref().and_then(|ms| ms.get(map)).cloned();
                let map_name = map.clone();
                let lean_cl = lean.clone();
                post_inlined_maps.insert(
                    map.clone(),
                    MapSubst::new(move |k2: E| match &w_opt {
                        None => E::get(map_name.clone(), k2),
                        Some(MapUpdate::Each { each, value }) => {
                            let val_in = subst_e(value, &lean_cl);
                            let mut vars = IndexMap::new();
                            vars.insert(each.clone(), k2);
                            subst_e(&val_in, &Subst::vars_only(vars))
                        }
                        Some(MapUpdate::Point { key: wk, value: wv }) => E::ite(
                            C::eq(k2.clone(), subst_e(wk, &lean_cl)),
                            subst_e(wv, &lean_cl),
                            E::get(map_name.clone(), k2),
                        ),
                    }),
                );
            }
            let mut x_vars = IndexMap::new();
            x_vars.insert(sum.key.clone(), x_var.clone());
            let after_inlined = try_subst_e(
                &sum.term,
                &Subst {
                    vars: x_vars,
                    maps: post_inlined_maps,
                    flags: IndexMap::new(),
                },
            )?;
            let mut hyps = vec![assume_inlined.clone(), ri.clone()];
            hyps.extend(cell_laws(laws, &read, &x_var));
            hyps.push(C::not(C::eq(after_inlined, E::konst(0))));
            goals.push(Goal::new(format!("{s} @reset"), hyps));
        }
    }

    let true_c = kernel_true_c();
    let assumed_c = facts
        .into_iter()
        .rev()
        .fold(true_c.clone(), |acc, f| C::and(vec![f, acc]));

    let mut new_state = m.state.clone();
    for s in sums_map.keys() {
        new_state.insert(s.clone(), E::konst(0));
    }
    let mut new_flags = flags;
    for (k, v) in qflags {
        new_flags.insert(k, v);
    }
    let mut new_step_state = m.step.state.clone().unwrap_or_default();
    for (k, v) in steps {
        new_step_state.insert(k, v);
    }

    let mut machine = m.clone();
    machine.sums = None;
    machine.state = new_state;
    machine.step = StepDef {
        flags: Some(new_flags),
        state: Some(new_step_state),
        maps: m.step.maps.clone(),
    };
    machine.assume = Some(C::and(vec![m.assume.clone().unwrap_or(true_c), assumed_c]));

    Ok((machine, goals))
}

pub fn sum_runtime(m: &Machine) -> Result<Machine, String> {
    let Some(sums) = &m.sums else {
        return Ok(m.clone());
    };
    if sums.is_empty() {
        return Ok(m.clone());
    }
    let (mut machine, _) = sum_machine(m, None, &[])?;
    if let Some(flags) = machine.step.flags.take() {
        let filtered: IndexMap<String, C> = flags
            .into_iter()
            .filter(|(f, _)| !sums.keys().any(|s| sum_parts(s).flag == *f))
            .collect();
        machine.step.flags = Some(filtered);
    }
    machine.assume = m.assume.clone();
    Ok(machine)
}

/// Lowers a machine (with history or sums) to its plain machine.
pub fn plain_of(m: &Machine) -> Result<Machine, String> {
    if m.history.is_some() {
        Ok(history_machine(m)?.0)
    } else if m.sums.as_ref().is_some_and(|s| !s.is_empty()) {
        Ok(sum_machine(m, None, &[])?.0)
    } else {
        Ok(m.clone())
    }
}

/// Side goals beside a plain machine's inductive goals (history record/prune goals, sum cover/reset goals).
pub fn side_goals(m: &Machine, laws: &[Law]) -> Result<Vec<Goal>, String> {
    if m.history.is_some() {
        Ok(history_machine(m)?.1)
    } else if m.sums.as_ref().is_some_and(|s| !s.is_empty()) {
        Ok(sum_machine(m, None, laws)?.1)
    } else {
        Ok(Vec::new())
    }
}

// --- Inductive obligations & check_laws ----------------------------------------------------------

/// Generates start and step inductive proof obligations for `laws` on `m`.
pub fn obligations(
    m: &Machine,
    laws: &[Law],
    instances: &IndexMap<String, Instances>,
    only: Option<usize>,
) -> Result<Vec<Goal>, String> {
    if m.history.is_some() || m.sums.as_ref().is_some_and(|s| !s.is_empty()) {
        let side = if only.is_none() {
            side_goals(m, laws)?
        } else {
            Vec::new()
        };
        let plain = plain_of(m)?;
        let mut out = obligations(&plain, laws, instances, only)?;
        out.extend(side);
        return Ok(out);
    }
    if m.counts.as_ref().is_some_and(|c| !c.is_empty()) {
        return Err(format!(
            "{} counts: its goals are countedObligations'",
            m.name
        ));
    }
    scope(m, laws)?;
    let ok = m.state.values().all(natural)
        && m.step
            .state
            .as_ref()
            .is_none_or(|st| st.values().all(natural))
        && m.step.maps.as_ref().is_none_or(|ms| {
            ms.values().all(|w| match w {
                MapUpdate::Each { value, .. } => natural(value),
                MapUpdate::Point { key, value } => natural(key) && natural(value),
            })
        })
        && m.step
            .flags
            .as_ref()
            .is_none_or(|fs| fs.values().all(natural_c))
        && laws.iter().all(|l| natural_c(&l.holds));
    if !ok
        || !m
            .facts
            .as_deref()
            .unwrap_or(&[])
            .iter()
            .all(|l| natural_c(&l.holds))
        || laws.iter().any(|l| mentions(&l.holds, &m.inputs))
    {
        return Err(
            "a negative constant or factor, or a law about a request, is outside the kernel".into(),
        );
    }

    let proven = |law: &Law| -> C {
        match &law.forall {
            Some(forall) => {
                let mut vars = IndexMap::new();
                vars.insert(forall.clone(), E::var(format!("{forall}#")));
                subst_c(&law.holds, &Subst::vars_only(vars))
            }
            None => law.holds.clone(),
        }
    };

    let pre = pre_of(&m.params, m.pre.as_ref())?;
    let u = update_of(m)?;
    let assume: Vec<C> = match &m.assume {
        Some(a) => vec![inline_flags(m, a)?],
        None => Vec::new(),
    };
    let has_word = has_word_division_machine(m)
        || laws.iter().any(has_word_division_law)
        || instances.values().any(has_word_division_instances);

    let empty_inst = Instances::new();
    let mut out = Vec::new();
    for (i, law) in laws.iter().enumerate() {
        if only.is_some_and(|idx| idx != i) {
            continue;
        }
        let inst = instances.get(&law.name).unwrap_or(&empty_inst);
        let start = given(m, run_holds(run_from(start_of(m)), &pre)?, inst);
        let mut step_hyps = pre.clone();
        step_hyps.extend(assume.iter().cloned());
        step_hyps.extend(assumed(laws, inst));
        step_hyps.extend(closing(m, inst)?);
        let turn = run_step(
            run_holds(given(m, run_from(Subst::empty()), inst), &step_hyps)?,
            &u,
        )?;
        let p = proven(law);
        out.push(make_goal(
            format!("{} @start", law.name),
            &start,
            at_end(&start, &p)?,
            has_word,
        ));
        out.push(make_goal(
            format!("{} @step", law.name),
            &turn,
            at_end(&turn, &p)?,
            has_word,
        ));
    }
    Ok(out)
}

/// Checks an inductive proof of `laws` on `m` (returns `false` on any scope error or failed tree).
pub fn check_laws(m: &Machine, laws: &[Law], proof: &LawsProof) -> bool {
    let Ok(goals) = obligations(m, laws, &proof.instances, None) else {
        return false;
    };
    goals.iter().all(|g| {
        proof
            .trees
            .get(&g.name)
            .is_some_and(|t| check(g, t))
    })
}

/// Same as `check_laws`, returning an explanatory refusal reason when rejected.
pub fn refuse_laws(m: &Machine, laws: &[Law], proof: &LawsProof) -> Option<String> {
    let goals = match obligations(m, laws, &proof.instances, None) {
        Ok(gs) => gs,
        Err(e) => return Some(e),
    };
    for g in &goals {
        let Some(t) = proof.trees.get(&g.name) else {
            return Some(format!("{}: missing proof tree", g.name));
        };
        if !check(g, t) {
            return Some(format!("{}: its tree doesn't refute it", g.name));
        }
    }
    None
}

// --- Step laws -----------------------------------------------------------------------------------

pub(crate) fn laws_only(inst: &Instances) -> Instances {
    inst.iter()
        .filter(|(k, _)| !k.starts_with('?'))
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect()
}

/// Names introduced by a `k`-step run past its first frame.
pub fn step_zone(m: &Machine, k: usize) -> Vec<String> {
    let mut out = Vec::new();
    for i in 0..k.saturating_sub(1) {
        let (vars, _) = later_names(m, i + 2);
        for e in vars.values() {
            if let E::Var { name } = e {
                out.push(name.clone());
            }
        }
    }
    for i in 0..k.saturating_sub(1) {
        for n in m.state.keys() {
            out.push(state_name(n, i + 1));
        }
    }
    out
}

/// Generates the proof obligation for a 1-step or `k`-step law `sl`.
pub fn step_law_obligations(
    machine: &Machine,
    laws: &[Law],
    instances: &Instances,
    sl: &StepLaw,
) -> Result<Vec<Goal>, String> {
    let m = plain_of(machine)?;
    scope(&m, laws)?;
    let k = sl.steps.unwrap_or(1);
    if !(1..=64).contains(&k) {
        return Err(format!(
            "step law {}: steps is a whole number from 1 to 64",
            sl.name
        ));
    }
    let whens: Vec<&C> = match &sl.when {
        None => Vec::new(),
        Some(StepWhen::One(c)) => vec![c],
        Some(StepWhen::Many(cs)) => cs.iter().collect(),
    };
    if whens.len() > k {
        return Err(format!(
            "step law {}: one when per step at most",
            sl.name
        ));
    }
    let state: Vec<String> = m.state.keys().cloned().collect();
    let maps: Vec<String> = m
        .maps
        .as_ref()
        .map(|ms| ms.keys().cloned().collect())
        .unwrap_or_default();
    let carried: Vec<String> = m.input_maps.clone().unwrap_or_default();
    let flag_names: Vec<String> = m
        .step
        .flags
        .as_ref()
        .map(|fs| fs.keys().cloned().collect())
        .unwrap_or_default();
    let primes: Vec<String> = state
        .iter()
        .chain(maps.iter())
        .map(|n| format!("{n}'"))
        .collect();
    let laters: Vec<(IndexMap<String, E>, IndexMap<String, String>)> =
        (0..k - 1).map(|i| later_names(&m, i + 2)).collect();
    let later: Vec<String> = laters
        .iter()
        .flat_map(|(vs, _)| {
            vs.values().filter_map(|e| match e {
                E::Var { name } => Some(name.clone()),
                _ => None,
            })
        })
        .collect();
    let later_maps: Vec<String> = laters
        .iter()
        .flat_map(|(_, ms)| ms.values().cloned())
        .collect();
    let names: Vec<String> = (0..k - 1)
        .flat_map(|i| state.iter().map(move |n| state_name(n, i + 1)))
        .collect();

    let mut taken: Vec<String> = Vec::new();
    taken.extend(m.params.iter().cloned());
    taken.extend(m.inputs.iter().cloned());
    taken.extend(state.iter().cloned());
    taken.extend(maps.iter().cloned());
    taken.extend(carried.iter().cloned());

    let mut own_names = taken.clone();
    if let Some(fns) = &m.fns {
        own_names.extend(fns.keys().cloned());
    }
    for f in &flag_names {
        own_names.push(format!("?{f}"));
    }
    for (f, q) in quantified(&m) {
        own_names.extend(witnesses_of(f, q));
    }

    for p in primes
        .iter()
        .chain(later.iter())
        .chain(later_maps.iter())
        .chain(names.iter())
    {
        if own_names.iter().any(|o| o == p) {
            return Err(format!(
                "{}: {p} is a name of the machine and a name a step law reads",
                m.name
            ));
        }
    }

    let mut sl_keys: Vec<String> = Vec::new();
    if let Some(f) = &sl.forall {
        sl_keys.push(f.clone());
    }
    if let Some(ks) = &sl.keys {
        sl_keys.extend(ks.iter().cloned());
    }
    let key_what = format!("step law {}'s key", sl.name);
    for key in &sl_keys {
        plain_name(&key_what, key)?;
        if own_names
            .iter()
            .chain(primes.iter())
            .chain(later.iter())
            .chain(names.iter())
            .any(|n| n == key)
        {
            return Err(format!(
                "step law {}'s key {key} is already a name of {}",
                sl.name, m.name
            ));
        }
    }
    if let Some(extra) = &sl.keys {
        if !extra.is_empty() {
            let mut uniq = HashSet::new();
            let ok_first = sl.forall.as_ref().is_some_and(|f| {
                uniq.insert(f.as_str());
                extra.iter().all(|k| uniq.insert(k.as_str()))
            });
            if !ok_first || uniq.len() != extra.len() + 1 {
                return Err(format!(
                    "step law {}: further keys come with a first, each a different name",
                    sl.name
                ));
            }
        }
    }

    unquantified_c(&format!("step law {}", sl.name), &sl.then)?;
    let mut then_vars = taken.clone();
    then_vars.extend(state.iter().map(|n| format!("{n}'")));
    then_vars.extend(later.iter().cloned());
    then_vars.extend(sl_keys.iter().cloned());

    let mut then_maps = maps.clone();
    then_maps.extend(carried.iter().cloned());
    then_maps.extend(maps.iter().map(|n| format!("{n}'")));
    then_maps.extend(later_maps.iter().cloned());
    if let Some(fns) = &m.fns {
        then_maps.extend(fns.keys().cloned());
    }

    in_scope_cs(
        &format!("step law {}", sl.name),
        [&sl.then],
        &then_vars,
        &then_maps,
        &flag_names,
    )?;

    let mut when_maps = maps.clone();
    when_maps.extend(carried.iter().cloned());
    if let Some(fns) = &m.fns {
        when_maps.extend(fns.keys().cloned());
    }
    for w in &whens {
        unquantified_c(&format!("step law {}'s when", sl.name), w)?;
        in_scope_cs(
            &format!("step law {}'s when", sl.name),
            [*w],
            &taken,
            &when_maps,
            &flag_names,
        )?;
    }
    if !natural_c(&sl.then) || !whens.iter().all(|w| natural_c(w)) {
        return Err(format!(
            "step law {}: a negative constant or factor is outside the kernel",
            sl.name
        ));
    }

    let u = update_of(&m)?;
    let assume: Vec<C> = match &m.assume {
        Some(a) => vec![inline_flags(&m, a)?],
        None => Vec::new(),
    };
    let pre = pre_of(&m.params, m.pre.as_ref())?;
    let mut run = given(&m, run_holds(run_from(Subst::empty()), &pre)?, instances);
    for j in 1..=k {
        if j > 1 {
            let (lv, lm) = &laters[j - 2];
            run = run_reading(run, lv.clone(), lm.clone());
        }
        let mut hyps = assumed(laws, instances);
        hyps.extend(assume.iter().cloned());
        if let Some(w) = whens.get(j - 1) {
            hyps.push(inline_flags(&m, w)?);
        }
        hyps.extend(closing(&m, instances)?);
        run = run_step(run_holds(run, &hyps)?, &u)?;
        if j < k {
            run = name_state(run, &state, j);
        }
    }

    let goal_name = if k == 1 {
        format!("{} @step law", sl.name)
    } else {
        format!("{} @{k} steps", sl.name)
    };
    let concl = across(
        &run,
        &sl.then,
        &state,
        &maps,
        &IndexMap::new(),
        &flags_of(&m)?,
    )?;
    let has_word = has_word_division_machine(&m)
        || laws.iter().any(has_word_division_law)
        || has_word_division_instances(instances)
        || has_word_division_step_law(sl);
    Ok(vec![make_goal(goal_name, &run, concl, has_word)])
}

pub fn check_step_laws(
    m: &Machine,
    laws: &[Law],
    step_laws: &[StepLaw],
    proof: &StepProof,
) -> bool {
    if !check_laws(m, laws, &proof.laws) {
        return false;
    }
    let Ok(plain) = plain_of(m) else {
        return false;
    };
    step_laws.iter().all(|sl| {
        let inst = proof
            .per_step
            .as_ref()
            .and_then(|ps| ps.get(&sl.name))
            .unwrap_or(&proof.instances);
        let zone = step_zone(&plain, sl.steps.unwrap_or(1));
        let Ok(closed) = closing(&plain, &laws_only(inst)) else {
            return false;
        };
        let clean = assumed(laws, inst)
            .iter()
            .chain(assumed(plain.facts.as_deref().unwrap_or(&[]), inst).iter())
            .chain(closed.iter())
            .all(|c| !mentions(c, &zone));
        if !clean {
            return false;
        }
        let Ok(goals) = step_law_obligations(m, laws, inst, sl) else {
            return false;
        };
        goals
            .iter()
            .all(|g| proof.trees.get(&g.name).is_some_and(|t| check(g, t)))
    })
}

// --- k-induction ---------------------------------------------------------------------------------

pub fn k_induction_steps(machine: &Machine, kl: &KInduction) -> Result<Vec<StepLaw>, String> {
    let m = plain_of(machine)?;
    let l = &kl.law;
    let k = kl.k;
    if l.forall.is_some()
        || l.keys.as_ref().is_some_and(|ks| !ks.is_empty())
        || l.some.as_ref().is_some_and(|s| !s.is_empty())
        || l.ex.is_some()
    {
        return Err(format!("k-induction of {}: a law with no key", l.name));
    }
    if !(1..=64).contains(&k) {
        return Err(format!(
            "k-induction of {}: k is a whole number from 1 to 64",
            l.name
        ));
    }
    let mut ext = m.inputs.clone();
    for (f, q) in quantified(&m) {
        ext.push(format!("?{f}"));
        ext.extend(witnesses_of(f, q));
    }
    if let Some(fs) = &m.step.flags {
        for f in fs.keys() {
            ext.push(format!("?{f}"));
        }
    }
    if mentions(&l.holds, &ext) || m.state.keys().any(|n| ext.iter().any(|x| x == n)) {
        return Err(format!(
            "k-induction of {}: reads a request's name or a flag",
            l.name
        ));
    }
    let mut ext_and_state = ext;
    ext_and_state.extend(m.state.keys().cloned());
    for e in m.state.values() {
        if mentions_e(e, &ext_and_state) || has_get_e(e) {
            return Err(format!(
                "k-induction of {}: a start reads the params alone",
                l.name
            ));
        }
    }

    let start = C::and(
        m.state
            .iter()
            .map(|(n, e)| C::eq(E::var(n.clone()), e.clone()))
            .collect(),
    );
    let mut after_vars = IndexMap::new();
    for n in m.state.keys() {
        after_vars.insert(n.clone(), E::var(format!("{n}'")));
    }
    let mut after_maps = IndexMap::new();
    if let Some(ms) = &m.maps {
        for map in ms.keys() {
            after_maps.insert(map.clone(), MapSubst::rename(format!("{map}'")));
        }
    }
    let then = try_subst_c(
        &l.holds,
        &Subst {
            vars: after_vars,
            maps: after_maps,
            flags: IndexMap::new(),
        },
    )?;

    let mut out = Vec::with_capacity(k);
    for i in 0..(k - 1) {
        let mut whens = vec![C::and(vec![start.clone(), l.holds.clone()])];
        for _ in 0..i {
            whens.push(l.holds.clone());
        }
        out.push(StepLaw {
            name: format!("{} @base {}", l.name, i + 1),
            when: Some(StepWhen::Many(whens)),
            then: then.clone(),
            forall: None,
            keys: None,
            steps: Some(i + 1),
        });
    }
    out.push(StepLaw {
        name: format!("{} @k-step", l.name),
        when: Some(StepWhen::Many(vec![l.holds.clone(); k])),
        then,
        forall: None,
        keys: None,
        steps: Some(k),
    });
    Ok(out)
}

pub fn k_induction_start(
    machine: &Machine,
    kl: &KInduction,
    instances: &Instances,
) -> Result<Goal, String> {
    let m = plain_of(machine)?;
    let mut inst_map = IndexMap::new();
    inst_map.insert(kl.law.name.clone(), instances.clone());
    let mut gs = obligations(&m, std::slice::from_ref(&kl.law), &inst_map, None)?;
    Ok(gs.remove(0))
}

pub fn check_k_induction(
    m: &Machine,
    laws: &[Law],
    kl: &KInduction,
    proof: &StepProof,
) -> bool {
    let Ok(steps) = k_induction_steps(m, kl) else {
        return false;
    };
    let Ok(plain) = plain_of(m) else {
        return false;
    };
    let mut all_laws = laws.to_vec();
    all_laws.push(kl.law.clone());
    if scope(&plain, &all_laws).is_err() {
        return false;
    }
    let start_key = format!("{} @start", kl.law.name);
    let start_inst = proof
        .per_step
        .as_ref()
        .and_then(|ps| ps.get(&start_key))
        .unwrap_or(&proof.instances);
    let Ok(start) = k_induction_start(m, kl, start_inst) else {
        return false;
    };
    proof
        .trees
        .get(&start.name)
        .is_some_and(|t| check(&start, t))
        && check_step_laws(m, laws, &steps, proof)
}

// --- Progress ------------------------------------------------------------------------------------

pub fn progress_obligations(
    m0: &Machine,
    laws: &[Law],
    instances: &Instances,
    p: &Progress,
) -> Result<Vec<Goal>, String> {
    let m = plain_of(m0)?;
    let own_assume = if m0.sums.as_ref().is_some_and(|s| !s.is_empty()) {
        &m0.assume
    } else {
        &m.assume
    };
    scope(&m, laws)?;
    if !m.inputs.iter().all(|i| p.request.contains_key(i))
        || !p.request.values().all(natural)
        || mentions(&p.when, &m.inputs)
    {
        return Err("outside the kernel".into());
    }
    for e in p.request.values() {
        if mentions_e(e, &m.inputs) {
            return Err("a request is named from the state and params".into());
        }
    }
    let req = Subst::vars_only(p.request.clone());
    let mut flags = IndexMap::new();
    for (f, c) in flags_of(&m)? {
        flags.insert(f, try_subst_c(&c, &req)?);
    }

    let pre = pre_of(&m.params, m.pre.as_ref())?;
    let mut before_hyps = pre;
    before_hyps.extend(assumed(laws, instances));
    before_hyps.push(p.when.clone());
    let before = run_holds(given(&m, run_from(Subst::empty()), instances), &before_hyps)?;
    let asked = run_holds(
        run_reading(before, p.request.clone(), IndexMap::new()),
        &closing(&m, instances)?,
    )?;
    let caused = run_step(asked.clone(), &update_of(&m)?)?;
    let has_word = has_word_division_machine(&m)
        || laws.iter().any(has_word_division_law)
        || has_word_division_instances(instances)
        || has_word_division_progress(p);

    let mut out = Vec::new();
    if let Some(oa) = own_assume {
        let allowed_c = try_subst_c(&inline_flags(&m, oa)?, &req)?;
        out.push(make_goal(
            format!("{}: the request is allowed", p.name),
            &asked,
            allowed_c,
            has_word,
        ));
    }
    let state: Vec<String> = m.state.keys().cloned().collect();
    let maps: Vec<String> = m
        .maps
        .as_ref()
        .map(|ms| ms.keys().cloned().collect())
        .unwrap_or_default();
    let then_c = across(&caused, &p.then, &state, &maps, &p.request, &flags)?;
    out.push(make_goal(
        format!("{}: the step it causes", p.name),
        &caused,
        then_c,
        has_word,
    ));
    Ok(out)
}

// --- Liveness ------------------------------------------------------------------------------------

pub fn strongly(l: &Liveness) -> bool {
    l.fairness == Some(Fairness::Strong)
}

pub fn liveness_ranks(l: &Liveness) -> &[E] {
    &l.rank
}

pub type HelpfulRegion = (C, IndexMap<String, E>);

pub fn liveness_helpful(l: &Liveness) -> Result<Vec<HelpfulRegion>, String> {
    if l.request.is_some() == l.helpful.is_some() {
        return Err(format!(
            "liveness {}: a helpful request, or helpful requests with their regions",
            l.name
        ));
    }
    if let Some(helpful) = &l.helpful {
        Ok(helpful
            .iter()
            .map(|h| (h.when.clone().unwrap_or_else(kernel_true_c), h.request.clone()))
            .collect())
    } else {
        Ok(vec![(kernel_true_c(), l.request.clone().unwrap())])
    }
}

pub fn liveness_levels(l: &Liveness) -> Result<Vec<usize>, String> {
    if let Some(levels) = &l.levels {
        Ok(levels.clone())
    } else {
        let h = liveness_helpful(l)?;
        Ok((0..h.len()).collect())
    }
}

fn and2(a: C, b: C) -> C {
    C::and(vec![a, b])
}

fn or2(a: C, b: C) -> C {
    C::or(vec![a, b])
}

fn lex_lt_live(after: &[E], before: &[E]) -> C {
    if after.is_empty() || before.is_empty() {
        kernel_false_c()
    } else {
        or2(
            C::lt(after[0].clone(), before[0].clone()),
            and2(
                C::eq(after[0].clone(), before[0].clone()),
                lex_lt_live(&after[1..], &before[1..]),
            ),
        )
    }
}

fn eqs_live(after: &[E], before: &[E]) -> C {
    if after.is_empty() || before.is_empty() {
        kernel_true_c()
    } else {
        and2(
            C::eq(after[0].clone(), before[0].clone()),
            eqs_live(&after[1..], &before[1..]),
        )
    }
}

fn keep_live(ws: &[C], prime: &dyn Fn(&C) -> C) -> C {
    if ws.is_empty() {
        kernel_true_c()
    } else {
        and2(
            or2(C::not(ws[0].clone()), prime(&ws[0])),
            keep_live(&ws[1..], prime),
        )
    }
}

fn any_of_live(ws: &[C]) -> C {
    if ws.is_empty() {
        kernel_false_c()
    } else {
        or2(ws[0].clone(), any_of_live(&ws[1..]))
    }
}

fn named_req(req: &[(&String, &E)]) -> C {
    if req.is_empty() {
        kernel_true_c()
    } else {
        and2(
            C::eq(E::var(req[0].0.clone()), req[0].1.clone()),
            named_req(&req[1..]),
        )
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LivenessParts {
    pub stay: StepLaw,
    pub cover: StepLaw,
    pub helps: Vec<StepLaw>,
}

pub fn liveness_parts(m: &Machine, l: &Liveness) -> Result<LivenessParts, String> {
    let plain = plain_of(m)?;
    let queries: Vec<String> = m
        .history
        .as_ref()
        .map(|h| h.queries.keys().cloned().collect())
        .unwrap_or_default();
    let client: Vec<String> = plain
        .inputs
        .iter()
        .filter(|i| !queries.iter().any(|q| q == *i))
        .cloned()
        .collect();
    let ranks = liveness_ranks(l);
    let helpful = liveness_helpful(l)?;
    if ranks.is_empty() || helpful.is_empty() {
        return Err(format!(
            "liveness {}: a rank of one natural or more, and a helpful request or more",
            l.name
        ));
    }
    if mentions(&l.from, &plain.inputs) {
        return Err(format!(
            "liveness {}: from reads the state and params, not a request",
            l.name
        ));
    }
    if mentions(&l.to, &plain.inputs) {
        return Err(format!(
            "liveness {}: to reads the state and params, not a request",
            l.name
        ));
    }
    for (i, r) in ranks.iter().enumerate() {
        if mentions_e(r, &plain.inputs) {
            return Err(format!(
                "liveness {}: rank {} reads the state and params, not a request",
                l.name,
                i + 1
            ));
        }
    }
    for (i, (when, _)) in helpful.iter().enumerate() {
        if mentions(when, &plain.inputs) {
            return Err(format!(
                "liveness {}: region {} reads the state and params, not a request",
                l.name,
                i + 1
            ));
        }
    }
    for (_, req) in &helpful {
        for (input, t) in req {
            if !client.iter().any(|c| c == input) {
                let why = if queries.iter().any(|q| q == input) {
                    "a query, computed from the log"
                } else {
                    "none"
                };
                return Err(format!(
                    "liveness {}: a helpful request names inputs a client sends ({input} is {why})",
                    l.name
                ));
            }
            if mentions_e(t, &plain.inputs) {
                return Err(format!(
                    "liveness {}: the request's {input} is a term over the state and params",
                    l.name
                ));
            }
        }
    }

    let mut after_vars = IndexMap::new();
    for n in plain.state.keys() {
        after_vars.insert(n.clone(), E::var(format!("{n}'")));
    }
    let mut after_maps = IndexMap::new();
    if let Some(ms) = &plain.maps {
        for map in ms.keys() {
            after_maps.insert(map.clone(), MapSubst::rename(format!("{map}'")));
        }
    }
    let after = Subst {
        vars: after_vars,
        maps: after_maps,
        flags: IndexMap::new(),
    };
    let prime = |c: &C| subst_c(c, &after);
    let ranks2: Vec<E> = ranks.iter().map(|r| subst_e(r, &after)).collect();
    let to2 = prime(&l.to);
    let pending = and2(l.from.clone(), C::not(l.to.clone()));
    let lower = lex_lt_live(&ranks2, ranks);
    let regions: Vec<C> = helpful.iter().map(|(w, _)| w.clone()).collect();

    if strongly(l) {
        let levels = liveness_levels(l)?;
        if levels.len() != helpful.len() {
            return Err(format!(
                "liveness {}: a level, a natural, per helpful request",
                l.name
            ));
        }
        let stay = StepLaw {
            name: format!(
                "{}: each step stays or gets there, the rank never rising",
                l.name
            ),
            when: Some(StepWhen::One(pending.clone())),
            then: and2(
                or2(prime(&l.from), to2.clone()),
                or2(
                    to2.clone(),
                    or2(lower.clone(), eqs_live(&ranks2, ranks)),
                ),
            ),
            forall: None,
            keys: None,
            steps: None,
        };
        let cover = StepLaw {
            name: format!("{}: some helpful request applies", l.name),
            when: Some(StepWhen::One(pending.clone())),
            then: any_of_live(&regions),
            forall: None,
            keys: None,
            steps: None,
        };
        let helps = helpful
            .iter()
            .enumerate()
            .map(|(i, (when, req))| {
                let entries: Vec<(&String, &E)> = req.iter().collect();
                let higher: Vec<C> = regions
                    .iter()
                    .enumerate()
                    .filter(|(j, _)| levels[i] < levels[*j])
                    .map(|(_, r)| prime(r))
                    .collect();
                StepLaw {
                    name: format!("{}: helpful request {}", l.name, i + 1),
                    when: Some(StepWhen::One(and2(
                        pending.clone(),
                        and2(when.clone(), named_req(&entries)),
                    ))),
                    then: or2(to2.clone(), or2(lower.clone(), any_of_live(&higher))),
                    forall: None,
                    keys: None,
                    steps: None,
                }
            })
            .collect();
        return Ok(LivenessParts { stay, cover, helps });
    }

    let stay = StepLaw {
        name: format!(
            "{}: each step stays or gets there, the rank kept only with its region",
            l.name
        ),
        when: Some(StepWhen::One(pending.clone())),
        then: and2(
            or2(prime(&l.from), to2.clone()),
            or2(
                to2.clone(),
                or2(
                    lower.clone(),
                    and2(eqs_live(&ranks2, ranks), keep_live(&regions, &prime)),
                ),
            ),
        ),
        forall: None,
        keys: None,
        steps: None,
    };
    let cover = StepLaw {
        name: format!("{}: some helpful request applies", l.name),
        when: Some(StepWhen::One(pending.clone())),
        then: any_of_live(&regions),
        forall: None,
        keys: None,
        steps: None,
    };
    let helps = helpful
        .iter()
        .enumerate()
        .map(|(i, (when, req))| {
            let entries: Vec<(&String, &E)> = req.iter().collect();
            StepLaw {
                name: format!("{}: helpful request {}", l.name, i + 1),
                when: Some(StepWhen::One(and2(
                    pending.clone(),
                    and2(when.clone(), named_req(&entries)),
                ))),
                then: or2(to2.clone(), lower.clone()),
                forall: None,
                keys: None,
                steps: None,
            }
        })
        .collect();
    Ok(LivenessParts { stay, cover, helps })
}

// --- Loops (termination) -------------------------------------------------------------------------

pub fn loop_machine(l: &Loop) -> Machine {
    let mut step_state = IndexMap::new();
    for (v, e) in &l.body {
        step_state.insert(
            v.clone(),
            E::ite(l.cond.clone(), e.clone(), E::var(v.clone())),
        );
    }
    Machine {
        name: l.name.clone(),
        params: l.params.clone(),
        inputs: l.inputs.clone(),
        state: l.state.clone(),
        step: StepDef {
            flags: None,
            state: Some(step_state),
            maps: None,
        },
        pre: l.pre.clone(),
        assume: l.assume.clone(),
        ..Machine::default()
    }
}

pub fn loop_liveness(l: &Loop, rank: Vec<E>) -> Liveness {
    Liveness {
        name: format!("{} halts", l.name),
        from: kernel_true_c(),
        to: C::not(l.cond.clone()),
        rank,
        request: Some(IndexMap::new()),
        helpful: None,
        fairness: None,
        levels: None,
    }
}

pub fn loop_obligations(l: &Loop, laws: &[Law], rank: &[E]) -> Result<Vec<Goal>, String> {
    let mut names = l.params.clone();
    names.extend(l.inputs.iter().cloned());
    names.extend(l.state.keys().cloned());
    distinct(&l.name, &names)?;
    for name in l.body.keys() {
        if !l.state.contains_key(name) {
            return Err(format!(
                "{}'s body sets {name}, which isn't in its state",
                l.name
            ));
        }
    }
    in_scope_es(
        &format!("{}'s start", l.name),
        l.state.values(),
        &l.params,
        &[],
        &[],
    )?;
    in_scope_es(&l.name, l.body.values(), &names, &[], &[])?;
    if let Some(a) = &l.assume {
        in_scope_cs(&l.name, [a], &names, &[], &[])?;
    }
    let mut param_state = l.params.clone();
    param_state.extend(l.state.keys().cloned());
    in_scope_cs(
        &format!("{}'s while", l.name),
        [&l.cond],
        &param_state,
        &[],
        &[],
    )?;
    if let Some(p) = &l.pre {
        in_scope_cs(
            &format!("{}'s precondition", l.name),
            [p],
            &l.params,
            &[],
            &[],
        )?;
    }
    in_scope_es(
        &format!("{}'s rank and laws", l.name),
        rank.iter(),
        &param_state,
        &[],
        &[],
    )?;
    in_scope_cs(
        &format!("{}'s rank and laws", l.name),
        laws.iter().map(|law| &law.holds),
        &param_state,
        &[],
        &[],
    )?;
    if rank.iter().any(|r| mentions_e(r, &l.inputs)) {
        return Err("a rank reads the state and params, not the turn's input".into());
    }
    if !l.state.values().all(natural)
        || !l.body.values().all(natural)
        || !rank.iter().all(natural)
        || !natural_c(&l.cond)
        || !laws.iter().all(|law| {
            law.forall.is_none()
                && law.keys.as_ref().is_none_or(|ks| ks.is_empty())
                && natural_c(&law.holds)
                && !mentions(&law.holds, &l.inputs)
        })
    {
        return Err("outside the kernel".into());
    }
    let m = loop_machine(l);
    let parts = liveness_parts(&m, &loop_liveness(l, rank.to_vec()))?;
    let empty_map = IndexMap::new();
    let empty_inst = Instances::new();
    let mut out = obligations(&m, laws, &empty_map, None)?;
    for sl in std::iter::once(parts.stay)
        .chain(std::iter::once(parts.cover))
        .chain(parts.helps)
    {
        let mut gs = step_law_obligations(&m, laws, &empty_inst, &sl)?;
        out.push(gs.remove(0));
    }
    Ok(out)
}

// --- Loops (non-termination / recurrent sets) ----------------------------------------------------

pub fn recur_goal(l: &Loop, set: &C, wit: &IndexMap<String, E>) -> Goal {
    let w = Subst::vars_only(wit.clone());
    let body_sub = Subst::vars_only(l.body.clone());
    let assume = l.assume.clone().unwrap_or_else(kernel_true_c);
    let set_after_body = subst_c(set, &body_sub);
    Goal::new(
        format!("{} never ends: the set is closed", l.name),
        vec![
            set.clone(),
            C::not(C::and(vec![
                subst_c(&l.cond, &w),
                subst_c(&assume, &w),
                subst_c(&set_after_body, &w),
            ])),
        ],
    )
}

fn stem_ok(
    l: &Loop,
    start: &IndexMap<String, u64>,
    stem: &[IndexMap<String, u64>],
    set: &C,
    wit: &IndexMap<String, E>,
) -> Result<bool, String> {
    let mut names = l.params.clone();
    names.extend(l.inputs.iter().cloned());
    names.extend(l.state.keys().cloned());
    distinct(&l.name, &names)?;
    for name in l.body.keys() {
        if !l.state.contains_key(name) {
            return Err(format!(
                "{}'s body sets {name}, which isn't in its state",
                l.name
            ));
        }
    }
    in_scope_es(
        &format!("{}'s start", l.name),
        l.state.values(),
        &l.params,
        &[],
        &[],
    )?;
    in_scope_es(&l.name, l.body.values(), &names, &[], &[])?;
    if let Some(a) = &l.assume {
        in_scope_cs(&l.name, [a], &names, &[], &[])?;
    }
    let mut param_state = l.params.clone();
    param_state.extend(l.state.keys().cloned());
    in_scope_cs(
        &format!("{}'s while", l.name),
        [&l.cond],
        &param_state,
        &[],
        &[],
    )?;
    if let Some(p) = &l.pre {
        in_scope_cs(
            &format!("{}'s precondition", l.name),
            [p],
            &l.params,
            &[],
            &[],
        )?;
    }
    in_scope_cs(
        &format!("{}'s recurrent set and witness", l.name),
        [set],
        &param_state,
        &[],
        &[],
    )?;
    in_scope_es(
        &format!("{}'s recurrent set and witness", l.name),
        wit.values(),
        &param_state,
        &[],
        &[],
    )?;
    if !l.state.values().all(natural)
        || !l.body.values().all(natural)
        || !wit.values().all(natural)
        || !natural_c(&l.cond)
        || !natural_c(set)
        || l.pre.as_ref().is_some_and(|p| !natural_c(p))
        || l.assume.as_ref().is_some_and(|a| !natural_c(a))
    {
        return Err("outside the kernel".into());
    }
    let safe_vals = |o: &IndexMap<String, u64>| o.values().all(|&x| x <= SAFE_MAX as u64);
    if !start.keys().all(|n| l.params.iter().any(|p| p == n))
        || !safe_vals(start)
        || !stem.iter().all(|t| {
            t.keys().all(|n| l.inputs.iter().any(|i| i == n)) && safe_vals(t)
        })
    {
        return Err(format!(
            "{}: a start names params and a stem's turn inputs, each a natural",
            l.name
        ));
    }
    if !wit.keys().all(|n| l.inputs.iter().any(|i| i == n)) {
        return Ok(false);
    }

    let mut env: IndexMap<String, BigInt> = IndexMap::new();
    for n in &names {
        let v = start.get(n).copied().unwrap_or(0);
        env.insert(n.clone(), BigInt::from(v));
    }
    let true_c = kernel_true_c();
    if !nat_c(l.pre.as_ref().unwrap_or(&true_c), &env)? {
        return Ok(false);
    }
    let apply = |body: &IndexMap<String, E>, at: &IndexMap<String, BigInt>| -> Result<IndexMap<String, BigInt>, String> {
        let mut next = at.clone();
        for (n, e) in body {
            next.insert(n.clone(), nat_e(e, at)?);
        }
        Ok(next)
    };
    env = apply(&l.state, &env)?;
    for turn in stem {
        let mut at = env.clone();
        for n in &l.inputs {
            let v = turn.get(n).copied().unwrap_or(0);
            at.insert(n.clone(), BigInt::from(v));
        }
        if !nat_c(&l.cond, &at)? || !nat_c(l.assume.as_ref().unwrap_or(&true_c), &at)? {
            return Ok(false);
        }
        env = apply(&l.body, &at)?;
    }
    nat_c(set, &env)
}

pub fn check_recur(l: &Loop, r: &Recur) -> bool {
    let Ok(true) = stem_ok(l, &r.start, &r.stem, &r.set, &r.wit) else {
        return false;
    };
    check(&recur_goal(l, &r.set, &r.wit), &r.tree)
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct RecurCase {
    pub pins: Vec<(String, u64)>,
    pub cond: C,
    pub tree: Tree,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct RecurCases {
    pub start: IndexMap<String, u64>,
    pub stem: Vec<IndexMap<String, u64>>,
    pub set: C,
    pub wit: IndexMap<String, E>,
    pub cover: Tree,
    pub cases: Vec<RecurCase>,
}

fn is_tc(c: &C) -> bool {
    matches!(c, C::Le { a, b } if matches!((a.as_ref(), b.as_ref()), (E::Const { value: va }, E::Const { value: vb }) if va <= vb))
}

fn is_fc(c: &C) -> bool {
    match c {
        C::Lt { a, b } => matches!((a.as_ref(), b.as_ref()), (E::Const { value: va }, E::Const { value: vb }) if vb <= va),
        C::Le { a, b } => matches!((a.as_ref(), b.as_ref()), (E::Const { value: va }, E::Const { value: vb }) if vb < va),
        _ => false,
    }
}

fn k_f(value: u128, fallback: E) -> E {
    if value <= SAFE_MAX as u128 {
        E::konst(value as u64)
    } else {
        fallback
    }
}

fn fold_mul(k0: u64, a: E) -> E {
    if k0 == 0 {
        E::konst(0)
    } else if k0 == 1 {
        a
    } else if let E::Const { value } = a {
        k_f((k0 as u128) * (value as u128), E::mul(k0, E::konst(value)))
    } else {
        E::mul(k0, a)
    }
}

fn fold_term(e: &E) -> Result<E, String> {
    match e {
        E::Var { .. } | E::Const { .. } => Ok(e.clone()),
        E::Add { a, b } => {
            let fa = fold_term(a)?;
            let fb = fold_term(b)?;
            Ok(match (&fa, &fb) {
                (E::Const { value: 0 }, _) => fb,
                (_, E::Const { value: 0 }) => fa,
                (E::Const { value: va }, E::Const { value: vb }) => {
                    k_f((*va as u128) + (*vb as u128), E::add(fa, fb))
                }
                _ => E::add(fa, fb),
            })
        }
        E::Sub { a, b } => {
            let fa = fold_term(a)?;
            let fb = fold_term(b)?;
            Ok(match (&fa, &fb) {
                (_, E::Const { value: 0 }) => fa,
                (E::Const { value: va }, E::Const { value: vb }) => {
                    let d = va.saturating_sub(*vb);
                    k_f(d as u128, E::sub(fa, fb))
                }
                _ => E::sub(fa, fb),
            })
        }
        E::Mul { k, a } => Ok(fold_mul(*k, fold_term(a)?)),
        E::Min { a, b } => {
            let fa = fold_term(a)?;
            let fb = fold_term(b)?;
            Ok(match (&fa, &fb) {
                (E::Const { value: va }, E::Const { value: vb }) => E::konst((*va).min(*vb)),
                _ => E::min(fa, fb),
            })
        }
        E::Max { a, b } => {
            let fa = fold_term(a)?;
            let fb = fold_term(b)?;
            Ok(match (&fa, &fb) {
                (E::Const { value: va }, E::Const { value: vb }) => E::konst((*va).max(*vb)),
                _ => E::max(fa, fb),
            })
        }
        E::Prod { a, b } => {
            let fa = fold_term(a)?;
            let fb = fold_term(b)?;
            Ok(match (&fa, &fb) {
                (E::Const { value }, _) => fold_mul(*value, fb),
                (_, E::Const { value }) => fold_mul(*value, fa),
                _ => E::prod(fa, fb),
            })
        }
        E::If { c, then, els } => {
            let fc = fold_cond(c)?;
            if is_tc(&fc) {
                fold_term(then)
            } else if is_fc(&fc) {
                fold_term(els)
            } else {
                Ok(E::ite(fc, fold_term(then)?, fold_term(els)?))
            }
        }
        E::Get { map, key } => Ok(E::get(map.clone(), fold_term(key)?)),
        E::Tup { a, b } => Ok(E::tup(fold_term(a)?, fold_term(b)?)),
        E::Proj { k, a } => Ok(E::Proj {
            k: *k,
            a: Box::new(fold_term(a)?),
        }),
    }
}

fn fold_cond(c: &C) -> Result<C, String> {
    match c {
        C::Le { a, b } | C::Lt { a, b } | C::Eq { a, b } => {
            let fa = fold_term(a)?;
            let fb = fold_term(b)?;
            if let (E::Const { value: va }, E::Const { value: vb }) = (&fa, &fb) {
                let holds = match c {
                    C::Le { .. } => va <= vb,
                    C::Lt { .. } => va < vb,
                    C::Eq { .. } => va == vb,
                    _ => unreachable!(),
                };
                Ok(if holds {
                    kernel_true_c()
                } else {
                    kernel_false_c()
                })
            } else {
                Ok(match c {
                    C::Le { .. } => C::le(fa, fb),
                    C::Lt { .. } => C::lt(fa, fb),
                    C::Eq { .. } => C::eq(fa, fb),
                    _ => unreachable!(),
                })
            }
        }
        C::And { xs } | C::Or { xs } => {
            let is_and = matches!(c, C::And { .. });
            let mut ys = Vec::with_capacity(xs.len());
            for x in xs {
                ys.push(fold_cond(x)?);
            }
            if is_and {
                if ys.iter().any(is_fc) {
                    return Ok(kernel_false_c());
                }
                let zs: Vec<C> = ys.into_iter().filter(|y| !is_tc(y)).collect();
                Ok(if zs.is_empty() {
                    kernel_true_c()
                } else if zs.len() == 1 {
                    zs.into_iter().next().unwrap()
                } else {
                    C::and(zs)
                })
            } else {
                if ys.iter().any(is_tc) {
                    return Ok(kernel_true_c());
                }
                let zs: Vec<C> = ys.into_iter().filter(|y| !is_fc(y)).collect();
                Ok(if zs.is_empty() {
                    kernel_false_c()
                } else if zs.len() == 1 {
                    zs.into_iter().next().unwrap()
                } else {
                    C::or(zs)
                })
            }
        }
        C::Not { x } => {
            let fx = fold_cond(x)?;
            Ok(if is_tc(&fx) {
                kernel_false_c()
            } else if is_fc(&fx) {
                kernel_true_c()
            } else {
                C::not(fx)
            })
        }
        C::Flag { .. } | C::All { .. } => Err("a loop reads no flag".into()),
    }
}

fn plain_subst_e(e: &E, vars: &IndexMap<String, E>) -> Result<E, String> {
    match e {
        E::Var { name } => Ok(vars.get(name).cloned().unwrap_or_else(|| e.clone())),
        E::Const { .. } => Ok(e.clone()),
        E::Mul { k, a } => Ok(E::mul(*k, plain_subst_e(a, vars)?)),
        E::Proj { k, a } => Ok(E::Proj {
            k: *k,
            a: Box::new(plain_subst_e(a, vars)?),
        }),
        E::If { c, then, els } => Ok(E::ite(
            plain_subst_c(c, vars)?,
            plain_subst_e(then, vars)?,
            plain_subst_e(els, vars)?,
        )),
        E::Get { map, key } => Ok(E::get(map.clone(), plain_subst_e(key, vars)?)),
        E::Add { a, b } => Ok(E::add(plain_subst_e(a, vars)?, plain_subst_e(b, vars)?)),
        E::Sub { a, b } => Ok(E::sub(plain_subst_e(a, vars)?, plain_subst_e(b, vars)?)),
        E::Min { a, b } => Ok(E::min(plain_subst_e(a, vars)?, plain_subst_e(b, vars)?)),
        E::Max { a, b } => Ok(E::max(plain_subst_e(a, vars)?, plain_subst_e(b, vars)?)),
        E::Prod { a, b } => Ok(E::prod(plain_subst_e(a, vars)?, plain_subst_e(b, vars)?)),
        E::Tup { a, b } => Ok(E::tup(plain_subst_e(a, vars)?, plain_subst_e(b, vars)?)),
    }
}

fn plain_subst_c(c: &C, vars: &IndexMap<String, E>) -> Result<C, String> {
    match c {
        C::Flag { .. } | C::All { .. } => Err("a loop reads no flag".into()),
        C::Not { x } => Ok(C::not(plain_subst_c(x, vars)?)),
        C::And { xs } => {
            let mut out = Vec::with_capacity(xs.len());
            for x in xs {
                out.push(plain_subst_c(x, vars)?);
            }
            Ok(C::and(out))
        }
        C::Or { xs } => {
            let mut out = Vec::with_capacity(xs.len());
            for x in xs {
                out.push(plain_subst_c(x, vars)?);
            }
            Ok(C::or(out))
        }
        C::Lt { a, b } => Ok(C::lt(plain_subst_e(a, vars)?, plain_subst_e(b, vars)?)),
        C::Le { a, b } => Ok(C::le(plain_subst_e(a, vars)?, plain_subst_e(b, vars)?)),
        C::Eq { a, b } => Ok(C::eq(plain_subst_e(a, vars)?, plain_subst_e(b, vars)?)),
    }
}

pub fn fold_pinned(c: &C, pins: &[(String, u64)]) -> Result<C, String> {
    let mut vars = IndexMap::new();
    for (n, x) in pins {
        vars.insert(n.clone(), E::konst(*x));
    }
    fold_cond(&plain_subst_c(c, &vars)?)
}

pub fn pin_c(pins: &[(String, u64)]) -> C {
    if pins.is_empty() {
        kernel_true_c()
    } else if pins.len() == 1 {
        C::eq(E::var(pins[0].0.clone()), E::konst(pins[0].1))
    } else {
        C::and(vec![
            C::eq(E::var(pins[0].0.clone()), E::konst(pins[0].1)),
            pin_c(&pins[1..]),
        ])
    }
}

pub fn cover_goal(set: &C, cases: &[RecurCase]) -> Goal {
    let mut hyps = vec![set.clone()];
    for c in cases {
        hyps.push(C::not(C::and(vec![pin_c(&c.pins), c.cond.clone()])));
    }
    Goal::new("the set is covered by its cases", hyps)
}

pub fn case_goals(
    l: &Loop,
    set: &C,
    wit: &IndexMap<String, E>,
    cases: &[RecurCase],
) -> Result<Vec<Goal>, String> {
    let true_c = kernel_true_c();
    let mut out = Vec::with_capacity(cases.len());
    for c in cases {
        let mut pin_vars = IndexMap::new();
        for (n, x) in &c.pins {
            pin_vars.insert(n.clone(), E::konst(*x));
        }
        let mut w = IndexMap::new();
        for (n, t) in wit {
            w.insert(n.clone(), fold_term(&plain_subst_e(t, &pin_vars)?)?);
        }
        for (n, x) in &c.pins {
            w.insert(n.clone(), E::konst(*x));
        }
        let mut b = w.clone();
        for (n, t) in &l.body {
            b.insert(n.clone(), fold_term(&plain_subst_e(t, &w)?)?);
        }
        let neg = C::not(C::and(vec![
            fold_cond(&plain_subst_c(&l.cond, &w)?)?,
            fold_cond(&plain_subst_c(l.assume.as_ref().unwrap_or(&true_c), &w)?)?,
            fold_cond(&plain_subst_c(set, &b)?)?,
        ]));
        let label = c
            .pins
            .iter()
            .map(|(n, x)| format!("{n} = {x}"))
            .collect::<Vec<_>>()
            .join(", ");
        out.push(Goal::new(
            format!("{} never ends: the set is closed where {label}", l.name),
            vec![fold_pinned(&c.cond, &c.pins)?, neg],
        ));
    }
    Ok(out)
}

pub fn check_recur_cases(l: &Loop, r: &RecurCases) -> bool {
    let mut scope_vars = l.params.clone();
    scope_vars.extend(l.state.keys().cloned());
    for c in &r.cases {
        if in_scope_cs(&format!("{}'s case", l.name), [&c.cond], &scope_vars, &[], &[]).is_err() {
            return false;
        }
        let mut pin_names = HashSet::new();
        if !natural_c(&c.cond)
            || !c.pins.iter().all(|(n, x)| {
                scope_vars.iter().any(|s| s == n) && *x <= SAFE_MAX as u64 && pin_names.insert(n.as_str())
            })
        {
            return false;
        }
    }
    let Ok(true) = stem_ok(l, &r.start, &r.stem, &r.set, &r.wit) else {
        return false;
    };
    if !check(&cover_goal(&r.set, &r.cases), &r.cover) {
        return false;
    }
    let Ok(goals) = case_goals(l, &r.set, &r.wit, &r.cases) else {
        return false;
    };
    r.cases
        .iter()
        .zip(goals.iter())
        .all(|(c, g)| check(g, &c.tree))
}

// --- Folds (structural induction over binary trees) ----------------------------------------------

pub fn fold_obligations(f: &Fold, laws: &[Law]) -> Result<Vec<Goal>, String> {
    if !f.leaf.values().all(natural)
        || !f.node.values().all(natural)
        || !laws.iter().all(|law| {
            law.forall.is_none()
                && law.keys.as_ref().is_none_or(|ks| ks.is_empty())
                && natural_c(&law.holds)
                && !mentions(&law.holds, &f.inputs)
        })
    {
        return Err("outside the kernel".into());
    }
    let names: Vec<String> = f.leaf.keys().cloned().collect();
    let mut all_names = f.params.clone();
    all_names.extend(f.inputs.iter().cloned());
    all_names.extend(names.iter().cloned());
    distinct(&f.name, &all_names)?;

    let copies: Vec<String> = names
        .iter()
        .flat_map(|n| [format!("l_{n}"), format!("r_{n}")])
        .collect();
    for name in &all_names {
        if copies.iter().any(|c| c == name) {
            return Err(format!(
                "{}: {name} is a name of the fold and a child's copy (l_<name>, r_<name>)",
                f.name
            ));
        }
    }
    let mut leaf_sorted = names.clone();
    leaf_sorted.sort();
    let mut node_sorted: Vec<String> = f.node.keys().cloned().collect();
    node_sorted.sort();
    if leaf_sorted != node_sorted {
        return Err(format!("{}'s leaf and node set the same names", f.name));
    }

    let mut params_inputs = f.params.clone();
    params_inputs.extend(f.inputs.iter().cloned());
    in_scope_es(
        &format!("{}'s leaf", f.name),
        f.leaf.values(),
        &params_inputs,
        &[],
        &[],
    )?;
    if let Some(a) = &f.assume {
        in_scope_cs(
            &format!("{}'s leaf", f.name),
            [a],
            &params_inputs,
            &[],
            &[],
        )?;
    }

    let mut node_vars = params_inputs.clone();
    node_vars.extend(copies);
    in_scope_es(
        &format!("{}'s node", f.name),
        f.node.values(),
        &node_vars,
        &[],
        &[],
    )?;
    if let Some(p) = &f.pre {
        in_scope_cs(
            &format!("{}'s precondition", f.name),
            [p],
            &f.params,
            &[],
            &[],
        )?;
    }
    let mut param_names = f.params.clone();
    param_names.extend(names.iter().cloned());
    in_scope_cs(
        &format!("{}'s laws", f.name),
        laws.iter().map(|law| &law.holds),
        &param_names,
        &[],
        &[],
    )?;

    let side = |prefix: &str| -> Subst {
        let mut vars = IndexMap::new();
        for n in &names {
            vars.insert(n.clone(), E::var(format!("{prefix}{n}")));
        }
        Subst::vars_only(vars)
    };
    let mut assume = pre_of(&f.params, f.pre.as_ref())?;
    if let Some(a) = &f.assume {
        assume.push(a.clone());
    }
    let leaf = run_holds(run_from(Subst::vars_only(f.leaf.clone())), &assume)?;
    let mut node_hyps = assume;
    let l_sub = side("l_");
    let r_sub = side("r_");
    for h in laws {
        node_hyps.push(try_subst_c(&h.holds, &l_sub)?);
        node_hyps.push(try_subst_c(&h.holds, &r_sub)?);
    }
    let node = run_step(
        run_holds(run_from(Subst::empty()), &node_hyps)?,
        &Update {
            vars: f.node.clone(),
            maps: IndexMap::new(),
        },
    )?;
    let has_word = has_word_division_fold(f) || laws.iter().any(has_word_division_law);
    let mut out = Vec::with_capacity(laws.len() * 2);
    for law in laws {
        out.push(make_goal(
            format!("{} @leaf", law.name),
            &leaf,
            at_end(&leaf, &law.holds)?,
            has_word,
        ));
        out.push(make_goal(
            format!("{} @node", law.name),
            &node,
            at_end(&node, &law.holds)?,
            has_word,
        ));
    }
    Ok(out)
}

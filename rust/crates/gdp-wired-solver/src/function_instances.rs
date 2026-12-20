//! Function-fact instantiation (`div$k`/`mod$k`/user functions) and opt-in sorted
//! multi-argument function-instance discovery (port of `kernel/function-instances.ts` and
//! `kernel/prove.ts`'s `fnKeys` / `withFacts` / `match` / `matchMany`).
//!
//! Untrusted search only: proposes ordinary `Instances` of existing guarded facts.

use gdp_wired_ir::{BigInt, C, E, Goal, Instances, Law, Machine, SAFE_MAX};
use indexmap::{IndexMap, IndexSet};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, HashMap, HashSet};

/// Left-nested pairing `(a + b)^2 + b` matching `core/machine.ts`'s `pairE`.
pub fn pair_e(a: E, b: E) -> E {
    let s = E::add(a, b.clone());
    E::add(E::prod(s.clone(), s), b)
}

/// Encodes multi-argument function calls into one natural key (`argsKey` in `core/machine.ts`).
pub fn args_key(args: &[E]) -> E {
    assert!(!args.is_empty(), "args_key requires at least one argument");
    args[1..]
        .iter()
        .cloned()
        .fold(args[0].clone(), pair_e)
}

/// Decodes a multi-argument paired key of arity `n` (`pairedArgs` in `core/machine.ts`).
pub fn paired_args(key: &E, n: usize) -> Option<Vec<E>> {
    if n == 0 {
        return None;
    }
    if n == 1 {
        return Some(vec![key.clone()]);
    }
    if let E::Add { a, b } = key {
        if let E::Prod { a: pa, b: pb } = a.as_ref() {
            if let E::Add { a: sa, b: sb } = pa.as_ref() {
                if pa == pb && sb == b {
                    let mut first = paired_args(sa, n - 1)?;
                    first.push((**b).clone());
                    return Some(first);
                }
            }
        }
    }
    None
}

// --- Core structural matching & radix matching (from `prove.ts`) ---------------------------------

fn radix(e: &E) -> Option<Vec<(E, u64)>> {
    let mut out = Vec::new();
    fn go(x: &E, k: u64, out: &mut Vec<(E, u64)>) -> bool {
        match x {
            E::Add { a, b } => go(a, k, out) && go(b, k, out),
            E::Mul { k: mk, a } => match k.checked_mul(*mk) {
                Some(nk) => go(a, nk, out),
                None => false,
            },
            E::Var { .. } | E::Get { .. } => {
                out.push((x.clone(), k));
                true
            }
            _ => false,
        }
    }
    if !go(e, 1, &mut out) || out.len() < 2 {
        return None;
    }
    out.sort_by_key(|b| std::cmp::Reverse(b.1));
    if out.windows(2).all(|w| w[0].1 != w[1].1) {
        Some(out)
    } else {
        None
    }
}

/// Structural (and radix-sum) multi-variable pattern matcher (`matchMany` in `kernel/prove.ts`).
pub fn match_many(pattern: &E, term: &E, xs: &[String]) -> Option<IndexMap<String, E>> {
    let mut bound: IndexMap<String, E> = IndexMap::new();
    fn go_e(p: &E, t: &E, xs: &[String], bound: &mut IndexMap<String, E>) -> bool {
        if let E::Var { name } = p {
            if xs.iter().any(|x| x == name) {
                if let Some(prev) = bound.get(name) {
                    return prev == t;
                }
                bound.insert(name.clone(), t.clone());
                return true;
            }
        }
        match (p, t) {
            (E::Var { name: a }, E::Var { name: b }) => a == b,
            (E::Const { value: a }, E::Const { value: b }) => a == b,
            (E::Add { a: a1, b: b1 }, E::Add { a: a2, b: b2 })
            | (E::Sub { a: a1, b: b1 }, E::Sub { a: a2, b: b2 })
            | (E::Min { a: a1, b: b1 }, E::Min { a: a2, b: b2 })
            | (E::Max { a: a1, b: b1 }, E::Max { a: a2, b: b2 })
            | (E::Prod { a: a1, b: b1 }, E::Prod { a: a2, b: b2 })
            | (E::Tup { a: a1, b: b1 }, E::Tup { a: a2, b: b2 }) => {
                go_e(a1, a2, xs, bound) && go_e(b1, b2, xs, bound)
            }
            (E::Mul { k: k1, a: a1 }, E::Mul { k: k2, a: a2 }) => {
                k1 == k2 && go_e(a1, a2, xs, bound)
            }
            (E::Proj { k: k1, a: a1 }, E::Proj { k: k2, a: a2 }) => {
                k1 == k2 && go_e(a1, a2, xs, bound)
            }
            (E::Get { map: m1, key: k1 }, E::Get { map: m2, key: k2 }) => {
                m1 == m2 && go_e(k1, k2, xs, bound)
            }
            (
                E::If {
                    c: c1,
                    then: t1,
                    els: e1,
                },
                E::If {
                    c: c2,
                    then: t2,
                    els: e2,
                },
            ) => go_c(c1, c2, xs, bound) && go_e(t1, t2, xs, bound) && go_e(e1, e2, xs, bound),
            _ => false,
        }
    }
    fn go_c(p: &C, t: &C, xs: &[String], bound: &mut IndexMap<String, E>) -> bool {
        match (p, t) {
            (C::Flag { name: a }, C::Flag { name: b }) => a == b,
            (C::Not { x: a }, C::Not { x: b }) => go_c(a, b, xs, bound),
            (C::And { xs: a }, C::And { xs: b }) | (C::Or { xs: a }, C::Or { xs: b }) => {
                a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| go_c(x, y, xs, bound))
            }
            (C::Lt { a: a1, b: b1 }, C::Lt { a: a2, b: b2 })
            | (C::Le { a: a1, b: b1 }, C::Le { a: a2, b: b2 })
            | (C::Eq { a: a1, b: b1 }, C::Eq { a: a2, b: b2 }) => {
                go_e(a1, a2, xs, bound) && go_e(b1, b2, xs, bound)
            }
            _ => false,
        }
    }
    if go_e(pattern, term, xs, &mut bound) {
        return Some(bound);
    }
    let p_rad = radix(pattern)?;
    let t_rad = radix(term)?;
    if p_rad.len() != t_rad.len()
        || p_rad
            .iter()
            .zip(t_rad.iter())
            .any(|((_, c1), (_, c2))| c1 != c2)
    {
        return None;
    }
    let mut out: IndexMap<String, E> = IndexMap::new();
    for ((pe, _), (te, _)) in p_rad.iter().zip(t_rad.iter()) {
        if let E::Var { name } = pe {
            if xs.iter().any(|x| x == name) {
                if let Some(prev) = out.get(name) {
                    if prev != te {
                        return None;
                    }
                } else {
                    out.insert(name.clone(), te.clone());
                }
                continue;
            }
        }
        if pe != te {
            return None;
        }
    }
    Some(out)
}

/// Single-variable structural matcher (`match` in `kernel/prove.ts`).
pub fn match_term(pattern: &E, term: &E, x: &str) -> Option<E> {
    let xs = vec![x.to_string()];
    let b = match_many(pattern, term, &xs)?;
    b.get(x).cloned()
}

/// Collects every key argument at which `goals` invoke any declared function (including `div$k` / `mod$k`).
pub fn fn_keys(m: &Machine, goals: &[Goal]) -> Vec<E> {
    let fn_names: HashSet<&str> = m
        .fns
        .as_ref()
        .map(|fs| fs.keys().map(|s| s.as_str()).collect())
        .unwrap_or_default();
    let mut out: IndexSet<E> = IndexSet::new();
    let mut seen_e: HashSet<E> = HashSet::new();
    let mut seen_c: HashSet<C> = HashSet::new();

    fn walk_e(
        e: &E,
        fn_names: &HashSet<&str>,
        out: &mut IndexSet<E>,
        seen_e: &mut HashSet<E>,
        seen_c: &mut HashSet<C>,
    ) {
        if !seen_e.insert(e.clone()) {
            return;
        }
        match e {
            E::Var { .. } | E::Const { .. } => {}
            E::Get { map, key } => {
                if fn_names.contains(map.as_str())
                    || map.starts_with("div$")
                    || map.starts_with("mod$")
                {
                    out.insert((**key).clone());
                }
                walk_e(key, fn_names, out, seen_e, seen_c);
            }
            E::Mul { a, .. } | E::Proj { a, .. } => walk_e(a, fn_names, out, seen_e, seen_c),
            E::Add { a, b }
            | E::Sub { a, b }
            | E::Min { a, b }
            | E::Max { a, b }
            | E::Prod { a, b }
            | E::Tup { a, b } => {
                walk_e(a, fn_names, out, seen_e, seen_c);
                walk_e(b, fn_names, out, seen_e, seen_c);
            }
            E::If { c, then, els } => {
                walk_c(c, fn_names, out, seen_e, seen_c);
                walk_e(then, fn_names, out, seen_e, seen_c);
                walk_e(els, fn_names, out, seen_e, seen_c);
            }
        }
    }

    fn walk_c(
        c: &C,
        fn_names: &HashSet<&str>,
        out: &mut IndexSet<E>,
        seen_e: &mut HashSet<E>,
        seen_c: &mut HashSet<C>,
    ) {
        if !seen_c.insert(c.clone()) {
            return;
        }
        match c {
            C::Flag { .. } => {}
            C::All { c: inner, .. } => walk_c(inner, fn_names, out, seen_e, seen_c),
            C::Not { x } => walk_c(x, fn_names, out, seen_e, seen_c),
            C::And { xs } | C::Or { xs } => {
                for y in xs {
                    walk_c(y, fn_names, out, seen_e, seen_c);
                }
            }
            C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
                walk_e(a, fn_names, out, seen_e, seen_c);
                walk_e(b, fn_names, out, seen_e, seen_c);
            }
        }
    }

    for g in goals {
        for h in &g.hyps {
            walk_c(h, &fn_names, &mut out, &mut seen_e, &mut seen_c);
        }
    }
    out.into_iter().collect()
}

fn flat_tuples(keys: &[E], n: usize) -> Vec<E> {
    if n == 0 || keys.is_empty() {
        return Vec::new();
    }
    if n == 1 {
        return keys.to_vec();
    }
    let rest = flat_tuples(keys, n - 1);
    let stride = n - 1;
    let mut out = Vec::new();
    for a in keys {
        for chunk in rest.chunks(stride) {
            out.push(a.clone());
            out.extend(chunk.iter().cloned());
        }
    }
    out
}

/// Extends `inst` with instances of `m.facts` triggered by function calls at `keys`
/// (`withFacts` in `kernel/prove.ts`).
pub fn with_facts(m: &Machine, inst: &Instances, keys: &[E]) -> Instances {
    let mut out = inst.clone();
    let Some(facts) = &m.facts else {
        return out;
    };
    for f in facts {
        let Some(ref forall) = f.forall else {
            continue;
        };
        let extra_keys = f.keys.as_deref().unwrap_or(&[]);
        if !extra_keys.is_empty() {
            let mut vars = vec![forall.clone()];
            vars.extend(extra_keys.iter().cloned());
            let fact_goal = Goal::new("", vec![f.holds.clone()]);
            let reads = fn_keys(m, &[fact_goal]);
            if reads.is_empty() {
                out.insert(f.name.clone(), flat_tuples(keys, vars.len()));
                continue;
            }
            let mut partial: Vec<IndexMap<String, E>> = Vec::new();
            for pat in &reads {
                for key in keys {
                    if let Some(b) = match_many(pat, key, &vars) {
                        partial.push(b);
                    }
                }
            }
            let is_whole = |b: &IndexMap<String, E>| vars.iter().all(|x| b.contains_key(x));
            let agree = |a: &IndexMap<String, E>, b: &IndexMap<String, E>| {
                b.iter().all(|(x, e)| a.get(x).is_none_or(|ae| ae == e))
            };
            let mut found: Vec<IndexMap<String, E>> = Vec::new();
            for p in &partial {
                if is_whole(p) {
                    found.push(p.clone());
                }
            }
            for i in 0..partial.len() {
                for j in (i + 1)..partial.len() {
                    if agree(&partial[i], &partial[j]) {
                        let mut merged = partial[i].clone();
                        for (k, v) in &partial[j] {
                            merged.insert(k.clone(), v.clone());
                        }
                        if is_whole(&merged) {
                            found.push(merged);
                        }
                    }
                }
            }
            let mut entries = out.get(&f.name).cloned().unwrap_or_default();
            let mut seen: HashSet<Vec<E>> = HashSet::new();
            for chunk in entries.chunks(vars.len()) {
                if chunk.len() == vars.len() {
                    seen.insert(chunk.to_vec());
                }
            }
            for b in found {
                let tuple: Vec<E> = vars.iter().map(|x| b[x].clone()).collect();
                if seen.insert(tuple.clone()) {
                    entries.extend(tuple);
                }
            }
            out.insert(f.name.clone(), entries);
        } else {
            let mut entries = out.get(&f.name).cloned().unwrap_or_default();
            let mut seen: HashSet<E> = entries.iter().cloned().collect();
            let fact_goal = Goal::new("", vec![f.holds.clone()]);
            let reads = fn_keys(m, &[fact_goal]);
            let mut candidates: Vec<E> = keys.to_vec();
            for pat in &reads {
                for key in keys {
                    if let Some(b) = match_term(pat, key, forall) {
                        candidates.push(b);
                    }
                }
            }
            for e in candidates {
                if seen.insert(e.clone()) {
                    entries.push(e);
                }
            }
            out.insert(f.name.clone(), entries);
        }
    }
    out
}

// --- Opt-in sorted function-instance search (`kernel/function-instances.ts`) ---------------------

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct FunctionSortFn {
    pub args: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub result: Option<String>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct FunctionSortMap {
    pub result: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub args: Option<Vec<String>>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct FunctionInstanceLimits {
    pub work: usize,
    pub candidates: usize,
    pub tuples: usize,
    pub depth: usize,
}

impl Default for FunctionInstanceLimits {
    fn default() -> Self {
        Self {
            work: 500_000,
            candidates: 32,
            tuples: 256,
            depth: 4,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct FunctionInstanceSpec {
    pub sorts: BTreeMap<String, String>,
    pub functions: BTreeMap<String, FunctionSortFn>,
    #[serde(default)]
    pub maps: BTreeMap<String, FunctionSortMap>,
    #[serde(default)]
    pub variables: BTreeMap<String, String>,
    #[serde(default)]
    pub limits: FunctionInstanceLimits,
}

#[derive(Clone, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
pub struct FunctionInstanceStats {
    pub work: usize,
    pub matched: usize,
    pub generated: usize,
    pub candidates: usize,
    pub cyclic: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FunctionInstanceResult {
    Complete {
        instances: Instances,
        stats: FunctionInstanceStats,
    },
    Limited {
        reason: String,
        stats: FunctionInstanceStats,
    },
}

fn tick(stats: &mut FunctionInstanceStats, limit: usize, n: usize) -> Result<(), String> {
    if n > limit.saturating_sub(stats.work) {
        return Err("function-instantiation work limit".into());
    }
    stats.work += n;
    Ok(())
}

fn call_args(
    e: &E,
    arity: usize,
    stats: &mut FunctionInstanceStats,
    work_limit: usize,
) -> Result<Option<Vec<E>>, String> {
    if let Some(direct) = paired_args(e, arity) {
        return Ok(Some(direct));
    }
    let E::Const { value } = *e else {
        return Ok(None);
    };
    if value > SAFE_MAX as u64 {
        return Ok(None);
    }
    let mut out = Vec::with_capacity(arity);
    let mut z = BigInt::from(value);
    for _ in 1..arity {
        let mut lo = BigInt::zero();
        let mut hi = &z + &BigInt::one();
        while (&hi - &lo) > BigInt::one() {
            tick(stats, work_limit, 1)?;
            let sum = &lo + &hi;
            let (mid, _) = sum.div_rem(&BigInt::from(2u64));
            if (&mid * &mid) <= z {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        let b = &z - &(&lo * &lo);
        if b > lo {
            return Ok(None);
        }
        let b_u64 = b.to_u64().ok_or_else(|| "overflow decoding paired const".to_string())?;
        out.push(E::konst(b_u64));
        z = &lo - &b;
    }
    let z_u64 = z.to_u64().ok_or_else(|| "overflow decoding paired const".to_string())?;
    out.push(E::konst(z_u64));
    out.reverse();
    Ok(Some(out))
}

#[derive(Clone)]
struct FnRead {
    name: String,
    args: Vec<E>,
}

struct SortedFact {
    law: Law,
    vars: Vec<String>,
    sorts: Vec<String>,
    patterns: Vec<FnRead>,
}

#[derive(Clone)]
struct Candidate {
    e: E,
    priority: u8,
    depth: usize,
}

/// Returns true if `m` has guarded quantified facts matching functions declared in `spec`.
pub fn has_function_instances(m: &Machine, spec: &FunctionInstanceSpec) -> bool {
    let has_guarded = m.facts.as_deref().unwrap_or(&[]).iter().any(|f| {
        f.forall.is_some()
            && matches!(
                &f.holds,
                C::Or { xs } if xs.len() == 2 && matches!(xs[0], C::Not { .. })
            )
    });
    if !has_guarded {
        return false;
    }
    let Some(fns) = &m.fns else {
        return false;
    };
    spec.functions.keys().any(|name| fns.contains_key(name))
}

/// Proposes sorted multi-argument function-fact instances for `m` on `goals` (`extendFunctionInstances`).
pub fn extend_function_instances(
    m: &Machine,
    spec: &FunctionInstanceSpec,
    input: &Instances,
    goals: &[Goal],
) -> FunctionInstanceResult {
    let mut stats = FunctionInstanceStats::default();
    let limits = &spec.limits;

    // Validate sorts/functions/maps
    for (sort, param) in &spec.sorts {
        if sort.is_empty() || param.is_empty() {
            return FunctionInstanceResult::Limited {
                reason: "invalid function-instantiation sort".into(),
                stats,
            };
        }
    }
    for d in spec.functions.values() {
        if let Some(r) = &d.result {
            if !spec.sorts.contains_key(r) {
                return FunctionInstanceResult::Limited {
                    reason: "unknown result sort".into(),
                    stats,
                };
            }
        }
        if d.args.is_empty() || d.args.iter().any(|s| !spec.sorts.contains_key(s)) {
            return FunctionInstanceResult::Limited {
                reason: "unknown argument sort".into(),
                stats,
            };
        }
    }
    for d in spec.maps.values() {
        if !spec.sorts.contains_key(&d.result) {
            return FunctionInstanceResult::Limited {
                reason: "unknown result sort".into(),
                stats,
            };
        }
        if let Some(args) = &d.args {
            if args.is_empty() || args.iter().any(|s| !spec.sorts.contains_key(s)) {
                return FunctionInstanceResult::Limited {
                    reason: "unknown argument sort".into(),
                    stats,
                };
            }
        }
    }

    match extend_inner(m, spec, input, goals, limits, &mut stats) {
        Ok(instances) => FunctionInstanceResult::Complete { instances, stats },
        Err(reason) => FunctionInstanceResult::Limited { reason, stats },
    }
}

fn extend_inner(
    m: &Machine,
    spec: &FunctionInstanceSpec,
    input: &Instances,
    goals: &[Goal],
    limits: &FunctionInstanceLimits,
    stats: &mut FunctionInstanceStats,
) -> Result<Instances, String> {
    let mut by_param: HashMap<&str, Vec<&str>> = HashMap::new();
    for (s, p) in &spec.sorts {
        by_param.entry(p.as_str()).or_default().push(s.as_str());
    }

    let mut facts: Vec<SortedFact> = Vec::new();
    for law in m.facts.as_deref().unwrap_or(&[]) {
        let Some(ref forall) = law.forall else {
            continue;
        };
        let C::Or { xs } = &law.holds else {
            continue;
        };
        if xs.len() != 2 {
            continue;
        }
        let C::Not { x: guard } = &xs[0] else {
            continue;
        };
        tick(stats, limits.work, 1)?;
        let mut vars = vec![forall.clone()];
        if let Some(ks) = &law.keys {
            vars.extend(ks.iter().cloned());
        }
        let mut types: HashMap<String, String> = HashMap::new();
        fn collect_guard_types(
            c: &C,
            vars: &[String],
            by_param: &HashMap<&str, Vec<&str>>,
            types: &mut HashMap<String, String>,
            stats: &mut FunctionInstanceStats,
            work_limit: usize,
        ) -> Result<(), String> {
            tick(stats, work_limit, 1)?;
            match c {
                C::All { .. } | C::Flag { .. } => Ok(()),
                C::Not { x } => collect_guard_types(x, vars, by_param, types, stats, work_limit),
                C::And { xs } | C::Or { xs } => {
                    for y in xs {
                        collect_guard_types(y, vars, by_param, types, stats, work_limit)?;
                    }
                    Ok(())
                }
                C::Lt { a, b } => {
                    if let (E::Var { name: an }, E::Var { name: bn }) = (a.as_ref(), b.as_ref()) {
                        if vars.iter().any(|v| v == an) {
                            if let Some(ss) = by_param.get(bn.as_str()) {
                                if ss.len() == 1 {
                                    types.insert(an.clone(), ss[0].to_string());
                                }
                            }
                        }
                    }
                    Ok(())
                }
                _ => Ok(()),
            }
        }
        collect_guard_types(guard, &vars, &by_param, &mut types, stats, limits.work)?;
        if vars.iter().any(|v| !types.contains_key(v)) {
            continue;
        }
        let mut patterns = Vec::new();
        fn collect_patterns_e(
            e: &E,
            m: &Machine,
            spec: &FunctionInstanceSpec,
            patterns: &mut Vec<FnRead>,
            stats: &mut FunctionInstanceStats,
            work_limit: usize,
        ) -> Result<(), String> {
            tick(stats, work_limit, 1)?;
            match e {
                E::Var { .. } | E::Const { .. } => Ok(()),
                E::Get { map, key } => {
                    if let Some(d) = spec.functions.get(map) {
                        let arity = m
                            .fns
                            .as_ref()
                            .and_then(|fs| fs.get(map))
                            .and_then(|f| f.arity)
                            .unwrap_or(1);
                        if d.args.len() == arity {
                            if let Some(args) = call_args(key, d.args.len(), stats, work_limit)? {
                                patterns.push(FnRead {
                                    name: map.clone(),
                                    args,
                                });
                            }
                        }
                    }
                    collect_patterns_e(key, m, spec, patterns, stats, work_limit)
                }
                E::Mul { a, .. } | E::Proj { a, .. } => {
                    collect_patterns_e(a, m, spec, patterns, stats, work_limit)
                }
                E::Add { a, b }
                | E::Sub { a, b }
                | E::Min { a, b }
                | E::Max { a, b }
                | E::Prod { a, b }
                | E::Tup { a, b } => {
                    collect_patterns_e(a, m, spec, patterns, stats, work_limit)?;
                    collect_patterns_e(b, m, spec, patterns, stats, work_limit)
                }
                E::If { c, then, els } => {
                    collect_patterns_c(c, m, spec, patterns, stats, work_limit)?;
                    collect_patterns_e(then, m, spec, patterns, stats, work_limit)?;
                    collect_patterns_e(els, m, spec, patterns, stats, work_limit)
                }
            }
        }
        fn collect_patterns_c(
            c: &C,
            m: &Machine,
            spec: &FunctionInstanceSpec,
            patterns: &mut Vec<FnRead>,
            stats: &mut FunctionInstanceStats,
            work_limit: usize,
        ) -> Result<(), String> {
            match c {
                C::All { .. } | C::Flag { .. } => Ok(()),
                C::Not { x } => collect_patterns_c(x, m, spec, patterns, stats, work_limit),
                C::And { xs } | C::Or { xs } => {
                    for y in xs {
                        collect_patterns_c(y, m, spec, patterns, stats, work_limit)?;
                    }
                    Ok(())
                }
                C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
                    collect_patterns_e(a, m, spec, patterns, stats, work_limit)?;
                    collect_patterns_e(b, m, spec, patterns, stats, work_limit)
                }
            }
        }
        collect_patterns_c(&law.holds, m, spec, &mut patterns, stats, limits.work)?;
        if !patterns.is_empty() {
            let sorts = vars.iter().map(|v| types[v].clone()).collect();
            facts.push(SortedFact {
                law: law.clone(),
                vars,
                sorts,
                patterns,
            });
        }
    }

    if facts.is_empty() {
        return Ok(with_facts(m, input, &fn_keys(m, goals)));
    }

    let mut pools: IndexMap<String, IndexMap<E, Candidate>> = spec
        .sorts
        .keys()
        .map(|s| (s.clone(), IndexMap::new()))
        .collect();

    let add_cand = |pools: &mut IndexMap<String, IndexMap<E, Candidate>>,
                    sort: &str,
                    e: E,
                    priority: u8,
                    depth: usize,
                    stats: &mut FunctionInstanceStats|
     -> Result<bool, String> {
        let Some(pool) = pools.get_mut(sort) else {
            return Ok(false);
        };
        if let Some(had) = pool.get_mut(&e) {
            if priority < had.priority {
                had.priority = priority;
            }
            return Ok(false);
        }
        if pool.len() >= limits.candidates {
            return Err(format!("function-instantiation candidate limit for {sort}"));
        }
        tick(stats, limits.work, 1)?;
        pool.insert(e.clone(), Candidate { e, priority, depth });
        stats.candidates += 1;
        Ok(true)
    };

    fn variable_sort<'a>(spec: &'a FunctionInstanceSpec, name: &str) -> Option<&'a str> {
        spec.variables
            .get(name)
            .or_else(|| name.strip_suffix('#').and_then(|s| spec.variables.get(s)))
            .map(|s| s.as_str())
    }

    fn compatible(
        e: &E,
        sort: &str,
        spec: &FunctionInstanceSpec,
        stats: &mut FunctionInstanceStats,
        work_limit: usize,
    ) -> Result<bool, String> {
        tick(stats, work_limit, 1)?;
        match e {
            E::Var { name } => {
                let s = spec
                    .variables
                    .get(name)
                    .or_else(|| name.strip_suffix('#').and_then(|b| spec.variables.get(b)));
                Ok(s.is_none_or(|x| x == sort))
            }
            E::Tup { .. } => Ok(false),
            _ if !matches!(e, E::Const { .. }) && paired_args(e, 2).is_some() => Ok(false),
            E::If { then, els, .. } => {
                Ok(compatible(then, sort, spec, stats, work_limit)?
                    && compatible(els, sort, spec, stats, work_limit)?)
            }
            E::Get { map, key } => {
                if let Some(fn_d) = spec.functions.get(map) {
                    if let Some(res) = &fn_d.result {
                        if res != sort {
                            return Ok(false);
                        }
                    }
                    let Some(xs) = call_args(key, fn_d.args.len(), stats, work_limit)? else {
                        return Ok(false);
                    };
                    for (x, s) in xs.iter().zip(fn_d.args.iter()) {
                        if !compatible(x, s, spec, stats, work_limit)? {
                            return Ok(false);
                        }
                    }
                } else if let Some(mp_d) = spec.maps.get(map) {
                    if mp_d.result != sort {
                        return Ok(false);
                    }
                    if let Some(args) = &mp_d.args {
                        let Some(xs) = call_args(key, args.len(), stats, work_limit)? else {
                            return Ok(false);
                        };
                        for (x, s) in xs.iter().zip(args.iter()) {
                            if !compatible(x, s, spec, stats, work_limit)? {
                                return Ok(false);
                            }
                        }
                    }
                }
                Ok(true)
            }
            _ => Ok(true),
        }
    }

    let mut reads: Vec<FnRead> = Vec::new();
    let mut seen_e: HashSet<E> = HashSet::new();
    let mut seen_c: HashSet<C> = HashSet::new();

    type CandPools = IndexMap<String, IndexMap<E, Candidate>>;
    type AddCandFn<'a> =
        &'a dyn Fn(&mut CandPools, &str, E, u8, usize, &mut FunctionInstanceStats) -> Result<bool, String>;

    #[allow(clippy::too_many_arguments)]
    fn visit_e(
        e: &E,
        m: &Machine,
        spec: &FunctionInstanceSpec,
        pools: &mut CandPools,
        reads: &mut Vec<FnRead>,
        seen_e: &mut HashSet<E>,
        seen_c: &mut HashSet<C>,
        limits: &FunctionInstanceLimits,
        stats: &mut FunctionInstanceStats,
        add_cand: AddCandFn<'_>,
    ) -> Result<(), String> {
        tick(stats, limits.work, 1)?;
        if !seen_e.insert(e.clone()) {
            return Ok(());
        }
        match e {
            E::Var { name } => {
                if let Some(s) = variable_sort(spec, name) {
                    add_cand(pools, s, e.clone(), 1, 0, stats)?;
                }
            }
            E::Const { .. } => {}
            E::Get { map, key } => {
                if let Some(d) = spec.functions.get(map) {
                    if let Some(fdef) = m.fns.as_ref().and_then(|fs| fs.get(map)) {
                        if d.args.len() == fdef.arity.unwrap_or(1) {
                            if let Some(args) = call_args(key, d.args.len(), stats, limits.work)? {
                                let mut all_ok = true;
                                for (arg, s) in args.iter().zip(d.args.iter()) {
                                    if !compatible(arg, s, spec, stats, limits.work)? {
                                        all_ok = false;
                                        break;
                                    }
                                }
                                if all_ok {
                                    reads.push(FnRead {
                                        name: map.clone(),
                                        args: args.clone(),
                                    });
                                    for (arg, s) in args.into_iter().zip(d.args.iter()) {
                                        add_cand(pools, s, arg, 0, 0, stats)?;
                                    }
                                    if let Some(res) = &d.result {
                                        add_cand(pools, res, e.clone(), 1, 0, stats)?;
                                    }
                                }
                            }
                        }
                    }
                }
                if let Some(mp) = spec.maps.get(map) {
                    if compatible(e, &mp.result, spec, stats, limits.work)? {
                        add_cand(pools, &mp.result, e.clone(), 1, 0, stats)?;
                    }
                }
                visit_e(
                    key, m, spec, pools, reads, seen_e, seen_c, limits, stats, add_cand,
                )?;
            }
            E::Mul { a, .. } | E::Proj { a, .. } => {
                visit_e(
                    a, m, spec, pools, reads, seen_e, seen_c, limits, stats, add_cand,
                )?;
            }
            E::Add { a, b }
            | E::Sub { a, b }
            | E::Min { a, b }
            | E::Max { a, b }
            | E::Prod { a, b }
            | E::Tup { a, b } => {
                visit_e(
                    a, m, spec, pools, reads, seen_e, seen_c, limits, stats, add_cand,
                )?;
                visit_e(
                    b, m, spec, pools, reads, seen_e, seen_c, limits, stats, add_cand,
                )?;
            }
            E::If { c, then, els } => {
                scan_c(
                    c, m, spec, pools, reads, seen_e, seen_c, limits, stats, add_cand,
                )?;
                visit_e(
                    then, m, spec, pools, reads, seen_e, seen_c, limits, stats, add_cand,
                )?;
                visit_e(
                    els, m, spec, pools, reads, seen_e, seen_c, limits, stats, add_cand,
                )?;
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn scan_c(
        c: &C,
        m: &Machine,
        spec: &FunctionInstanceSpec,
        pools: &mut CandPools,
        reads: &mut Vec<FnRead>,
        seen_e: &mut HashSet<E>,
        seen_c: &mut HashSet<C>,
        limits: &FunctionInstanceLimits,
        stats: &mut FunctionInstanceStats,
        add_cand: AddCandFn<'_>,
    ) -> Result<(), String> {
        tick(stats, limits.work, 1)?;
        if matches!(c, C::All { .. } | C::Flag { .. }) || !seen_c.insert(c.clone()) {
            return Ok(());
        }
        match c {
            C::Lt { a, b } => {
                if let (E::Var { .. }, E::Var { name: bn }) = (a.as_ref(), b.as_ref()) {
                    let matches: Vec<&String> = spec
                        .sorts
                        .iter()
                        .filter(|(_, p)| *p == bn)
                        .map(|(s, _)| s)
                        .collect();
                    if matches.len() == 1
                        && compatible(a, matches[0], spec, stats, limits.work)?
                    {
                        add_cand(pools, matches[0], (**a).clone(), 1, 0, stats)?;
                    }
                }
                visit_e(
                    a, m, spec, pools, reads, seen_e, seen_c, limits, stats, add_cand,
                )?;
                visit_e(
                    b, m, spec, pools, reads, seen_e, seen_c, limits, stats, add_cand,
                )
            }
            C::Le { a, b } | C::Eq { a, b } => {
                visit_e(
                    a, m, spec, pools, reads, seen_e, seen_c, limits, stats, add_cand,
                )?;
                visit_e(
                    b, m, spec, pools, reads, seen_e, seen_c, limits, stats, add_cand,
                )
            }
            C::Not { x } => scan_c(
                x, m, spec, pools, reads, seen_e, seen_c, limits, stats, add_cand,
            ),
            C::And { xs } | C::Or { xs } => {
                for y in xs {
                    scan_c(
                        y, m, spec, pools, reads, seen_e, seen_c, limits, stats, add_cand,
                    )?;
                }
                Ok(())
            }
            C::All { .. } | C::Flag { .. } => Ok(()),
        }
    }

    for g in goals {
        for h in &g.hyps {
            scan_c(
                h,
                m,
                spec,
                &mut pools,
                &mut reads,
                &mut seen_e,
                &mut seen_c,
                limits,
                stats,
                &add_cand,
            )?;
        }
    }
    let sort_names: Vec<String> = pools.keys().cloned().collect();
    for s in &sort_names {
        add_cand(&mut pools, s, E::konst(0), 3, 0, stats)?;
    }

    // Topological ordering of result-bearing functions (detect cycles)
    let mut funcs: Vec<(&String, &FunctionSortFn)> = spec
        .functions
        .iter()
        .filter(|(name, d)| {
            d.result.is_some()
                && m.fns
                    .as_ref()
                    .is_some_and(|fs| fs.contains_key(name.as_str()))
        })
        .collect();
    let mut rank: HashMap<String, usize> = HashMap::new();
    let mut visiting: HashSet<String> = HashSet::new();
    let mut cyclic = false;
    fn level_of(
        sort: &str,
        funcs: &[(&String, &FunctionSortFn)],
        rank: &mut HashMap<String, usize>,
        visiting: &mut HashSet<String>,
        cyclic: &mut bool,
        stats: &mut FunctionInstanceStats,
        work_limit: usize,
    ) -> Result<usize, String> {
        tick(stats, work_limit, 1)?;
        if visiting.contains(sort) {
            *cyclic = true;
            return Ok(0);
        }
        if let Some(&r) = rank.get(sort) {
            return Ok(r);
        }
        visiting.insert(sort.to_string());
        let mut max_p = 0usize;
        let mut any = false;
        for (_, d) in funcs {
            if d.result.as_deref() == Some(sort) {
                for arg in &d.args {
                    any = true;
                    let l = level_of(arg, funcs, rank, visiting, cyclic, stats, work_limit)?;
                    if l > max_p {
                        max_p = l;
                    }
                }
            }
        }
        visiting.remove(sort);
        let n = if any { max_p + 1 } else { 0 };
        rank.insert(sort.to_string(), n);
        Ok(n)
    }
    for s in &sort_names {
        level_of(s, &funcs, &mut rank, &mut visiting, &mut cyclic, stats, limits.work)?;
    }
    stats.cyclic |= cyclic;
    funcs.sort_by_key(|(_, d)| rank.get(d.result.as_deref().unwrap()).copied().unwrap_or(0));

    let max_rounds = if cyclic { limits.depth + 1 } else { 1 };
    for _ in 0..max_rounds {
        let mut changed = false;
        for (fname, d) in &funcs {
            let res_sort = d.result.as_ref().unwrap();
            let mut arg_cands: Vec<Vec<Candidate>> = Vec::with_capacity(d.args.len());
            for s in &d.args {
                let mut cs: Vec<Candidate> = pools
                    .get(s)
                    .map(|p| p.values().cloned().collect())
                    .unwrap_or_default();
                cs.sort_by_key(|c| c.priority);
                arg_cands.push(cs);
            }
            let mut combos: Vec<Vec<Candidate>> = Vec::new();
            fn gen_combos(
                i: usize,
                arg_cands: &[Vec<Candidate>],
                cur: &mut Vec<Candidate>,
                out: &mut Vec<Vec<Candidate>>,
                stats: &mut FunctionInstanceStats,
                work_limit: usize,
            ) -> Result<(), String> {
                tick(stats, work_limit, 1)?;
                if i == arg_cands.len() {
                    out.push(cur.clone());
                    return Ok(());
                }
                for c in &arg_cands[i] {
                    tick(stats, work_limit, 1)?;
                    cur.push(c.clone());
                    gen_combos(i + 1, arg_cands, cur, out, stats, work_limit)?;
                    cur.pop();
                }
                Ok(())
            }
            let mut cur = Vec::new();
            gen_combos(0, &arg_cands, &mut cur, &mut combos, stats, limits.work)?;
            for xs in combos {
                let depth = 1 + xs.iter().map(|x| x.depth).max().unwrap_or(0);
                if cyclic && depth > limits.depth {
                    return Err("function-instantiation cyclic depth limit".into());
                }
                tick(stats, limits.work, xs.len() + 1)?;
                let es: Vec<E> = xs.into_iter().map(|x| x.e).collect();
                let app = E::get((*fname).clone(), args_key(&es));
                if add_cand(&mut pools, res_sort, app, 2, depth, stats)? {
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    // Handle remaining facts via legacy `with_facts`, then fill sorted facts
    let handled_names: HashSet<&str> = facts.iter().map(|f| f.law.name.as_str()).collect();
    let other_facts: Vec<Law> = m
        .facts
        .as_deref()
        .unwrap_or(&[])
        .iter()
        .filter(|f| !handled_names.contains(f.name.as_str()))
        .cloned()
        .collect();
    let mut out = if !other_facts.is_empty() {
        let mut m_other = m.clone();
        m_other.facts = Some(other_facts);
        with_facts(&m_other, input, &fn_keys(&m_other, goals))
    } else {
        input.clone()
    };

    for fact in &facts {
        let n = fact.vars.len();
        let prior = input.get(&fact.law.name).cloned().unwrap_or_default();
        if prior.len() % n != 0 {
            return Err("incomplete existing function-fact tuple".into());
        }
        if prior.len() / n > limits.tuples {
            return Err(format!(
                "function-instantiation existing tuple limit for {}",
                fact.law.name
            ));
        }
        tick(stats, limits.work, prior.len() + 1)?;
        let mut entries = prior;
        let mut seen: HashSet<Vec<E>> = HashSet::new();
        for chunk in entries.chunks(n) {
            seen.insert(chunk.to_vec());
        }
        let mut emit = |xs: Vec<E>, matched: bool, stats: &mut FunctionInstanceStats| -> Result<(), String> {
            tick(stats, limits.work, 1)?;
            if seen.contains(&xs) {
                return Ok(());
            }
            if seen.len() >= limits.tuples {
                return Err(format!(
                    "function-instantiation tuple limit for {}",
                    fact.law.name
                ));
            }
            seen.insert(xs.clone());
            entries.extend(xs);
            if matched {
                stats.matched += 1;
            } else {
                stats.generated += 1;
            }
            Ok(())
        };

        let mut partials: Vec<IndexMap<String, E>> = Vec::new();
        let mut partial_keys: HashSet<Vec<Option<E>>> = HashSet::new();
        for pat in &fact.patterns {
            for rd in &reads {
                tick(stats, limits.work, 1)?;
                if pat.name != rd.name || pat.args.len() != rd.args.len() {
                    continue;
                }
                let mut binding: IndexMap<String, E> = IndexMap::new();
                let mut ok = true;
                for (p, r) in pat.args.iter().zip(rd.args.iter()) {
                    if let Some(sub) = match_many(p, r, &fact.vars) {
                        for (k, v) in sub {
                            if let Some(prev) = binding.get(&k) {
                                if prev != &v {
                                    ok = false;
                                    break;
                                }
                            } else {
                                binding.insert(k, v);
                            }
                        }
                    } else {
                        ok = false;
                        break;
                    }
                    if !ok {
                        break;
                    }
                }
                if ok && !binding.is_empty() {
                    let bkey: Vec<Option<E>> =
                        fact.vars.iter().map(|v| binding.get(v).cloned()).collect();
                    if partial_keys.insert(bkey) {
                        if partials.len() >= limits.tuples {
                            return Err("function-instantiation pattern limit".into());
                        }
                        partials.push(binding);
                    }
                }
            }
        }

        let mut joined: Vec<IndexMap<String, E>> = vec![IndexMap::new()];
        let mut joined_keys: HashSet<Vec<Option<E>>> = HashSet::new();
        joined_keys.insert(vec![None; n]);
        for partial in &partials {
            let count = joined.len();
            for j in 0..count {
                tick(stats, limits.work, 1)?;
                let prior_b = &joined[j];
                if partial
                    .iter()
                    .any(|(v, e)| prior_b.get(v).is_some_and(|pe| pe != e))
                {
                    continue;
                }
                let mut merged = prior_b.clone();
                for (v, e) in partial {
                    merged.insert(v.clone(), e.clone());
                }
                let bkey: Vec<Option<E>> =
                    fact.vars.iter().map(|v| merged.get(v).cloned()).collect();
                if !joined_keys.insert(bkey) {
                    continue;
                }
                if joined.len() >= limits.tuples {
                    return Err("function-instantiation pattern-set limit".into());
                }
                if fact.vars.iter().all(|v| merged.contains_key(v)) {
                    let tuple: Vec<E> = fact.vars.iter().map(|v| merged[v].clone()).collect();
                    emit(tuple, true, stats)?;
                }
                joined.push(merged);
            }
        }

        // Cartesian product over sorted pools
        let mut sort_cands: Vec<Vec<E>> = Vec::with_capacity(fact.sorts.len());
        for s in &fact.sorts {
            let mut cs: Vec<Candidate> = pools
                .get(s)
                .map(|p| p.values().cloned().collect())
                .unwrap_or_default();
            cs.sort_by_key(|c| c.priority);
            sort_cands.push(cs.into_iter().map(|c| c.e).collect());
        }
        fn emit_cartesian<F>(
            i: usize,
            sort_cands: &[Vec<E>],
            cur: &mut Vec<E>,
            emit: &mut F,
            stats: &mut FunctionInstanceStats,
            work_limit: usize,
        ) -> Result<(), String>
        where
            F: FnMut(Vec<E>, bool, &mut FunctionInstanceStats) -> Result<(), String>,
        {
            tick(stats, work_limit, 1)?;
            if i == sort_cands.len() {
                return emit(cur.clone(), false, stats);
            }
            for e in &sort_cands[i] {
                tick(stats, work_limit, 1)?;
                cur.push(e.clone());
                emit_cartesian(i + 1, sort_cands, cur, emit, stats, work_limit)?;
                cur.pop();
            }
            Ok(())
        }
        let mut cur = Vec::new();
        emit_cartesian(0, &sort_cands, &mut cur, &mut emit, stats, limits.work)?;
        out.insert(fact.law.name.clone(), entries);
    }

    Ok(out)
}

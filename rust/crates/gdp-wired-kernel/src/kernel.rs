//! Core trusted proof-tree checker and leaf-row generator (1:1 port of `kernel/kernel.ts` lines 1-510).
//!
//! Leaf row ordering matches `kernel/kernel.ts` and `docs/interchange.md` verbatim:
//! 1. Path atoms in decision order (`L` for yes, `1 - L` for no),
//! 2. Hypotheses' facts in order,
//! 3. Equal map cells among names read so far in first-read order,
//! 4. LIFO term columns (`min`, `max`, `sub`, `if` over const branches, then decided branch equalities),
//! 5. Naturality `-name` for every name read so far in first-read order,
//! 6. Squares (`-t*t`) and products (`-p*q`).

use crate::check::check_refutation;
use gdp_wired_ir::{
    C, Constraint, E, Goal, Lin, RowSrc, SAFE_MAX, Tree, cmp_utf16, is_safe_int, safe_add,
    safe_mul,
};
use indexmap::{IndexMap, IndexSet};
use std::collections::{HashMap, HashSet};
use std::sync::{OnceLock, RwLock};

/// A single decision atom on a branch path (`holds == true`: `lin <= 0`; `holds == false`: `lin >= 1`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PathAtom {
    pub lin: Lin,
    pub holds: bool,
}

/// Atoms decided so far along a tree branch, keyed by `canon(lin)` in decision order.
pub type Path = IndexMap<String, PathAtom>;

/// Canonical text of a linear form (`key:coef,...` sorted by UTF-16 code units).
#[inline]
pub fn canon(lin: &Lin) -> String {
    lin.canon()
}

/// Canonical text of `1 - lin` without building an intermediate `Lin`.
#[inline]
pub fn canon_flip(lin: &Lin) -> String {
    lin.canon_flip()
}

/// Converts a path atom to its linear constraint (`lin <= 0` when `holds`, `1 - lin <= 0` otherwise).
pub fn atom_of(lin: &Lin, holds: bool) -> Constraint {
    let out = if holds {
        lin.clone()
    } else {
        Lin::k(1).add(&lin.scale(-1))
    };
    Constraint::new(out, "")
}

/// Is `lin <= 0` decided by `path`?
///
/// A form with any coefficient past a JS safe integer (`|c| > 2^53 - 1`) decides nothing.
/// A constant form (no key other than `'1'`) decides itself (`constant <= 0`).
pub fn decide(lin: &Lin, path: &Path) -> Option<bool> {
    let mut constant = true;
    for (key, c) in lin.iter_js_order() {
        if !is_safe_int(c) {
            return None;
        }
        if key != "1" {
            constant = false;
        }
    }
    if constant {
        return Some(lin.constant() <= 0);
    }
    if let Some(atom) = path.get(&lin.canon()) {
        return Some(atom.holds);
    }
    if let Some(atom) = path.get(&lin.canon_flip()) {
        return Some(!atom.holds);
    }
    None
}

// --- Process-local hash-consed term column table -------------------------------------------------

#[derive(Default)]
struct TermTable {
    ids: HashMap<E, usize>,
    table: Vec<E>,
}

static TERM_TABLE: OnceLock<RwLock<TermTable>> = OnceLock::new();

fn term_table() -> &'static RwLock<TermTable> {
    TERM_TABLE.get_or_init(|| RwLock::new(TermTable::default()))
}

fn term_id(e: &E) -> usize {
    if let Ok(guard) = term_table().read() {
        if let Some(&id) = guard.ids.get(e) {
            return id;
        }
    }
    let mut guard = term_table().write().expect("term table lock poisoned");
    if let Some(&id) = guard.ids.get(e) {
        return id;
    }
    let id = guard.table.len();
    guard.table.push(e.clone());
    guard.ids.insert(e.clone(), id);
    id
}

/// Process-local column name `⟦n⟧` standing for an open choice term (`sub`, `min`, `max`, `if`).
pub fn term_column(e: &E) -> String {
    format!("⟦{}⟧", term_id(e))
}

/// Resolves a term column name `⟦n⟧` back to its `E` term, if registered.
pub fn column_term(name: &str) -> Option<E> {
    let inner = name.strip_prefix('⟦')?.strip_suffix('⟧')?;
    if inner.is_empty() || !inner.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let idx: usize = inner.parse().ok()?;
    let guard = term_table().read().expect("term table lock poisoned");
    guard.table.get(idx).cloned()
}

/// Snapshot of registered term columns (output-only; never mutates the table).
pub fn snapshot_kernel_term_state() -> Vec<E> {
    term_table()
        .read()
        .expect("term table lock poisoned")
        .table
        .clone()
}

/// Whether `name` is a valid map name that cannot collide with column/cell/monomial/tuple syntax.
pub fn plain_map(name: &str) -> bool {
    name != "1"
        && !name
            .chars()
            .any(|ch| matches!(ch, '*' | '[' | ']' | ',' | ':' | '⟦' | '⟧' | '⟨' | '⟩' | '|'))
}

#[inline]
fn is_bad_var_name(name: &str) -> bool {
    name == "1"
        || name
            .chars()
            .any(|ch| matches!(ch, '*' | '[' | ']' | ',' | ':' | '⟦' | '⟨' | '⟩' | '|'))
}

// --- Products, factors, cells --------------------------------------------------------------------

/// Splits a monomial name at every `*` outside `[...]` cell brackets.
pub fn factors_of(name: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut depth: usize = 0;
    let mut start: usize = 0;
    for (i, ch) in name.char_indices() {
        match ch {
            '[' => depth += 1,
            ']' => depth = depth.saturating_sub(1),
            '*' if depth == 0 => {
                out.push(name[start..i].to_string());
                start = i + 1;
            }
            _ => {}
        }
    }
    out.push(name[start..].to_string());
    out
}

pub fn is_monomial(name: &str) -> bool {
    factors_of(name).len() > 1
}

pub fn is_cell(name: &str) -> bool {
    name.contains('[') && !is_monomial(name)
}

/// Multiplies two linear forms into monomials, returning `None` if any term column `⟦` appears
/// or if any coefficient, product, or partial sum exceeds JS safe integers.
pub(crate) fn times(a: &Lin, b: &Lin) -> Option<Lin> {
    let mut out: IndexMap<String, i64> = IndexMap::new();
    for (p, cp) in a.iter_js_order() {
        for (q, cq) in b.iter_js_order() {
            if p.contains('⟦') || q.contains('⟦') {
                return None;
            }
            if !is_safe_int(cp) || !is_safe_int(cq) {
                return None;
            }
            let prod = safe_mul(cp, cq)?;
            let mut fs: Vec<String> = Vec::new();
            if p != "1" {
                fs.extend(factors_of(p));
            }
            if q != "1" {
                fs.extend(factors_of(q));
            }
            fs.sort_by(|x, y| cmp_utf16(x, y));
            let key = if fs.is_empty() {
                "1".to_string()
            } else {
                fs.join("*")
            };
            let cur = out.get(&key).copied().unwrap_or(0);
            let sum = safe_add(cur, prod)?;
            out.insert(key, sum);
        }
    }
    out.retain(|_, v| *v != 0);
    Some(Lin { terms: out })
}

// --- Linear forms, comparisons, truth, facts -----------------------------------------------------

/// Tuple key parts as linear forms (`tup(a, b)` -> `[a, ...parts(b)]`; `proj 1` of >=3-tuple drops first).
pub(crate) fn try_key_parts(e: &E, path: &Path) -> Result<Option<Vec<Lin>>, String> {
    match e {
        E::Proj { k, a } => {
            if *k == 0 {
                return Ok(None);
            }
            let Some(ps) = try_key_parts(a, path)? else {
                return Ok(None);
            };
            if ps.len() >= 3 {
                Ok(Some(ps[1..].to_vec()))
            } else {
                Ok(None)
            }
        }
        E::Tup { a, b } => {
            let Some(la) = try_linear(a, path)? else {
                return Ok(None);
            };
            if !matches!(b.as_ref(), E::Tup { .. }) {
                let Some(lb) = try_linear(b, path)? else {
                    return Ok(None);
                };
                return Ok(Some(vec![la, lb]));
            }
            let Some(rest) = try_key_parts(b, path)? else {
                return Ok(None);
            };
            let mut out = Vec::with_capacity(1 + rest.len());
            out.push(la);
            out.extend(rest);
            Ok(Some(out))
        }
        _ => Ok(None),
    }
}

pub fn key_parts(e: &E, path: &Path) -> Option<Vec<Lin>> {
    try_key_parts(e, path).expect("flags are inlined before the kernel sees them")
}

/// Fallible `linear` that returns `Err` if an un-inlined `C::Flag` is encountered.
pub fn try_linear(e: &E, path: &Path) -> Result<Option<Lin>, String> {
    let out = try_linear_op(e, path)?;
    Ok(out.filter(|l| l.is_exact()))
}

fn try_linear_op(e: &E, path: &Path) -> Result<Option<Lin>, String> {
    match e {
        E::Var { name } => {
            if is_bad_var_name(name) {
                Ok(None)
            } else {
                Ok(Some(Lin::v(name.clone())))
            }
        }
        E::Const { value } => {
            if *value > SAFE_MAX as u64 {
                Ok(None)
            } else {
                Ok(Some(Lin::k(*value as i64)))
            }
        }
        E::Mul { k, a } => {
            let Some(la) = try_linear(a, path)? else {
                return Ok(None);
            };
            if *k > SAFE_MAX as u64 {
                return Ok(None);
            }
            Ok(la.checked_scale(*k as i64))
        }
        E::Prod { a, b } => {
            let Some(la) = try_linear(a, path)? else {
                return Ok(None);
            };
            let Some(lb) = try_linear(b, path)? else {
                return Ok(None);
            };
            Ok(times(&la, &lb))
        }
        E::Add { a, b } => {
            let Some(la) = try_linear(a, path)? else {
                return Ok(None);
            };
            let Some(lb) = try_linear(b, path)? else {
                return Ok(None);
            };
            Ok(la.checked_add(&lb))
        }
        E::Sub { a, b } | E::Min { a, b } | E::Max { a, b } => {
            let Some(la) = try_linear(a, path)? else {
                return Ok(None);
            };
            let Some(lb) = try_linear(b, path)? else {
                return Ok(None);
            };
            let ab = la.sub(&lb);
            let ba = lb.sub(&la);
            let a_le_b = decide(&ab, path);
            let b_le_a = decide(&ba, path);
            match e {
                E::Sub { .. } => match b_le_a {
                    Some(true) => Ok(Some(ab)),
                    Some(false) => Ok(Some(Lin::zero())),
                    None => Ok(Some(Lin::v(term_column(e)))),
                },
                E::Min { .. } => match a_le_b {
                    None => Ok(Some(Lin::v(term_column(e)))),
                    Some(true) => Ok(Some(la)),
                    Some(false) => Ok(Some(lb)),
                },
                E::Max { .. } => match a_le_b {
                    None => Ok(Some(Lin::v(term_column(e)))),
                    Some(true) => Ok(Some(lb)),
                    Some(false) => Ok(Some(la)),
                },
                _ => unreachable!(),
            }
        }
        E::If { c, then, els } => match try_truth(c, path)? {
            None => Ok(Some(Lin::v(term_column(e)))),
            Some(true) => try_linear(then, path),
            Some(false) => try_linear(els, path),
        },
        E::Get { map, key } => {
            if !plain_map(map) {
                return Ok(None);
            }
            if matches!(key.as_ref(), E::Tup { .. } | E::Proj { .. }) {
                if let Some(keys) = try_key_parts(key, path)? {
                    let inner = keys
                        .iter()
                        .map(|k| k.canon())
                        .collect::<Vec<_>>()
                        .join("|");
                    return Ok(Some(Lin::v(format!("{map}[⟨{inner}⟩]"))));
                }
                if matches!(key.as_ref(), E::Tup { .. }) {
                    return Ok(None);
                }
            }
            let Some(kl) = try_linear(key, path)? else {
                return Ok(None);
            };
            Ok(Some(Lin::v(format!("{map}[{}]", kl.canon()))))
        }
        E::Tup { .. } => Ok(None),
        E::Proj { k, a } => {
            let Some(ps) = try_key_parts(a, path)? else {
                return Ok(None);
            };
            if *k == 0 {
                Ok(Some(ps[0].clone()))
            } else if ps.len() == 2 {
                Ok(Some(ps[1].clone()))
            } else {
                Ok(None)
            }
        }
    }
}

/// Term's linear form under `path` (panics only if an un-inlined `C::Flag` appears).
pub fn linear(e: &E, path: &Path) -> Option<Lin> {
    try_linear(e, path).expect("flags are inlined before the kernel sees them")
}

/// Whether `path` decides a choice's top-level branch.
pub fn try_decided(e: &E, path: &Path) -> Result<bool, String> {
    match e {
        E::If { c, .. } => Ok(try_truth(c, path)?.is_some()),
        E::Sub { a, b } | E::Min { a, b } | E::Max { a, b } => {
            let Some(la) = try_linear(a, path)? else {
                return Ok(false);
            };
            let Some(lb) = try_linear(b, path)? else {
                return Ok(false);
            };
            let diff = if matches!(e, E::Sub { .. }) {
                lb.sub(&la)
            } else {
                la.sub(&lb)
            };
            Ok(decide(&diff, path).is_some())
        }
        _ => Ok(true),
    }
}

pub fn decided(e: &E, path: &Path) -> bool {
    try_decided(e, path).expect("flags are inlined before the kernel sees them")
}

/// Rows contributed by a term column `⟦n⟧`: bounds (`min`, `max`, `sub`, constant-branch `if`)
/// followed by branch equality once `path` decides the choice.
pub fn try_term_rows(name: &str, path: &Path) -> Result<Vec<Lin>, String> {
    let Some(e) = column_term(name) else {
        return Err(format!("unknown term column {name}"));
    };
    let col = Lin::v(name.to_string());
    let mut out = Vec::new();
    match &e {
        E::Min { a, b } | E::Max { a, b } | E::Sub { a, b } => {
            if let (Some(la), Some(lb)) = (try_linear(a, path)?, try_linear(b, path)?) {
                match &e {
                    E::Min { .. } => {
                        out.push(col.sub(&la));
                        out.push(col.sub(&lb));
                    }
                    E::Max { .. } => {
                        out.push(la.sub(&col));
                        out.push(lb.sub(&col));
                    }
                    E::Sub { .. } => {
                        out.push(la.sub(&lb).sub(&col));
                        out.push(col.sub(&la));
                    }
                    _ => unreachable!(),
                }
            }
        }
        E::If { then, els, .. } => {
            if let (Some(la), Some(lb)) = (try_linear(then, path)?, try_linear(els, path)?) {
                let is_const = |l: &Lin| l.iter_js_order().all(|(k, c)| k == "1" || c == 0);
                if is_const(&la) && is_const(&lb) {
                    out.push(col.sub(&la.add(&lb)));
                }
            }
        }
        _ => {}
    }
    if try_decided(&e, path)? {
        if let Some(r) = try_linear(&e, path)? {
            out.push(col.sub(&r));
            out.push(r.sub(&col));
        }
    }
    Ok(out)
}

pub fn term_rows(name: &str, path: &Path) -> Vec<Lin> {
    try_term_rows(name, path).expect("valid term column without flags")
}

/// Equality of two tuple terms decomposed into the equalities of their two parts.
pub fn tuple_eq(c: &C) -> Option<(C, C)> {
    match c {
        C::Eq { a, b } => match (a.as_ref(), b.as_ref()) {
            (E::Tup { a: a1, b: a2 }, E::Tup { a: b1, b: b2 }) => Some((
                C::eq((**a1).clone(), (**b1).clone()),
                C::eq((**a2).clone(), (**b2).clone()),
            )),
            _ => None,
        },
        _ => None,
    }
}

/// Same as `tuple_eq`, wrapped in `C::And`.
pub fn tuple_and(c: &C) -> Option<C> {
    tuple_eq(c).map(|(p0, p1)| C::and(vec![p0, p1]))
}

struct Comparison {
    when: Vec<Lin>,
    unless: Vec<Vec<Lin>>,
}

fn try_comparison(c: &C, path: &Path) -> Result<Option<Comparison>, String> {
    let (a, b) = match c {
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => (a, b),
        _ => return Ok(None),
    };
    let Some(la) = try_linear(a, path)? else {
        return Ok(None);
    };
    let Some(lb) = try_linear(b, path)? else {
        return Ok(None);
    };
    let ab = la.sub(&lb);
    let ba = lb.sub(&la);
    if !ab.is_exact() {
        return Ok(None);
    }
    let one = Lin::k(1);
    let cmp = match c {
        C::Le { .. } => Comparison {
            when: vec![ab],
            unless: vec![vec![ba.add(&one)]],
        },
        C::Lt { .. } => Comparison {
            when: vec![ab.add(&one)],
            unless: vec![vec![ba]],
        },
        C::Eq { .. } => Comparison {
            when: vec![ab.clone(), ba.clone()],
            unless: vec![vec![ab.add(&one)], vec![ba.add(&one)]],
        },
        _ => unreachable!(),
    };
    Ok(Some(cmp))
}

/// Kleene three-valued truth of a condition under `path`.
pub fn try_truth(c: &C, path: &Path) -> Result<Option<bool>, String> {
    match c {
        C::Flag { .. } => Err("flags are inlined before the kernel sees them".into()),
        C::All { .. } => Ok(None),
        C::Not { x } => Ok(try_truth(x, path)?.map(|t| !t)),
        C::And { xs } | C::Or { xs } => {
            let mut ts = Vec::with_capacity(xs.len());
            for y in xs {
                ts.push(try_truth(y, path)?);
            }
            let dominant = matches!(c, C::Or { .. });
            if ts.contains(&Some(dominant)) {
                Ok(Some(dominant))
            } else if ts.iter().all(|&t| t == Some(!dominant)) {
                Ok(Some(!dominant))
            } else {
                Ok(None)
            }
        }
        C::Lt { .. } | C::Le { .. } | C::Eq { .. } => {
            if let Some((p0, p1)) = tuple_eq(c) {
                let a = try_truth(&p0, path)?;
                let b = try_truth(&p1, path)?;
                return Ok(if a == Some(false) || b == Some(false) {
                    Some(false)
                } else if a == Some(true) && b == Some(true) {
                    Some(true)
                } else {
                    None
                });
            }
            let Some(cmp) = try_comparison(c, path)? else {
                return Ok(None);
            };
            let ts: Vec<Option<bool>> = cmp.when.iter().map(|l| decide(l, path)).collect();
            if ts.contains(&Some(false)) {
                Ok(Some(false))
            } else if ts.iter().all(|&t| t == Some(true)) {
                Ok(Some(true))
            } else {
                Ok(None)
            }
        }
    }
}

pub fn truth(c: &C, path: &Path) -> Option<bool> {
    try_truth(c, path).expect("flags are inlined before the kernel sees them")
}

/// Linear facts (`lin <= 0`) implied by hypothesis `c` (or `!c` when `positive == false`) under `path`.
pub fn try_facts(c: &C, path: &Path, positive: bool) -> Result<Vec<Lin>, String> {
    match c {
        C::Flag { .. } => Err("flags are inlined before the kernel sees them".into()),
        C::All { .. } => Ok(Vec::new()),
        C::Not { x } => try_facts(x, path, !positive),
        C::And { xs } | C::Or { xs } => {
            if matches!(c, C::And { .. }) == positive {
                let mut out = Vec::new();
                for y in xs {
                    out.extend(try_facts(y, path, positive)?);
                }
                Ok(out)
            } else {
                let mut open = Vec::new();
                for y in xs {
                    if try_truth(y, path)? != Some(!positive) {
                        open.push(y);
                    }
                }
                if open.is_empty() {
                    Ok(vec![Lin::k(1)])
                } else if open.len() == 1 {
                    try_facts(open[0], path, positive)
                } else {
                    Ok(Vec::new())
                }
            }
        }
        C::Lt { .. } | C::Le { .. } | C::Eq { .. } => {
            if let Some((p0, p1)) = tuple_eq(c) {
                if positive {
                    let mut out = try_facts(&p0, path, true)?;
                    out.extend(try_facts(&p1, path, true)?);
                    return Ok(out);
                }
                let mut open = Vec::new();
                for y in [&p0, &p1] {
                    if try_truth(y, path)? != Some(true) {
                        open.push(y);
                    }
                }
                return if open.is_empty() {
                    Ok(vec![Lin::k(1)])
                } else if open.len() == 1 {
                    try_facts(open[0], path, false)
                } else {
                    Ok(Vec::new())
                };
            }
            let Some(cmp) = try_comparison(c, path)? else {
                return Ok(Vec::new());
            };
            if positive {
                return Ok(cmp.when);
            }
            let open: Vec<Vec<Lin>> = cmp
                .unless
                .into_iter()
                .filter(|atoms| !atoms.iter().any(|l| decide(l, path) == Some(false)))
                .collect();
            if open.is_empty() {
                Ok(vec![Lin::k(1)])
            } else if open.len() == 1 {
                Ok(open.into_iter().next().unwrap())
            } else {
                Ok(Vec::new())
            }
        }
    }
}

pub fn facts(c: &C, path: &Path, positive: bool) -> Vec<Lin> {
    try_facts(c, path, positive).expect("flags are inlined before the kernel sees them")
}

// --- Cell parsing and leaf row assembly ----------------------------------------------------------

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CellParts {
    pub map: String,
    pub key: Option<Lin>,
    pub keys: Option<Vec<Lin>>,
}

pub(crate) fn split_outer(text: &str, sep: char) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut depth: usize = 0;
    let mut start: usize = 0;
    for (i, ch) in text.char_indices() {
        match ch {
            '[' | '⟨' => depth += 1,
            ']' | '⟩' => depth = depth.saturating_sub(1),
            c if c == sep && depth == 0 => {
                parts.push(&text[start..i]);
                start = i + c.len_utf8();
            }
            _ => {}
        }
    }
    parts.push(&text[start..]);
    parts
}

fn lin_of(text: &str) -> Lin {
    let mut terms: IndexMap<String, i64> = IndexMap::new();
    for part in split_outer(text, ',') {
        if !part.is_empty() {
            if let Some(at) = part.rfind(':') {
                let k = part[..at].to_string();
                // On unparseable number (only possible from malformed untrusted split vars),
                // store i64::MAX which fails is_safe_int, matching JS Number(..) -> NaN.
                let v = part[at + 1..].parse::<i64>().unwrap_or(i64::MAX);
                terms.insert(k, v);
            } else {
                terms.insert(part.to_string(), i64::MAX);
            }
        }
    }
    Lin { terms }
}

/// Parses a cell column name `M[k]` or `M[⟨k1|k2|…⟩]` into its map name and key form(s).
pub fn cell_parts(cell: &str) -> CellParts {
    let Some(open) = cell.find('[') else {
        return CellParts {
            map: cell.to_string(),
            key: Some(Lin::zero()),
            keys: None,
        };
    };
    let map = cell[..open].to_string();
    let rest = &cell[open + 1..];
    let inner = rest.strip_suffix(']').unwrap_or(rest);
    if let Some(tuple_inner) = inner.strip_prefix('⟨').and_then(|s| s.strip_suffix('⟩')) {
        let keys = split_outer(tuple_inner, '|').into_iter().map(lin_of).collect();
        CellParts {
            map,
            key: None,
            keys: Some(keys),
        }
    } else {
        CellParts {
            map,
            key: Some(lin_of(inner)),
            keys: None,
        }
    }
}

fn same_key(p: &CellParts, q: &CellParts, path: &Path) -> bool {
    let zero = |a: &Lin, b: &Lin| -> bool {
        let d = a.sub(b);
        decide(&d, path) == Some(true) && decide(&d.scale(-1), path) == Some(true)
    };
    if let (Some(pk), Some(qk)) = (&p.key, &q.key) {
        return zero(pk, qk);
    }
    if let (Some(pks), Some(qks)) = (&p.keys, &q.keys) {
        return pks.len() == qks.len() && pks.iter().zip(qks.iter()).all(|(a, b)| zero(a, b));
    }
    false
}

/// Assembles all leaf constraints for `goal` under `path` in exact `kernel/kernel.ts` order.
pub fn try_leaf_constraints(goal: &Goal, path: &Path) -> Result<Vec<Constraint>, String> {
    let mut rows: Vec<Constraint> = Vec::new();
    // 1. Path atoms in decision order
    for (atom_idx, a) in path.values().enumerate() {
        let lin = if a.holds {
            a.lin.clone()
        } else {
            Lin::k(1).add(&a.lin.scale(-1))
        };
        rows.push(Constraint {
            lin,
            label: String::new(),
            src: Some(RowSrc::Atom(atom_idx)),
            strict: false,
        });
    }
    // 2. Hypotheses' facts in order
    for (i, h) in goal.hyps.iter().enumerate() {
        for lin in try_facts(h, path, true)? {
            rows.push(Constraint {
                lin,
                label: String::new(),
                src: Some(RowSrc::Fact(i)),
                strict: false,
            });
        }
    }
    // Names read so far, in first-read order
    let mut names: IndexSet<String> = IndexSet::new();
    for row in &rows {
        for (key, _) in row.lin.iter_js_order() {
            if key != "1" {
                names.insert(key.to_string());
            }
        }
    }
    // 3. Equal map cells among names read so far in first-read order
    let cells: Vec<(String, CellParts)> = names
        .iter()
        .filter(|n| is_cell(n))
        .map(|n| (n.clone(), cell_parts(n)))
        .collect();
    for i in 0..cells.len() {
        for j in (i + 1)..cells.len() {
            let (p_name, p) = &cells[i];
            let (q_name, q) = &cells[j];
            if p.map != q.map || !same_key(p, q, path) {
                continue;
            }
            let p_row = Lin::v(p_name.clone());
            let q_row = Lin::v(q_name.clone());
            rows.push(Constraint {
                lin: p_row.sub(&q_row),
                label: String::new(),
                src: Some(RowSrc::Pair(p_name.clone(), q_name.clone())),
                strict: false,
            });
            rows.push(Constraint {
                lin: q_row.sub(&p_row),
                label: String::new(),
                src: Some(RowSrc::Pair(p_name.clone(), q_name.clone())),
                strict: false,
            });
        }
    }
    // 4. LIFO term columns
    let mut seen: HashSet<String> = HashSet::new();
    let mut todo: Vec<String> = names
        .iter()
        .filter(|n| n.starts_with('⟦'))
        .cloned()
        .collect();
    while let Some(name) = todo.pop() {
        if !seen.insert(name.clone()) {
            continue;
        }
        for lin in try_term_rows(&name, path)? {
            for (key, _) in lin.iter_js_order() {
                if key != "1" {
                    names.insert(key.to_string());
                    if key.starts_with('⟦') && !seen.contains(key) {
                        todo.push(key.to_string());
                    }
                }
            }
            rows.push(Constraint {
                lin,
                label: String::new(),
                src: Some(RowSrc::Term(name.clone())),
                strict: false,
            });
        }
    }
    // 5. Naturality `-name` for every name read so far in first-read order
    for name in &names {
        let mut terms = IndexMap::new();
        terms.insert(name.clone(), -1);
        rows.push(Constraint {
            lin: Lin { terms },
            label: String::new(),
            src: Some(RowSrc::Nat(name.clone())),
            strict: false,
        });
    }
    Ok(rows)
}

pub fn leaf_constraints(goal: &Goal, path: &Path) -> Vec<Constraint> {
    try_leaf_constraints(goal, path).expect("valid goal without flags or unknown columns")
}

/// Appends squares (`-t*t`) followed by products (`-p*q`) to leaf rows.
pub fn with_products(
    rows: &[Constraint],
    pairs: &[(usize, usize)],
    squares: &[Lin],
) -> Vec<Constraint> {
    let mut out = rows.to_vec();
    for t in squares {
        let lin = times(t, t).map(|tt| tt.scale(-1)).unwrap_or_else(Lin::zero);
        out.push(Constraint::new(lin, ""));
    }
    for &(i, j) in pairs {
        let lin = match (out.get(i), out.get(j)) {
            (Some(p), Some(q)) => times(&p.lin, &q.lin)
                .map(|pq| pq.scale(-1))
                .unwrap_or_else(Lin::zero),
            _ => Lin::zero(),
        };
        out.push(Constraint::new(lin, ""));
    }
    out
}

/// Checks a proof tree against `goal` starting at `path`.
pub fn check_at(goal: &Goal, tree: &Tree, path: &Path) -> bool {
    match tree {
        Tree::Leaf {
            leaf,
            squares,
            products,
        } => {
            let Ok(rows) = try_leaf_constraints(goal, path) else {
                return false;
            };
            let all_rows = with_products(
                &rows,
                products.as_deref().unwrap_or(&[]),
                squares.as_deref().unwrap_or(&[]),
            );
            check_refutation(&all_rows, leaf, true)
        }
        Tree::Split { split, yes, no } => {
            let id = split.canon();
            if path.contains_key(&id) || split.terms.keys().all(|k| k == "1") {
                return false;
            }
            let mut yes_path = path.clone();
            yes_path.insert(
                id.clone(),
                PathAtom {
                    lin: split.clone(),
                    holds: true,
                },
            );
            let mut no_path = path.clone();
            no_path.insert(
                id,
                PathAtom {
                    lin: split.clone(),
                    holds: false,
                },
            );
            check_at(goal, yes, &yes_path) && check_at(goal, no, &no_path)
        }
    }
}

/// Checks a proof tree against `goal` from an empty path (1:1 port of `kernel/kernel.ts`'s `check`).
pub fn check(goal: &Goal, tree: &Tree) -> bool {
    check_at(goal, tree, &Path::new())
}

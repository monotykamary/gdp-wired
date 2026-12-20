//! Untrusted DAG blowup detection, structural DAG interning, and bounded-selector
//! pre-splitting (port of `kernel/dag-split.ts`).
//!
//! Nothing here is trusted: every proof tree constructed is an ordinary kernel split tree
//! verified by `gdp_wired_kernel::check`, and every model returned is evaluated against
//! every hypothesis of the original goal.

use crate::reader::{TheoryReader, TheoryTrail};
use crate::solver::{SolverVerdict, solve};
use gdp_wired_ir::{
    C, E, Env, Goal, Lin, Machine, Step, Tree, WorkBudget, cpair, eval_c, eval_e, safe_add,
    safe_mul,
};
use gdp_wired_kernel::{
    Path, PathAtom, canon, canon_flip, cell_parts, check_refutation, column_term, kernel_true_c,
    linear, term_column, truth, with_products,
};
use indexmap::IndexMap;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

pub use crate::reader::{HypAstInfo, has_dag_blowup, hyp_ast_info};

/// Default minimum distinct DAG nodes before attempting bounded-selector pre-splitting.
pub const DEFAULT_PRE_SPLIT_TERMS: usize = 2_500;

fn false_c() -> C {
    C::le(E::konst(1), E::konst(0))
}

/// Bottom-up structural DAG interner assigning canonical integer IDs to `E`, `C`, and `&[C]`.
#[derive(Default, Debug)]
pub struct DagInterner {
    e_table: HashMap<E, usize>,
    c_table: HashMap<C, usize>,
    hyps_table: HashMap<Vec<usize>, usize>,
    next_id: usize,
}

impl DagInterner {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn clear(&mut self) {
        self.e_table.clear();
        self.c_table.clear();
        self.hyps_table.clear();
        self.next_id = 0;
    }

    pub fn id_e(&mut self, e: &E) -> usize {
        if let Some(&id) = self.e_table.get(e) {
            return id;
        }
        self.next_id += 1;
        let id = self.next_id;
        self.e_table.insert(e.clone(), id);
        id
    }

    pub fn id_c(&mut self, c: &C) -> usize {
        if let Some(&id) = self.c_table.get(c) {
            return id;
        }
        self.next_id += 1;
        let id = self.next_id;
        self.c_table.insert(c.clone(), id);
        id
    }

    pub fn id_hyps(&mut self, hyps: &[C]) -> usize {
        let ids: Vec<usize> = hyps.iter().map(|h| self.id_c(h)).collect();
        if let Some(&id) = self.hyps_table.get(&ids) {
            return id;
        }
        self.next_id += 1;
        let id = self.next_id;
        self.hyps_table.insert(ids, id);
        id
    }
}

/// Counts distinct AST nodes across `hyps`.
pub fn count_dag_hyps(hyps: &[C]) -> usize {
    let mut seen_e: HashSet<&E> = HashSet::new();
    let mut seen_c: HashSet<&C> = HashSet::new();

    fn walk_e<'a>(e: &'a E, seen_e: &mut HashSet<&'a E>, seen_c: &mut HashSet<&'a C>) {
        if !seen_e.insert(e) {
            return;
        }
        match e {
            E::Var { .. } | E::Const { .. } => {}
            E::Mul { a, .. } | E::Proj { a, .. } => walk_e(a, seen_e, seen_c),
            E::Get { key, .. } => walk_e(key, seen_e, seen_c),
            E::Add { a, b }
            | E::Sub { a, b }
            | E::Min { a, b }
            | E::Max { a, b }
            | E::Prod { a, b }
            | E::Tup { a, b } => {
                walk_e(a, seen_e, seen_c);
                walk_e(b, seen_e, seen_c);
            }
            E::If { c, then, els } => {
                walk_c(c, seen_e, seen_c);
                walk_e(then, seen_e, seen_c);
                walk_e(els, seen_e, seen_c);
            }
        }
    }

    fn walk_c<'a>(c: &'a C, seen_e: &mut HashSet<&'a E>, seen_c: &mut HashSet<&'a C>) {
        if !seen_c.insert(c) {
            return;
        }
        match c {
            C::Flag { .. } => {}
            C::All { c: inner, .. } => walk_c(inner, seen_e, seen_c),
            C::Not { x } => walk_c(x, seen_e, seen_c),
            C::And { xs } | C::Or { xs } => {
                for y in xs {
                    walk_c(y, seen_e, seen_c);
                }
            }
            C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
                walk_e(a, seen_e, seen_c);
                walk_e(b, seen_e, seen_c);
            }
        }
    }

    for h in hyps {
        walk_c(h, &mut seen_e, &mut seen_c);
    }
    seen_e.len() + seen_c.len()
}

/// Evaluates a cell's key linear form (`M[k:1,1:-2]` or `M[⟨a:1|b:1⟩]`) under witness `w`.
pub fn key_value(cell: &str, w: &BTreeMap<String, i64>) -> Option<u64> {
    let open = cell.find('[')?;
    let inner = cell[open + 1..].strip_suffix(']')?;
    if inner.starts_with('⟨') {
        let cp = cell_parts(cell);
        let keys = cp.keys?;
        let mut vals = Vec::with_capacity(keys.len());
        for k in &keys {
            let v = key_value(&format!("_[{}]", canon(k)), w)?;
            vals.push(v);
        }
        let mut acc = *vals.last()?;
        for &a in vals[..vals.len() - 1].iter().rev() {
            acc = cpair(a, acc).ok()?;
        }
        return Some(acc);
    }
    let mut parts: Vec<&str> = Vec::new();
    let mut depth = 0usize;
    let mut from = 0usize;
    for (i, ch) in inner.char_indices() {
        match ch {
            '[' => depth += 1,
            ']' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                parts.push(&inner[from..i]);
                from = i + 1;
            }
            _ => {}
        }
    }
    parts.push(&inner[from..]);
    let mut value: i128 = 0;
    for part in parts {
        if part.is_empty() {
            continue;
        }
        let at = part.rfind(':')?;
        let name = &part[..at];
        let coef: i128 = part[at + 1..].parse().ok()?;
        if name == "1" {
            value += coef;
        } else if let Some(&v) = w.get(name) {
            value += coef * (v as i128);
        } else if name.contains('[') {
            return None;
        }
    }
    if value < 0 || value > u64::MAX as i128 {
        None
    } else {
        Some(value as u64)
    }
}

/// Evaluates `goal.hyps` under candidate witness `w` and returns the indices of hypotheses
/// violated by `w` (or empty if `w` satisfies every hypothesis).
pub fn broken_of(
    goal: &Goal,
    w0: &BTreeMap<String, i64>,
    ids: Option<&[usize]>,
    first_only: bool,
) -> Vec<usize> {
    let mut maps: BTreeSet<String> = BTreeSet::new();
    let mut all_vars: BTreeSet<String> = BTreeSet::new();
    fn collect_e(e: &E, maps: &mut BTreeSet<String>, vars: &mut BTreeSet<String>) {
        match e {
            E::Var { name } => {
                vars.insert(name.clone());
            }
            E::Const { .. } => {}
            E::Get { map, key } => {
                maps.insert(map.clone());
                collect_e(key, maps, vars);
            }
            E::Mul { a, .. } | E::Proj { a, .. } => collect_e(a, maps, vars),
            E::Add { a, b }
            | E::Sub { a, b }
            | E::Min { a, b }
            | E::Max { a, b }
            | E::Prod { a, b }
            | E::Tup { a, b } => {
                collect_e(a, maps, vars);
                collect_e(b, maps, vars);
            }
            E::If { c, then, els } => {
                collect_c(c, maps, vars);
                collect_e(then, maps, vars);
                collect_e(els, maps, vars);
            }
        }
    }
    fn collect_c(c: &C, maps: &mut BTreeSet<String>, vars: &mut BTreeSet<String>) {
        match c {
            C::Flag { .. } => {}
            C::All { c: inner, .. } => collect_c(inner, maps, vars),
            C::Not { x } => collect_c(x, maps, vars),
            C::And { xs } | C::Or { xs } => {
                for y in xs {
                    collect_c(y, maps, vars);
                }
            }
            C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
                collect_e(a, maps, vars);
                collect_e(b, maps, vars);
            }
        }
    }
    for h in &goal.hyps {
        collect_c(h, &mut maps, &mut all_vars);
    }

    let mut mm = Machine::default();
    let mut map_inits = IndexMap::new();
    for mp in &maps {
        map_inits.insert(mp.clone(), 0u64);
    }
    mm.maps = Some(map_inits);

    let mut w = w0.clone();
    let mut st = gdp_wired_ir::State::default();

    let build_env = |w_cur: &BTreeMap<String, i64>| -> Env {
        let mut env = Env::new();
        for v in &all_vars {
            env.insert(v.clone(), 0);
        }
        for (k, &v) in w_cur {
            if v >= 0 {
                env.insert(k.clone(), v as u64);
            }
        }
        env
    };

    for pass in 0..3 {
        if pass > 0 {
            let env = build_env(&w);
            let col_names: Vec<String> = w
                .keys()
                .filter(|n| n.starts_with('⟦'))
                .cloned()
                .collect();
            for n in col_names {
                if let Some(e) = column_term(&n) {
                    if let Ok(val) = eval_e(&e, &env, &st, &mm) {
                        w.insert(n, val as i64);
                    }
                }
            }
        }
        st = gdp_wired_ir::State::default();
        for mp in &maps {
            st.maps.insert(mp.clone(), BTreeMap::new());
        }
        for (cell, &value) in &w {
            if value < 0 {
                continue;
            }
            if let Some(br) = cell.find('[') {
                if cell.ends_with(']') {
                    let mp = &cell[..br];
                    if st.maps.contains_key(mp) {
                        if let Some(k) = key_value(cell, &w) {
                            st.maps.get_mut(mp).unwrap().insert(k, value as u64);
                        }
                    }
                }
            }
        }
    }

    let env = build_env(&w);
    let default_ids: Vec<usize> = (0..goal.hyps.len()).collect();
    let check_ids = ids.unwrap_or(&default_ids);
    let mut out = Vec::new();
    for &i in check_ids.iter().rev() {
        let ok = eval_c(&goal.hyps[i], &env, &st, &mm).unwrap_or(false);
        if !ok {
            out.push(i);
            if first_only {
                break;
            }
        }
    }
    out.reverse();
    out
}

/// Collects variables with an unconditional upper bound `0 <= x <= hi` in top-level conjuncts.
pub fn root_upper_bounds(goal: &Goal) -> BTreeMap<String, u64> {
    let mut hi: BTreeMap<String, u64> = BTreeMap::new();
    let mut bound = |name: &str, u: u64| {
        if u < 1 {
            return;
        }
        hi.entry(name.to_string())
            .and_modify(|prev| {
                if u < *prev {
                    *prev = u;
                }
            })
            .or_insert(u);
    };
    fn eq_const(c: &C) -> Option<(&str, u64)> {
        if let C::Eq { a, b } = c {
            if let (E::Var { name }, E::Const { value }) = (a.as_ref(), b.as_ref()) {
                return Some((name.as_str(), *value));
            }
            if let (E::Const { value }, E::Var { name }) = (a.as_ref(), b.as_ref()) {
                return Some((name.as_str(), *value));
            }
        }
        None
    }

    fn collect(
        c: &C,
        pos: bool,
        seen: &mut HashSet<(*const C, bool)>,
        bound: &mut impl FnMut(&str, u64),
    ) {
        if !seen.insert((c as *const C, pos)) {
            return;
        }
        match c {
            C::Not { x } => collect(x, !pos, seen, bound),
            C::And { xs } if pos => {
                for y in xs {
                    collect(y, pos, seen, bound);
                }
            }
            C::Or { xs } if !pos => {
                for y in xs {
                    collect(y, pos, seen, bound);
                }
            }
            C::Or { xs } if pos && xs.len() >= 2 => {
                let mut var_name: Option<&str> = None;
                let mut max_val = 0u64;
                let mut ok = true;
                for y in xs {
                    let Some((nm, v)) = eq_const(y) else {
                        ok = false;
                        break;
                    };
                    if let Some(prev) = var_name {
                        if prev != nm {
                            ok = false;
                            break;
                        }
                    } else {
                        var_name = Some(nm);
                    }
                    if v > max_val {
                        max_val = v;
                    }
                }
                if ok {
                    if let Some(nm) = var_name {
                        if max_val >= 1 {
                            bound(nm, max_val);
                        }
                    }
                }
            }
            C::Le { a, b } if pos => {
                if let (E::Var { name }, E::Const { value }) = (a.as_ref(), b.as_ref()) {
                    bound(name, *value);
                }
            }
            C::Lt { a, b } if pos => {
                if let (E::Var { name }, E::Const { value }) = (a.as_ref(), b.as_ref()) {
                    if *value >= 1 {
                        bound(name, *value - 1);
                    }
                }
            }
            C::Lt { a, b } if !pos => {
                if let (E::Const { value }, E::Var { name }) = (a.as_ref(), b.as_ref()) {
                    bound(name, *value);
                }
            }
            C::Le { a, b } if !pos => {
                if let (E::Const { value }, E::Var { name }) = (a.as_ref(), b.as_ref()) {
                    if *value >= 1 {
                        bound(name, *value - 1);
                    }
                }
            }
            _ => {}
        }
    }

    let mut seen = HashSet::new();
    for h in &goal.hyps {
        collect(h, true, &mut seen, &mut bound);
    }
    hi
}

fn le_lin(sel: &str, c: u64) -> Lin {
    let mut terms = IndexMap::new();
    terms.insert(sel.to_string(), 1);
    if c > 0 {
        terms.insert("1".to_string(), -(c as i64));
    }
    Lin { terms }
}

fn ge0_lin(sel: &str) -> Lin {
    let mut terms = IndexMap::new();
    terms.insert(sel.to_string(), -1);
    Lin { terms }
}

/// Builds the order-encoded path `P_k` for `sel = k` over `0..=hi`.
pub fn order_path(sel: &str, hi: u64, k: u64) -> Path {
    let mut p = Path::new();
    let hi_l = le_lin(sel, hi);
    let g0_l = ge0_lin(sel);
    p.insert(canon(&hi_l), PathAtom { lin: hi_l, holds: true });
    p.insert(canon(&g0_l), PathAtom { lin: g0_l, holds: true });
    for j in 0..k {
        let l = le_lin(sel, j);
        p.insert(canon(&l), PathAtom { lin: l, holds: false });
    }
    for j in k..hi {
        let l = le_lin(sel, j);
        p.insert(canon(&l), PathAtom { lin: l, holds: true });
    }
    p
}

#[derive(Clone, Debug)]
pub struct SpecializedGoal {
    pub goal: Goal,
    pub rewritten: IndexMap<E, E>,
    pub nodes: usize,
}

/// Specializes `goal` under `path` (`P_k`), folding only conditions directly decided by
/// `gdp_wired_kernel::truth(_, path)`.
pub fn specialize_goal(goal: &Goal, path: &Path, sel: &str, k: u64) -> SpecializedGoal {
    let mut e_memo: HashMap<E, E> = HashMap::new();
    let mut c_cond_memo: HashMap<C, C> = HashMap::new();
    let mut c_pos_memo: HashMap<C, C> = HashMap::new();
    let mut c_neg_memo: HashMap<C, C> = HashMap::new();
    let mut rewritten: IndexMap<E, E> = IndexMap::new();

    fn spec_e(
        e: &E,
        path: &Path,
        e_memo: &mut HashMap<E, E>,
        c_cond_memo: &mut HashMap<C, C>,
        rewritten: &mut IndexMap<E, E>,
    ) -> E {
        if let Some(hit) = e_memo.get(e) {
            return hit.clone();
        }
        let out = match e {
            E::Var { .. } | E::Const { .. } => e.clone(),
            E::Mul { k: mk, a } => {
                let na = spec_e(a, path, e_memo, c_cond_memo, rewritten);
                if &na == a.as_ref() {
                    e.clone()
                } else {
                    E::mul(*mk, na)
                }
            }
            E::Proj { k: pk, a } => {
                let na = spec_e(a, path, e_memo, c_cond_memo, rewritten);
                if &na == a.as_ref() {
                    e.clone()
                } else {
                    E::proj(*pk, na)
                }
            }
            E::Get { map, key } => {
                let nk = spec_e(key, path, e_memo, c_cond_memo, rewritten);
                if &nk == key.as_ref() {
                    e.clone()
                } else {
                    E::get(map.clone(), nk)
                }
            }
            E::Add { a, b }
            | E::Sub { a, b }
            | E::Min { a, b }
            | E::Max { a, b }
            | E::Prod { a, b }
            | E::Tup { a, b } => {
                let na = spec_e(a, path, e_memo, c_cond_memo, rewritten);
                let nb = spec_e(b, path, e_memo, c_cond_memo, rewritten);
                if &na == a.as_ref() && &nb == b.as_ref() {
                    e.clone()
                } else {
                    let rebuilt = match e {
                        E::Add { .. } => E::add(na, nb),
                        E::Sub { .. } => E::sub(na, nb),
                        E::Min { .. } => E::min(na, nb),
                        E::Max { .. } => E::max(na, nb),
                        E::Prod { .. } => E::prod(na, nb),
                        E::Tup { .. } => E::tup(na, nb),
                        _ => unreachable!(),
                    };
                    if matches!(e, E::Sub { .. } | E::Min { .. } | E::Max { .. }) {
                        rewritten.insert(rebuilt.clone(), e.clone());
                    }
                    rebuilt
                }
            }
            E::If { c, then, els } => match truth(c, path) {
                Some(true) => spec_e(then, path, e_memo, c_cond_memo, rewritten),
                Some(false) => spec_e(els, path, e_memo, c_cond_memo, rewritten),
                None => {
                    let nc = spec_cond(c, path, e_memo, c_cond_memo, rewritten);
                    let nt = spec_e(then, path, e_memo, c_cond_memo, rewritten);
                    let ne = spec_e(els, path, e_memo, c_cond_memo, rewritten);
                    if &nc == c.as_ref() && &nt == then.as_ref() && &ne == els.as_ref() {
                        e.clone()
                    } else {
                        let rebuilt = E::ite(nc, nt, ne);
                        rewritten.insert(rebuilt.clone(), e.clone());
                        rebuilt
                    }
                }
            },
        };
        e_memo.insert(e.clone(), out.clone());
        out
    }

    fn spec_cond(
        c: &C,
        path: &Path,
        e_memo: &mut HashMap<E, E>,
        c_cond_memo: &mut HashMap<C, C>,
        rewritten: &mut IndexMap<E, E>,
    ) -> C {
        if let Some(hit) = c_cond_memo.get(c) {
            return hit.clone();
        }
        let out = match truth(c, path) {
            Some(true) => kernel_true_c(),
            Some(false) => false_c(),
            None => match c {
                C::Flag { .. } | C::All { .. } => c.clone(),
                C::Not { x } => {
                    let nx = spec_cond(x, path, e_memo, c_cond_memo, rewritten);
                    if &nx == x.as_ref() {
                        c.clone()
                    } else {
                        C::not(nx)
                    }
                }
                C::And { xs } | C::Or { xs } => {
                    let dom = matches!(c, C::Or { .. });
                    let mut out_xs = Vec::new();
                    let mut changed = false;
                    let mut short = None;
                    for y in xs {
                        match truth(y, path) {
                            Some(t) if t == dom => {
                                short = Some(if dom { kernel_true_c() } else { false_c() });
                                break;
                            }
                            Some(_) => {
                                changed = true;
                            }
                            None => {
                                let sy = spec_cond(y, path, e_memo, c_cond_memo, rewritten);
                                if &sy != y {
                                    changed = true;
                                }
                                out_xs.push(sy);
                            }
                        }
                    }
                    if let Some(s) = short {
                        s
                    } else if out_xs.is_empty() {
                        if dom { false_c() } else { kernel_true_c() }
                    } else if out_xs.len() == 1 {
                        out_xs.pop().unwrap()
                    } else if changed {
                        if dom { C::or(out_xs) } else { C::and(out_xs) }
                    } else {
                        c.clone()
                    }
                }
                C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
                    let na = spec_e(a, path, e_memo, c_cond_memo, rewritten);
                    let nb = spec_e(b, path, e_memo, c_cond_memo, rewritten);
                    if &na == a.as_ref() && &nb == b.as_ref() {
                        c.clone()
                    } else {
                        match c {
                            C::Lt { .. } => C::lt(na, nb),
                            C::Le { .. } => C::le(na, nb),
                            C::Eq { .. } => C::eq(na, nb),
                            _ => unreachable!(),
                        }
                    }
                }
            },
        };
        c_cond_memo.insert(c.clone(), out.clone());
        out
    }

    #[allow(clippy::too_many_arguments)]
    fn spec_h(
        c: &C,
        pos: bool,
        path: &Path,
        e_memo: &mut HashMap<E, E>,
        c_cond_memo: &mut HashMap<C, C>,
        c_pos_memo: &mut HashMap<C, C>,
        c_neg_memo: &mut HashMap<C, C>,
        rewritten: &mut IndexMap<E, E>,
    ) -> C {
        let hit = if pos {
            c_pos_memo.get(c)
        } else {
            c_neg_memo.get(c)
        };
        if let Some(h) = hit {
            return h.clone();
        }
        let out = match c {
            C::Flag { .. } | C::All { .. } => c.clone(),
            C::Not { x } => {
                let nx = spec_h(x, !pos, path, e_memo, c_cond_memo, c_pos_memo, c_neg_memo, rewritten);
                if &nx == x.as_ref() {
                    c.clone()
                } else {
                    C::not(nx)
                }
            }
            C::And { xs } | C::Or { xs } => {
                let is_and = matches!(c, C::And { .. });
                if is_and == pos {
                    let mut out_xs = Vec::new();
                    let mut changed = false;
                    let mut short = None;
                    for y in xs {
                        let ty = truth(y, path);
                        if ty == Some(!pos) {
                            short = Some(spec_h(
                                y, pos, path, e_memo, c_cond_memo, c_pos_memo, c_neg_memo,
                                rewritten,
                            ));
                            break;
                        }
                        if ty == Some(pos) {
                            changed = true;
                            continue;
                        }
                        let sy = spec_h(
                            y, pos, path, e_memo, c_cond_memo, c_pos_memo, c_neg_memo, rewritten,
                        );
                        if &sy != y {
                            changed = true;
                        }
                        out_xs.push(sy);
                    }
                    if let Some(s) = short {
                        s
                    } else if out_xs.is_empty() {
                        if pos { kernel_true_c() } else { false_c() }
                    } else if out_xs.len() == 1 {
                        out_xs.pop().unwrap()
                    } else if changed {
                        if is_and { C::and(out_xs) } else { C::or(out_xs) }
                    } else {
                        c.clone()
                    }
                } else {
                    let mut out_xs = Vec::new();
                    let mut changed = false;
                    for y in xs {
                        if truth(y, path) == Some(!pos) {
                            changed = true;
                            continue;
                        }
                        let sy = spec_h(
                            y, pos, path, e_memo, c_cond_memo, c_pos_memo, c_neg_memo, rewritten,
                        );
                        if &sy != y {
                            changed = true;
                        }
                        out_xs.push(sy);
                    }
                    if out_xs.is_empty() {
                        if pos { false_c() } else { kernel_true_c() }
                    } else if out_xs.len() == 1 {
                        out_xs.pop().unwrap()
                    } else if changed {
                        if is_and { C::and(out_xs) } else { C::or(out_xs) }
                    } else {
                        c.clone()
                    }
                }
            }
            C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
                let na = spec_e(a, path, e_memo, c_cond_memo, rewritten);
                let nb = spec_e(b, path, e_memo, c_cond_memo, rewritten);
                if &na == a.as_ref() && &nb == b.as_ref() {
                    c.clone()
                } else {
                    match c {
                        C::Lt { .. } => C::lt(na, nb),
                        C::Le { .. } => C::le(na, nb),
                        C::Eq { .. } => C::eq(na, nb),
                        _ => unreachable!(),
                    }
                }
            }
        };
        if pos {
            c_pos_memo.insert(c.clone(), out.clone());
        } else {
            c_neg_memo.insert(c.clone(), out.clone());
        }
        out
    }

    let eq_sel = C::eq(E::var(sel), E::konst(k));
    let mut hyps = vec![eq_sel];
    let tc = kernel_true_c();
    if let Some((last_h, rest)) = goal.hyps.split_last() {
        for h in rest {
            let sh = spec_h(
                h,
                true,
                path,
                &mut e_memo,
                &mut c_cond_memo,
                &mut c_pos_memo,
                &mut c_neg_memo,
                &mut rewritten,
            );
            if sh != tc {
                hyps.push(sh);
            }
        }
        hyps.push(spec_h(
            last_h,
            true,
            path,
            &mut e_memo,
            &mut c_cond_memo,
            &mut c_pos_memo,
            &mut c_neg_memo,
            &mut rewritten,
        ));
    }
    let nodes = count_dag_hyps(&hyps);
    let out_goal = Goal {
        name: format!("{} [{sel}={k}]", goal.name),
        hyps,
        word_division: goal.word_division,
    };
    SpecializedGoal {
        goal: out_goal,
        rewritten,
        nodes,
    }
}

/// Identifies a bounded selector variable (`0 <= sel <= hi <= 63`) whose specialization
/// genuinely shrinks the DAG.
pub fn find_selector(goal: &Goal, orig_nodes: usize) -> Option<(String, u64)> {
    let bounds = root_upper_bounds(goal);
    if bounds.is_empty() {
        return None;
    }
    let mut tested: HashMap<String, HashSet<u64>> = HashMap::new();
    let mut hits: HashMap<String, usize> = HashMap::new();

    fn scan_e(
        e: &E,
        bounds: &BTreeMap<String, u64>,
        tested: &mut HashMap<String, HashSet<u64>>,
        hits: &mut HashMap<String, usize>,
        seen_e: &mut HashSet<*const E>,
        seen_c: &mut HashSet<*const C>,
    ) {
        if !seen_e.insert(e as *const E) {
            return;
        }
        match e {
            E::Var { .. } | E::Const { .. } => {}
            E::Mul { a, .. } | E::Proj { a, .. } => scan_e(a, bounds, tested, hits, seen_e, seen_c),
            E::Get { key, .. } => scan_e(key, bounds, tested, hits, seen_e, seen_c),
            E::Add { a, b }
            | E::Sub { a, b }
            | E::Min { a, b }
            | E::Max { a, b }
            | E::Prod { a, b }
            | E::Tup { a, b } => {
                scan_e(a, bounds, tested, hits, seen_e, seen_c);
                scan_e(b, bounds, tested, hits, seen_e, seen_c);
            }
            E::If { c, then, els } => {
                scan_c(c, bounds, tested, hits, seen_e, seen_c);
                scan_e(then, bounds, tested, hits, seen_e, seen_c);
                scan_e(els, bounds, tested, hits, seen_e, seen_c);
            }
        }
    }

    fn scan_c(
        c: &C,
        bounds: &BTreeMap<String, u64>,
        tested: &mut HashMap<String, HashSet<u64>>,
        hits: &mut HashMap<String, usize>,
        seen_e: &mut HashSet<*const E>,
        seen_c: &mut HashSet<*const C>,
    ) {
        if !seen_c.insert(c as *const C) {
            return;
        }
        match c {
            C::Flag { .. } => {}
            C::All { c: inner, .. } => scan_c(inner, bounds, tested, hits, seen_e, seen_c),
            C::Not { x } => scan_c(x, bounds, tested, hits, seen_e, seen_c),
            C::And { xs } | C::Or { xs } => {
                for y in xs {
                    scan_c(y, bounds, tested, hits, seen_e, seen_c);
                }
            }
            C::Eq { a, b } => {
                let pair = match (a.as_ref(), b.as_ref()) {
                    (E::Var { name }, E::Const { value }) => Some((name.as_str(), *value)),
                    (E::Const { value }, E::Var { name }) => Some((name.as_str(), *value)),
                    _ => None,
                };
                if let Some((nm, val)) = pair {
                    if let Some(&u) = bounds.get(nm) {
                        if val <= u {
                            tested.entry(nm.to_string()).or_default().insert(val);
                            *hits.entry(nm.to_string()).or_default() += 1;
                        }
                    }
                }
                scan_e(a, bounds, tested, hits, seen_e, seen_c);
                scan_e(b, bounds, tested, hits, seen_e, seen_c);
            }
            C::Lt { a, b } | C::Le { a, b } => {
                scan_e(a, bounds, tested, hits, seen_e, seen_c);
                scan_e(b, bounds, tested, hits, seen_e, seen_c);
            }
        }
    }

    let mut seen_e = HashSet::new();
    let mut seen_c = HashSet::new();
    for h in &goal.hyps {
        scan_c(h, &bounds, &mut tested, &mut hits, &mut seen_e, &mut seen_c);
    }

    let mut cands: Vec<(String, usize, usize, u64)> = tested
        .into_iter()
        .filter_map(|(name, set)| {
            let u = *bounds.get(&name)?;
            if set.len() >= 2 && u <= 63 {
                let h = hits.get(&name).copied().unwrap_or(0);
                Some((name, set.len(), h, u))
            } else {
                None
            }
        })
        .collect();
    cands.sort_by(|a, b| b.1.cmp(&a.1).then(b.2.cmp(&a.2)).then(a.3.cmp(&b.3)));

    for (sel, _, _, hi) in cands.into_iter().take(3) {
        let mut sample = BTreeSet::new();
        sample.insert(0);
        sample.insert(hi / 2);
        sample.insert(hi);
        let mut sum = 0usize;
        let mut min_nodes = usize::MAX;
        for &v in &sample {
            let n = specialize_goal(goal, &order_path(&sel, hi, v), &sel, v).nodes;
            sum += n;
            if n < min_nodes {
                min_nodes = n;
            }
        }
        let mean = sum as f64 / sample.len() as f64;
        if mean <= 0.70 * (orig_nodes as f64)
            && (mean * ((hi + 1) as f64) <= 2.2 * (orig_nodes as f64)
                || (min_nodes as f64) <= 0.25 * (orig_nodes as f64))
        {
            return Some((sel, hi));
        }
    }
    None
}

/// Incremental trail + `TheoryReader` wrapper for widening multi-leaf trees onto a large goal.
pub struct ReaderTrail {
    pub trail: TheoryTrail,
    pub reader: TheoryReader,
}

impl ReaderTrail {
    pub fn new(goal: Goal) -> Self {
        Self {
            trail: TheoryTrail::new(),
            reader: TheoryReader::new(goal),
        }
    }

    pub fn push(&mut self, name: String, lin: Lin, holds: bool) -> bool {
        let ok = self.trail.push(name.clone(), lin, holds, false);
        if ok {
            self.reader.touch(&name);
        }
        ok
    }

    pub fn pop(&mut self) {
        if let Some(a) = self.trail.pop() {
            self.reader.touch(&a.name);
        }
    }

    pub fn to_path(&self) -> Path {
        self.trail.to_path()
    }

    pub fn leaf_rows(&mut self) -> Vec<crate::reader::Row> {
        self.reader.begin();
        self.reader.leaf_rows(&self.trail)
    }
}

/// Widens a proof tree proved on `part` (at empty path) back onto `(whole, root_wp)` using
/// incremental `ReaderTrail`s.
#[allow(clippy::too_many_arguments)]
pub fn widen_with_trail<F>(
    part: &Goal,
    whole: &Goal,
    tree: &Tree,
    opaque: &IndexMap<String, E>,
    root_wp: &Path,
    wt: &mut ReaderTrail,
    budget: &mut WorkBudget,
    fallback: &mut F,
) -> Option<Tree>
where
    F: FnMut(&Goal, &Path, &mut WorkBudget) -> Option<Tree>,
{
    let mut pt = ReaderTrail::new(part.clone());
    let mut pushed_root = 0usize;
    for (key, a) in root_wp {
        if wt.push(key.clone(), a.lin.clone(), a.holds) {
            pushed_root += 1;
        }
    }

    fn rename_lin(
        lin: &Lin,
        opaque: &IndexMap<String, E>,
        wt: &ReaderTrail,
    ) -> Option<Lin> {
        if opaque.is_empty() {
            return Some(lin.clone());
        }
        let wp = wt.to_path();
        let mut out: IndexMap<String, i64> = IndexMap::new();
        for (key, coef) in lin.iter_js_order() {
            if let Some(e) = opaque.get(key) {
                let l = linear(e, &wp)?;
                for (k2, c2) in l.iter_js_order() {
                    let prod = safe_mul(c2, coef)?;
                    let cur = out.get(k2).copied().unwrap_or(0);
                    let next = safe_add(cur, prod)?;
                    if next == 0 {
                        out.shift_remove(k2);
                    } else {
                        out.insert(k2.to_string(), next);
                    }
                }
            } else if opaque.keys().any(|n| key.contains(n.as_str())) {
                return None;
            } else {
                let cur = out.get(key).copied().unwrap_or(0);
                let next = safe_add(cur, coef)?;
                if next == 0 {
                    out.shift_remove(key);
                } else {
                    out.insert(key.to_string(), next);
                }
            }
        }
        Some(Lin { terms: out })
    }

    #[allow(clippy::too_many_arguments)]
    fn go<F>(
        node: &Tree,
        whole: &Goal,
        opaque: &IndexMap<String, E>,
        pt: &mut ReaderTrail,
        wt: &mut ReaderTrail,
        budget: &mut WorkBudget,
        fallback: &mut F,
    ) -> Option<Tree>
    where
        F: FnMut(&Goal, &Path, &mut WorkBudget) -> Option<Tree>,
    {
        if !budget.charge(1) {
            return None;
        }
        match node {
            Tree::Split { split, yes, no } => {
                let id = canon(split);
                let Some(wl) = rename_lin(split, opaque, wt) else {
                    let wp = wt.to_path();
                    return fallback(whole, &wp, budget);
                };
                let wid = canon(&wl);
                let known = if wl.terms.keys().all(|k| k == "1") {
                    Some(wl.constant() <= 0)
                } else if let Some((v, _)) = wt.trail.on.get(&wid) {
                    Some(*v)
                } else if let Some((v, _)) = wt.trail.on.get(&canon_flip(&wl)) {
                    Some(!*v)
                } else {
                    None
                };
                if let Some(kval) = known {
                    let pushed_p = pt.push(id, split.clone(), kval);
                    let res = go(
                        if kval { yes } else { no },
                        whole,
                        opaque,
                        pt,
                        wt,
                        budget,
                        fallback,
                    );
                    if pushed_p {
                        pt.pop();
                    }
                    return res;
                }
                let p_yes = pt.push(id.clone(), split.clone(), true);
                let w_yes = wt.push(wid.clone(), wl.clone(), true);
                let yes_t = go(yes, whole, opaque, pt, wt, budget, fallback);
                if w_yes {
                    wt.pop();
                }
                if p_yes {
                    pt.pop();
                }
                let yes_t = yes_t?;

                let p_no = pt.push(id, split.clone(), false);
                let w_no = wt.push(wid, wl.clone(), false);
                let no_t = go(no, whole, opaque, pt, wt, budget, fallback);
                if w_no {
                    wt.pop();
                }
                if p_no {
                    pt.pop();
                }
                let no_t = no_t?;
                Some(Tree::Split {
                    split: wl,
                    yes: Box::new(yes_t),
                    no: Box::new(no_t),
                })
            }
            Tree::Leaf {
                leaf,
                squares,
                products,
            } => {
                let rp = pt.leaf_rows();
                if budget.exhausted() {
                    return None;
                }
                let rw = wt.leaf_rows();
                let mut at: HashMap<String, usize> = HashMap::new();
                for (i, r) in rw.iter().enumerate() {
                    at.entry(canon(&r.lin)).or_insert(i);
                }
                let map_idx = |i: usize| -> Option<usize> {
                    if i >= rp.len() {
                        return Some(i - rp.len() + rw.len());
                    }
                    let l = rename_lin(&rp[i].lin, opaque, wt)?;
                    at.get(&canon(&l)).copied()
                };
                let mut new_squares: Option<Vec<Lin>> = None;
                let mut ok = true;
                if let Some(sqs) = squares {
                    let mut mapped_sq = Vec::with_capacity(sqs.len());
                    for s in sqs {
                        if let Some(rs) = rename_lin(s, opaque, wt) {
                            mapped_sq.push(rs);
                        } else {
                            ok = false;
                            break;
                        }
                    }
                    new_squares = Some(mapped_sq);
                }
                let mut new_leaf = Vec::with_capacity(leaf.len());
                if ok {
                    for st in leaf {
                        match st {
                            Step::Input { index } => {
                                if let Some(j) = map_idx(*index) {
                                    new_leaf.push(Step::Input { index: j });
                                } else {
                                    ok = false;
                                    break;
                                }
                            }
                            other => new_leaf.push(other.clone()),
                        }
                    }
                }
                let mut new_products: Option<Vec<(usize, usize)>> = None;
                if ok {
                    if let Some(prods) = products {
                        let mut mapped_p = Vec::with_capacity(prods.len());
                        for &(i, j) in prods {
                            if let (Some(pi), Some(pj)) = (map_idx(i), map_idx(j)) {
                                mapped_p.push((pi, pj));
                            } else {
                                ok = false;
                                break;
                            }
                        }
                        new_products = Some(mapped_p);
                    }
                }
                if ok && !opaque.is_empty() {
                    let rw_cs: Vec<_> = rw.iter().map(|r| r.to_constraint()).collect();
                    let all_cs = with_products(
                        &rw_cs,
                        new_products.as_deref().unwrap_or(&[]),
                        new_squares.as_deref().unwrap_or(&[]),
                    );
                    if !check_refutation(&all_cs, &new_leaf, true) {
                        ok = false;
                    }
                }
                if ok {
                    return Some(Tree::Leaf {
                        leaf: new_leaf,
                        squares: new_squares,
                        products: new_products,
                    });
                }
                if let Some(absurd) = rw
                    .iter()
                    .position(|r| r.lin.terms.keys().all(|k| k == "1") && r.lin.constant() > 0)
                {
                    return Some(Tree::Leaf {
                        leaf: vec![Step::Input { index: absurd }],
                        squares: None,
                        products: None,
                    });
                }
                let wp = wt.to_path();
                fallback(whole, &wp, budget)
            }
        }
    }

    let result = go(tree, whole, opaque, &mut pt, wt, budget, fallback);
    for _ in 0..pushed_root {
        wt.pop();
    }
    result
}

/// Outcome returned by `pre_split_by_selector`.
#[derive(Clone, Debug)]
pub enum PreSplitOutcome {
    Proved { tree: Tree },
    Sat { witness: BTreeMap<String, i64> },
    Unknown { why: String },
}

/// Pre-splits a large-DAG goal over a bounded selector `0 <= sel <= hi`, proves each
/// specialized subgoal, widens each proof tree back to `goal`, and stitches them into
/// one ordinary kernel split tree.
pub fn pre_split_by_selector<G, F>(
    goal: &Goal,
    orig_nodes: usize,
    budget: &mut WorkBudget,
    mut grow_sub: G,
    mut grow_fallback: F,
) -> Option<PreSplitOutcome>
where
    G: FnMut(&Goal, &mut WorkBudget) -> PreSplitOutcome,
    F: FnMut(&Goal, &Path, &mut WorkBudget) -> Option<Tree>,
{
    let (sel, hi) = find_selector(goal, orig_nodes)?;
    let hi_atom = le_lin(&sel, hi);
    let g0_atom = ge0_lin(&sel);

    struct Case {
        k: u64,
        path: Path,
        spec: Option<SpecializedGoal>,
        nodes: usize,
        tree: Option<Tree>,
    }

    let mut cases: Vec<Case> = Vec::with_capacity((hi + 1) as usize);
    let mut total_spec_nodes = 0usize;
    for k in 0..=hi {
        let path = order_path(&sel, hi, k);
        let spec = specialize_goal(goal, &path, &sel, k);
        let nodes = spec.nodes;
        total_spec_nodes += nodes;
        cases.push(Case {
            k,
            path,
            spec: Some(spec),
            nodes,
            tree: None,
        });
    }

    let mut whole_trail: Option<ReaderTrail> = None;
    let mut order: Vec<usize> = (0..cases.len()).collect();
    order.sort_by_key(|&idx| (cases[idx].nodes, cases[idx].k));

    let mut proven_count = 0usize;
    let mut tried = 0usize;

    for &idx in &order {
        if budget.exhausted() {
            return Some(PreSplitOutcome::Unknown {
                why: "pre-split budget exhausted".into(),
            });
        }
        tried += 1;
        let part = cases[idx].spec.as_ref().unwrap().goal.clone();
        match grow_sub(&part, budget) {
            PreSplitOutcome::Proved { tree } => {
                let mut opaque = IndexMap::new();
                if let Some(ref spec) = cases[idx].spec {
                    for (rew, orig) in &spec.rewritten {
                        opaque.insert(term_column(rew), orig.clone());
                    }
                }
                let wt = whole_trail.get_or_insert_with(|| ReaderTrail::new(goal.clone()));
                let path = cases[idx].path.clone();
                let widened = widen_with_trail(
                    &part,
                    goal,
                    &tree,
                    &opaque,
                    &path,
                    wt,
                    budget,
                    &mut grow_fallback,
                );
                let Some(wtree) = widened else {
                    return Some(PreSplitOutcome::Unknown {
                        why: "pre-split widen failed".into(),
                    });
                };
                cases[idx].tree = Some(wtree);
                cases[idx].spec = None;
                proven_count += 1;
            }
            PreSplitOutcome::Sat { mut witness } => {
                witness.insert(sel.clone(), cases[idx].k as i64);
                if broken_of(goal, &witness, None, true).is_empty() {
                    return Some(PreSplitOutcome::Sat { witness });
                }
                if cases.len() >= 4
                    && tried >= 2
                    && proven_count == 0
                    && (total_spec_nodes as f64) > 1.5 * (orig_nodes as f64)
                {
                    return None;
                }
                return Some(PreSplitOutcome::Unknown {
                    why: "pre-split candidate model did not confirm".into(),
                });
            }
            PreSplitOutcome::Unknown { why } => {
                if cases.len() >= 4
                    && tried >= 2
                    && proven_count == 0
                    && (total_spec_nodes as f64) > 1.5 * (orig_nodes as f64)
                {
                    return None;
                }
                return Some(PreSplitOutcome::Unknown { why });
            }
        }
    }

    if cases.iter().any(|c| c.tree.is_none()) {
        return None;
    }

    let wt = whole_trail.get_or_insert_with(|| ReaderTrail::new(goal.clone()));
    let hi_id = canon(&hi_atom);
    let g0_id = canon(&g0_atom);

    // Check outer guard `sel <= hi` false side
    wt.push(hi_id.clone(), hi_atom.clone(), false);
    let no_hi_rows: Vec<_> = wt.leaf_rows().into_iter().map(|r| r.to_constraint()).collect();
    wt.pop();
    let SolverVerdict::Refuted { steps: no_hi_steps } = solve(&no_hi_rows, true, budget) else {
        return None;
    };
    let no_hi_leaf = Tree::Leaf {
        leaf: no_hi_steps,
        squares: None,
        products: None,
    };

    // Check outer guard `-sel <= 0` false side
    wt.push(hi_id, hi_atom.clone(), true);
    wt.push(g0_id, g0_atom.clone(), false);
    let no_g0_rows: Vec<_> = wt.leaf_rows().into_iter().map(|r| r.to_constraint()).collect();
    wt.pop();
    wt.pop();
    let SolverVerdict::Refuted { steps: no_g0_steps } = solve(&no_g0_rows, true, budget) else {
        return None;
    };
    let no_g0_leaf = Tree::Leaf {
        leaf: no_g0_steps,
        squares: None,
        products: None,
    };

    // Stitch all widened action subtrees along the order-encoded chain
    let mut chain = cases[hi as usize].tree.take()?;
    for k in (0..hi).rev() {
        let mut branch = cases[k as usize].tree.take()?;
        let idx_k = 2 + k as usize;
        for m in ((k + 1)..hi).rev() {
            let idx_m = 2 + m as usize;
            let dead_leaf = Tree::Leaf {
                leaf: vec![
                    Step::Input { index: idx_k },
                    Step::Input { index: idx_m },
                    Step::Combine {
                        a: 0,
                        b: 1,
                        ma: 1,
                        mb: 1,
                    },
                ],
                squares: None,
                products: None,
            };
            branch = Tree::Split {
                split: le_lin(&sel, m),
                yes: Box::new(branch),
                no: Box::new(dead_leaf),
            };
        }
        chain = Tree::Split {
            split: le_lin(&sel, k),
            yes: Box::new(branch),
            no: Box::new(chain),
        };
    }

    let stitched = Tree::Split {
        split: hi_atom,
        yes: Box::new(Tree::Split {
            split: g0_atom,
            yes: Box::new(chain),
            no: Box::new(no_g0_leaf),
        }),
        no: Box::new(no_hi_leaf),
    };
    Some(PreSplitOutcome::Proved { tree: stitched })
}

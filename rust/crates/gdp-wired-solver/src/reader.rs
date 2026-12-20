//! Incremental theory row reader (`TheoryReader`) tracking open atoms, active leaf rows,
//! and decision reasons for CDCL(T) conflict cores and DAG-split widening.
//!
//! Port of `kernel/reader.ts` with exact kernel row-order agreement with
//! `gdp_wired_kernel::try_leaf_constraints`.

use gdp_wired_ir::{C, Constraint, E, Goal, Lin, RowSrc, SAFE_MAX, cmp_utf16, is_safe_int, safe_add, safe_mul};
use gdp_wired_kernel::{
    CellParts, Path, PathAtom, atom_of, canon, canon_flip, cell_parts, column_term, factors_of,
    is_cell, plain_map, term_column, tuple_and,
};
use indexmap::{IndexMap, IndexSet};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::sync::Arc;

/// Decision reason: canonical names of trail atoms required to derive a value or row.
pub type Reason = Arc<BTreeSet<String>>;

pub fn empty_reason() -> Reason {
    Arc::new(BTreeSet::new())
}

pub fn unit_reason(name: &str) -> Reason {
    let mut s = BTreeSet::new();
    s.insert(name.to_string());
    Arc::new(s)
}

pub fn join_reason(a: &Reason, b: &Reason) -> Reason {
    if a.is_empty() || Arc::ptr_eq(a, b) {
        return Arc::clone(b);
    }
    if b.is_empty() {
        return Arc::clone(a);
    }
    let (small, large) = if a.len() <= b.len() { (a, b) } else { (b, a) };
    if small.iter().all(|x| large.contains(x)) {
        return Arc::clone(large);
    }
    let mut out = (**a).clone();
    for x in b.iter() {
        out.insert(x.clone());
    }
    Arc::new(out)
}

/// Trail entry representing a decided atom on the search trail.
#[derive(Clone, Debug)]
pub struct TrailAtom {
    pub name: String,
    pub lin: Lin,
    pub holds: bool,
    pub quiet: bool,
}

/// Read-only view of a search trail consumed by `TheoryReader`.
pub trait Trail {
    /// Returns `(value, position_on_trail)` if `name` is currently decided.
    fn get(&self, name: &str) -> Option<(bool, usize)>;
    /// Monotonic stamp written when trail position `at` was assigned.
    fn stamp(&self, at: usize) -> u64;
    /// Current trail length.
    fn len(&self) -> usize;
    fn is_empty(&self) -> bool {
        self.len() == 0
    }
    /// Returns the atom at trail position `at`.
    fn atom_at(&self, at: usize) -> &TrailAtom;
}

/// Concrete stack-based trail usable by `dag_split`, `unfold`, and standalone callers.
#[derive(Clone, Debug, Default)]
pub struct TheoryTrail {
    pub stack: Vec<TrailAtom>,
    pub on: HashMap<String, (bool, usize)>,
    pub stamps: Vec<u64>,
    stamp_gen: u64,
}

impl TheoryTrail {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn from_path(path: &Path) -> Self {
        let mut t = Self::new();
        for (name, atom) in path {
            t.push(name.clone(), atom.lin.clone(), atom.holds, false);
        }
        t
    }

    pub fn push(&mut self, name: String, lin: Lin, holds: bool, quiet: bool) -> bool {
        if self.on.contains_key(&name) {
            return false;
        }
        let pos = self.stack.len();
        self.stamp_gen += 1;
        if pos == self.stamps.len() {
            self.stamps.push(self.stamp_gen);
        } else {
            self.stamps[pos] = self.stamp_gen;
        }
        self.on.insert(name.clone(), (holds, pos));
        self.stack.push(TrailAtom {
            name,
            lin,
            holds,
            quiet,
        });
        true
    }

    pub fn pop(&mut self) -> Option<TrailAtom> {
        let atom = self.stack.pop()?;
        self.on.remove(&atom.name);
        Some(atom)
    }

    pub fn to_path(&self) -> Path {
        let mut p = Path::new();
        for a in &self.stack {
            p.insert(
                a.name.clone(),
                PathAtom {
                    lin: a.lin.clone(),
                    holds: a.holds,
                },
            );
        }
        p
    }
}

impl Trail for TheoryTrail {
    fn get(&self, name: &str) -> Option<(bool, usize)> {
        self.on.get(name).copied()
    }

    fn stamp(&self, at: usize) -> u64 {
        self.stamps[at]
    }

    fn len(&self) -> usize {
        self.stack.len()
    }

    fn atom_at(&self, at: usize) -> &TrailAtom {
        &self.stack[at]
    }
}

/// Linear row paired with its conflict reason and optional hypothesis source.
#[derive(Clone, Debug)]
pub struct Row {
    pub lin: Lin,
    pub w: Reason,
    pub src: Option<RowSrc>,
}

impl Row {
    pub fn to_constraint(&self) -> Constraint {
        Constraint {
            lin: self.lin.clone(),
            label: String::new(),
            src: self.src.clone(),
            strict: false,
        }
    }
}

/// Kernel-identical monomial product of two linear forms.
pub fn times(a: &Lin, b: &Lin) -> Option<Lin> {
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

/// Returns all variable names (excluding constant key `"1"`) of `lin` in JS property order.
pub fn names_of(lin: &Lin) -> Vec<String> {
    lin.iter_js_order()
        .filter(|(k, _)| *k != "1")
        .map(|(k, _)| k.to_string())
        .collect()
}

/// Parses a plain cell name `M[k:1,1:-2]`'s key linear form.
pub fn key_lin(cell: &str) -> Lin {
    cell_parts(cell).key.unwrap_or_else(Lin::zero)
}

#[inline]
fn is_bad_var_name(name: &str) -> bool {
    name == "1"
        || name
            .chars()
            .any(|ch| matches!(ch, '*' | '[' | ']' | ',' | ':' | '⟦' | '⟨' | '⟩' | '|'))
}

#[inline]
fn is_constant_lin(lin: &Lin) -> bool {
    lin.iter_js_order().all(|(k, c)| k == "1" || c == 0)
}

/// AST size and DAG-blowup metadata for a condition (`hypAstInfo` in `reader.ts`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HypAstInfo {
    pub nodes: usize,
    pub dag: bool,
}

const UNFOLD_CAP: usize = 1_000_000;

/// Counts distinct structural subtrees in `root` and checks whether the unrolled tree size
/// exceeds `max(16384, 2 * distinct_nodes)`.
pub fn hyp_ast_info(root: &C) -> HypAstInfo {
    let mut e_sizes: HashMap<&E, usize> = HashMap::new();
    let mut c_sizes: HashMap<&C, usize> = HashMap::new();
    let mut distinct_e: HashSet<&E> = HashSet::new();
    let mut distinct_c: HashSet<&C> = HashSet::new();

    fn measure_e<'a>(
        e: &'a E,
        e_sizes: &mut HashMap<&'a E, usize>,
        c_sizes: &mut HashMap<&'a C, usize>,
        distinct_e: &mut HashSet<&'a E>,
        distinct_c: &mut HashSet<&'a C>,
    ) -> usize {
        if let Some(&s) = e_sizes.get(e) {
            return s;
        }
        distinct_e.insert(e);
        let s = match e {
            E::Var { .. } | E::Const { .. } => 1,
            E::Mul { a, .. } | E::Proj { a, .. } => {
                1usize.saturating_add(measure_e(a, e_sizes, c_sizes, distinct_e, distinct_c))
            }
            E::Get { key, .. } => {
                1usize.saturating_add(measure_e(key, e_sizes, c_sizes, distinct_e, distinct_c))
            }
            E::Add { a, b }
            | E::Sub { a, b }
            | E::Min { a, b }
            | E::Max { a, b }
            | E::Prod { a, b }
            | E::Tup { a, b } => 1usize
                .saturating_add(measure_e(a, e_sizes, c_sizes, distinct_e, distinct_c))
                .saturating_add(measure_e(b, e_sizes, c_sizes, distinct_e, distinct_c)),
            E::If { c, then, els } => 1usize
                .saturating_add(measure_c(c, e_sizes, c_sizes, distinct_e, distinct_c))
                .saturating_add(measure_e(then, e_sizes, c_sizes, distinct_e, distinct_c))
                .saturating_add(measure_e(els, e_sizes, c_sizes, distinct_e, distinct_c)),
        }
        .min(UNFOLD_CAP);
        e_sizes.insert(e, s);
        s
    }

    fn measure_c<'a>(
        c: &'a C,
        e_sizes: &mut HashMap<&'a E, usize>,
        c_sizes: &mut HashMap<&'a C, usize>,
        distinct_e: &mut HashSet<&'a E>,
        distinct_c: &mut HashSet<&'a C>,
    ) -> usize {
        if let Some(&s) = c_sizes.get(c) {
            return s;
        }
        distinct_c.insert(c);
        let s = match c {
            C::Flag { .. } => 1,
            C::All { c: inner, .. } => {
                1usize.saturating_add(measure_c(inner, e_sizes, c_sizes, distinct_e, distinct_c))
            }
            C::Not { x } => {
                1usize.saturating_add(measure_c(x, e_sizes, c_sizes, distinct_e, distinct_c))
            }
            C::And { xs } | C::Or { xs } => {
                let mut acc = 1usize;
                for y in xs {
                    acc = acc
                        .saturating_add(measure_c(y, e_sizes, c_sizes, distinct_e, distinct_c))
                        .min(UNFOLD_CAP);
                }
                acc
            }
            C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => 1usize
                .saturating_add(measure_e(a, e_sizes, c_sizes, distinct_e, distinct_c))
                .saturating_add(measure_e(b, e_sizes, c_sizes, distinct_e, distinct_c)),
        }
        .min(UNFOLD_CAP);
        c_sizes.insert(c, s);
        s
    }

    let unrolled = measure_c(
        root,
        &mut e_sizes,
        &mut c_sizes,
        &mut distinct_e,
        &mut distinct_c,
    );
    let nodes = distinct_e.len() + distinct_c.len();
    let dag = unrolled >= UNFOLD_CAP || unrolled > (nodes.saturating_mul(2)).max(16_384);
    HypAstInfo { nodes, dag }
}

/// Whether unrolling shared subtrees of `root` exhibits DAG blowup.
pub fn has_dag_blowup(root: &C) -> bool {
    hyp_ast_info(root).dag
}

// --- Reason + Memoized Value Metadata ------------------------------------------------------------

#[derive(Clone, Debug)]
struct R {
    w: Reason,
    pos: i64,
    fin: bool,
}

impl R {
    fn r0() -> Self {
        Self {
            w: empty_reason(),
            pos: -1,
            fin: true,
        }
    }
    fn r1() -> Self {
        Self {
            w: empty_reason(),
            pos: -1,
            fin: false,
        }
    }
    fn unfin(mut self) -> Self {
        self.fin = false;
        self
    }
    fn both(a: &R, b: &R) -> Self {
        Self {
            w: join_reason(&a.w, &b.w),
            pos: a.pos.max(b.pos),
            fin: a.fin && b.fin,
        }
    }
}

#[derive(Clone, Debug)]
struct LinVal {
    lin: Option<Lin>,
    r: R,
    stamp: u64,
    node: u64,
    kid: usize,
}

#[derive(Clone, Debug)]
struct TruthVal {
    t: Option<bool>,
    r: R,
    stamp: u64,
    node: u64,
    kid: usize,
}

#[derive(Clone, Debug)]
struct FactVal {
    rows: Vec<Row>,
    pos: i64,
    fin: bool,
    stamp: u64,
    node: u64,
}

#[derive(Clone, Debug)]
struct FormMeta {
    names: Vec<usize>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
enum SegKind {
    Fact(usize),
    Term(usize),
    Pair(usize, usize),
    Part(usize, usize),
}

#[derive(Clone, Debug)]
struct HypPart {
    c: C,
    positive: bool,
    seg_id: usize,
    fv: Option<FactVal>,
}

/// Incremental theory row reader tracking open atoms, active leaf rows, and decision reasons.
pub struct TheoryReader {
    pub goal: Goal,
    node: u64,

    // Interned expressions/conditions for O(1) memoization across tree nodes.
    e_ids: HashMap<E, usize>,
    c_ids: HashMap<C, usize>,
    lin_cache: Vec<Option<LinVal>>,
    truth_cache: Vec<Option<TruthVal>>,

    // Dependency graph for `touch(atom_name)` invalidation.
    clean: Vec<bool>,
    found_gen: Vec<u64>,
    last_up_gen: Vec<u64>,
    up: Vec<Vec<(usize, u64)>>,
    by_atom: HashMap<String, Vec<(usize, u64)>>,
    key_seg: Vec<Option<usize>>,
    seg_kinds: Vec<SegKind>,
    seg_kids: Vec<usize>,
    seg_cached: Vec<Option<Vec<Row>>>,
    finding_kid: Option<usize>,
    finding_gen: u64,
    finding_cur: u64,

    // Per-hypothesis flattened conjunct parts & open atoms.
    fact_segs: Vec<Option<usize>>,
    fact_vals: Vec<Option<FactVal>>,
    parts_of: Vec<Option<Vec<HypPart>>>,
    open_kids: Vec<Option<usize>>,
    open_vals: Vec<Option<(Vec<Lin>, u64)>>,

    // Canonical form and variable/cell/term tables.
    form_ids: HashMap<String, usize>,
    form_metas: Vec<FormMeta>,
    name_ids: HashMap<String, usize>,
    name_text: Vec<String>,
    name_kind: Vec<u8>, // 0 = plain, 1 = term column, 2 = cell
    cell_cache: HashMap<String, CellParts>,
    nat_rows: HashMap<String, Row>,
    unit_reasons: HashMap<String, Reason>,

    // Live incremental row set (`sync`) for CDCL(T).
    pub live: Vec<Row>,
    pub entered: Vec<usize>,
    pub left: Vec<usize>,
    pub cells: IndexMap<String, IndexSet<String>>,
    pub cells_changed: usize,
    syncing: bool,
    dirty_segs: HashSet<usize>,
    slot: Vec<Option<usize>>,
    copies: Vec<Vec<Row>>,
    c12: Vec<usize>,
    c_t: Vec<usize>,
    in_trail: Vec<Option<Row>>,
    in_parts: HashMap<usize, Vec<Row>>,
    in_seg: HashMap<usize, Vec<Row>>,
    term_segs: Vec<Option<usize>>,
    pair_segs: HashMap<(usize, usize), usize>,
    live_cells_by_map: HashMap<String, IndexSet<usize>>,
    in_nat: Vec<Option<Row>>,
    hyps_in: usize,
    sync_n: u64,
    mark_n: Vec<u64>,
    was_live: Vec<bool>,
    changed: Vec<usize>,
    cells_on: usize,
}

impl TheoryReader {
    pub fn new(goal: Goal) -> Self {
        let nh = goal.hyps.len();
        Self {
            goal,
            node: 0,
            e_ids: HashMap::new(),
            c_ids: HashMap::new(),
            lin_cache: Vec::new(),
            truth_cache: Vec::new(),
            clean: Vec::new(),
            found_gen: Vec::new(),
            last_up_gen: Vec::new(),
            up: Vec::new(),
            by_atom: HashMap::new(),
            key_seg: Vec::new(),
            seg_kinds: Vec::new(),
            seg_kids: Vec::new(),
            seg_cached: Vec::new(),
            finding_kid: None,
            finding_gen: 0,
            finding_cur: 0,
            fact_segs: vec![None; nh],
            fact_vals: vec![None; nh],
            parts_of: vec![None; nh],
            open_kids: vec![None; nh],
            open_vals: vec![None; nh],
            form_ids: HashMap::new(),
            form_metas: Vec::new(),
            name_ids: HashMap::new(),
            name_text: Vec::new(),
            name_kind: Vec::new(),
            cell_cache: HashMap::new(),
            nat_rows: HashMap::new(),
            unit_reasons: HashMap::new(),
            live: Vec::new(),
            entered: Vec::new(),
            left: Vec::new(),
            cells: IndexMap::new(),
            cells_changed: 0,
            syncing: false,
            dirty_segs: HashSet::new(),
            slot: Vec::new(),
            copies: Vec::new(),
            c12: Vec::new(),
            c_t: Vec::new(),
            in_trail: Vec::new(),
            in_parts: HashMap::new(),
            in_seg: HashMap::new(),
            term_segs: Vec::new(),
            pair_segs: HashMap::new(),
            live_cells_by_map: HashMap::new(),
            in_nat: Vec::new(),
            hyps_in: 0,
            sync_n: 0,
            mark_n: Vec::new(),
            was_live: Vec::new(),
            changed: Vec::new(),
            cells_on: 0,
        }
    }

    /// Starts a new search node.
    pub fn begin(&mut self) {
        self.node += 1;
    }

    fn alloc_key(&mut self, seg: Option<usize>) -> usize {
        let kid = self.clean.len();
        self.clean.push(false);
        self.found_gen.push(0);
        self.last_up_gen.push(0);
        self.up.push(Vec::new());
        self.key_seg.push(seg);
        kid
    }

    fn new_seg(&mut self, kind: SegKind) -> usize {
        let seg_id = self.seg_kinds.len();
        let kid = self.alloc_key(Some(seg_id));
        self.seg_kinds.push(kind);
        self.seg_kids.push(kid);
        self.seg_cached.push(None);
        seg_id
    }

    fn add_edge(edges: &mut Vec<(usize, u64)>, fk: usize, fg: u64) {
        for (k, g) in edges.iter_mut() {
            if *k == fk {
                *g = fg;
                return;
            }
        }
        edges.push((fk, fg));
    }

    fn read_id(&mut self, kid: usize) {
        let fg = self.finding_cur;
        if fg == 0 || self.last_up_gen[kid] == fg {
            return;
        }
        self.last_up_gen[kid] = fg;
        if let Some(fk) = self.finding_kid {
            Self::add_edge(&mut self.up[kid], fk, fg);
        }
    }

    fn read_atom(&mut self, name: &str) {
        let fg = self.finding_cur;
        if fg == 0 {
            return;
        }
        if let Some(fk) = self.finding_kid {
            let entry = self.by_atom.entry(name.to_string()).or_default();
            Self::add_edge(entry, fk, fg);
        }
    }

    fn enter_finding(&mut self, kid: usize) -> (Option<usize>, u64) {
        let prev = (self.finding_kid, self.finding_cur);
        self.finding_gen += 1;
        let now = self.finding_gen;
        self.found_gen[kid] = now;
        self.finding_kid = Some(kid);
        self.finding_cur = now;
        prev
    }

    fn leave_finding(&mut self, prev: (Option<usize>, u64)) {
        self.finding_kid = prev.0;
        self.finding_cur = prev.1;
    }

    /// Marks every cached value depending on trail atom `name` dirty.
    pub fn touch(&mut self, name: &str) {
        let mut todo: Vec<usize> = Vec::new();
        let mut seen: HashSet<usize> = HashSet::new();
        if let Some(edges) = self.by_atom.get_mut(name) {
            let mut w = 0usize;
            for i in 0..edges.len() {
                let (k, fg) = edges[i];
                if self.found_gen[k] == fg {
                    todo.push(k);
                    edges[w] = (k, fg);
                    w += 1;
                }
            }
            edges.truncate(w);
        }
        while let Some(kid) = todo.pop() {
            if !seen.insert(kid) {
                continue;
            }
            self.clean[kid] = false;
            if let Some(seg) = self.key_seg[kid] {
                if self.syncing {
                    self.dirty_segs.insert(seg);
                }
            }
            let mut w = 0usize;
            let len = self.up[kid].len();
            for i in 0..len {
                let (k, fg) = self.up[kid][i];
                if self.found_gen[k] == fg {
                    todo.push(k);
                    self.up[kid][w] = (k, fg);
                    w += 1;
                }
            }
            self.up[kid].truncate(w);
        }
    }

    fn ok_id(&mut self, fin: bool, pos: i64, stamp: u64, node: u64, kid: usize, trail: &dyn Trail) -> bool {
        if self.clean[kid] || node == self.node {
            return true;
        }
        if fin && (pos < 0 || ((pos as usize) < trail.len() && trail.stamp(pos as usize) == stamp)) {
            self.clean[kid] = true;
            return true;
        }
        false
    }

    fn unit(&mut self, name: &str) -> Reason {
        if let Some(r) = self.unit_reasons.get(name) {
            return Arc::clone(r);
        }
        let r = unit_reason(name);
        self.unit_reasons.insert(name.to_string(), Arc::clone(&r));
        r
    }

    fn intern_e(&mut self, e: &E) -> usize {
        if let Some(&id) = self.e_ids.get(e) {
            return id;
        }
        let id = self.lin_cache.len();
        self.e_ids.insert(e.clone(), id);
        self.lin_cache.push(None);
        id
    }

    fn intern_c(&mut self, c: &C) -> usize {
        if let Some(&id) = self.c_ids.get(c) {
            return id;
        }
        let id = self.truth_cache.len();
        self.c_ids.insert(c.clone(), id);
        self.truth_cache.push(None);
        id
    }

    fn intern_name(&mut self, name: &str) -> usize {
        if let Some(&id) = self.name_ids.get(name) {
            return id;
        }
        let id = self.name_text.len();
        self.name_ids.insert(name.to_string(), id);
        self.name_text.push(name.to_string());
        let kind = if name.starts_with('⟦') {
            1
        } else if is_cell(name) {
            2
        } else {
            0
        };
        self.name_kind.push(kind);
        self.c12.push(0);
        self.c_t.push(0);
        self.in_nat.push(None);
        self.term_segs.push(None);
        id
    }

    pub fn form_id(&mut self, lin: &Lin) -> usize {
        let text = canon(lin);
        if let Some(&id) = self.form_ids.get(&text) {
            return id;
        }
        let id = self.form_metas.len();
        let names: Vec<usize> = lin
            .iter_js_order()
            .filter(|(k, _)| *k != "1")
            .map(|(k, _)| self.intern_name(k))
            .collect();
        self.form_ids.insert(text, id);
        self.form_metas.push(FormMeta { names });
        self.slot.push(None);
        self.copies.push(Vec::new());
        self.mark_n.push(0);
        self.was_live.push(false);
        id
    }

    pub fn reads_column(&mut self, lin: &Lin) -> bool {
        let fid = self.form_id(lin);
        self.form_metas[fid]
            .names
            .iter()
            .any(|&nid| self.name_kind[nid] == 1)
    }

    pub fn form_var_count(&mut self, lin: &Lin) -> usize {
        let fid = self.form_id(lin);
        self.form_metas[fid].names.len()
    }

    pub fn slot_of(&self, form_id: usize) -> Option<usize> {
        self.slot.get(form_id).copied().flatten()
    }

    pub fn has_cells(&self) -> bool {
        self.cells_on > 0
    }

    fn cell_of(&mut self, name: &str) -> CellParts {
        if let Some(cp) = self.cell_cache.get(name) {
            return cp.clone();
        }
        let cp = cell_parts(name);
        self.cell_cache.insert(name.to_string(), cp.clone());
        cp
    }

    /// Decides `lin <= 0` against `trail`, returning `(truth, reason)`.
    fn dec(&mut self, lin: &Lin, trail: &dyn Trail) -> (Option<bool>, R) {
        let mut constant = true;
        for (k, c) in lin.iter_js_order() {
            if !is_safe_int(c) {
                return (None, R::r1());
            }
            if k != "1" {
                constant = false;
            }
        }
        if constant {
            return (Some(lin.constant() <= 0), R::r0());
        }
        let a = canon(lin);
        let f = canon_flip(lin);
        self.read_atom(&a);
        self.read_atom(&f);
        if let Some((val, at)) = trail.get(&a) {
            let w = self.unit(&a);
            return (
                Some(val),
                R {
                    w,
                    pos: at as i64,
                    fin: true,
                },
            );
        }
        if let Some((val, at)) = trail.get(&f) {
            let w = self.unit(&f);
            return (
                Some(!val),
                R {
                    w,
                    pos: at as i64,
                    fin: true,
                },
            );
        }
        (None, R::r1())
    }

    fn linear_val(&mut self, e: &E, trail: &dyn Trail) -> LinVal {
        let eid = self.intern_e(e);
        if let Some(had) = self.lin_cache[eid].clone() {
            self.read_id(had.kid);
            if self.ok_id(had.r.fin, had.r.pos, had.stamp, had.node, had.kid, trail) {
                return had;
            }
            let prev = self.enter_finding(had.kid);
            let out = self.linear0(e, had.kid, trail);
            self.leave_finding(prev);
            self.lin_cache[eid] = Some(out.clone());
            self.clean[had.kid] = true;
            return out;
        }
        let kid = self.alloc_key(None);
        self.read_id(kid);
        let prev = self.enter_finding(kid);
        let out = self.linear0(e, kid, trail);
        self.leave_finding(prev);
        self.lin_cache[eid] = Some(out.clone());
        self.clean[kid] = true;
        out
    }

    fn linear0(&mut self, e: &E, kid: usize, trail: &dyn Trail) -> LinVal {
        let mut r = R::r0();
        let mut lin: Option<Lin> = match e {
            E::Var { name } => {
                if is_bad_var_name(name) {
                    None
                } else {
                    Some(Lin::v(name.clone()))
                }
            }
            E::Const { value } => {
                if *value > SAFE_MAX as u64 {
                    None
                } else {
                    Some(Lin::k(*value as i64))
                }
            }
            E::Mul { k, a } => {
                let av = self.linear_val(a, trail);
                r = av.r;
                if *k <= SAFE_MAX as u64 {
                    av.lin.and_then(|l| l.checked_scale(*k as i64))
                } else {
                    None
                }
            }
            E::Prod { a, b } => {
                let av = self.linear_val(a, trail);
                let bv = self.linear_val(b, trail);
                r = R::both(&av.r, &bv.r);
                match (av.lin, bv.lin) {
                    (Some(la), Some(lb)) => times(&la, &lb),
                    _ => None,
                }
            }
            E::Add { a, b } => {
                let av = self.linear_val(a, trail);
                let bv = self.linear_val(b, trail);
                r = R::both(&av.r, &bv.r);
                match (av.lin, bv.lin) {
                    (Some(la), Some(lb)) => la.checked_add(&lb),
                    _ => None,
                }
            }
            E::Sub { a, b } | E::Min { a, b } | E::Max { a, b } => {
                let av = self.linear_val(a, trail);
                let bv = self.linear_val(b, trail);
                match (av.lin, bv.lin) {
                    (Some(la), Some(lb)) => {
                        let diff = if matches!(e, E::Sub { .. }) {
                            lb.sub(&la)
                        } else {
                            la.sub(&lb)
                        };
                        let (dt, dr) = self.dec(&diff, trail);
                        match dt {
                            None => {
                                r = R::r1();
                                Some(Lin::v(term_column(e)))
                            }
                            Some(holds) => {
                                r = R::both(&R::both(&av.r, &bv.r), &dr);
                                match e {
                                    E::Sub { .. } => {
                                        if holds {
                                            Some(la.sub(&lb))
                                        } else {
                                            Some(Lin::zero())
                                        }
                                    }
                                    E::Min { .. } => Some(if holds { la } else { lb }),
                                    E::Max { .. } => Some(if holds { lb } else { la }),
                                    _ => unreachable!(),
                                }
                            }
                        }
                    }
                    _ => {
                        r = R::both(&av.r, &bv.r);
                        None
                    }
                }
            }
            E::If { c, then, els } => {
                let cv = self.truth_val(c, trail);
                match cv.t {
                    None => {
                        r = R::r1();
                        Some(Lin::v(term_column(e)))
                    }
                    Some(b) => {
                        let branch = if b { then } else { els };
                        let xv = self.linear_val(branch, trail);
                        r = R::both(&cv.r, &xv.r);
                        xv.lin
                    }
                }
            }
            E::Get { map, key } => {
                if !plain_map(map) {
                    None
                } else if matches!(key.as_ref(), E::Tup { .. } | E::Proj { .. }) {
                    let (ps, pr) = self.tparts(key, trail);
                    if let Some(lins) = ps {
                        r = pr;
                        let inner = lins.iter().map(canon).collect::<Vec<_>>().join("|");
                        Some(Lin::v(format!("{map}[⟨{inner}⟩]")))
                    } else if matches!(key.as_ref(), E::Tup { .. }) {
                        r = pr;
                        None
                    } else {
                        let kv = self.linear_val(key, trail);
                        r = kv.r;
                        kv.lin.map(|kl| Lin::v(format!("{map}[{}]", canon(&kl))))
                    }
                } else {
                    let kv = self.linear_val(key, trail);
                    r = kv.r;
                    kv.lin.map(|kl| Lin::v(format!("{map}[{}]", canon(&kl))))
                }
            }
            E::Tup { .. } => None,
            E::Proj { k, a } => {
                let (ps, pr) = self.tparts(a, trail);
                r = pr;
                match ps {
                    Some(lins) if *k == 0 => Some(lins[0].clone()),
                    Some(lins) if lins.len() == 2 => Some(lins[1].clone()),
                    _ => None,
                }
            }
        };
        if let Some(ref l) = lin {
            if !l.is_exact() {
                lin = None;
            }
        }
        let stamp = if r.pos < 0 {
            0
        } else {
            trail.stamp(r.pos as usize)
        };
        LinVal {
            lin,
            r,
            stamp,
            node: self.node,
            kid,
        }
    }

    fn tparts(&mut self, e: &E, trail: &dyn Trail) -> (Option<Vec<Lin>>, R) {
        match e {
            E::Proj { k, a } => {
                if *k == 0 {
                    return (None, R::r0());
                }
                let (ps, pr) = self.tparts(a, trail);
                match ps {
                    Some(lins) if lins.len() >= 3 => (Some(lins[1..].to_vec()), pr),
                    _ => (None, pr),
                }
            }
            E::Tup { a, b } => {
                let av = self.linear_val(a, trail);
                let Some(la) = av.lin else {
                    return (None, av.r);
                };
                if !matches!(b.as_ref(), E::Tup { .. }) {
                    let bv = self.linear_val(b, trail);
                    let rr = R::both(&av.r, &bv.r);
                    return match bv.lin {
                        Some(lb) => (Some(vec![la, lb]), rr),
                        None => (None, rr),
                    };
                }
                let (rest, rr) = self.tparts(b, trail);
                let combined = R::both(&av.r, &rr);
                match rest {
                    Some(mut lins) => {
                        let mut out = Vec::with_capacity(1 + lins.len());
                        out.push(la);
                        out.append(&mut lins);
                        (Some(out), combined)
                    }
                    None => (None, combined),
                }
            }
            _ => (None, R::r0()),
        }
    }

    fn cmp_atoms(
        &mut self,
        c: &C,
        trail: &dyn Trail,
    ) -> Option<(Vec<Lin>, Vec<Vec<Lin>>, R)> {
        let (a, b) = match c {
            C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => (a, b),
            _ => return None,
        };
        if matches!(a.as_ref(), E::Tup { .. }) || matches!(b.as_ref(), E::Tup { .. }) {
            return None;
        }
        let av = self.linear_val(a, trail);
        let bv = self.linear_val(b, trail);
        let (Some(la), Some(lb)) = (av.lin, bv.lin) else {
            return None;
        };
        let ab = la.sub(&lb);
        let ba = lb.sub(&la);
        if !ab.is_exact() {
            return None;
        }
        let one = Lin::k(1);
        let r = R::both(&av.r, &bv.r);
        match c {
            C::Le { .. } => Some((vec![ab], vec![vec![ba.add(&one)]], r)),
            C::Lt { .. } => Some((vec![ab.add(&one)], vec![vec![ba]], r)),
            C::Eq { .. } => Some((vec![ab.clone(), ba.clone()], vec![vec![ab.add(&one)], vec![ba.add(&one)]], r)),
            _ => unreachable!(),
        }
    }

    fn truth_val(&mut self, c: &C, trail: &dyn Trail) -> TruthVal {
        let cid = self.intern_c(c);
        if let Some(had) = self.truth_cache[cid].clone() {
            self.read_id(had.kid);
            if self.ok_id(had.r.fin, had.r.pos, had.stamp, had.node, had.kid, trail) {
                return had;
            }
            let prev = self.enter_finding(had.kid);
            let out = self.truth0(c, had.kid, trail);
            self.leave_finding(prev);
            self.truth_cache[cid] = Some(out.clone());
            self.clean[had.kid] = true;
            return out;
        }
        let kid = self.alloc_key(None);
        self.read_id(kid);
        let prev = self.enter_finding(kid);
        let out = self.truth0(c, kid, trail);
        self.leave_finding(prev);
        self.truth_cache[cid] = Some(out.clone());
        self.clean[kid] = true;
        out
    }

    fn truth0(&mut self, c: &C, kid: usize, trail: &dyn Trail) -> TruthVal {
        let (t, r) = match c {
            C::Flag { .. } => (None, R::r1()),
            C::All { .. } => (None, R::r1()),
            C::Not { x } => {
                let xv = self.truth_val(x, trail);
                (xv.t.map(|b| !b), xv.r)
            }
            C::And { xs } | C::Or { xs } => {
                let dominant = matches!(c, C::Or { .. });
                let mut vals = Vec::with_capacity(xs.len());
                for y in xs {
                    vals.push(self.truth_val(y, trail));
                }
                let mut best: Option<&TruthVal> = None;
                for x in &vals {
                    if x.t == Some(dominant) {
                        let better = match best {
                            None => true,
                            Some(b) => {
                                x.r.w.len() < b.r.w.len()
                                    || (x.r.w.len() == b.r.w.len() && x.r.fin && !b.r.fin)
                            }
                        };
                        if better {
                            best = Some(x);
                        }
                    }
                }
                if let Some(b) = best {
                    (Some(dominant), b.r.clone())
                } else if vals.iter().all(|x| x.t == Some(!dominant)) {
                    let mut acc = R::r0();
                    for x in &vals {
                        acc = R::both(&acc, &x.r);
                    }
                    (Some(!dominant), acc)
                } else {
                    (None, R::r1())
                }
            }
            C::Lt { .. } | C::Le { .. } | C::Eq { .. } => {
                if let Some(and_c) = tuple_and(c) {
                    let xv = self.truth_val(&and_c, trail);
                    (xv.t, xv.r)
                } else if let Some((when, _unless, cmp_r)) = self.cmp_atoms(c, trail) {
                    let mut ds = Vec::with_capacity(when.len());
                    for lin in &when {
                        ds.push(self.dec(lin, trail));
                    }
                    let mut best_false: Option<&R> = None;
                    for (dt, dr) in &ds {
                        if *dt == Some(false)
                            && best_false.is_none_or(|b| dr.w.len() < b.w.len())
                        {
                            best_false = Some(dr);
                        }
                    }
                    if let Some(bf) = best_false {
                        let x = R::both(&cmp_r, bf);
                        (
                            Some(false),
                            R {
                                w: x.w,
                                pos: x.pos,
                                fin: cmp_r.fin,
                            },
                        )
                    } else if ds.iter().all(|(dt, _)| *dt == Some(true)) {
                        let mut acc = cmp_r;
                        for (_, dr) in &ds {
                            acc = R::both(&acc, dr);
                        }
                        (Some(true), acc)
                    } else {
                        (None, cmp_r.unfin())
                    }
                } else {
                    (None, R::r1())
                }
            }
        };
        let fin = t.is_some() && r.fin;
        let stamp = if r.pos < 0 {
            0
        } else {
            trail.stamp(r.pos as usize)
        };
        TruthVal {
            t,
            r: R {
                w: r.w,
                pos: r.pos,
                fin,
            },
            stamp,
            node: self.node,
            kid,
        }
    }

    fn facts_of(
        &mut self,
        c: &C,
        positive: bool,
        hyp_idx: usize,
        trail: &dyn Trail,
        out: &mut Vec<Row>,
    ) -> R {
        match c {
            C::Flag { .. } | C::All { .. } => R::r0(),
            C::Not { x } => self.facts_of(x, !positive, hyp_idx, trail, out),
            C::And { xs } | C::Or { xs } => {
                if matches!(c, C::And { .. }) == positive {
                    let mut acc = R::r0();
                    for y in xs {
                        let r = self.facts_of(y, positive, hyp_idx, trail, out);
                        acc = R::both(&acc, &r);
                    }
                    acc
                } else {
                    let mut closed = R::r0();
                    let mut open: Vec<&C> = Vec::new();
                    for y in xs {
                        let tv = self.truth_val(y, trail);
                        if tv.t == Some(!positive) {
                            closed = R::both(&closed, &tv.r);
                        } else {
                            open.push(y);
                        }
                    }
                    if open.is_empty() {
                        out.push(Row {
                            lin: Lin::k(1),
                            w: Arc::clone(&closed.w),
                            src: Some(RowSrc::Fact(hyp_idx)),
                        });
                        closed
                    } else if open.len() > 1 {
                        closed.unfin()
                    } else {
                        let mut inner = Vec::new();
                        let r = self.facts_of(open[0], positive, hyp_idx, trail, &mut inner);
                        for row in inner {
                            out.push(Row {
                                lin: row.lin,
                                w: join_reason(&row.w, &closed.w),
                                src: Some(RowSrc::Fact(hyp_idx)),
                            });
                        }
                        let last = self.truth_val(open[0], trail);
                        let x = R::both(&R::both(&closed, &r), &last.r);
                        R {
                            w: x.w,
                            pos: x.pos,
                            fin: x.fin && last.t.is_some(),
                        }
                    }
                }
            }
            C::Lt { .. } | C::Le { .. } | C::Eq { .. } => {
                if let Some(and_c) = tuple_and(c) {
                    return self.facts_of(&and_c, positive, hyp_idx, trail, out);
                }
                let Some((when, unless, cmp_r)) = self.cmp_atoms(c, trail) else {
                    return R::r1();
                };
                if positive {
                    for lin in when {
                        out.push(Row {
                            lin,
                            w: Arc::clone(&cmp_r.w),
                            src: Some(RowSrc::Fact(hyp_idx)),
                        });
                    }
                    return cmp_r;
                }
                let mut closed = cmp_r;
                let mut open: Vec<Vec<Lin>> = Vec::new();
                for atoms in unless {
                    let mut shut: Option<R> = None;
                    for lin in &atoms {
                        let (dt, dr) = self.dec(lin, trail);
                        if dt == Some(false) {
                            shut = Some(dr);
                            break;
                        }
                    }
                    if let Some(sr) = shut {
                        closed = R::both(&closed, &sr);
                    } else {
                        open.push(atoms);
                    }
                }
                if open.is_empty() {
                    out.push(Row {
                        lin: Lin::k(1),
                        w: Arc::clone(&closed.w),
                        src: Some(RowSrc::Fact(hyp_idx)),
                    });
                    closed
                } else if open.len() > 1 {
                    closed.unfin()
                } else {
                    for lin in open.into_iter().next().unwrap() {
                        out.push(Row {
                            lin,
                            w: Arc::clone(&closed.w),
                            src: Some(RowSrc::Fact(hyp_idx)),
                        });
                    }
                    closed.unfin()
                }
            }
        }
    }

    fn ensure_parts(&mut self, hyp_idx: usize) {
        if self.parts_of[hyp_idx].is_some() {
            return;
        }
        let h = self.goal.hyps[hyp_idx].clone();
        let mut flat_items: Vec<(C, bool)> = Vec::new();
        fn flatten(c: &C, positive: bool, out: &mut Vec<(C, bool)>) {
            match c {
                C::Not { x } => flatten(x, !positive, out),
                C::And { xs } if positive => {
                    for y in xs {
                        flatten(y, positive, out);
                    }
                }
                C::Or { xs } if !positive => {
                    for y in xs {
                        flatten(y, positive, out);
                    }
                }
                _ => out.push((c.clone(), positive)),
            }
        }
        flatten(&h, true, &mut flat_items);
        let mut parts = Vec::with_capacity(flat_items.len());
        for (j, (c, positive)) in flat_items.into_iter().enumerate() {
            let seg_id = self.new_seg(SegKind::Part(hyp_idx, j));
            parts.push(HypPart {
                c,
                positive,
                seg_id,
                fv: None,
            });
        }
        self.parts_of[hyp_idx] = Some(parts);
    }

    fn eval_part(&mut self, hyp_idx: usize, part_idx: usize, trail: &dyn Trail) -> FactVal {
        self.ensure_parts(hyp_idx);
        let seg_id = self.parts_of[hyp_idx].as_ref().unwrap()[part_idx].seg_id;
        let kid = self.seg_kids[seg_id];
        self.read_id(kid);
        if let Some(had) = self.parts_of[hyp_idx].as_ref().unwrap()[part_idx]
            .fv
            .clone()
        {
            if self.ok_id(had.fin, had.pos, had.stamp, had.node, kid, trail) {
                return had;
            }
        }
        let c = self.parts_of[hyp_idx].as_ref().unwrap()[part_idx].c.clone();
        let positive = self.parts_of[hyp_idx].as_ref().unwrap()[part_idx].positive;
        let prev = self.enter_finding(kid);
        let mut rows = Vec::new();
        let r = self.facts_of(&c, positive, hyp_idx, trail, &mut rows);
        self.leave_finding(prev);
        let stamp = if r.pos < 0 {
            0
        } else {
            trail.stamp(r.pos as usize)
        };
        let fv = FactVal {
            rows,
            pos: r.pos,
            fin: r.fin,
            stamp,
            node: self.node,
        };
        self.parts_of[hyp_idx].as_mut().unwrap()[part_idx].fv = Some(fv.clone());
        self.clean[kid] = true;
        fv
    }

    fn facts_hyp(&mut self, hyp_idx: usize, trail: &dyn Trail) -> FactVal {
        let seg_id = match self.fact_segs[hyp_idx] {
            Some(s) => s,
            None => {
                let s = self.new_seg(SegKind::Fact(hyp_idx));
                self.fact_segs[hyp_idx] = Some(s);
                s
            }
        };
        let kid = self.seg_kids[seg_id];
        self.read_id(kid);
        if let Some(had) = self.fact_vals[hyp_idx].clone() {
            if self.ok_id(had.fin, had.pos, had.stamp, had.node, kid, trail) {
                return had;
            }
        }
        let prev = self.enter_finding(kid);
        self.ensure_parts(hyp_idx);
        let n_parts = self.parts_of[hyp_idx].as_ref().unwrap().len();
        let mut rows = Vec::new();
        let mut pos = -1i64;
        let mut fin = true;
        for j in 0..n_parts {
            let f = self.eval_part(hyp_idx, j, trail);
            rows.extend(f.rows);
            if f.pos > pos {
                pos = f.pos;
            }
            fin &= f.fin;
        }
        self.leave_finding(prev);
        let stamp = if pos < 0 {
            0
        } else {
            trail.stamp(pos as usize)
        };
        let fv = FactVal {
            rows,
            pos,
            fin,
            stamp,
            node: self.node,
        };
        self.fact_vals[hyp_idx] = Some(fv.clone());
        self.clean[kid] = true;
        fv
    }

    fn facts_fin(&mut self, hyp_idx: usize, trail: &dyn Trail) -> bool {
        self.ensure_parts(hyp_idx);
        let n_parts = self.parts_of[hyp_idx].as_ref().unwrap().len();
        for j in 0..n_parts {
            if !self.eval_part(hyp_idx, j, trail).fin {
                return false;
            }
        }
        true
    }

    fn decided_e(&mut self, e: &E, trail: &dyn Trail) -> bool {
        match e {
            E::If { c, .. } => self.truth_val(c, trail).t.is_some(),
            E::Sub { a, b } | E::Min { a, b } | E::Max { a, b } => {
                let av = self.linear_val(a, trail);
                let bv = self.linear_val(b, trail);
                let (Some(la), Some(lb)) = (av.lin, bv.lin) else {
                    return false;
                };
                let diff = if matches!(e, E::Sub { .. }) {
                    lb.sub(&la)
                } else {
                    la.sub(&lb)
                };
                self.dec(&diff, trail).0.is_some()
            }
            _ => true,
        }
    }

    /// Computes term column rows with their reasons, matching `gdp_wired_kernel::term_rows`.
    pub fn term_rows(&mut self, name: &str, trail: &dyn Trail) -> Vec<Row> {
        let Some(e) = column_term(name) else {
            return Vec::new();
        };
        let col = Lin::v(name.to_string());
        let mut out = Vec::new();
        match &e {
            E::Min { a, b } | E::Max { a, b } | E::Sub { a, b } => {
                let av = self.linear_val(a, trail);
                let bv = self.linear_val(b, trail);
                let w = join_reason(&av.r.w, &bv.r.w);
                if let (Some(la), Some(lb)) = (av.lin, bv.lin) {
                    let lins = match &e {
                        E::Min { .. } => [col.sub(&la), col.sub(&lb)],
                        E::Max { .. } => [la.sub(&col), lb.sub(&col)],
                        E::Sub { .. } => [la.sub(&lb).sub(&col), col.sub(&la)],
                        _ => unreachable!(),
                    };
                    for lin in lins {
                        out.push(Row {
                            lin,
                            w: Arc::clone(&w),
                            src: Some(RowSrc::Term(name.to_string())),
                        });
                    }
                }
            }
            E::If { then, els, .. } => {
                let av = self.linear_val(then, trail);
                let bv = self.linear_val(els, trail);
                if let (Some(la), Some(lb)) = (av.lin, bv.lin) {
                    if is_constant_lin(&la) && is_constant_lin(&lb) {
                        out.push(Row {
                            lin: col.sub(&la.add(&lb)),
                            w: join_reason(&av.r.w, &bv.r.w),
                            src: Some(RowSrc::Term(name.to_string())),
                        });
                    }
                }
            }
            _ => {}
        }
        if self.decided_e(&e, trail) {
            let rv = self.linear_val(&e, trail);
            if let Some(rlin) = rv.lin {
                out.push(Row {
                    lin: col.sub(&rlin),
                    w: Arc::clone(&rv.r.w),
                    src: Some(RowSrc::Term(name.to_string())),
                });
                out.push(Row {
                    lin: rlin.sub(&col),
                    w: rv.r.w,
                    src: Some(RowSrc::Term(name.to_string())),
                });
            }
        }
        out
    }

    fn equal_cells_reason(&mut self, p: &CellParts, q: &CellParts, trail: &dyn Trail) -> Option<Reason> {
        if p.map != q.map {
            return None;
        }
        let mut w = empty_reason();
        if let (Some(pk), Some(qk)) = (&p.key, &q.key) {
            let d = pk.sub(qk);
            let neg = d.scale(-1);
            let (tx, rx) = self.dec(&d, trail);
            let (ty, ry) = self.dec(&neg, trail);
            if tx != Some(true) || ty != Some(true) {
                return None;
            }
            w = join_reason(&w, &join_reason(&rx.w, &ry.w));
            return Some(w);
        }
        if let (Some(pks), Some(qks)) = (&p.keys, &q.keys) {
            if pks.len() != qks.len() {
                return None;
            }
            for (a, b) in pks.iter().zip(qks.iter()) {
                let d = a.sub(b);
                let neg = d.scale(-1);
                let (tx, rx) = self.dec(&d, trail);
                let (ty, ry) = self.dec(&neg, trail);
                if tx != Some(true) || ty != Some(true) {
                    return None;
                }
                w = join_reason(&w, &join_reason(&rx.w, &ry.w));
            }
            return Some(w);
        }
        None
    }

    fn nat_row(&mut self, name: &str) -> Row {
        if let Some(r) = self.nat_rows.get(name) {
            return r.clone();
        }
        let mut terms = IndexMap::new();
        terms.insert(name.to_string(), -1);
        let r = Row {
            lin: Lin { terms },
            w: empty_reason(),
            src: Some(RowSrc::Nat(name.to_string())),
        };
        self.nat_rows.insert(name.to_string(), r.clone());
        r
    }

    /// Computes all leaf rows in exact `gdp_wired_kernel::try_leaf_constraints` order,
    /// each annotated with its minimal trail reason `w` and source `src`.
    pub fn leaf_rows(&mut self, trail: &dyn Trail) -> Vec<Row> {
        let mut rows: Vec<Row> = Vec::new();
        // 1. Non-quiet trail atoms in decision order.
        let mut atom_idx = 0usize;
        for i in 0..trail.len() {
            let a = trail.atom_at(i);
            if a.quiet {
                continue;
            }
            let lin = atom_of(&a.lin, a.holds).lin;
            let w = self.unit(&a.name);
            rows.push(Row {
                lin,
                w,
                src: Some(RowSrc::Atom(atom_idx)),
            });
            atom_idx += 1;
        }
        // 2. Hypotheses' facts in order.
        for i in 0..self.goal.hyps.len() {
            let fv = self.facts_hyp(i, trail);
            rows.extend(fv.rows);
        }
        // Names in first-read order.
        let mut names: IndexSet<usize> = IndexSet::new();
        for r in &rows {
            let fid = self.form_id(&r.lin);
            let ns = self.form_metas[fid].names.clone();
            for nid in ns {
                names.insert(nid);
            }
        }
        // 3. Equal map cells among names read so far.
        let cell_nids: Vec<usize> = names
            .iter()
            .copied()
            .filter(|&nid| self.name_kind[nid] == 2)
            .collect();
        let cell_infos: Vec<(String, CellParts)> = cell_nids
            .iter()
            .map(|&nid| {
                let nm = self.name_text[nid].clone();
                let cp = self.cell_of(&nm);
                (nm, cp)
            })
            .collect();
        for i in 0..cell_infos.len() {
            for j in (i + 1)..cell_infos.len() {
                let (ref pn, ref pp) = cell_infos[i];
                let (ref qn, ref qp) = cell_infos[j];
                if let Some(w) = self.equal_cells_reason(pp, qp, trail) {
                    let pv = Lin::v(pn.clone());
                    let qv = Lin::v(qn.clone());
                    rows.push(Row {
                        lin: pv.sub(&qv),
                        w: Arc::clone(&w),
                        src: Some(RowSrc::Pair(pn.clone(), qn.clone())),
                    });
                    rows.push(Row {
                        lin: qv.sub(&pv),
                        w,
                        src: Some(RowSrc::Pair(pn.clone(), qn.clone())),
                    });
                }
            }
        }
        // 4. LIFO term columns.
        let mut done: HashSet<usize> = HashSet::new();
        let mut todo: Vec<usize> = names
            .iter()
            .copied()
            .filter(|&nid| self.name_kind[nid] == 1)
            .collect();
        while let Some(nid) = todo.pop() {
            if !done.insert(nid) {
                continue;
            }
            let nm = self.name_text[nid].clone();
            for r in self.term_rows(&nm, trail) {
                let fid = self.form_id(&r.lin);
                let rns = self.form_metas[fid].names.clone();
                for n2 in rns {
                    names.insert(n2);
                    if self.name_kind[n2] == 1 && !done.contains(&n2) {
                        todo.push(n2);
                    }
                }
                rows.push(r);
            }
        }
        // 5. Naturality `-name` for every name in first-read order.
        for nid in names {
            let nm = self.name_text[nid].clone();
            rows.push(self.nat_row(&nm));
        }
        rows
    }

    /// Deduplicated leaf rows (one per canonical form, retaining the copy with shortest reason).
    pub fn rows(&mut self, trail: &dyn Trail) -> Vec<Row> {
        let all = self.leaf_rows(trail);
        let mut out: Vec<Row> = Vec::new();
        let mut seen: HashMap<usize, usize> = HashMap::new();
        for r in all {
            let fid = self.form_id(&r.lin);
            if let Some(&at) = seen.get(&fid) {
                if r.w.len() < out[at].w.len() {
                    out[at] = r;
                }
            } else {
                seen.insert(fid, out.len());
                out.push(r);
            }
        }
        out
    }

    // --- Incremental live row synchronization (`sync`) -------------------------------------------

    /// Synchronizes `self.live`, `self.entered`, `self.left`, and `self.cells` incrementally
    /// from trail position `from`.
    pub fn sync(&mut self, trail: &dyn Trail, from: usize) {
        self.syncing = true;
        self.sync_n += 1;
        self.changed.clear();

        let n = trail.len();
        let max_len = n.max(self.in_trail.len());
        if self.in_trail.len() < max_len {
            self.in_trail.resize(max_len, None);
        }
        for i in from..max_len {
            let cur = if i < n && !trail.atom_at(i).quiet {
                let a = trail.atom_at(i);
                let lin = atom_of(&a.lin, a.holds).lin;
                let w = self.unit(&a.name);
                Some(Row {
                    lin,
                    w,
                    src: Some(RowSrc::Atom(i)),
                })
            } else {
                None
            };
            let had = self.in_trail[i].clone();
            let same = match (&cur, &had) {
                (None, None) => true,
                (Some(a), Some(b)) => canon(&a.lin) == canon(&b.lin) && a.w == b.w,
                _ => false,
            };
            if same {
                continue;
            }
            if let Some(ref r) = cur {
                self.add_copy(r.clone(), 1, None, trail);
            }
            if let Some(ref h) = had {
                self.remove_copy(h, 1, None);
            }
            self.in_trail[i] = cur;
        }
        self.in_trail.truncate(n);

        while self.hyps_in < self.goal.hyps.len() {
            let h = self.hyps_in;
            self.hyps_in += 1;
            self.ensure_parts(h);
            let segs: Vec<usize> = self.parts_of[h]
                .as_ref()
                .unwrap()
                .iter()
                .map(|p| p.seg_id)
                .collect();
            for s in segs {
                self.dirty_segs.insert(s);
            }
        }

        let dirty: Vec<usize> = self.dirty_segs.drain().collect();
        for seg_id in dirty {
            match self.seg_kinds[seg_id] {
                SegKind::Fact(_) => {}
                SegKind::Part(hi, pj) => {
                    let fv = self.eval_part(hi, pj, trail);
                    let had = self.in_parts.get(&seg_id).cloned().unwrap_or_default();
                    for r in &fv.rows {
                        self.add_copy(r.clone(), 1, None, trail);
                    }
                    for r in &had {
                        self.remove_copy(r, 1, None);
                    }
                    self.in_parts.insert(seg_id, fv.rows);
                }
                SegKind::Term(nid) => {
                    if self.in_seg.contains_key(&seg_id) {
                        let now = self.eval_seg_rows(seg_id, trail);
                        let had = self.in_seg.insert(seg_id, now.clone()).unwrap_or_default();
                        for r in &now {
                            self.add_copy(r.clone(), 2, Some(nid), trail);
                        }
                        for r in &had {
                            self.remove_copy(r, 2, Some(nid));
                        }
                    }
                }
                SegKind::Pair(_, _) => {
                    if self.in_seg.contains_key(&seg_id) {
                        let now = self.eval_seg_rows(seg_id, trail);
                        let had = self.in_seg.insert(seg_id, now.clone()).unwrap_or_default();
                        for r in &now {
                            self.add_copy(r.clone(), 0, None, trail);
                        }
                        for r in &had {
                            self.remove_copy(r, 0, None);
                        }
                    }
                }
            }
        }

        self.entered.clear();
        self.left.clear();
        let changed = std::mem::take(&mut self.changed);
        for fid in changed {
            let now = !self.copies[fid].is_empty();
            if now && !self.was_live[fid] {
                self.entered.push(fid);
            } else if !now && self.was_live[fid] {
                self.left.push(fid);
            }
        }
    }

    fn eval_seg_rows(&mut self, seg_id: usize, trail: &dyn Trail) -> Vec<Row> {
        let kid = self.seg_kids[seg_id];
        if self.clean[kid] {
            if let Some(cached) = &self.seg_cached[seg_id] {
                return cached.clone();
            }
        }
        let kind = self.seg_kinds[seg_id];
        let prev = self.enter_finding(kid);
        let rows = match kind {
            SegKind::Term(nid) => {
                let nm = self.name_text[nid].clone();
                self.term_rows(&nm, trail)
            }
            SegKind::Pair(a, b) => {
                let pn = self.name_text[a].clone();
                let qn = self.name_text[b].clone();
                let pp = self.cell_of(&pn);
                let qp = self.cell_of(&qn);
                if let Some(w) = self.equal_cells_reason(&pp, &qp, trail) {
                    let pv = Lin::v(pn.clone());
                    let qv = Lin::v(qn.clone());
                    vec![
                        Row {
                            lin: pv.sub(&qv),
                            w: Arc::clone(&w),
                            src: Some(RowSrc::Pair(pn.clone(), qn.clone())),
                        },
                        Row {
                            lin: qv.sub(&pv),
                            w,
                            src: Some(RowSrc::Pair(pn, qn)),
                        },
                    ]
                } else {
                    Vec::new()
                }
            }
            _ => Vec::new(),
        };
        self.leave_finding(prev);
        self.seg_cached[seg_id] = Some(rows.clone());
        self.clean[kid] = true;
        rows
    }

    fn mark(&mut self, fid: usize, live_before: bool) {
        if self.mark_n[fid] == self.sync_n {
            return;
        }
        self.mark_n[fid] = self.sync_n;
        self.was_live[fid] = live_before;
        self.changed.push(fid);
    }

    fn add_copy(&mut self, r: Row, kind: u8, self_nid: Option<usize>, trail: &dyn Trail) {
        let fid = self.form_id(&r.lin);
        let names = self.form_metas[fid].names.clone();
        if self.copies[fid].is_empty() {
            self.mark(fid, false);
            self.slot[fid] = Some(self.live.len());
            self.live.push(r.clone());
        } else if let Some(at) = self.slot[fid] {
            if r.w.len() < self.live[at].w.len() {
                self.live[at] = r.clone();
            }
        }
        self.copies[fid].push(r);
        if kind != 0 {
            for nid in names {
                if Some(nid) != self_nid {
                    self.count_up(nid, kind, trail);
                }
            }
        }
    }

    fn remove_copy(&mut self, r: &Row, kind: u8, self_nid: Option<usize>) {
        let fid = self.form_id(&r.lin);
        let names = self.form_metas[fid].names.clone();
        if let Some(pos) = self.copies[fid]
            .iter()
            .position(|c| c.w == r.w && c.src == r.src)
        {
            self.copies[fid].swap_remove(pos);
        } else if !self.copies[fid].is_empty() {
            self.copies[fid].pop();
        }
        let at = self.slot[fid].unwrap();
        if self.copies[fid].is_empty() {
            self.mark(fid, true);
            let last = self.live.pop().unwrap();
            if at < self.live.len() {
                let last_fid = self.form_id(&last.lin);
                self.live[at] = last;
                self.slot[last_fid] = Some(at);
            }
            self.slot[fid] = None;
        } else {
            let best = self.copies[fid]
                .iter()
                .min_by_key(|c| c.w.len())
                .unwrap()
                .clone();
            self.live[at] = best;
        }
        if kind != 0 {
            for nid in names {
                if Some(nid) != self_nid {
                    self.count_down(nid, kind);
                }
            }
        }
    }

    fn count_up(&mut self, nid: usize, kind: u8, trail: &dyn Trail) {
        let before = self.c12[nid] + self.c_t[nid];
        if kind == 1 {
            self.c12[nid] += 1;
        } else {
            self.c_t[nid] += 1;
        }
        if before == 0 {
            self.name_on(nid, trail);
        }
        if kind == 1 && self.c12[nid] == 1 && self.name_kind[nid] == 2 {
            self.cell_on(nid, trail);
        }
    }

    fn count_down(&mut self, nid: usize, kind: u8) {
        if kind == 1 {
            self.c12[nid] = self.c12[nid].saturating_sub(1);
        } else {
            self.c_t[nid] = self.c_t[nid].saturating_sub(1);
        }
        if kind == 1 && self.c12[nid] == 0 && self.name_kind[nid] == 2 {
            self.cell_off(nid);
        }
        if self.c12[nid] + self.c_t[nid] == 0 {
            self.name_off(nid);
        }
    }

    fn name_on(&mut self, nid: usize, trail: &dyn Trail) {
        let nm = self.name_text[nid].clone();
        let nr = self.nat_row(&nm);
        self.in_nat[nid] = Some(nr.clone());
        self.add_copy(nr, 0, None, trail);
        if self.name_kind[nid] == 2 {
            self.cells_on += 1;
            self.cells_changed += 1;
            let map = self.cell_of(&nm).map;
            self.cells.entry(map).or_default().insert(nm);
        }
        if self.name_kind[nid] == 1 {
            let seg = match self.term_segs[nid] {
                Some(s) => s,
                None => {
                    let s = self.new_seg(SegKind::Term(nid));
                    self.term_segs[nid] = Some(s);
                    s
                }
            };
            self.seg_on(seg, trail);
        }
    }

    fn name_off(&mut self, nid: usize) {
        if let Some(nr) = self.in_nat[nid].take() {
            self.remove_copy(&nr, 0, None);
        }
        if self.name_kind[nid] == 2 {
            self.cells_on = self.cells_on.saturating_sub(1);
            self.cells_changed += 1;
            let nm = self.name_text[nid].clone();
            let map = self.cell_of(&nm).map;
            if let Some(set) = self.cells.get_mut(&map) {
                set.shift_remove(&nm);
            }
        }
        if self.name_kind[nid] == 1 {
            if let Some(seg) = self.term_segs[nid] {
                self.seg_off(seg);
            }
        }
    }

    fn seg_on(&mut self, seg_id: usize, trail: &dyn Trail) {
        let rows = self.eval_seg_rows(seg_id, trail);
        self.in_seg.insert(seg_id, rows.clone());
        let (kind, self_nid) = match self.seg_kinds[seg_id] {
            SegKind::Term(nid) => (2, Some(nid)),
            _ => (0, None),
        };
        for r in rows {
            self.add_copy(r, kind, self_nid, trail);
        }
    }

    fn seg_off(&mut self, seg_id: usize) {
        let Some(rows) = self.in_seg.remove(&seg_id) else {
            return;
        };
        let (kind, self_nid) = match self.seg_kinds[seg_id] {
            SegKind::Term(nid) => (2, Some(nid)),
            _ => (0, None),
        };
        for r in &rows {
            self.remove_copy(r, kind, self_nid);
        }
    }

    fn pair_seg(&mut self, a: usize, b: usize) -> usize {
        let key = if a < b { (a, b) } else { (b, a) };
        if let Some(&s) = self.pair_segs.get(&key) {
            return s;
        }
        let s = self.new_seg(SegKind::Pair(key.0, key.1));
        self.pair_segs.insert(key, s);
        s
    }

    fn cell_on(&mut self, nid: usize, trail: &dyn Trail) {
        let nm = self.name_text[nid].clone();
        let map = self.cell_of(&nm).map;
        let existing: Vec<usize> = self
            .live_cells_by_map
            .get(&map)
            .map(|s| s.iter().copied().collect())
            .unwrap_or_default();
        for q in existing {
            let seg = self.pair_seg(nid, q);
            self.seg_on(seg, trail);
        }
        self.live_cells_by_map.entry(map).or_default().insert(nid);
    }

    fn cell_off(&mut self, nid: usize) {
        let nm = self.name_text[nid].clone();
        let map = self.cell_of(&nm).map;
        if let Some(set) = self.live_cells_by_map.get_mut(&map) {
            set.shift_remove(&nid);
        }
        let remaining: Vec<usize> = self
            .live_cells_by_map
            .get(&map)
            .map(|s| s.iter().copied().collect())
            .unwrap_or_default();
        for q in remaining {
            let seg = self.pair_seg(nid, q);
            self.seg_off(seg);
        }
    }

    /// Hypothesis indices read by a slice of rows.
    pub fn hyps_of(rows: &[&Row]) -> Vec<usize> {
        let mut out = BTreeSet::new();
        for r in rows {
            if let Some(RowSrc::Fact(h)) = r.src {
                out.insert(h);
            }
        }
        out.into_iter().collect()
    }

    /// Hypothesis index of a row, or `-1` if not from a hypothesis.
    pub fn src_of(row: &Row) -> i32 {
        match row.src {
            Some(RowSrc::Fact(h)) => h as i32,
            _ => -1,
        }
    }

    // --- Open atoms (`open_list`) ----------------------------------------------------------------

    /// Returns open decision atoms for hypothesis `hyp_idx` at `trail`.
    pub fn open_list(&mut self, hyp_idx: usize, trail: &dyn Trail) -> Vec<Lin> {
        let kid = match self.open_kids[hyp_idx] {
            Some(k) => k,
            None => {
                let k = self.alloc_key(None);
                self.open_kids[hyp_idx] = Some(k);
                k
            }
        };
        if let Some((ref lins, n)) = self.open_vals[hyp_idx] {
            if self.clean[kid] || n == self.node {
                return lins.clone();
            }
        }
        let prev = self.enter_finding(kid);
        let lins = if self.facts_fin(hyp_idx, trail) {
            Vec::new()
        } else {
            let h = self.goal.hyps[hyp_idx].clone();
            let mut out = Vec::new();
            let mut seen_p = HashSet::new();
            let mut seen_n = HashSet::new();
            let mut seen_e: HashMap<E, bool> = HashMap::new();
            let mut seen_c: HashMap<C, bool> = HashMap::new();
            self.open_h_dag(
                &h,
                true,
                trail,
                &mut out,
                &mut seen_p,
                &mut seen_n,
                &mut seen_e,
                &mut seen_c,
            );
            out
        };
        self.leave_finding(prev);
        self.open_vals[hyp_idx] = Some((lins.clone(), self.node));
        self.clean[kid] = true;
        lins
    }

    fn open_e_dag(
        &mut self,
        e: &E,
        trail: &dyn Trail,
        out: &mut Vec<Lin>,
        seen_e: &mut HashMap<E, bool>,
        seen_c: &mut HashMap<C, bool>,
    ) -> bool {
        if matches!(e, E::Var { .. } | E::Const { .. }) {
            return false;
        }
        if let Some(&had) = seen_e.get(e) {
            return had;
        }
        seen_e.insert(e.clone(), false);
        let before = out.len();
        let mut had = false;
        match e {
            E::Var { .. } | E::Const { .. } => {}
            E::Mul { a, .. } => had = self.open_e_dag(a, trail, out, seen_e, seen_c),
            E::Prod { a, b } | E::Tup { a, b } => {
                let ea = self.open_e_dag(a, trail, out, seen_e, seen_c);
                let eb = self.open_e_dag(b, trail, out, seen_e, seen_c);
                had = ea || eb;
            }
            E::Get { key, .. } => had = self.open_e_dag(key, trail, out, seen_e, seen_c),
            E::Proj { k, a } => {
                let inner = match a.as_ref() {
                    E::Tup { a: t0, b: t1 } => {
                        if *k == 0 {
                            t0.as_ref()
                        } else {
                            t1.as_ref()
                        }
                    }
                    other => other,
                };
                had = self.open_e_dag(inner, trail, out, seen_e, seen_c);
            }
            E::If { c, then, els } => {
                let tv = self.truth_val(c, trail);
                had = match tv.t {
                    None => self.open_c_dag(c, trail, out, seen_e, seen_c),
                    Some(b) => self.open_e_dag(if b { then } else { els }, trail, out, seen_e, seen_c),
                };
            }
            E::Add { a, b } | E::Sub { a, b } | E::Min { a, b } | E::Max { a, b } => {
                if self.linear_val(e, trail).r.fin {
                    return false;
                }
                let ea = self.open_e_dag(a, trail, out, seen_e, seen_c);
                let eb = self.open_e_dag(b, trail, out, seen_e, seen_c);
                if !matches!(e, E::Add { .. }) {
                    let av = self.linear_val(a, trail).lin;
                    let bv = self.linear_val(b, trail).lin;
                    if let (Some(la), Some(lb)) = (av, bv) {
                        if !self.decided_e(e, trail) {
                            let d = if matches!(e, E::Sub { .. }) {
                                lb.sub(&la)
                            } else {
                                la.sub(&lb)
                            };
                            out.push(d);
                        }
                    }
                }
                had = ea || eb || out.len() > before;
            }
        }
        had = had || out.len() > before;
        if had {
            seen_e.insert(e.clone(), true);
        }
        had
    }

    fn open_c_dag(
        &mut self,
        c: &C,
        trail: &dyn Trail,
        out: &mut Vec<Lin>,
        seen_e: &mut HashMap<E, bool>,
        seen_c: &mut HashMap<C, bool>,
    ) -> bool {
        if matches!(c, C::Flag { .. } | C::All { .. }) {
            return false;
        }
        if let Some(&had) = seen_c.get(c) {
            return had;
        }
        seen_c.insert(c.clone(), false);
        if self.truth_val(c, trail).t.is_some() {
            return false;
        }
        let before = out.len();
        let mut had = false;
        match c {
            C::Flag { .. } | C::All { .. } => {}
            C::Not { x } => had = self.open_c_dag(x, trail, out, seen_e, seen_c),
            C::And { xs } | C::Or { xs } => {
                for y in xs {
                    if self.open_c_dag(y, trail, out, seen_e, seen_c) {
                        had = true;
                    }
                }
            }
            C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
                if let Some(and_c) = tuple_and(c) {
                    had = self.open_c_dag(&and_c, trail, out, seen_e, seen_c);
                } else {
                    let la = self.linear_val(a, trail).lin;
                    let lb = self.linear_val(b, trail).lin;
                    let mut own = Vec::new();
                    if let (Some(la), Some(lb)) = (la, lb) {
                        let d = la.sub(&lb);
                        match c {
                            C::Le { .. } => own.push(d),
                            C::Lt { .. } => own.push(d.add(&Lin::k(1))),
                            C::Eq { .. } => {
                                own.push(d.clone());
                                own.push(d.scale(-1));
                            }
                            _ => unreachable!(),
                        }
                    }
                    let ea = self.open_e_dag(a, trail, out, seen_e, seen_c);
                    let eb = self.open_e_dag(b, trail, out, seen_e, seen_c);
                    out.extend(own);
                    had = ea || eb || out.len() > before;
                }
            }
        }
        had = had || out.len() > before;
        if had {
            seen_c.insert(c.clone(), true);
        }
        had
    }

    #[allow(clippy::too_many_arguments)]
    fn open_h_dag(
        &mut self,
        c: &C,
        positive: bool,
        trail: &dyn Trail,
        out: &mut Vec<Lin>,
        seen_p: &mut HashSet<C>,
        seen_n: &mut HashSet<C>,
        seen_e: &mut HashMap<E, bool>,
        seen_c: &mut HashMap<C, bool>,
    ) {
        let bag = if positive { &mut *seen_p } else { &mut *seen_n };
        if !bag.insert(c.clone()) {
            return;
        }
        match c {
            C::Not { x } => self.open_h_dag(x, !positive, trail, out, seen_p, seen_n, seen_e, seen_c),
            C::And { xs } if positive => {
                for y in xs {
                    self.open_h_dag(y, positive, trail, out, seen_p, seen_n, seen_e, seen_c);
                }
            }
            C::Or { xs } if !positive => {
                for y in xs {
                    self.open_h_dag(y, positive, trail, out, seen_p, seen_n, seen_e, seen_c);
                }
            }
            C::And { xs } | C::Or { xs } => {
                if self.truth_val(c, trail).t.is_some() {
                    return;
                }
                let mut open = Vec::new();
                for y in xs {
                    if self.truth_val(y, trail).t != Some(!positive) {
                        open.push(y);
                    }
                }
                if open.len() == 1 {
                    self.open_h_dag(open[0], positive, trail, out, seen_p, seen_n, seen_e, seen_c);
                } else {
                    self.open_c_dag(c, trail, out, seen_e, seen_c);
                }
            }
            C::Flag { .. } | C::All { .. } => {}
            C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
                if let Some(and_c) = tuple_and(c) {
                    self.open_h_dag(&and_c, positive, trail, out, seen_p, seen_n, seen_e, seen_c);
                    return;
                }
                let ea = self.open_e_dag(a, trail, out, seen_e, seen_c);
                let eb = self.open_e_dag(b, trail, out, seen_e, seen_c);
                if !ea
                    && !eb
                    && !positive
                    && matches!(c, C::Eq { .. })
                    && self.truth_val(c, trail).t.is_none()
                {
                    self.open_c_dag(c, trail, out, seen_e, seen_c);
                }
            }
        }
    }
}

/// Alias matching `kernel/reader.ts`'s `Reader`.
pub type Reader = TheoryReader;

// --- Clausal reading (`Clausal` in `kernel/reader.ts`) -------------------------------------------

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Lit {
    pub lin: Lin,
    pub holds: bool,
}

impl Lit {
    pub fn negated(&self) -> Self {
        Self {
            lin: self.lin.clone(),
            holds: !self.holds,
        }
    }
}

/// Returns a literal's canonical variable name (the lexicographically smaller of `canon(lin)` and
/// `canon_flip(lin)`) and its Boolean polarity.
pub fn lit_var(l: &Lit) -> (String, bool) {
    let a = canon(&l.lin);
    let f = canon_flip(&l.lin);
    if cmp_utf16(&f, &a) == std::cmp::Ordering::Less {
        (f, !l.holds)
    } else {
        (a, l.holds)
    }
}

#[derive(Clone, Debug)]
pub struct ClausalClause {
    pub lits: Vec<Lit>,
    pub hyp: usize,
    pub own: bool,
    pub out: bool,
}

#[derive(Clone, Debug)]
struct Case {
    g: Vec<Lit>,
    lin: Lin,
}

enum GateLit {
    Lit(Lit),
    Const(bool),
}

enum CmpAtoms {
    Atoms(Vec<Lit>),
    Const(bool),
}

/// Plaisted–Greenbaum clausal encoder for model-search / interpolation queries.
pub struct Clausal {
    pub made: Vec<ClausalClause>,
    max_cases: usize,
    n: usize,
    hyp: usize,
    gm: HashMap<C, (GateLit, u8)>,
    cm: HashMap<E, Vec<Case>>,
}

impl Clausal {
    pub fn new(max_cases: usize) -> Self {
        Self {
            made: Vec::new(),
            max_cases,
            n: 0,
            hyp: 0,
            gm: HashMap::new(),
            cm: HashMap::new(),
        }
    }

    pub fn add(&mut self, c: &C, hyp: usize) -> bool {
        self.hyp = hyp;
        self.top(c, true).is_ok()
    }

    fn fresh(&mut self, kind: char) -> String {
        let id = self.n;
        self.n += 1;
        format!("{kind}{}_{id}", self.hyp)
    }

    fn push_clause(&mut self, lits: Vec<Lit>, own: bool, last: bool) {
        let mut seen: HashMap<String, bool> = HashMap::new();
        let mut out: Vec<Lit> = Vec::new();
        let last_in = lits.last().cloned();
        for l in lits {
            let (x, val) = lit_var(&l);
            if let Some(&had) = seen.get(&x) {
                if had != val {
                    return;
                }
            } else {
                seen.insert(x, val);
                out.push(l);
            }
        }
        let is_out = last && out.last() == last_in.as_ref();
        self.made.push(ClausalClause {
            lits: out,
            hyp: self.hyp,
            own,
            out: is_out,
        });
    }

    fn top(&mut self, c: &C, positive: bool) -> Result<(), ()> {
        match c {
            C::Not { x } => self.top(x, !positive),
            C::And { xs } | C::Or { xs } => {
                if matches!(c, C::And { .. }) == positive {
                    for y in xs {
                        self.top(y, positive)?;
                    }
                    return Ok(());
                }
                let mut lits = Vec::new();
                for y in xs {
                    let gl = self.lit(y, if positive { 1 } else { 2 })?;
                    match gl {
                        GateLit::Const(b) => {
                            if b == positive {
                                return Ok(());
                            }
                        }
                        GateLit::Lit(l) => {
                            lits.push(if positive { l } else { l.negated() });
                        }
                    }
                }
                self.push_clause(lits, false, false);
                Ok(())
            }
            C::Lt { .. } | C::Le { .. } | C::Eq { .. } => {
                let cases = self.cmp_cases(c)?;
                for (g, atoms) in cases {
                    let neg_g: Vec<Lit> = g.iter().map(Lit::negated).collect();
                    if positive {
                        match atoms {
                            CmpAtoms::Const(false) => self.push_clause(neg_g, false, false),
                            CmpAtoms::Const(true) => {}
                            CmpAtoms::Atoms(as_) => {
                                for a in as_ {
                                    let mut cl = neg_g.clone();
                                    cl.push(a);
                                    self.push_clause(cl, false, true);
                                }
                            }
                        }
                    } else {
                        match atoms {
                            CmpAtoms::Const(true) => self.push_clause(neg_g, false, false),
                            CmpAtoms::Const(false) => {}
                            CmpAtoms::Atoms(as_) => {
                                let mut cl = neg_g;
                                cl.extend(as_.iter().map(Lit::negated));
                                self.push_clause(cl, false, false);
                            }
                        }
                    }
                }
                Ok(())
            }
            C::Flag { .. } | C::All { .. } => Err(()),
        }
    }

    fn lit(&mut self, c: &C, pol: u8) -> Result<GateLit, ()> {
        match c {
            C::Not { x } => {
                let flipped = ((pol & 1) << 1) | ((pol & 2) >> 1);
                return Ok(match self.lit(x, flipped)? {
                    GateLit::Const(b) => GateLit::Const(!b),
                    GateLit::Lit(l) => GateLit::Lit(l.negated()),
                });
            }
            C::Flag { .. } | C::All { .. } => return Err(()),
            _ => {}
        }
        if let Some((gl, done)) = self.gm.get(c) {
            match gl {
                GateLit::Const(b) => return Ok(GateLit::Const(*b)),
                GateLit::Lit(l) if (pol & !done) == 0 => return Ok(GateLit::Lit(l.clone())),
                _ => {}
            }
        }
        let prev_done = self.gm.get(c).map_or(0, |(_, d)| *d);
        let mut g_lit = self.gm.get(c).and_then(|(gl, _)| match gl {
            GateLit::Lit(l) => Some(l.clone()),
            _ => None,
        });
        let need = pol & !prev_done;

        let out = match c {
            C::And { xs } | C::Or { xs } => {
                let dominant = matches!(c, C::Or { .. });
                let mut kids = Vec::new();
                let mut fold = None;
                for y in xs {
                    match self.lit(y, need)? {
                        GateLit::Const(b) => {
                            if b == dominant {
                                fold = Some(dominant);
                                break;
                            }
                        }
                        GateLit::Lit(l) => kids.push(l),
                    }
                }
                if let Some(b) = fold {
                    GateLit::Const(b)
                } else if kids.is_empty() {
                    GateLit::Const(!dominant)
                } else if kids.len() == 1 {
                    GateLit::Lit(kids.pop().unwrap())
                } else {
                    let t = g_lit.take().unwrap_or_else(|| Lit {
                        lin: Lin::v(self.fresh('τ')),
                        holds: true,
                    });
                    if (need & 1) != 0 {
                        if dominant {
                            let mut cl = vec![t.negated()];
                            cl.extend(kids.iter().cloned());
                            self.push_clause(cl, true, false);
                        } else {
                            for x in &kids {
                                self.push_clause(vec![t.negated(), x.clone()], true, false);
                            }
                        }
                    }
                    if (need & 2) != 0 {
                        if dominant {
                            for x in &kids {
                                self.push_clause(vec![t.clone(), x.negated()], true, false);
                            }
                        } else {
                            let mut cl = vec![t.clone()];
                            cl.extend(kids.iter().map(Lit::negated));
                            self.push_clause(cl, true, false);
                        }
                    }
                    GateLit::Lit(t)
                }
            }
            C::Lt { .. } | C::Le { .. } | C::Eq { .. } => {
                let cases = self.cmp_cases(c)?;
                if cases.len() == 1 && cases[0].0.is_empty() {
                    match &cases[0].1 {
                        CmpAtoms::Const(b) => GateLit::Const(*b),
                        CmpAtoms::Atoms(as_) if as_.len() == 1 => GateLit::Lit(as_[0].clone()),
                        _ => {
                            let t = g_lit.take().unwrap_or_else(|| Lit {
                                lin: Lin::v(self.fresh('τ')),
                                holds: true,
                            });
                            self.emit_cmp_gate(&t, &cases, need);
                            GateLit::Lit(t)
                        }
                    }
                } else {
                    let t = g_lit.take().unwrap_or_else(|| Lit {
                        lin: Lin::v(self.fresh('τ')),
                        holds: true,
                    });
                    self.emit_cmp_gate(&t, &cases, need);
                    GateLit::Lit(t)
                }
            }
            _ => unreachable!(),
        };
        let stored = match &out {
            GateLit::Const(b) => GateLit::Const(*b),
            GateLit::Lit(l) => GateLit::Lit(l.clone()),
        };
        self.gm.insert(c.clone(), (stored, prev_done | need));
        Ok(out)
    }

    fn emit_cmp_gate(&mut self, t: &Lit, cases: &[(Vec<Lit>, CmpAtoms)], need: u8) {
        for (g, atoms) in cases {
            let neg_g: Vec<Lit> = g.iter().map(Lit::negated).collect();
            if (need & 1) != 0 {
                match atoms {
                    CmpAtoms::Const(false) => {
                        let mut cl = vec![t.negated()];
                        cl.extend(neg_g.iter().cloned());
                        self.push_clause(cl, true, false);
                    }
                    CmpAtoms::Const(true) => {}
                    CmpAtoms::Atoms(as_) => {
                        for a in as_ {
                            let mut cl = vec![t.negated()];
                            cl.extend(neg_g.iter().cloned());
                            cl.push(a.clone());
                            self.push_clause(cl, true, true);
                        }
                    }
                }
            }
            if (need & 2) != 0 {
                match atoms {
                    CmpAtoms::Const(true) => {
                        let mut cl = vec![t.clone()];
                        cl.extend(neg_g.iter().cloned());
                        self.push_clause(cl, true, false);
                    }
                    CmpAtoms::Const(false) => {}
                    CmpAtoms::Atoms(as_) => {
                        let mut cl = vec![t.clone()];
                        cl.extend(neg_g.iter().cloned());
                        cl.extend(as_.iter().map(Lit::negated));
                        self.push_clause(cl, true, false);
                    }
                }
            }
        }
    }

    fn cmp_cases(&mut self, c: &C) -> Result<Vec<(Vec<Lit>, CmpAtoms)>, ()> {
        let (a, b) = match c {
            C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => (a, b),
            _ => return Err(()),
        };
        let ca = self.cases(a)?;
        let cb = self.cases(b)?;
        let crossed = Self::cross(&ca, &cb, |x, y| x.sub(y));
        let mut out = Vec::new();
        for cs in crossed {
            let d = cs.lin;
            let lins: Vec<Lin> = match c {
                C::Le { .. } => vec![d],
                C::Lt { .. } => vec![d.add(&Lin::k(1))],
                C::Eq { .. } => vec![d.clone(), d.scale(-1)],
                _ => unreachable!(),
            };
            let mut atoms = Vec::new();
            let mut falsified = false;
            for lin in lins {
                if !is_constant_lin(&lin) {
                    atoms.push(Lit { lin, holds: true });
                } else if lin.constant() > 0 {
                    falsified = true;
                    break;
                }
            }
            if falsified {
                out.push((cs.g, CmpAtoms::Const(false)));
            } else if atoms.is_empty() {
                out.push((cs.g, CmpAtoms::Const(true)));
            } else {
                out.push((cs.g, CmpAtoms::Atoms(atoms)));
            }
        }
        Ok(out)
    }

    fn join_guard(g: &[Lit], more: &[Lit]) -> Option<Vec<Lit>> {
        if more.is_empty() {
            return Some(g.to_vec());
        }
        if g.is_empty() {
            return Some(more.to_vec());
        }
        let mut out = g.to_vec();
        let mut ids: HashMap<String, bool> = g.iter().map(lit_var).collect();
        for l in more {
            let (x, val) = lit_var(l);
            if let Some(&had) = ids.get(&x) {
                if had != val {
                    return None;
                }
            } else {
                ids.insert(x, val);
                out.push(l.clone());
            }
        }
        Some(out)
    }

    fn cross<F>(xs: &[Case], ys: &[Case], f: F) -> Vec<Case>
    where
        F: Fn(&Lin, &Lin) -> Lin,
    {
        let mut out = Vec::new();
        for x in xs {
            for y in ys {
                if let Some(g) = Self::join_guard(&x.g, &y.g) {
                    out.push(Case {
                        g,
                        lin: f(&x.lin, &y.lin),
                    });
                }
            }
        }
        out
    }

    fn cases(&mut self, e: &E) -> Result<Vec<Case>, ()> {
        if let Some(had) = self.cm.get(e) {
            return Ok(had.clone());
        }
        let mut out: Vec<Case> = match e {
            E::Var { name } => {
                if is_bad_var_name(name) {
                    return Err(());
                }
                vec![Case {
                    g: Vec::new(),
                    lin: Lin::v(name.clone()),
                }]
            }
            E::Const { value } => {
                if *value > SAFE_MAX as u64 {
                    return Err(());
                }
                vec![Case {
                    g: Vec::new(),
                    lin: Lin::k(*value as i64),
                }]
            }
            E::Add { a, b } => {
                let ca = self.cases(a)?;
                let cb = self.cases(b)?;
                Self::cross(&ca, &cb, |x, y| x.add(y))
            }
            E::Mul { k, a } => {
                if *k > SAFE_MAX as u64 {
                    return Err(());
                }
                let ca = self.cases(a)?;
                ca.into_iter()
                    .map(|c| Case {
                        g: c.g,
                        lin: c.lin.scale(*k as i64),
                    })
                    .collect()
            }
            E::Sub { a, b } | E::Min { a, b } | E::Max { a, b } => {
                let ca = self.cases(a)?;
                let cb = self.cases(b)?;
                let mut res = Vec::new();
                for x in &ca {
                    for y in &cb {
                        let Some(g) = Self::join_guard(&x.g, &y.g) else {
                            continue;
                        };
                        let d = if matches!(e, E::Sub { .. }) {
                            y.lin.sub(&x.lin)
                        } else {
                            x.lin.sub(&y.lin)
                        };
                        let (yes_lin, no_lin) = match e {
                            E::Sub { .. } => (x.lin.sub(&y.lin), Lin::zero()),
                            E::Min { .. } => (x.lin.clone(), y.lin.clone()),
                            E::Max { .. } => (y.lin.clone(), x.lin.clone()),
                            _ => unreachable!(),
                        };
                        if is_constant_lin(&d) {
                            res.push(Case {
                                g,
                                lin: if d.constant() <= 0 { yes_lin } else { no_lin },
                            });
                        } else {
                            let l = Lit { lin: d, holds: true };
                            if let Some(gy) = Self::join_guard(&g, std::slice::from_ref(&l)) {
                                res.push(Case { g: gy, lin: yes_lin });
                            }
                            let nl = l.negated();
                            if let Some(gn) = Self::join_guard(&g, std::slice::from_ref(&nl)) {
                                res.push(Case { g: gn, lin: no_lin });
                            }
                        }
                    }
                }
                res
            }
            E::Get { map, key } => {
                let (is_div, divisor) = if let Some(rest) = map.strip_prefix("div$") {
                    (true, rest.parse::<i64>().map_err(|_| ())?)
                } else if let Some(rest) = map.strip_prefix("mod$") {
                    (false, rest.parse::<i64>().map_err(|_| ())?)
                } else {
                    return Err(());
                };
                if divisor < 1 {
                    return Err(());
                }
                let ck = self.cases(key)?;
                let mut res = Vec::new();
                for x in ck {
                    let q = Lin::v(self.fresh('ϰ'));
                    let cq = q.scale(divisor);
                    let neg_g: Vec<Lit> = x.g.iter().map(Lit::negated).collect();
                    for lin in [
                        cq.sub(&x.lin),
                        x.lin.sub(&cq).add(&Lin::k(1 - divisor)),
                    ] {
                        let mut cl = neg_g.clone();
                        cl.push(Lit { lin, holds: true });
                        self.push_clause(cl, false, false);
                    }
                    res.push(Case {
                        g: x.g,
                        lin: if is_div { q } else { x.lin.sub(&cq) },
                    });
                }
                res
            }
            E::If { c, then, els } => match self.lit(c, 3)? {
                GateLit::Const(b) => self.cases(if b { then } else { els })?,
                GateLit::Lit(l) => {
                    let ct = self.cases(then)?;
                    let ce = self.cases(els)?;
                    let mut res = Vec::new();
                    for x in ct {
                        if let Some(g) = Self::join_guard(&x.g, std::slice::from_ref(&l)) {
                            res.push(Case { g, lin: x.lin });
                        }
                    }
                    let nl = l.negated();
                    for x in ce {
                        if let Some(g) = Self::join_guard(&x.g, std::slice::from_ref(&nl)) {
                            res.push(Case { g, lin: x.lin });
                        }
                    }
                    res
                }
            },
            E::Prod { .. } | E::Tup { .. } | E::Proj { .. } => return Err(()),
        };
        if out.len() > self.max_cases {
            let col = Lin::v(self.fresh('ϰ'));
            for c in &out {
                let neg_g: Vec<Lit> = c.g.iter().map(Lit::negated).collect();
                for lin in [col.sub(&c.lin), c.lin.sub(&col)] {
                    if !is_constant_lin(&lin) {
                        let mut cl = neg_g.clone();
                        cl.push(Lit { lin, holds: true });
                        self.push_clause(cl, false, true);
                    } else if lin.constant() > 0 {
                        self.push_clause(neg_g.clone(), false, false);
                    }
                }
            }
            out = vec![Case {
                g: Vec::new(),
                lin: col,
            }];
        }
        self.cm.insert(e.clone(), out.clone());
        Ok(out)
    }
}

//! CDCL(T) prover over linear arithmetic atoms with 1-UIP clause learning, VSIDS + phase saving,
//! Luby restarts, incremental `Simplex` + `TheoryReader` theory checks, resolution `Dag`
//! recording (usable by Craig interpolation in `gdp-wired-discover`), and exact unfolding into
//! a kernel-checked `Tree`.
//!
//! Port of `kernel/cdcl.ts`.

use crate::prove::{ProveOutcome, cell_pair, near_of, open_at, tuple_cell_pairs, unit_atoms};
use crate::reader::{Row, TheoryReader, TheoryTrail, Trail, TrailAtom, names_of};
use crate::simplex::{Simplex, SimplexVerdict};
use crate::solver::{SolverVerdict, refute_fast, solve, solve_with_max_rows};
use gdp_wired_ir::{
    Constraint, Goal, Lin, Step, Tree, WorkBudget, cmp_utf16,
};
use gdp_wired_kernel::{
    DagCert, DagCertNode, DagLit, Path, PathAtom, atom_of, canon, canon_flip, check_at,
    check_dag_cert, check_refutation, is_monomial, leaf_constraints, try_leaf_constraints,
};
use indexmap::IndexMap;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

/// A node in a CDCL(T) resolution refutation DAG.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum DagNode {
    /// Theory refutation leaf: local linear inputs, derivation steps, and optional metadata.
    Leaf {
        inputs: Vec<Lin>,
        steps: Vec<Step>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        src: Option<Vec<i32>>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        lits: Option<Vec<(Lin, bool)>>,
    },
    /// Resolution of two earlier DAG nodes on linear atom `on` (`yes`: `on <= 0`, `no`: `1 - on <= 0`).
    Res {
        yes: usize,
        no: usize,
        on: Lin,
    },
    /// Input hypothesis clause (used in clausal mode).
    Hyp {
        hyp: usize,
        lits: Vec<(Lin, bool)>,
    },
}

/// Resolution DAG recorded by CDCL(T), ending at `top` (empty clause / root refutation).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Dag {
    pub nodes: Vec<DagNode>,
    pub top: usize,
    pub clausal: bool,
}

#[derive(Clone, Debug)]
pub struct CdclOptions {
    pub max_leaves: usize,
    pub max_nodes: usize,
    pub model_only: bool,
    pub record_dag: bool,
    pub record_core: bool,
    pub point_phase: bool,
    pub use_lp: bool,
}

impl Default for CdclOptions {
    fn default() -> Self {
        Self {
            max_leaves: 20_000,
            max_nodes: 200_000,
            model_only: false,
            record_dag: true,
            record_core: false,
            point_phase: false,
            use_lp: true,
        }
    }
}

/// Controls whether `grow_cdcl_dag` unfolds to a `Tree` first or emits a `DagCert` directly.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DagCertMode {
    /// Try `unfold` up to `opts.max_leaves`, falling back to `DagCert` if unfolding blows up.
    Fallback,
    /// Skip tree unfolding and emit a kernel-checked `DagCert` directly from the CDCL resolution DAG.
    Always,
    /// Tree unfolding only (no `DagCert` fallback).
    Never,
}

/// Outcome of `grow_cdcl_dag`, supporting both ordinary `Tree` proofs and compact `DagCert` proofs.
#[derive(Clone, Debug)]
pub enum CdclDagOutcome {
    ProvedTree {
        tree: Tree,
        dag: Dag,
        nodes: usize,
    },
    ProvedDag {
        cert: DagCert,
        dag: Dag,
        nodes: usize,
    },
    Sat {
        witness: BTreeMap<String, i64>,
        path: Path,
        nodes: usize,
    },
    Unknown {
        why: String,
        path: Path,
        nodes: usize,
    },
}

/// Detailed CDCL(T) outcome including the resolution `Dag` for downstream interpolation.
#[derive(Clone, Debug)]
pub enum CdclOutcome {
    Proved {
        tree: Tree,
        dag: Dag,
        nodes: usize,
    },
    Refuted {
        dag: Option<Dag>,
        core: Option<Vec<usize>>,
        nodes: usize,
    },
    Sat {
        witness: BTreeMap<String, i64>,
        path: Path,
        nodes: usize,
    },
    Unknown {
        why: String,
        path: Path,
        nodes: usize,
    },
}

fn key_of(lin: &Lin) -> String {
    let a = canon(lin);
    let b = canon_flip(lin);
    if cmp_utf16(&b, &a) == std::cmp::Ordering::Less {
        b
    } else {
        a
    }
}

fn localize(rows: &[Row], steps: &[Step]) -> (Vec<Lin>, Vec<Step>, Vec<usize>) {
    let mut inputs: Vec<Lin> = Vec::new();
    let mut at: HashMap<usize, usize> = HashMap::new();
    let mut from: Vec<usize> = Vec::new();
    let mut out: Vec<Step> = Vec::with_capacity(steps.len());
    for st in steps {
        match st {
            Step::Input { index } => {
                let index = *index;
                let j = if let Some(&j) = at.get(&index) {
                    j
                } else {
                    let j = inputs.len();
                    at.insert(index, j);
                    inputs.push(rows[index].lin.clone());
                    from.push(index);
                    j
                };
                out.push(Step::Input { index: j });
            }
            other => out.push(other.clone()),
        }
    }
    (inputs, out, from)
}

fn localize_constraints(
    rows: &[Constraint],
    steps: &[Step],
) -> (Vec<Lin>, Vec<Step>, Vec<usize>) {
    let mut inputs: Vec<Lin> = Vec::new();
    let mut at: HashMap<usize, usize> = HashMap::new();
    let mut from: Vec<usize> = Vec::new();
    let mut out: Vec<Step> = Vec::with_capacity(steps.len());
    for st in steps {
        match st {
            Step::Input { index } => {
                let index = *index;
                let j = if let Some(&j) = at.get(&index) {
                    j
                } else {
                    let j = inputs.len();
                    at.insert(index, j);
                    inputs.push(rows[index].lin.clone());
                    from.push(index);
                    j
                };
                out.push(Step::Input { index: j });
            }
            other => out.push(other.clone()),
        }
    }
    (inputs, out, from)
}

fn luby(i: usize) -> usize {
    let mut n = 1usize;
    while (1usize << n) - 1 < i + 1 {
        n += 1;
    }
    if (1usize << n) - 1 == i + 1 {
        1usize << (n - 1)
    } else {
        luby(i + 1 - (1usize << (n - 1)))
    }
}

#[derive(Clone, Debug)]
struct Var {
    name: String,
    lin: Lin,
    terms: Vec<(String, i64)>,
    col: bool,
    val: Option<bool>,
    level: usize,
    reason: Option<usize>,
    at: usize,
    act: f64,
    reflex: f64,
    phase: bool,
}

#[derive(Clone, Debug)]
struct Clause {
    /// Nogood literals: `(var_name -> forbidden_val)` — conflict when every literal matches `var.val`.
    lits: IndexMap<String, bool>,
    /// Corresponding DAG node index (`None` only for lazy unmaterialized bound propagations).
    node: Option<usize>,
    /// Variable IDs + polarities for fast unit propagation.
    vs: Vec<usize>,
    ps: Vec<bool>,
}

#[derive(Clone, Debug)]
struct PendingBound {
    /// Reason trail atoms with their values when the bound fired.
    w_vals: Vec<(String, bool)>,
    used: Vec<Lin>,
    src: Vec<i32>,
    hyps: Vec<usize>,
    name: String,
    val: bool,
}

struct CdclTrail {
    stack: Vec<TrailAtom>,
    on: HashMap<String, (bool, usize)>,
    stamps: Vec<u64>,
    stamp_gen: u64,
}

impl CdclTrail {
    fn new() -> Self {
        Self {
            stack: Vec::new(),
            on: HashMap::new(),
            stamps: Vec::new(),
            stamp_gen: 0,
        }
    }

    fn push(&mut self, name: String, lin: Lin, holds: bool) -> usize {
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
            quiet: false,
        });
        pos
    }

    fn pop(&mut self) -> Option<TrailAtom> {
        let a = self.stack.pop()?;
        self.on.remove(&a.name);
        Some(a)
    }

    fn to_path(&self) -> Path {
        let mut p = Path::new();
        for a in &self.stack {
            p.insert(
                a.name.clone(),
                gdp_wired_kernel::PathAtom {
                    lin: a.lin.clone(),
                    holds: a.holds,
                },
            );
        }
        p
    }
}

impl Trail for CdclTrail {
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

/// Top-level CDCL(T) solver returning `ProveOutcome`, guaranteed to pass `gdp_wired_kernel::check`
/// before returning `ProveOutcome::Proved`.
pub fn grow_cdcl(goal: &Goal, budget: &mut WorkBudget) -> ProveOutcome {
    let opts = CdclOptions::default();
    match grow_cdcl_with_dag(goal, &Path::new(), budget, &opts) {
        CdclOutcome::Proved { tree, .. } => {
            if check_at(goal, &tree, &Path::new()) {
                ProveOutcome::Proved { tree }
            } else {
                ProveOutcome::Unknown {
                    why: "cdcl tree failed kernel check".into(),
                }
            }
        }
        CdclOutcome::Sat { witness, .. } => ProveOutcome::Sat { witness },
        CdclOutcome::Unknown { why, .. } => ProveOutcome::Unknown { why },
        CdclOutcome::Refuted { .. } => ProveOutcome::Unknown {
            why: "refuted, not unfolded".into(),
        },
    }
}

/// Full CDCL(T) solver returning the kernel-checked `Tree` together with its resolution `Dag`.
pub fn grow_cdcl_with_dag(
    goal: &Goal,
    root: &Path,
    budget: &mut WorkBudget,
    opts: &CdclOptions,
) -> CdclOutcome {
    grow_cdcl_core(goal, root, budget, opts, false)
}

fn grow_cdcl_core(
    goal: &Goal,
    root: &Path,
    budget: &mut WorkBudget,
    opts: &CdclOptions,
    skip_unfold: bool,
) -> CdclOutcome {
    let mut vars: Vec<Var> = Vec::new();
    let mut var_by_name: HashMap<String, usize> = HashMap::new();
    let mut trail = CdclTrail::new();
    let mut trail_vids: Vec<usize> = Vec::new();
    let mut levels: Vec<usize> = Vec::new();
    let mut root_names: HashSet<String> = HashSet::new();
    let mut cols_on: usize = 0;
    let split_reflex = crate::proof_reflex::active_split_reflex();
    let reflex_split_on = split_reflex.enabled && split_reflex.split_max_init_act > 0.0;

    let ensure = |lin: &Lin,
                  vars: &mut Vec<Var>,
                  var_by_name: &mut HashMap<String, usize>|
     -> usize {
        let key = key_of(lin);
        if let Some(&id) = var_by_name.get(&key) {
            return id;
        }
        let flip = key != canon(lin);
        let stored = if flip {
            atom_of(lin, false).lin
        } else {
            lin.clone()
        };
        let terms: Vec<(String, i64)> = stored
            .iter_js_order()
            .filter(|(k, _)| *k != "1")
            .map(|(k, c)| (k.to_string(), c))
            .collect();
        let col = terms.iter().any(|(k, _)| k.starts_with('⟦'));
        let init_reflex = if reflex_split_on {
            crate::proof_reflex::score_split_atom_with(
                &stored,
                Some(&terms),
                Some(col),
                false,
                &split_reflex,
            )
        } else {
            0.0
        };
        let id = vars.len();
        vars.push(Var {
            name: key.clone(),
            lin: stored,
            terms,
            col,
            val: None,
            level: 0,
            reason: None,
            at: 0,
            act: 0.0,
            reflex: init_reflex,
            phase: !flip,
        });
        var_by_name.insert(key, id);
        id
    };

    // Seed root decisions at level 0
    for a in root.values() {
        let vid = ensure(&a.lin, &mut vars, &mut var_by_name);
        let val = vars[vid].name == canon(&a.lin) && a.holds
            || vars[vid].name != canon(&a.lin) && !a.holds;
        let name = vars[vid].name.clone();
        let stored_lin = vars[vid].lin.clone();
        let at = trail.push(name.clone(), stored_lin, val);
        vars[vid].val = Some(val);
        vars[vid].level = 0;
        vars[vid].at = at;
        trail_vids.push(vid);
        root_names.insert(name);
        if vars[vid].col {
            cols_on += 1;
        }
    }
    let fixed = trail.len();

    let mut reader = TheoryReader::new(goal.clone());
    let near = near_of(goal);
    let last_hyp = goal.hyps.len().checked_sub(1);
    let mut hyp_order: Vec<usize> = Vec::new();
    if let Some(last) = last_hyp {
        hyp_order.push(last);
        for (i, &is_near) in near[..last].iter().enumerate() {
            if is_near {
                hyp_order.push(i);
            }
        }
        for (i, &is_near) in near[..last].iter().enumerate() {
            if !is_near {
                hyp_order.push(i);
            }
        }
    }
    let cached_units = unit_atoms(goal);

    let mut nodes: Vec<DagNode> = Vec::new();
    let mut leaf_hyps: HashMap<usize, Vec<usize>> = HashMap::new();
    let mut clauses: Vec<Clause> = Vec::new();
    let mut occ: Vec<Vec<usize>> = Vec::new(); // indexed by 2*vid + (pos as usize)
    let mut pending: HashMap<usize, PendingBound> = HashMap::new();
    let mut inc: f64 = 1.0;

    let mut bx = Simplex::new_bounds_only(true);
    let mut bx_in: HashSet<usize> = HashSet::new();
    let mut sx: Option<Simplex> = opts.use_lp.then(|| Simplex::new(true));
    let mut sx_initialized = false;
    let mut to_assert: HashSet<usize> = HashSet::new();
    let mut to_retract: HashSet<usize> = HashSet::new();

    let mut low_at: usize = 0;
    let mut qhead: usize = 0;
    let mut restart_at: usize = 32;
    let mut n_restart: usize = 0;
    let mut since_restart: usize = 0;
    let mut search_nodes: usize = 0;

    let assign = |vid: usize,
                  val: bool,
                  reason: Option<usize>,
                  vars: &mut [Var],
                  trail: &mut CdclTrail,
                  trail_vids: &mut Vec<usize>,
                  levels: &[usize],
                  cols_on: &mut usize,
                  low_at: &mut usize,
                  reader: &mut TheoryReader| {
        *low_at = (*low_at).min(trail.len());
        let name = vars[vid].name.clone();
        let stored_lin = vars[vid].lin.clone();
        let pos = trail.push(name.clone(), stored_lin, val);
        vars[vid].val = Some(val);
        vars[vid].level = levels.len();
        vars[vid].at = pos;
        vars[vid].phase = val;
        vars[vid].reason = reason;
        trail_vids.push(vid);
        if vars[vid].col {
            *cols_on += 1;
        }
        reader.touch(&name);
    };

    let undo_to = |target_level: usize,
                   vars: &mut [Var],
                   trail: &mut CdclTrail,
                   trail_vids: &mut Vec<usize>,
                   levels: &mut Vec<usize>,
                   cols_on: &mut usize,
                   low_at: &mut usize,
                   reader: &mut TheoryReader| {
        let keep = levels.get(target_level).copied().unwrap_or(trail.len());
        let min_len = keep.max(fixed);
        while trail.len() > min_len {
            let a = trail.pop().unwrap();
            let vid = trail_vids.pop().unwrap();
            vars[vid].val = None;
            vars[vid].level = 0;
            vars[vid].reason = None;
            if vars[vid].col {
                *cols_on = cols_on.saturating_sub(1);
            }
            reader.touch(&a.name);
        }
        *low_at = (*low_at).min(trail.len());
        levels.truncate(target_level);
    };

    let add_clause = |lits: IndexMap<String, bool>,
                      node: Option<usize>,
                      var_by_name: &HashMap<String, usize>,
                      clauses: &mut Vec<Clause>,
                      occ: &mut Vec<Vec<usize>>|
     -> usize {
        let ci = clauses.len();
        let mut vs = Vec::with_capacity(lits.len());
        let mut ps = Vec::with_capacity(lits.len());
        for (name, &pos) in &lits {
            let vid = var_by_name[name];
            vs.push(vid);
            ps.push(pos);
            let code = 2 * vid + usize::from(pos);
            if occ.len() <= code {
                occ.resize(code + 1, Vec::new());
            }
            occ[code].push(ci);
        }
        clauses.push(Clause { lits, node, vs, ps });
        ci
    };

    let make_leaf = |w_vals: Vec<(String, bool)>,
                     inputs: Vec<Lin>,
                     steps: Vec<Step>,
                     hyps: Option<Vec<usize>>,
                     src: Option<Vec<i32>>,
                     vars: &[Var],
                     var_by_name: &HashMap<String, usize>,
                     root_names: &HashSet<String>,
                     nodes: &mut Vec<DagNode>,
                     leaf_hyps: &mut HashMap<usize, Vec<usize>>|
     -> Clause {
        let mut lits = IndexMap::new();
        for (name, val) in w_vals {
            if !root_names.contains(&name) {
                lits.insert(name, val);
            }
        }
        let dag_lits = opts.record_dag.then(|| {
            lits.iter()
                .map(|(nm, &v)| (vars[var_by_name[nm]].lin.clone(), v))
                .collect()
        });
        let node_idx = nodes.len();
        nodes.push(DagNode::Leaf {
            inputs,
            steps,
            src: if opts.record_dag { src } else { None },
            lits: dag_lits,
        });
        if let Some(hs) = hyps {
            leaf_hyps.insert(node_idx, hs);
        }
        let vs: Vec<usize> = lits.keys().map(|nm| var_by_name[nm]).collect();
        let ps: Vec<bool> = lits.values().copied().collect();
        Clause {
            lits,
            node: Some(node_idx),
            vs,
            ps,
        }
    };

    let materialize = |ci: usize,
                       pending: &mut HashMap<usize, PendingBound>,
                       clauses: &mut [Clause],
                       vars: &[Var],
                       var_by_name: &HashMap<String, usize>,
                       root_names: &HashSet<String>,
                       nodes: &mut Vec<DagNode>,
                       leaf_hyps: &mut HashMap<usize, Vec<usize>>,
                       budget: &mut WorkBudget|
     -> bool {
        if clauses[ci].node.is_some() {
            return true;
        }
        let Some(b) = pending.remove(&ci) else {
            return false;
        };
        let vid = var_by_name[&b.name];
        let mut local: Vec<Constraint> = b
            .used
            .iter()
            .map(|lin| Constraint::new(lin.clone(), ""))
            .collect();
        local.push(atom_of(&vars[vid].lin, !b.val));
        let SolverVerdict::Refuted { steps } = solve(&local, true, budget) else {
            return false;
        };
        let (inputs, loc_steps, from) = localize_constraints(&local, &steps);
        let mut w_vals = b.w_vals;
        w_vals.push((b.name.clone(), !b.val));
        let src_mapped = opts
            .record_dag
            .then(|| from.iter().map(|&i| b.src.get(i).copied().unwrap_or(-1)).collect());
        let hyps = opts.record_core.then_some(b.hyps);
        let made = make_leaf(
            w_vals,
            inputs,
            loc_steps,
            hyps,
            src_mapped,
            vars,
            var_by_name,
            root_names,
            nodes,
            leaf_hyps,
        );
        clauses[ci].lits = made.lits;
        clauses[ci].node = made.node;
        clauses[ci].vs = made.vs;
        clauses[ci].ps = made.ps;
        true
    };

    let levels_of = |c: &Clause, vars: &[Var], var_by_name: &HashMap<String, usize>| -> (usize, usize, Option<String>, usize) {
        let mut top = 0usize;
        let mut has_any = false;
        let mut here = 0usize;
        let mut latest: Option<String> = None;
        let mut best_at = 0usize;
        for name in c.lits.keys() {
            let v = &vars[var_by_name[name]];
            if !has_any || v.level > top {
                has_any = true;
                top = v.level;
                here = 1;
                latest = Some(name.clone());
                best_at = v.at;
            } else if v.level == top {
                here += 1;
                if v.at >= best_at {
                    latest = Some(name.clone());
                    best_at = v.at;
                }
            }
        }
        let mut below = 0usize;
        for name in c.lits.keys() {
            if latest.as_deref() == Some(name.as_str()) {
                continue;
            }
            let lv = vars[var_by_name[name]].level;
            if lv > below {
                below = lv;
            }
        }
        (top, here, latest, below)
    };

    // Main CDCL(T) loop
    loop {
        search_nodes += 1;
        if search_nodes > opts.max_nodes || !budget.charge(1) {
            return CdclOutcome::Unknown {
                why: if search_nodes > opts.max_nodes {
                    "nodes".into()
                } else {
                    "budget".into()
                },
                path: trail.to_path(),
                nodes: search_nodes,
            };
        }

        // 1. Unit propagation over learned clauses
        let mut conflict_ci: Option<usize> = None;
        while qhead < trail_vids.len() {
            let vid = trail_vids[qhead];
            qhead += 1;
            let code = 2 * vid + usize::from(vars[vid].val.unwrap());
            let Some(os) = occ.get(code) else {
                continue;
            };
            let os_copy = os.clone();
            for ci in os_copy {
                let c = &clauses[ci];
                let mut open_vid: Option<usize> = None;
                let mut open_p = false;
                let mut n_open = 0usize;
                let mut satisfied = false;
                for k in 0..c.vs.len() {
                    let y = c.vs[k];
                    match vars[y].val {
                        None => {
                            n_open += 1;
                            if n_open > 1 {
                                break;
                            }
                            open_vid = Some(y);
                            open_p = c.ps[k];
                        }
                        Some(v) if v != c.ps[k] => {
                            satisfied = true;
                            break;
                        }
                        _ => {}
                    }
                }
                if satisfied || n_open > 1 {
                    continue;
                }
                if n_open == 0 {
                    conflict_ci = Some(ci);
                    break;
                }
                assign(
                    open_vid.unwrap(),
                    !open_p,
                    Some(ci),
                    &mut vars,
                    &mut trail,
                    &mut trail_vids,
                    &levels,
                    &mut cols_on,
                    &mut low_at,
                    &mut reader,
                );
            }
            if conflict_ci.is_some() {
                break;
            }
        }

        let conflict: Clause = if let Some(ci) = conflict_ci {
            if !materialize(
                ci,
                &mut pending,
                &mut clauses,
                &vars,
                &var_by_name,
                &root_names,
                &mut nodes,
                &mut leaf_hyps,
                budget,
            ) {
                return CdclOutcome::Unknown {
                    why: "failed to materialize conflict clause".into(),
                    path: trail.to_path(),
                    nodes: search_nodes,
                };
            }
            clauses[ci].clone()
        } else {
            // 2. Sync theory rows incrementally
            reader.begin();
            reader.sync(&trail, low_at);
            low_at = trail.len();

            let left_ids = reader.left.clone();
            let entered_ids = reader.entered.clone();
            for id in left_ids {
                if bx_in.remove(&id) {
                    bx.retract(id);
                }
                if sx.is_some() && !to_assert.remove(&id) {
                    to_retract.insert(id);
                }
            }
            for id in entered_ids {
                if let Some(slot) = reader.slot_of(id) {
                    let lin = reader.live[slot].lin.clone();
                    if reader.form_var_count(&lin) == 1 {
                        bx_in.insert(id);
                        bx.assert_bound(id, &lin, false);
                    }
                    if sx.is_some() && !to_retract.remove(&id) {
                        to_assert.insert(id);
                    }
                }
            }

            // 3. Collect candidate open atoms (units, conclusion, near, far, open cell pairs)
            let mut cands: Vec<usize> = Vec::new();
            let mut seen_cands: HashSet<usize> = HashSet::new();
            let push_lins = |lins: &[Lin],
                             cands: &mut Vec<usize>,
                             seen_cands: &mut HashSet<usize>,
                             vars: &mut Vec<Var>,
                             var_by_name: &mut HashMap<String, usize>| {
                for lin in lins {
                    if names_of(lin).is_empty() {
                        continue;
                    }
                    let vid = ensure(lin, vars, var_by_name);
                    if seen_cands.insert(vid) && vars[vid].val.is_none() {
                        cands.push(vid);
                    }
                }
            };
            let mut first_tier_end = 0usize;
            push_lins(&cached_units, &mut cands, &mut seen_cands, &mut vars, &mut var_by_name);
            if !cands.is_empty() {
                first_tier_end = cands.len();
            }
            for &hi in &hyp_order {
                let lins = reader.open_list(hi, &trail);
                push_lins(&lins, &mut cands, &mut seen_cands, &mut vars, &mut var_by_name);
                if first_tier_end == 0 && !cands.is_empty() {
                    first_tier_end = cands.len();
                }
            }
            // Open cell pairs
            if reader.has_cells() {
                let mut cell_lins: Vec<Lin> = Vec::new();
                for set in reader.cells.values() {
                    let ns: Vec<&String> = set.iter().collect();
                    for i in 0..ns.len() {
                        for j in (i + 1)..ns.len() {
                            if let Some(parts) = tuple_cell_pairs(ns[i], ns[j]) {
                                for (d, neg) in parts {
                                    let dv = ensure(&d, &mut vars, &mut var_by_name);
                                    let sd = vars[dv].name == canon(&d);
                                    let a = vars[dv].val.map(|v| if sd { v } else { !v });
                                    if a.is_none() {
                                        cell_lins.push(d);
                                        break;
                                    }
                                    let nv = ensure(&neg, &mut vars, &mut var_by_name);
                                    let sn = vars[nv].name == canon(&neg);
                                    let b = vars[nv].val.map(|v| if sn { v } else { !v });
                                    if a == Some(true) && b.is_none() {
                                        cell_lins.push(neg);
                                        break;
                                    }
                                    if !(a == Some(true) && b == Some(true)) {
                                        break;
                                    }
                                }
                            } else {
                                let (d, neg) = cell_pair(ns[i], ns[j]);
                                let dv = ensure(&d, &mut vars, &mut var_by_name);
                                let sd = vars[dv].name == canon(&d);
                                let a = vars[dv].val.map(|v| if sd { v } else { !v });
                                if a.is_none() {
                                    cell_lins.push(d);
                                } else if a == Some(true) {
                                    let nv = ensure(&neg, &mut vars, &mut var_by_name);
                                    let sn = vars[nv].name == canon(&neg);
                                    let b = vars[nv].val.map(|v| if sn { v } else { !v });
                                    if b.is_none() {
                                        cell_lins.push(neg);
                                    }
                                }
                            }
                        }
                    }
                }
                push_lins(&cell_lins, &mut cands, &mut seen_cands, &mut vars, &mut var_by_name);
            }

            let open = !cands.is_empty();

            // 4. Bound propagation using single-variable rows in `bx`
            if open {
                let mut forced = 0usize;
                for &vid in &cands {
                    if vars[vid].val.is_some() || vars[vid].col {
                        continue;
                    }
                    let mut bj = Vec::with_capacity(vars[vid].terms.len());
                    let mut all_known = true;
                    for (nm, _) in &vars[vid].terms {
                        if let Some(j) = bx.index_of(nm) {
                            bj.push(j);
                        } else {
                            all_known = false;
                            break;
                        }
                    }
                    if !all_known {
                        continue;
                    }
                    let side = |val: bool| -> Option<Vec<usize>> {
                        let mut sum = vars[vid].lin.constant() as f64;
                        let mut used = Vec::with_capacity(bj.len());
                        for (q, &j) in bj.iter().enumerate() {
                            let c = vars[vid].terms[q].1 as f64;
                            let up = (c > 0.0) == val;
                            let b = if up { bx.high(j) } else { bx.low(j) };
                            if !b.is_finite() {
                                return None;
                            }
                            let why_id = if up { bx.high_why(j)? } else { bx.low_why(j)? };
                            let slot = reader.slot_of(why_id)?;
                            sum += c * b;
                            used.push(slot);
                        }
                        if (val && sum <= 0.0) || (!val && sum >= 1.0) {
                            Some(used)
                        } else {
                            None
                        }
                    };
                    for val in [true, false] {
                        if let Some(used_slots) = side(val) {
                            let mut w_map: BTreeMap<String, bool> = BTreeMap::new();
                            let mut used_lins = Vec::with_capacity(used_slots.len());
                            let mut src_vec = Vec::with_capacity(used_slots.len());
                            let mut used_rows_refs = Vec::with_capacity(used_slots.len());
                            for &slot in &used_slots {
                                let r = &reader.live[slot];
                                for nm in r.w.iter() {
                                    if let Some(&v_id) = var_by_name.get(nm) {
                                        if let Some(tv) = vars[v_id].val {
                                            w_map.insert(nm.clone(), tv);
                                        }
                                    }
                                }
                                used_lins.push(r.lin.clone());
                                src_vec.push(TheoryReader::src_of(r));
                                used_rows_refs.push(r);
                            }
                            let hyps_vec = TheoryReader::hyps_of(&used_rows_refs);
                            let name = vars[vid].name.clone();
                            let mut lits = IndexMap::new();
                            lits.insert(name.clone(), !val);
                            let ci = clauses.len();
                            clauses.push(Clause {
                                lits,
                                node: None,
                                vs: vec![vid],
                                ps: vec![!val],
                            });
                            pending.insert(
                                ci,
                                PendingBound {
                                    w_vals: w_map.into_iter().collect(),
                                    used: used_lins,
                                    src: src_vec,
                                    hyps: hyps_vec,
                                    name,
                                    val,
                                },
                            );
                            assign(
                                vid,
                                val,
                                Some(ci),
                                &mut vars,
                                &mut trail,
                                &mut trail_vids,
                                &levels,
                                &mut cols_on,
                                &mut low_at,
                                &mut reader,
                            );
                            forced += 1;
                            break;
                        }
                    }
                }
                if forced > 0 {
                    continue;
                }
            }

            // 5. Theory check: incremental Simplex + exact solve / refute_fast
            let live_len = reader.live.len();
            let mut steps_opt: Option<Vec<Step>> = None;
            let mut lp_sat = false;
            let mut verdict_opt: Option<SolverVerdict> = None;

            if let Some(ref mut lp) = sx {
                let over = lp.size() > 4 * live_len + 500 || lp.nnz() > 8 * live_len;
                if over || !sx_initialized {
                    *lp = Simplex::new(true);
                    let ordered_rows = reader.rows(&trail);
                    for r in &ordered_rows {
                        let fid = reader.form_id(&r.lin);
                        lp.assert_bound(fid, &r.lin, false);
                    }
                    sx_initialized = true;
                } else {
                    for &id in &to_retract {
                        lp.retract(id);
                    }
                    for &id in &to_assert {
                        if let Some(slot) = reader.slot_of(id) {
                            lp.assert_bound(id, &reader.live[slot].lin, false);
                        }
                    }
                }
                to_assert.clear();
                to_retract.clear();

                let mut lp_res = lp.settle();
                if matches!(lp_res, SimplexVerdict::Sat) {
                    lp_res = lp.check(5_000);
                }
                if let SimplexVerdict::Conflict { rows: conflict_ids } = lp_res {
                    let mut support: Vec<usize> = conflict_ids
                        .into_iter()
                        .filter_map(|fid| reader.slot_of(fid))
                        .collect();
                    support.sort_unstable();
                    support.dedup();
                    let sub: Vec<Constraint> = support
                        .iter()
                        .map(|&slot| reader.live[slot].to_constraint())
                        .collect();
                    if let SolverVerdict::Refuted { steps } = solve(&sub, true, budget) {
                        steps_opt = Some(
                            steps
                                .into_iter()
                                .map(|s| match s {
                                    Step::Input { index } => Step::Input {
                                        index: support[index],
                                    },
                                    other => other,
                                })
                                .collect(),
                        );
                    }
                } else if matches!(lp_res, SimplexVerdict::Sat) {
                    lp_sat = true;
                }
            }

            if steps_opt.is_none() && !(open && lp_sat) {
                let ordered = reader.rows(&trail);
                let korder: Vec<usize> = ordered
                    .iter()
                    .filter_map(|r| {
                        let fid = reader.form_id(&r.lin);
                        reader.slot_of(fid)
                    })
                    .collect();
                let columns = cols_on > 0;
                let idx: Vec<usize> = korder
                    .iter()
                    .copied()
                    .filter(|&slot| {
                        let lin = reader.live[slot].lin.clone();
                        columns || !reader.reads_column(&lin)
                    })
                    .collect();
                let plain_cs: Vec<Constraint> = idx
                    .iter()
                    .map(|&slot| reader.live[slot].to_constraint())
                    .collect();

                if open && plain_cs.len() > 60 {
                    if let Some(fast_steps) = refute_fast(&plain_cs, budget) {
                        steps_opt = Some(
                            fast_steps
                                .into_iter()
                                .map(|s| match s {
                                    Step::Input { index } => Step::Input { index: idx[index] },
                                    other => other,
                                })
                                .collect(),
                        );
                    }
                }
                if steps_opt.is_none() {
                    let v = if open && plain_cs.len() > 60 {
                        solve_with_max_rows(&plain_cs, 2 * plain_cs.len(), true, budget)
                    } else {
                        solve(&plain_cs, true, budget)
                    };
                    if let SolverVerdict::Refuted { steps } = v {
                        steps_opt = Some(
                            steps
                                .into_iter()
                                .map(|s| match s {
                                    Step::Input { index } => Step::Input { index: idx[index] },
                                    other => other,
                                })
                                .collect(),
                        );
                    } else {
                        verdict_opt = Some(v);
                    }
                }
                if steps_opt.is_none() && open && !columns && live_len > plain_cs.len() {
                    let all_cs: Vec<Constraint> = korder
                        .iter()
                        .map(|&slot| reader.live[slot].to_constraint())
                        .collect();
                    if let Some(fast_steps) = refute_fast(&all_cs, budget) {
                        steps_opt = Some(
                            fast_steps
                                .into_iter()
                                .map(|s| match s {
                                    Step::Input { index } => Step::Input {
                                        index: korder[index],
                                    },
                                    other => other,
                                })
                                .collect(),
                        );
                    }
                }
            }

            if let Some(steps) = steps_opt {
                // Build theory conflict clause from the reasons of the input rows read by `steps`
                let mut w_map: BTreeMap<String, bool> = BTreeMap::new();
                let mut used_rows: Vec<&Row> = Vec::new();
                for s in &steps {
                    if let Step::Input { index } = *s {
                        let r = &reader.live[index];
                        used_rows.push(r);
                        for nm in r.w.iter() {
                            if let Some(&v_id) = var_by_name.get(nm) {
                                if let Some(tv) = vars[v_id].val {
                                    w_map.insert(nm.clone(), tv);
                                }
                            }
                        }
                    }
                }
                let (inputs, loc_steps, from) = localize(&reader.live, &steps);
                let src = opts
                    .record_dag
                    .then(|| from.iter().map(|&i| TheoryReader::src_of(&reader.live[i])).collect());
                let hyps = opts.record_core.then(|| TheoryReader::hyps_of(&used_rows));
                make_leaf(
                    w_map.into_iter().collect(),
                    inputs,
                    loc_steps,
                    hyps,
                    src,
                    &vars,
                    &var_by_name,
                    &root_names,
                    &mut nodes,
                    &mut leaf_hyps,
                )
            } else {
                // 6. Decide next open atom: highest VSIDS activity first; when all open atoms
                // have zero conflict activity, apply Proof-Reflex split preference strictly WITHIN
                // the first non-empty semantic tier (units > conclusion > near hypotheses > cell pairs).
                let mut pick: Option<usize> = None;
                let mut best_act = -1.0f64;
                for &vid in &cands {
                    if vars[vid].val.is_none() && vars[vid].act > best_act {
                        best_act = vars[vid].act;
                        pick = Some(vid);
                    }
                }
                let tier_end = if first_tier_end > 0 {
                    first_tier_end
                } else {
                    cands.len()
                };
                if reflex_split_on && best_act == 0.0 && tier_end > 1 {
                    if let Some(p0) = pick {
                        let margin = split_reflex.split_max_init_act * 0.25;
                        let mut best_reflex = vars[p0].reflex + margin;
                        for &vid in &cands[1..tier_end] {
                            if vars[vid].val.is_none() && vars[vid].reflex > best_reflex {
                                best_reflex = vars[vid].reflex;
                                pick = Some(vid);
                            }
                        }
                    }
                }
                // Phase hinting from simplex point
                if (opts.model_only || opts.point_phase) && lp_sat {
                    if let (Some(vid), Some(ref lp)) = (pick, &sx) {
                        if !vars[vid].col {
                            if let Some(at) = lp.holds(&vars[vid].lin) {
                                vars[vid].phase = at;
                            }
                        }
                    }
                }
                // Branch-and-bound on fractional point if no open atoms remain
                if pick.is_none() {
                    if let Some(SolverVerdict::Unknown { point: Some(ref pt) }) = verdict_opt {
                        for (x0, &val) in pt {
                            if is_monomial(x0) {
                                continue;
                            }
                            let mut terms = IndexMap::new();
                            terms.insert(x0.clone(), 1);
                            if val != 0 {
                                terms.insert("1".to_string(), -val);
                            }
                            let lin = Lin { terms };
                            let vid = ensure(&lin, &mut vars, &mut var_by_name);
                            if vars[vid].val.is_none() {
                                pick = Some(vid);
                                break;
                            }
                        }
                    }
                }
                // Fallback: kernel's own `open_at` check
                if pick.is_none() {
                    let p = trail.to_path();
                    let krows = leaf_constraints(goal, &p);
                    for lin in open_at(goal, &p, &krows) {
                        if names_of(&lin).is_empty() {
                            continue;
                        }
                        let vid = ensure(&lin, &mut vars, &mut var_by_name);
                        if vars[vid].val.is_none() {
                            pick = Some(vid);
                            break;
                        }
                    }
                }
                let Some(pvid) = pick else {
                    return match verdict_opt {
                        Some(SolverVerdict::Sat { witness, .. }) => CdclOutcome::Sat {
                            witness: witness.into_iter().collect(),
                            path: trail.to_path(),
                            nodes: search_nodes,
                        },
                        _ => CdclOutcome::Unknown {
                            why: "no split".into(),
                            path: trail.to_path(),
                            nodes: search_nodes,
                        },
                    };
                };
                levels.push(trail.len());
                let phase = vars[pvid].phase;
                assign(
                    pvid,
                    phase,
                    None,
                    &mut vars,
                    &mut trail,
                    &mut trail_vids,
                    &levels,
                    &mut cols_on,
                    &mut low_at,
                    &mut reader,
                );
                continue;
            }
        };

        // 7. Conflict analysis (1-UIP resolution + DAG recording)
        since_restart += 1;
        let mut c = conflict;
        loop {
            if c.lits.is_empty() {
                let top = c.node.unwrap();
                let dag = Dag {
                    nodes: nodes.clone(),
                    top,
                    clausal: false,
                };
                if opts.model_only || skip_unfold {
                    let core = if opts.record_core {
                        let mut core_set = BTreeSet::new();
                        let mut seen = HashSet::new();
                        let mut todo = vec![top];
                        while let Some(i) = todo.pop() {
                            if !seen.insert(i) {
                                continue;
                            }
                            match &nodes[i] {
                                DagNode::Res { yes, no, .. } => {
                                    todo.push(*yes);
                                    todo.push(*no);
                                }
                                DagNode::Leaf { .. } => {
                                    if let Some(hs) = leaf_hyps.get(&i) {
                                        for &h in hs {
                                            core_set.insert(h);
                                        }
                                    }
                                }
                                DagNode::Hyp { hyp, .. } => {
                                    core_set.insert(*hyp);
                                }
                            }
                        }
                        Some(core_set.into_iter().collect())
                    } else {
                        None
                    };
                    return CdclOutcome::Refuted {
                        dag: opts.record_dag.then_some(dag),
                        core,
                        nodes: search_nodes,
                    };
                }
                let Some(tree) = unfold(goal, &dag, root, opts.max_leaves, budget) else {
                    return CdclOutcome::Unknown {
                        why: "unfold".into(),
                        path: trail.to_path(),
                        nodes: search_nodes,
                    };
                };
                if !check_at(goal, &tree, root) {
                    return CdclOutcome::Unknown {
                        why: "cdcl unfolded tree failed kernel check_at".into(),
                        path: trail.to_path(),
                        nodes: search_nodes,
                    };
                }
                return CdclOutcome::Proved {
                    tree,
                    dag,
                    nodes: search_nodes,
                };
            }

            let (top, here, latest_opt, _) = levels_of(&c, &vars, &var_by_name);
            if top < levels.len() {
                undo_to(
                    top,
                    &mut vars,
                    &mut trail,
                    &mut trail_vids,
                    &mut levels,
                    &mut cols_on,
                    &mut low_at,
                    &mut reader,
                );
                qhead = trail_vids.len();
            }
            let Some(latest) = latest_opt else {
                break;
            };
            let lvid = var_by_name[&latest];
            if top > 0 && (here == 1 || vars[lvid].reason.is_none()) {
                break;
            }
            let Some(r_ci) = vars[lvid].reason else {
                // Should only happen if a level-0 decision had no reason (root atom already stripped)
                return CdclOutcome::Unknown {
                    why: "unresolvable level-0 literal".into(),
                    path: trail.to_path(),
                    nodes: search_nodes,
                };
            };
            if !materialize(
                r_ci,
                &mut pending,
                &mut clauses,
                &vars,
                &var_by_name,
                &root_names,
                &mut nodes,
                &mut leaf_hyps,
                budget,
            ) {
                return CdclOutcome::Unknown {
                    why: "failed to materialize reason clause".into(),
                    path: trail.to_path(),
                    nodes: search_nodes,
                };
            }
            let r_node = clauses[r_ci].node.unwrap();
            let c_node = c.node.unwrap();
            let c_pos = c.lits[&latest];
            let (yes_node, no_node) = if c_pos {
                (c_node, r_node)
            } else {
                (r_node, c_node)
            };
            let res_idx = nodes.len();
            nodes.push(DagNode::Res {
                yes: yes_node,
                no: no_node,
                on: vars[lvid].lin.clone(),
            });
            let mut new_lits = c.lits.clone();
            new_lits.shift_remove(&latest);
            for (w, &p) in &clauses[r_ci].lits {
                if w != &latest {
                    new_lits.insert(w.clone(), p);
                }
            }
            let vs: Vec<usize> = new_lits.keys().map(|nm| var_by_name[nm]).collect();
            let ps: Vec<bool> = new_lits.values().copied().collect();
            c = Clause {
                lits: new_lits,
                node: Some(res_idx),
                vs,
                ps,
            };
        }

        // Bump VSIDS activities
        for name in c.lits.keys() {
            let vid = var_by_name[name];
            vars[vid].act += inc;
            if vars[vid].act > 1e100 {
                for v in &mut vars {
                    v.act *= 1e-100;
                }
                inc *= 1e-100;
            }
        }
        inc /= 0.95;

        let (top, here, uip_opt, below) = levels_of(&c, &vars, &var_by_name);
        let learned_ci = add_clause(c.lits.clone(), c.node, &var_by_name, &mut clauses, &mut occ);
        if here != 1 {
            undo_to(
                top.saturating_sub(1),
                &mut vars,
                &mut trail,
                &mut trail_vids,
                &mut levels,
                &mut cols_on,
                &mut low_at,
                &mut reader,
            );
            qhead = qhead.min(trail_vids.len());
            continue;
        }
        undo_to(
            below,
            &mut vars,
            &mut trail,
            &mut trail_vids,
            &mut levels,
            &mut cols_on,
            &mut low_at,
            &mut reader,
        );
        qhead = trail_vids.len();
        let uip = uip_opt.unwrap();
        let uip_vid = var_by_name[&uip];
        let uip_forbidden = c.lits[&uip];
        assign(
            uip_vid,
            !uip_forbidden,
            Some(learned_ci),
            &mut vars,
            &mut trail,
            &mut trail_vids,
            &levels,
            &mut cols_on,
            &mut low_at,
            &mut reader,
        );

        // Luby restart
        if since_restart >= restart_at {
            since_restart = 0;
            n_restart += 1;
            restart_at = 32 * luby(n_restart);
            undo_to(
                0,
                &mut vars,
                &mut trail,
                &mut trail_vids,
                &mut levels,
                &mut cols_on,
                &mut low_at,
                &mut reader,
            );
            qhead = qhead.min(trail_vids.len());
        }
    }
}

/// Unfolds a CDCL(T) resolution `Dag` into an ordinary kernel `Tree` below `root`.
pub fn unfold(
    goal: &Goal,
    dag: &Dag,
    root: &Path,
    max_leaves: usize,
    budget: &mut WorkBudget,
) -> Option<Tree> {
    let mut trail = TheoryTrail::new();
    let mut reader = TheoryReader::new(goal.clone());
    for (k, a) in root {
        trail.push(k.clone(), a.lin.clone(), a.holds, false);
        reader.touch(k);
    }
    let mut leaves = 0usize;

    fn go(
        i: usize,
        dag: &Dag,
        trail: &mut TheoryTrail,
        reader: &mut TheoryReader,
        leaves: &mut usize,
        max_leaves: usize,
        budget: &mut WorkBudget,
    ) -> Option<Tree> {
        match &dag.nodes[i] {
            DagNode::Res { yes, no, on } => {
                let key = canon(on);
                let flip_key = canon_flip(on);
                if let Some((val, _)) = trail.on.get(&key).copied() {
                    return go(
                        if val { *yes } else { *no },
                        dag,
                        trail,
                        reader,
                        leaves,
                        max_leaves,
                        budget,
                    );
                }
                if let Some((val, _)) = trail.on.get(&flip_key).copied() {
                    return go(
                        if !val { *yes } else { *no },
                        dag,
                        trail,
                        reader,
                        leaves,
                        max_leaves,
                        budget,
                    );
                }
                if on.terms.keys().all(|k| k == "1") {
                    let holds = on.constant() <= 0;
                    return go(
                        if holds { *yes } else { *no },
                        dag,
                        trail,
                        reader,
                        leaves,
                        max_leaves,
                        budget,
                    );
                }
                trail.push(key.clone(), on.clone(), true, false);
                reader.touch(&key);
                let yes_t = go(*yes, dag, trail, reader, leaves, max_leaves, budget);
                trail.pop();
                reader.touch(&key);
                let yes_t = yes_t?;

                trail.push(key.clone(), on.clone(), false, false);
                reader.touch(&key);
                let no_t = go(*no, dag, trail, reader, leaves, max_leaves, budget);
                trail.pop();
                reader.touch(&key);
                let no_t = no_t?;

                Some(Tree::Split {
                    split: on.clone(),
                    yes: Box::new(yes_t),
                    no: Box::new(no_t),
                })
            }
            DagNode::Hyp { .. } => None,
            DagNode::Leaf { inputs, steps, .. } => {
                *leaves += 1;
                if *leaves > max_leaves || !budget.charge(1) {
                    return None;
                }
                reader.begin();
                let rows = reader.leaf_rows(trail);
                let constraints: Vec<Constraint> =
                    rows.iter().map(|r| r.to_constraint()).collect();
                let mut at: HashMap<String, usize> = HashMap::new();
                for (j, r) in rows.iter().enumerate() {
                    at.entry(canon(&r.lin)).or_insert(j);
                }
                let mut mapped = Vec::with_capacity(steps.len());
                let mut all_mapped = true;
                for s in steps {
                    match s {
                        Step::Input { index } => {
                            if let Some(&j) = at.get(&canon(&inputs[*index])) {
                                mapped.push(Step::Input { index: j });
                            } else {
                                all_mapped = false;
                                break;
                            }
                        }
                        other => mapped.push(other.clone()),
                    }
                }
                if all_mapped && check_refutation(&constraints, &mapped, true) {
                    return Some(Tree::Leaf {
                        leaf: mapped,
                        squares: None,
                        products: None,
                    });
                }
                // Fallback: longer path reads rows slightly differently; refute afresh.
                if constraints.len() > 60 {
                    if let Some(fast) = refute_fast(&constraints, budget) {
                        return Some(Tree::Leaf {
                            leaf: fast,
                            squares: None,
                            products: None,
                        });
                    }
                }
                if let SolverVerdict::Refuted { steps: fresh } = solve(&constraints, true, budget) {
                    return Some(Tree::Leaf {
                        leaf: fresh,
                        squares: None,
                        products: None,
                    });
                }
                None
            }
        }
    }

    go(dag.top, dag, &mut trail, &mut reader, &mut leaves, max_leaves, budget)
}

/// Emits a compact, topologically ordered `DagCert` directly from a CDCL(T) resolution `Dag`
/// without unfolding into a split tree, and verifies it through `gdp_wired_kernel::check_dag_cert`
/// before returning `Some(cert)`.
pub fn emit_dag_cert(
    goal: &Goal,
    dag: &Dag,
    root: &Path,
    budget: &mut WorkBudget,
) -> Option<DagCert> {
    if dag.top >= dag.nodes.len() {
        return None;
    }

    // Iterative post-order reachability from `dag.top` (prunes dead branches and prevents cycles).
    let mut order: Vec<usize> = Vec::new();
    let mut state: Vec<u8> = vec![0; dag.nodes.len()];
    let mut stack: Vec<usize> = vec![dag.top];
    while let Some(&u) = stack.last() {
        if state[u] == 2 {
            stack.pop();
            continue;
        }
        match &dag.nodes[u] {
            DagNode::Hyp { .. } => return None,
            DagNode::Res { yes, no, .. } => {
                if state[u] == 0 {
                    state[u] = 1;
                    if *yes >= dag.nodes.len() || *no >= dag.nodes.len() {
                        return None;
                    }
                    if state[*yes] == 1 || state[*no] == 1 {
                        return None;
                    }
                    if state[*no] == 0 {
                        stack.push(*no);
                    }
                    if state[*yes] == 0 {
                        stack.push(*yes);
                    }
                    continue;
                }
            }
            DagNode::Leaf { .. } => {}
        }
        stack.pop();
        state[u] = 2;
        order.push(u);
    }

    let canon_lin = |lin: &Lin| -> Lin {
        let mut keys: Vec<&str> = lin
            .terms
            .iter()
            .filter(|(_, c)| **c != 0)
            .map(|(k, _)| k.as_str())
            .collect();
        keys.sort_by(|a, b| cmp_utf16(a, b));
        let mut terms = IndexMap::with_capacity(keys.len());
        for k in keys {
            terms.insert(k.to_string(), lin.terms[k]);
        }
        Lin { terms }
    };

    let mut remap: Vec<Option<usize>> = vec![None; dag.nodes.len()];
    let mut out_nodes: Vec<DagCertNode> = Vec::with_capacity(order.len());

    for (idx, &u) in order.iter().enumerate() {
        remap[u] = Some(idx);
        match &dag.nodes[u] {
            DagNode::Hyp { .. } => return None,
            DagNode::Res { yes, no, on } => {
                let y = remap[*yes]?;
                let n = remap[*no]?;
                if y >= idx || n >= idx {
                    return None;
                }
                out_nodes.push(DagCertNode::Res {
                    yes: y,
                    no: n,
                    pivot: canon_lin(on),
                });
            }
            DagNode::Leaf {
                inputs,
                steps,
                lits: lits_opt,
                ..
            } => {
                let raw_lits = lits_opt.as_ref()?;
                let lits: Vec<DagLit> = raw_lits
                    .iter()
                    .map(|(lin, holds)| DagLit {
                        lin: canon_lin(lin),
                        holds: *holds,
                    })
                    .collect();

                let mut leaf_path = Path::new();
                let mut dup: usize = 0;
                for a in root.values() {
                    let id = canon(&a.lin);
                    if leaf_path.contains_key(&id) {
                        leaf_path.insert(format!("@{dup}"), a.clone());
                        dup += 1;
                    } else {
                        leaf_path.insert(id, a.clone());
                    }
                }
                for lit in &lits {
                    let id = canon(&lit.lin);
                    let atom = PathAtom {
                        lin: lit.lin.clone(),
                        holds: lit.holds,
                    };
                    if leaf_path.contains_key(&id) {
                        leaf_path.insert(format!("@{dup}"), atom);
                        dup += 1;
                    } else {
                        leaf_path.insert(id, atom);
                    }
                }

                let rows = try_leaf_constraints(goal, &leaf_path).ok()?;
                let mut at: HashMap<String, usize> = HashMap::with_capacity(rows.len());
                for (j, r) in rows.iter().enumerate() {
                    at.entry(canon(&r.lin)).or_insert(j);
                }

                let mut mapped = Vec::with_capacity(steps.len());
                let mut all_mapped = true;
                for s in steps {
                    match s {
                        Step::Input { index } => {
                            let Some(inp) = inputs.get(*index) else {
                                all_mapped = false;
                                break;
                            };
                            if let Some(&j) = at.get(&canon(inp)) {
                                mapped.push(Step::Input { index: j });
                            } else {
                                all_mapped = false;
                                break;
                            }
                        }
                        other => mapped.push(other.clone()),
                    }
                }

                let leaf_steps = if all_mapped && check_refutation(&rows, &mapped, true) {
                    mapped
                } else if rows.len() > 60 {
                    if let Some(fast) = refute_fast(&rows, budget) {
                        if check_refutation(&rows, &fast, true) {
                            fast
                        } else {
                            match solve(&rows, true, budget) {
                                SolverVerdict::Refuted { steps: fresh }
                                    if check_refutation(&rows, &fresh, true) =>
                                {
                                    fresh
                                }
                                _ => return None,
                            }
                        }
                    } else {
                        match solve(&rows, true, budget) {
                            SolverVerdict::Refuted { steps: fresh }
                                if check_refutation(&rows, &fresh, true) =>
                            {
                                fresh
                            }
                            _ => return None,
                        }
                    }
                } else {
                    match solve(&rows, true, budget) {
                        SolverVerdict::Refuted { steps: fresh }
                            if check_refutation(&rows, &fresh, true) =>
                        {
                            fresh
                        }
                        _ => return None,
                    }
                };

                out_nodes.push(DagCertNode::Leaf {
                    lits,
                    leaf: leaf_steps,
                    products: None,
                    squares: None,
                });
            }
        }
    }

    let cert = DagCert { nodes: out_nodes };
    check_dag_cert(goal, &cert, root).then_some(cert)
}

/// Runs CDCL(T) and emits either a kernel-checked `Tree` or a kernel-checked `DagCert`
/// depending on `mode`, bypassing exponential tree unfolding when `Always` or when `unfold`
/// hits `opts.max_leaves` under `Fallback`.
pub fn grow_cdcl_dag(
    goal: &Goal,
    root: &Path,
    budget: &mut WorkBudget,
    opts: &CdclOptions,
    mode: DagCertMode,
) -> CdclDagOutcome {
    let search_opts = CdclOptions {
        record_dag: true,
        ..opts.clone()
    };
    match grow_cdcl_core(goal, root, budget, &search_opts, true) {
        CdclOutcome::Refuted {
            dag: Some(dag),
            nodes,
            ..
        } => {
            if mode != DagCertMode::Always {
                if let Some(tree) = unfold(goal, &dag, root, opts.max_leaves, budget) {
                    if check_at(goal, &tree, root) {
                        return CdclDagOutcome::ProvedTree { tree, dag, nodes };
                    }
                }
                if mode == DagCertMode::Never {
                    return CdclDagOutcome::Unknown {
                        why: "unfold".into(),
                        path: root.clone(),
                        nodes,
                    };
                }
            }
            if let Some(cert) = emit_dag_cert(goal, &dag, root, budget) {
                CdclDagOutcome::ProvedDag { cert, dag, nodes }
            } else {
                CdclDagOutcome::Unknown {
                    why: "dag_cert".into(),
                    path: root.clone(),
                    nodes,
                }
            }
        }
        CdclOutcome::Proved { tree, dag, nodes } => CdclDagOutcome::ProvedTree { tree, dag, nodes },
        CdclOutcome::Sat {
            witness,
            path,
            nodes,
        } => CdclDagOutcome::Sat {
            witness,
            path,
            nodes,
        },
        CdclOutcome::Unknown { why, path, nodes } => CdclDagOutcome::Unknown { why, path, nodes },
        CdclOutcome::Refuted {
            dag: None, nodes, ..
        } => CdclDagOutcome::Unknown {
            why: "refuted without dag".into(),
            path: root.clone(),
            nodes,
        },
    }
}

#[cfg(test)]
mod dag_cert_tests {
    use super::*;
    use gdp_wired_ir::{C, E};
    use gdp_wired_kernel::{check_dag_cert_json, check_dag_goal, encode_dag_cert_json};

    fn pebbling_goal(stages: usize) -> Goal {
        let mut hyps = vec![
            C::or(vec![
                C::le(E::var("la0"), E::konst(0)),
                C::le(E::var("lb0"), E::konst(0)),
            ]),
            C::or(vec![
                C::le(E::var("ra0"), E::konst(0)),
                C::le(E::var("rb0"), E::konst(0)),
            ]),
        ];
        for i in 0..stages {
            let ls = [E::var(format!("la{i}")), E::var(format!("lb{i}"))];
            let rs = [E::var(format!("ra{i}")), E::var(format!("rb{i}"))];
            let l_next = [
                C::le(E::var(format!("la{}", i + 1)), E::konst(0)),
                C::le(E::var(format!("lb{}", i + 1)), E::konst(0)),
            ];
            let r_next = [
                C::le(E::var(format!("ra{}", i + 1)), E::konst(0)),
                C::le(E::var(format!("rb{}", i + 1)), E::konst(0)),
            ];
            for p in &ls {
                for q in &rs {
                    hyps.push(C::or(vec![
                        C::le(E::konst(1), p.clone()),
                        C::le(E::konst(1), q.clone()),
                        l_next[0].clone(),
                        l_next[1].clone(),
                    ]));
                    hyps.push(C::or(vec![
                        C::le(E::konst(1), p.clone()),
                        C::le(E::konst(1), q.clone()),
                        r_next[0].clone(),
                        r_next[1].clone(),
                    ]));
                }
            }
        }
        hyps.push(C::le(E::konst(1), E::var(format!("la{stages}"))));
        hyps.push(C::le(E::konst(1), E::var(format!("lb{stages}"))));
        Goal::new(format!("pebbling-{stages}"), hyps)
    }

    #[test]
    fn exponential_pebbling_hits_unfold_wall_but_proves_linearly_with_dag_cert() {
        let stages = 18;
        let g = pebbling_goal(stages);
        let tree_opts = CdclOptions {
            max_leaves: 2_000,
            ..CdclOptions::default()
        };

        // 1. Tree unfolding alone hits max_leaves on Omega(2^18) pebbling DAG!
        let mut budget_tree = WorkBudget::unlimited();
        let t_tree = std::time::Instant::now();
        let tree_only = grow_cdcl_dag(&g, &Path::new(), &mut budget_tree, &tree_opts, DagCertMode::Never);
        let tree_ms = t_tree.elapsed().as_secs_f64() * 1000.0;
        assert!(matches!(tree_only, CdclDagOutcome::Unknown { ref why, .. } if why == "unfold"));

        // 2. Direct DagCert mode proves compactly and verifies with check_dag_goal + JSON round-trip!
        let mut budget_dag = WorkBudget::unlimited();
        let t0 = std::time::Instant::now();
        let out = grow_cdcl_dag(
            &g,
            &Path::new(),
            &mut budget_dag,
            &CdclOptions::default(),
            DagCertMode::Always,
        );
        let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
        match out {
            CdclDagOutcome::ProvedDag { cert, .. } => {
                let t_chk = std::time::Instant::now();
                assert!(check_dag_goal(&g, &cert));
                let chk_ms = t_chk.elapsed().as_secs_f64() * 1000.0;
                let json = encode_dag_cert_json(&cert);
                assert!(check_dag_cert_json(&g, &json, &Path::new()));
                eprintln!(
                    "[rust dag-cert bench] pebbling-{stages}: tree unfold FAILED at max_leaves=2000 after {tree_ms:.1}ms; \
                     DagCert proved+checked in {elapsed_ms:.1}ms (check={chk_ms:.1}ms) with {} nodes (vs Omega(2^{stages}) = {} tree leaves)",
                    cert.nodes.len(),
                    1usize << stages
                );
                assert!(cert.nodes.len() < 200 * stages);
                assert!(cert.nodes.len() * 32 < (1usize << stages));
            }
            other => panic!("expected ProvedDag, got {other:?}"),
        }

        // 3. Automatic fallback past max_leaves also recovers cleanly!
        let mut budget_fb = WorkBudget::unlimited();
        let fb_opts = CdclOptions {
            max_leaves: 256,
            ..CdclOptions::default()
        };
        match grow_cdcl_dag(&g, &Path::new(), &mut budget_fb, &fb_opts, DagCertMode::Fallback) {
            CdclDagOutcome::ProvedDag { cert, .. } => assert!(check_dag_goal(&g, &cert)),
            other => panic!("expected ProvedDag fallback, got {other:?}"),
        }
    }

    #[test]
    fn dag_cert_respects_non_empty_root_path() {
        let g = Goal::new(
            "root-path",
            vec![
                C::or(vec![
                    C::le(E::var("x"), E::konst(0)),
                    C::le(E::var("y"), E::konst(0)),
                ]),
                C::le(E::konst(1), E::var("y")),
            ],
        );
        let mut root = Path::new();
        let x_lin = Lin::v("x");
        root.insert(
            canon(&x_lin),
            PathAtom {
                lin: x_lin,
                holds: false,
            },
        );
        let mut budget = WorkBudget::unlimited();
        match grow_cdcl_dag(
            &g,
            &root,
            &mut budget,
            &CdclOptions::default(),
            DagCertMode::Always,
        ) {
            CdclDagOutcome::ProvedDag { cert, .. } => {
                assert!(check_dag_cert(&g, &cert, &root));
                assert!(!check_dag_goal(&g, &cert));
            }
            other => panic!("expected ProvedDag under root, got {other:?}"),
        }
    }
}

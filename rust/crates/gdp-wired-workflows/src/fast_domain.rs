//! Fast Deterministic Interval + Difference-Bound Pre-Pass (`fast_domain`).
//!
//! Inspired by Blood's `compiler/prove/{kernel,witness}.blood`, this module provides a
//! zero-search, deterministic linear-arithmetic pre-pass over a `Goal`'s leaf constraints
//! (`gdp_wired_kernel::try_leaf_constraints(goal, &Path::new())`) before invoking the general
//! Simplex / Fourier–Motzkin / CDCL split-tree prover.
//!
//! ## Discharged Fragments
//! 1. **Direct contradictory constant rows** (`c <= 0` with `c > 0`) -> [`FastDischargeKind::ContradictoryRow`].
//! 2. **Single-variable integer interval emptiness** (`a*x + c <= 0`, including naturality
//!    `-x <= 0` and integer tightening via `Step::Cut` when `|a| > 1`) detecting `lo(x) > hi(x)`,
//!    plus direct multi-variable interval refutation -> [`FastDischargeKind::IntervalEmpty`].
//! 3. **Two-variable difference constraints** (`a*y - a*x + c <= 0`, with `Step::Cut` when `a > 1`)
//!    unified with single-variable intervals via a virtual `ZERO` potential node and Bellman-Ford
//!    negative-cycle detection (capturing pure negative difference cycles AND arbitrary transitive
//!    `lo(x) + d > hi(y)` chains, plus transitively tightened multi-variable bounds) ->
//!    [`FastDischargeKind::DifferenceCycle`].
//!
//! ## Zero-Solver-Trust Invariant
//! [`try_fast_discharge_goal`] **never** returns `solved == true` or `checked == true` unless it
//! constructs a concrete [`gdp_wired_ir::Tree`] (`Step::Input`, `Step::Combine`, `Step::Cut`) and
//! independently verifies `gdp_wired_kernel::check(goal, &tree) == true`.

use gdp_wired_ir::{Goal, LawsProof, Step, Tree, Verdict, ceil_div_i64, is_safe_int};
use gdp_wired_kernel::{Path, check, try_leaf_constraints};
use gdp_wired_solver::{ProveOptions, ProveOutcome, grow};
use indexmap::IndexMap;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

/// Maximum graph size for Bellman-Ford in the fast pre-pass (keeps pre-pass strictly sub-ms).
const MAX_BF_NODES: usize = 2_048;
/// Maximum `|V| * |E|` relaxation budget for Bellman-Ford in the fast pre-pass.
const MAX_BF_RELAXATIONS: usize = 2_000_000;

/// Classification of how the fast deterministic abstract-domain pre-pass handled a [`Goal`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum FastDischargeKind {
    /// A single constant leaf row `c <= 0` with `c > 0`.
    ContradictoryRow,
    /// Single-variable interval emptiness `lo(x) > hi(x)` (including `Step::Cut` tightening and
    /// naturality `x >= 0`) or direct interval refutation of a linear row.
    IntervalEmpty,
    /// Negative cycle in the difference-bound potential graph (pure difference cycle or
    /// transitive interval + difference chain `lo(x) + d > hi(y)` through the `ZERO` node).
    DifferenceCycle,
    /// Not discharged by the fast pre-pass; caller should fall back to the full prover.
    NotDischarged,
}

/// Outcome of [`try_fast_discharge_goal`].
///
/// Invariant: `solved` and `checked` are `true` **if and only if** `tree` is `Some(t)` and
/// `gdp_wired_kernel::check(goal, &t)` returned `true`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FastDomainResult {
    pub solved: bool,
    pub checked: bool,
    pub kind: FastDischargeKind,
    pub tree: Option<Tree>,
}

impl FastDomainResult {
    /// Construct an undischarged outcome (`solved: false, checked: false, tree: None`).
    pub fn not_discharged() -> Self {
        Self {
            solved: false,
            checked: false,
            kind: FastDischargeKind::NotDischarged,
            tree: None,
        }
    }
}

/// Provenance of a normalized unit linear constraint derived from a single leaf row.
///
/// When `div == 1`, emitted as `Step::Input { index: row_idx }`.
/// When `div > 1`, emitted as `Step::Input { index: row_idx }` followed by `Step::Cut { of, g: div }`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct RowSrcUnit {
    row_idx: usize,
    div: i64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct VarBound {
    val: i64,
    src: RowSrcUnit,
}

/// Raw two-variable difference constraint `to - from <= weight`, i.e., `to - from - weight <= 0`.
#[derive(Clone, Debug, PartialEq, Eq)]
struct RawDiffEdge {
    from: String,
    to: String,
    weight: i64,
    src: RowSrcUnit,
}

/// Indexed directed edge in the potential graph (node `0` is virtual `ZERO`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct GraphEdge {
    from: usize,
    to: usize,
    weight: i64,
    src: RowSrcUnit,
}

/// Emit the unit constraint (`Input`, plus `Cut` if `src.div > 1`) and return its step index.
#[inline]
fn emit_unit_row(steps: &mut Vec<Step>, src: RowSrcUnit) -> usize {
    let inp = steps.len();
    steps.push(Step::Input { index: src.row_idx });
    if src.div > 1 {
        let cut = steps.len();
        steps.push(Step::Cut {
            of: inp,
            g: src.div,
        });
        cut
    } else {
        inp
    }
}

/// Gate EVERY discharge result on an independent trusted-kernel verification!
fn verify_leaf_tree(
    goal: &Goal,
    steps: Vec<Step>,
    kind: FastDischargeKind,
) -> Option<FastDomainResult> {
    if steps.is_empty() {
        return None;
    }
    let tree = Tree::Leaf {
        leaf: steps,
        squares: None,
        products: None,
    };
    if check(goal, &tree) {
        Some(FastDomainResult {
            solved: true,
            checked: true,
            kind,
            tree: Some(tree),
        })
    } else {
        None
    }
}

/// Emit a telescoped sum of edges `[e_0, e_1, ..., e_{k-1}]` in order via `Step::Combine { ma: 1, mb: 1 }`.
fn emit_edge_chain(steps: &mut Vec<Step>, edges: &[GraphEdge], chain: &[usize]) -> Option<usize> {
    let (&first, rest) = chain.split_first()?;
    let mut acc = emit_unit_row(steps, edges[first].src);
    for &e_idx in rest {
        let next = emit_unit_row(steps, edges[e_idx].src);
        let combined = steps.len();
        steps.push(Step::Combine {
            a: acc,
            b: next,
            ma: 1,
            mb: 1,
        });
        acc = combined;
    }
    Some(acc)
}

/// Run Bellman-Ford from all vertices (`dist[v] = 0`) to detect any negative cycle in the
/// potential graph (including cycles through `ZERO` representing `lo(x) + d > hi(y)`).
///
/// Returns edge indices in forward directed cycle order `v_0 -> v_1 -> ... -> v_0`.
fn find_negative_cycle(num_nodes: usize, edges: &[GraphEdge]) -> Option<Vec<usize>> {
    if num_nodes == 0 || edges.is_empty() {
        return None;
    }
    if num_nodes > MAX_BF_NODES || num_nodes.saturating_mul(edges.len()) > MAX_BF_RELAXATIONS {
        return None;
    }

    let mut dist = vec![0i128; num_nodes];
    let mut pred_edge: Vec<Option<usize>> = vec![None; num_nodes];
    let mut trigger_node: Option<usize> = None;

    for iter in 0..num_nodes {
        let mut updated: Option<usize> = None;
        for (e_idx, e) in edges.iter().enumerate() {
            let cand = dist[e.from] + (e.weight as i128);
            if cand < dist[e.to] {
                dist[e.to] = cand;
                pred_edge[e.to] = Some(e_idx);
                updated = Some(e.to);
            }
        }
        let Some(node) = updated else {
            // Fixed point reached early: no negative cycle exists.
            return None;
        };
        if iter + 1 == num_nodes {
            trigger_node = Some(node);
        }
    }

    let mut cur = trigger_node?;
    // Walk back `num_nodes` predecessor hops to guarantee `cur` lies strictly on a directed cycle.
    for _ in 0..num_nodes {
        let e_idx = pred_edge[cur]?;
        cur = edges[e_idx].from;
    }

    let start = cur;
    let mut cycle_edges = Vec::new();
    let mut visited = vec![false; num_nodes];
    loop {
        let e_idx = pred_edge[cur]?;
        cycle_edges.push(e_idx);
        cur = edges[e_idx].from;
        if cur == start {
            break;
        }
        if visited[cur] || cycle_edges.len() > num_nodes {
            return None;
        }
        visited[cur] = true;
    }
    cycle_edges.reverse();

    // Sanity-check that total weight is strictly negative.
    let total_weight: i128 = cycle_edges
        .iter()
        .map(|&e_idx| edges[e_idx].weight as i128)
        .sum();
    if total_weight < 0 {
        Some(cycle_edges)
    } else {
        None
    }
}

/// Shortest paths from `ZERO` (`node 0`) in a cycle-free graph: `dist[v]` gives upper bound
/// `v <= dist[v]` (i.e. `v - dist[v] <= 0`), and `reconstruct_path_from_zero` returns edges
/// `ZERO -> ... -> v` in forward order.
fn shortest_paths_from_zero(
    num_nodes: usize,
    edges: &[GraphEdge],
) -> (Vec<Option<i128>>, Vec<Option<usize>>) {
    let mut dist: Vec<Option<i128>> = vec![None; num_nodes];
    let mut pred: Vec<Option<usize>> = vec![None; num_nodes];
    dist[0] = Some(0);
    for _ in 0..num_nodes.saturating_sub(1) {
        let mut changed = false;
        for (e_idx, e) in edges.iter().enumerate() {
            let Some(du) = dist[e.from] else {
                continue;
            };
            let cand = du + (e.weight as i128);
            if dist[e.to].is_none_or(|dv| cand < dv) {
                dist[e.to] = Some(cand);
                pred[e.to] = Some(e_idx);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    (dist, pred)
}

/// Shortest paths to `ZERO` (`node 0`) in a cycle-free graph: `dist[v]` gives `-v <= dist[v]`
/// (i.e. lower bound `v >= -dist[v]`), and `succ[v]` gives the outgoing edge along `v -> ... -> ZERO`.
fn shortest_paths_to_zero(
    num_nodes: usize,
    edges: &[GraphEdge],
) -> (Vec<Option<i128>>, Vec<Option<usize>>) {
    let mut dist: Vec<Option<i128>> = vec![None; num_nodes];
    let mut succ: Vec<Option<usize>> = vec![None; num_nodes];
    dist[0] = Some(0);
    for _ in 0..num_nodes.saturating_sub(1) {
        let mut changed = false;
        for (e_idx, e) in edges.iter().enumerate() {
            let Some(dv) = dist[e.to] else {
                continue;
            };
            let cand = dv + (e.weight as i128);
            if dist[e.from].is_none_or(|du| cand < du) {
                dist[e.from] = Some(cand);
                succ[e.from] = Some(e_idx);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    (dist, succ)
}

fn reconstruct_from_zero(
    target: usize,
    edges: &[GraphEdge],
    pred: &[Option<usize>],
    max_len: usize,
) -> Option<Vec<usize>> {
    let mut path = Vec::new();
    let mut cur = target;
    while cur != 0 {
        let e_idx = pred[cur]?;
        path.push(e_idx);
        cur = edges[e_idx].from;
        if path.len() > max_len {
            return None;
        }
    }
    path.reverse();
    Some(path)
}

fn reconstruct_to_zero(
    source: usize,
    edges: &[GraphEdge],
    succ: &[Option<usize>],
    max_len: usize,
) -> Option<Vec<usize>> {
    let mut path = Vec::new();
    let mut cur = source;
    while cur != 0 {
        let e_idx = succ[cur]?;
        path.push(e_idx);
        cur = edges[e_idx].to;
        if path.len() > max_len {
            return None;
        }
    }
    Some(path)
}

/// Attempt to discharge a [`Goal`] using the fast deterministic interval + difference-bound
/// abstract domain, producing a kernel-verified [`Tree`] on success.
///
/// **Zero-solver-trust guarantee:** Never returns `solved == true` without `check(goal, &tree) == true`.
pub fn try_fast_discharge_goal(goal: &Goal) -> FastDomainResult {
    let Ok(rows) = try_leaf_constraints(goal, &Path::new()) else {
        return FastDomainResult::not_discharged();
    };

    // Pass 1: Direct contradictory constant rows (`c <= 0` with `c > 0`), while also classifying
    // single-variable bounds, two-variable difference constraints, and general multi-variable rows.
    let mut lower_bounds: BTreeMap<String, VarBound> = BTreeMap::new();
    let mut upper_bounds: BTreeMap<String, VarBound> = BTreeMap::new();
    let mut raw_diffs: Vec<RawDiffEdge> = Vec::new();
    type MultiRow = (usize, Vec<(String, i64)>, i64);
    let mut multi_rows: Vec<MultiRow> = Vec::new();

    for (idx, constraint) in rows.iter().enumerate() {
        let lin = &constraint.lin;
        if !lin.is_exact() {
            continue;
        }
        let constant = lin.constant();
        let mut vars: Vec<(String, i64)> = Vec::new();
        for (k, c) in lin.iter_js_order() {
            if k != "1" && c != 0 {
                vars.push((k.to_string(), c));
            }
        }

        match vars.len() {
            0 => {
                if constant > 0 {
                    if let Some(res) = verify_leaf_tree(
                        goal,
                        vec![Step::Input { index: idx }],
                        FastDischargeKind::ContradictoryRow,
                    ) {
                        return res;
                    }
                }
            }
            1 => {
                let (var, a) = vars.into_iter().next().unwrap();
                if a > 0 {
                    // a * x + c <= 0  ==>  x + ceil(c / a) <= 0  ==>  x <= -ceil(c / a)
                    let c_unit = if a == 1 {
                        constant
                    } else {
                        ceil_div_i64(constant, a)
                    };
                    if is_safe_int(c_unit) {
                        if let Some(hi) = c_unit.checked_neg().filter(|&v| is_safe_int(v)) {
                            let cand = VarBound {
                                val: hi,
                                src: RowSrcUnit {
                                    row_idx: idx,
                                    div: a,
                                },
                            };
                            match upper_bounds.get(&var) {
                                Some(existing) if existing.val <= cand.val => {}
                                _ => {
                                    upper_bounds.insert(var, cand);
                                }
                            }
                        }
                    }
                } else {
                    // -g * x + c <= 0 (g = -a > 0)  ==>  -x + ceil(c / g) <= 0  ==>  x >= ceil(c / g)
                    if let Some(g) = a.checked_neg().filter(|&v| v > 0 && is_safe_int(v)) {
                        let lo = if g == 1 {
                            constant
                        } else {
                            ceil_div_i64(constant, g)
                        };
                        if is_safe_int(lo) {
                            let cand = VarBound {
                                val: lo,
                                src: RowSrcUnit {
                                    row_idx: idx,
                                    div: g,
                                },
                            };
                            match lower_bounds.get(&var) {
                                Some(existing) if existing.val >= cand.val => {}
                                _ => {
                                    lower_bounds.insert(var, cand);
                                }
                            }
                        }
                    }
                }
            }
            2 => {
                let (u, au) = &vars[0];
                let (v, av) = &vars[1];
                if let Some(neg_av) = av.checked_neg() {
                    if *au == neg_av {
                        let (pos_var, neg_var, a) = if *au > 0 {
                            (u.clone(), v.clone(), *au)
                        } else {
                            (v.clone(), u.clone(), *av)
                        };
                        // a*pos - a*neg + c <= 0  ==>  pos - neg + ceil(c/a) <= 0  ==>  pos - neg <= -ceil(c/a)
                        let c_unit = if a == 1 {
                            constant
                        } else {
                            ceil_div_i64(constant, a)
                        };
                        if is_safe_int(c_unit) {
                            if let Some(weight) = c_unit.checked_neg().filter(|&w| is_safe_int(w)) {
                                raw_diffs.push(RawDiffEdge {
                                    from: neg_var,
                                    to: pos_var,
                                    weight,
                                    src: RowSrcUnit {
                                        row_idx: idx,
                                        div: a,
                                    },
                                });
                                continue;
                            }
                        }
                    }
                }
                multi_rows.push((idx, vars, constant));
            }
            _ => {
                multi_rows.push((idx, vars, constant));
            }
        }
    }

    // Pass 2: Single-variable interval emptiness (`lo(x) > hi(x)`).
    for (var, lo) in &lower_bounds {
        if let Some(hi) = upper_bounds.get(var) {
            if lo.val > hi.val {
                let mut steps = Vec::with_capacity(5);
                let s_hi = emit_unit_row(&mut steps, hi.src);
                let s_lo = emit_unit_row(&mut steps, lo.src);
                steps.push(Step::Combine {
                    a: s_hi,
                    b: s_lo,
                    ma: 1,
                    mb: 1,
                });
                if let Some(res) = verify_leaf_tree(goal, steps, FastDischargeKind::IntervalEmpty) {
                    return res;
                }
            }
        }
    }

    // Pass 3: Difference-bound potential graph + `ZERO` node -> Bellman-Ford negative cycle
    // detection (handles pure difference cycles AND `lo(x) + d > hi(y)` chains).
    let mut node_ids: BTreeMap<String, usize> = BTreeMap::new();
    let mut graph_edges: Vec<GraphEdge> = Vec::new();
    let mut num_nodes: usize = 1; // node 0 = ZERO

    if !raw_diffs.is_empty() {
        for var in lower_bounds
            .keys()
            .chain(upper_bounds.keys())
            .chain(raw_diffs.iter().map(|d| &d.from))
            .chain(raw_diffs.iter().map(|d| &d.to))
        {
            if !node_ids.contains_key(var) {
                let id = num_nodes;
                num_nodes += 1;
                node_ids.insert(var.clone(), id);
            }
        }

        // Deduplicate parallel edges (from, to), keeping the minimum (tightest) weight.
        let mut best_edge: BTreeMap<(usize, usize), GraphEdge> = BTreeMap::new();
        let mut add_edge = |e: GraphEdge| {
            match best_edge.get(&(e.from, e.to)) {
                Some(existing) if existing.weight <= e.weight => {}
                _ => {
                    best_edge.insert((e.from, e.to), e);
                }
            }
        };

        // Upper bound x <= hi  <=>  x - ZERO <= hi  (edge ZERO -> x, weight hi)
        for (var, hi) in &upper_bounds {
            let id = node_ids[var];
            add_edge(GraphEdge {
                from: 0,
                to: id,
                weight: hi.val,
                src: hi.src,
            });
        }
        // Lower bound x >= lo  <=>  ZERO - x <= -lo  (edge x -> ZERO, weight -lo)
        for (var, lo) in &lower_bounds {
            if let Some(neg_lo) = lo.val.checked_neg().filter(|&v| is_safe_int(v)) {
                let id = node_ids[var];
                add_edge(GraphEdge {
                    from: id,
                    to: 0,
                    weight: neg_lo,
                    src: lo.src,
                });
            }
        }
        // Difference constraint to - from <= weight  (edge from -> to, weight)
        for d in &raw_diffs {
            let from = node_ids[&d.from];
            let to = node_ids[&d.to];
            add_edge(GraphEdge {
                from,
                to,
                weight: d.weight,
                src: d.src,
            });
        }

        graph_edges = best_edge.into_values().collect();

        if let Some(cycle) = find_negative_cycle(num_nodes, &graph_edges) {
            let mut steps = Vec::with_capacity(cycle.len() * 3);
            if emit_edge_chain(&mut steps, &graph_edges, &cycle).is_some() {
                if let Some(res) =
                    verify_leaf_tree(goal, steps, FastDischargeKind::DifferenceCycle)
                {
                    return res;
                }
            }
        }
    }

    // Pass 4: General multi-variable row refutation via direct 1-var intervals, and (if a
    // cycle-free difference graph is present) transitively tightened intervals from `ZERO`.
    if !multi_rows.is_empty() {
        // 4a. Direct 1-var interval lower-bounding of each multi-variable row.
        for (idx, vars, constant) in &multi_rows {
            let mut min_val: i128 = *constant as i128;
            let mut all_bounded = true;
            for (var, coef) in vars {
                if *coef > 0 {
                    if let Some(lo) = lower_bounds.get(var) {
                        min_val += (*coef as i128) * (lo.val as i128);
                    } else {
                        all_bounded = false;
                        break;
                    }
                } else if let Some(hi) = upper_bounds.get(var) {
                    min_val += (*coef as i128) * (hi.val as i128);
                } else {
                    all_bounded = false;
                    break;
                }
            }
            if all_bounded && min_val > 0 {
                let mut steps = Vec::with_capacity(1 + vars.len() * 3);
                let mut acc = steps.len();
                steps.push(Step::Input { index: *idx });
                let mut ok = true;
                for (var, coef) in vars {
                    let (src, mult) = if *coef > 0 {
                        (lower_bounds[var].src, *coef)
                    } else {
                        match coef.checked_neg().filter(|&m| m > 0 && is_safe_int(m)) {
                            Some(m) => (upper_bounds[var].src, m),
                            None => {
                                ok = false;
                                break;
                            }
                        }
                    };
                    let b_step = emit_unit_row(&mut steps, src);
                    let next = steps.len();
                    steps.push(Step::Combine {
                        a: acc,
                        b: b_step,
                        ma: 1,
                        mb: mult,
                    });
                    acc = next;
                }
                if ok {
                    if let Some(res) =
                        verify_leaf_tree(goal, steps, FastDischargeKind::IntervalEmpty)
                    {
                        return res;
                    }
                }
            }
        }

        // 4b. Transitive interval bounds propagated through the difference graph (`ZERO ~> v`, `v ~> ZERO`).
        if !graph_edges.is_empty()
            && num_nodes <= MAX_BF_NODES
            && num_nodes.saturating_mul(graph_edges.len()) <= MAX_BF_RELAXATIONS
        {
            let (dist_from_zero, pred_from_zero) = shortest_paths_from_zero(num_nodes, &graph_edges);
            let (dist_to_zero, succ_to_zero) = shortest_paths_to_zero(num_nodes, &graph_edges);

            for (idx, vars, constant) in &multi_rows {
                let mut min_val: i128 = *constant as i128;
                let mut all_bounded = true;
                for (var, coef) in vars {
                    let Some(&id) = node_ids.get(var) else {
                        all_bounded = false;
                        break;
                    };
                    if *coef > 0 {
                        // lower bound: v >= -dist_to_zero[v]
                        if let Some(d) = dist_to_zero[id] {
                            min_val += (*coef as i128) * (-d);
                        } else {
                            all_bounded = false;
                            break;
                        }
                    } else {
                        // upper bound: v <= dist_from_zero[v]
                        if let Some(d) = dist_from_zero[id] {
                            min_val += (*coef as i128) * d;
                        } else {
                            all_bounded = false;
                            break;
                        }
                    }
                }
                if all_bounded && min_val > 0 {
                    let mut steps = Vec::new();
                    let mut acc = steps.len();
                    steps.push(Step::Input { index: *idx });
                    let mut ok = true;
                    for (var, coef) in vars {
                        let id = node_ids[var];
                        let (path_edges, mult) = if *coef > 0 {
                            match reconstruct_to_zero(id, &graph_edges, &succ_to_zero, num_nodes) {
                                Some(p) => (p, *coef),
                                None => {
                                    ok = false;
                                    break;
                                }
                            }
                        } else {
                            let Some(m) = coef.checked_neg().filter(|&m| m > 0 && is_safe_int(m))
                            else {
                                ok = false;
                                break;
                            };
                            match reconstruct_from_zero(
                                id,
                                &graph_edges,
                                &pred_from_zero,
                                num_nodes,
                            ) {
                                Some(p) => (p, m),
                                None => {
                                    ok = false;
                                    break;
                                }
                            }
                        };
                        let Some(b_step) = emit_edge_chain(&mut steps, &graph_edges, &path_edges)
                        else {
                            ok = false;
                            break;
                        };
                        let next = steps.len();
                        steps.push(Step::Combine {
                            a: acc,
                            b: b_step,
                            ma: 1,
                            mb: mult,
                        });
                        acc = next;
                    }
                    if ok {
                        if let Some(res) =
                            verify_leaf_tree(goal, steps, FastDischargeKind::DifferenceCycle)
                        {
                            return res;
                        }
                    }
                }
            }
        }
    }

    FastDomainResult::not_discharged()
}

/// Internal detailed prover returning the [`Verdict`], optional kernel-checked [`Tree`], and
/// [`FastDischargeKind`] (used by [`crate::proof_cache::ProofCache`]).
pub(crate) fn prove_qf_goal_fast_detailed(goal: &Goal) -> (Verdict, Option<Tree>, FastDischargeKind) {
    let fast = try_fast_discharge_goal(goal);
    if fast.solved && fast.checked {
        if let Some(tree) = fast.tree {
            let mut trees = IndexMap::new();
            trees.insert(goal.name.clone(), tree.clone());
            let proof = LawsProof {
                instances: IndexMap::new(),
                trees,
            };
            return (Verdict::proven_checked(Some(proof)), Some(tree), fast.kind);
        }
    }

    // Fallback: run core split-tree prover `gdp_wired_solver::grow` to preserve the kernel-verified
    // `Tree` certificate, falling back to `crate::authz::prove_qf_goal` on `Unknown`.
    let mut opts = ProveOptions::default();
    match grow(goal, &mut opts) {
        ProveOutcome::Proved { tree } if check(goal, &tree) => {
            let mut trees = IndexMap::new();
            trees.insert(goal.name.clone(), tree.clone());
            let proof = LawsProof {
                instances: IndexMap::new(),
                trees,
            };
            (
                Verdict::proven_checked(Some(proof)),
                Some(tree),
                FastDischargeKind::NotDischarged,
            )
        }
        ProveOutcome::Sat { witness } => (
            Verdict::failed(
                Some(goal.name.clone()),
                "sat",
                Some("counterexample witness found".into()),
                Some(witness),
            ),
            None,
            FastDischargeKind::NotDischarged,
        ),
        _ => (
            crate::authz::prove_qf_goal(goal),
            None,
            FastDischargeKind::NotDischarged,
        ),
    }
}

/// Prove a quantifier-free [`Goal`] using [`try_fast_discharge_goal`] as a zero-search fast path,
/// falling back to the full prover when the goal is not in the fast interval/difference fragment.
///
/// Always verifies every returned proof tree through `gdp_wired_kernel::check`.
pub fn prove_qf_goal_fast(goal: &Goal) -> Verdict {
    let fast = try_fast_discharge_goal(goal);
    if fast.solved && fast.checked {
        if let Some(tree) = fast.tree {
            let mut trees = IndexMap::new();
            trees.insert(goal.name.clone(), tree);
            return Verdict::proven_checked(Some(LawsProof {
                instances: IndexMap::new(),
                trees,
            }));
        }
    }
    crate::authz::prove_qf_goal(goal)
}

#[cfg(test)]
mod tests {
    use super::*;
    use gdp_wired_ir::{C, E};

    fn assert_discharged(goal: &Goal, expected_kind: FastDischargeKind) -> Tree {
        let res = try_fast_discharge_goal(goal);
        assert!(res.solved, "expected solved for goal `{}`: {res:?}", goal.name);
        assert!(res.checked, "expected checked for goal `{}`: {res:?}", goal.name);
        assert_eq!(res.kind, expected_kind, "unexpected kind for goal `{}`", goal.name);
        let tree = res.tree.expect("discharged result must carry Tree");
        assert!(
            check(goal, &tree),
            "kernel check failed for discharged goal `{}`: {tree:?}",
            goal.name
        );
        tree
    }

    #[test]
    fn discharges_direct_contradictory_constant_row() {
        // 5 < 3  =>  5 - 3 + 1 = 3 <= 0
        let goal = Goal::new("const_contra", vec![C::lt(E::konst(5), E::konst(3))]);
        let tree = assert_discharged(&goal, FastDischargeKind::ContradictoryRow);
        match tree {
            Tree::Leaf { leaf, .. } => assert_eq!(leaf, vec![Step::Input { index: 0 }]),
            other => panic!("expected Leaf tree, got {other:?}"),
        }

        // Empty Or (`false`) produces `1 <= 0`
        let false_goal = Goal::new("false_c", vec![C::false_c()]);
        assert_discharged(&false_goal, FastDischargeKind::ContradictoryRow);
    }

    #[test]
    fn discharges_single_var_interval_empty_and_naturality() {
        // x >= 10 && x <= 5
        let goal = Goal::new(
            "interval_empty",
            vec![
                C::le(E::konst(10), E::var("x")),
                C::le(E::var("x"), E::konst(5)),
            ],
        );
        assert_discharged(&goal, FastDischargeKind::IntervalEmpty);

        // x + 1 <= 0  contradicts naturality `-x <= 0`
        let nat_goal = Goal::new(
            "nat_contra",
            vec![C::lt(E::add(E::var("x"), E::konst(1)), E::konst(1))],
        );
        assert_discharged(&nat_goal, FastDischargeKind::IntervalEmpty);
    }

    #[test]
    fn discharges_integer_cut_two_x_eq_one_and_scaled_upper() {
        // 2x == 1  <=>  2x <= 1 && -2x <= -1  (integer empty via Step::Cut!)
        let goal = Goal::new("two_x_eq_1", vec![C::eq(E::mul(2, E::var("x")), E::konst(1))]);
        let tree = assert_discharged(&goal, FastDischargeKind::IntervalEmpty);
        match tree {
            Tree::Leaf { leaf, .. } => {
                assert!(
                    leaf.iter().any(|s| matches!(s, Step::Cut { g: 2, .. })),
                    "expected Step::Cut with g=2, got {leaf:?}"
                );
            }
            other => panic!("expected Leaf tree, got {other:?}"),
        }

        // 3x <= 5 (tightens to x <= 1) && x >= 2
        let goal2 = Goal::new(
            "three_x_le_5_and_ge_2",
            vec![
                C::le(E::mul(3, E::var("x")), E::konst(5)),
                C::le(E::konst(2), E::var("x")),
            ],
        );
        assert_discharged(&goal2, FastDischargeKind::IntervalEmpty);

        // 2x >= 3 (cuts to x >= 2) && x <= 1
        let goal3 = Goal::new(
            "two_x_ge_3_and_le_1",
            vec![
                C::le(E::konst(3), E::mul(2, E::var("x"))),
                C::le(E::var("x"), E::konst(1)),
            ],
        );
        assert_discharged(&goal3, FastDischargeKind::IntervalEmpty);
    }

    #[test]
    fn handles_empty_goal_and_unexpanded_flag_gracefully() {
        let empty = Goal::new("empty", vec![]);
        assert_eq!(try_fast_discharge_goal(&empty), FastDomainResult::not_discharged());

        let flagged = Goal::new("flagged", vec![C::flag("unexpanded")]);
        assert_eq!(try_fast_discharge_goal(&flagged), FastDomainResult::not_discharged());

        // Parallel difference edges: looser edge first, tighter edge second -> still finds cycle!
        let parallel = Goal::new(
            "parallel_edges",
            vec![
                C::le(E::var("x"), E::add(E::var("y"), E::konst(10))),
                C::lt(E::var("x"), E::var("y")),
                C::le(E::var("y"), E::var("x")),
            ],
        );
        assert_discharged(&parallel, FastDischargeKind::DifferenceCycle);
    }

    #[test]
    fn discharges_three_node_negative_difference_cycle() {
        // x <= y - 1 (x + 1 <= y), y <= z - 1 (y + 1 <= z), z <= x - 1 (z + 1 <= x)
        let goal = Goal::new(
            "diff_cycle_3",
            vec![
                C::lt(E::var("x"), E::var("y")),
                C::lt(E::var("y"), E::var("z")),
                C::lt(E::var("z"), E::var("x")),
            ],
        );
        assert_discharged(&goal, FastDischargeKind::DifferenceCycle);

        // Scaled difference cycle: 2x < 2y (2x - 2y + 1 <= 0 -> cuts to x - y + 1 <= 0) && y <= x
        let scaled = Goal::new(
            "scaled_diff_cycle",
            vec![
                C::lt(E::mul(2, E::var("x")), E::mul(2, E::var("y"))),
                C::le(E::var("y"), E::var("x")),
            ],
        );
        assert_discharged(&scaled, FastDischargeKind::DifferenceCycle);
    }

    #[test]
    fn discharges_interval_plus_difference_chains() {
        // 0 <= i, i < n, n <= len, i >= len
        let bounds_chain = Goal::new(
            "bounds_chain",
            vec![
                C::le(E::konst(0), E::var("i")),
                C::lt(E::var("i"), E::var("n")),
                C::le(E::var("n"), E::var("len")),
                C::le(E::var("len"), E::var("i")),
            ],
        );
        assert_discharged(&bounds_chain, FastDischargeKind::DifferenceCycle);

        // Explicit lo(x) + d > hi(y) contradiction through ZERO:
        // x >= 10, x + 5 <= y, y <= 14
        let lo_hi_chain = Goal::new(
            "lo_plus_d_gt_hi",
            vec![
                C::le(E::konst(10), E::var("x")),
                C::le(E::add(E::var("x"), E::konst(5)), E::var("y")),
                C::le(E::var("y"), E::konst(14)),
            ],
        );
        assert_discharged(&lo_hi_chain, FastDischargeKind::DifferenceCycle);

        // Multi-hop transitive interval + diff chain: x >= 10, x + 3 <= y, y + 4 <= z, z <= 16
        let multi_hop = Goal::new(
            "multi_hop_lo_hi",
            vec![
                C::le(E::konst(10), E::var("x")),
                C::le(E::add(E::var("x"), E::konst(3)), E::var("y")),
                C::le(E::add(E::var("y"), E::konst(4)), E::var("z")),
                C::le(E::var("z"), E::konst(16)),
            ],
        );
        assert_discharged(&multi_hop, FastDischargeKind::DifferenceCycle);

        // Naturality (x >= 0) + difference (x + 3 <= y) + upper bound (y <= 2)
        let nat_diff = Goal::new(
            "nat_plus_diff_upper",
            vec![
                C::le(E::add(E::var("x"), E::konst(3)), E::var("y")),
                C::le(E::var("y"), E::konst(2)),
            ],
        );
        assert_discharged(&nat_diff, FastDischargeKind::DifferenceCycle);
    }

    #[test]
    fn discharges_multi_var_row_with_intervals_and_transitive_bounds() {
        // Direct multi-var interval refutation: x >= 5, y >= 6, x + y <= 10
        let direct_multi = Goal::new(
            "sum_interval_contra",
            vec![
                C::le(E::konst(5), E::var("x")),
                C::le(E::konst(6), E::var("y")),
                C::le(E::add(E::var("x"), E::var("y")), E::konst(10)),
            ],
        );
        assert_discharged(&direct_multi, FastDischargeKind::IntervalEmpty);

        // Transitive difference-bound + multi-var row: x >= 5, x + 2 <= y, x + y <= 11 (implies y >= 7 => x + y >= 12)
        let trans_multi = Goal::new(
            "trans_sum_contra",
            vec![
                C::le(E::konst(5), E::var("x")),
                C::le(E::add(E::var("x"), E::konst(2)), E::var("y")),
                C::le(E::add(E::var("x"), E::var("y")), E::konst(11)),
            ],
        );
        assert_discharged(&trans_multi, FastDischargeKind::DifferenceCycle);
    }

    #[test]
    fn satisfiable_goal_returns_not_discharged_and_fast_prover_handles_fallback() {
        let sat_goal = Goal::new(
            "sat_chain",
            vec![
                C::le(E::var("x"), E::var("y")),
                C::le(E::var("y"), E::var("z")),
                C::le(E::var("z"), E::konst(10)),
            ],
        );
        let res = try_fast_discharge_goal(&sat_goal);
        assert!(!res.solved);
        assert!(!res.checked);
        assert_eq!(res.kind, FastDischargeKind::NotDischarged);
        assert!(res.tree.is_none());

        let v_sat = prove_qf_goal_fast(&sat_goal);
        assert!(!v_sat.proven);
        assert!(!v_sat.checked);
        assert_eq!(v_sat.stuck.as_deref(), Some("sat"));

        // Disjunctive goal requiring Tree::Split: fast pre-pass returns NotDischarged,
        // `prove_qf_goal_fast` falls back and proves it!
        let split_goal = Goal::new(
            "needs_split",
            vec![
                C::or(vec![
                    C::lt(E::var("x"), E::konst(5)),
                    C::lt(E::var("x"), E::konst(3)),
                ]),
                C::le(E::konst(10), E::var("x")),
            ],
        );
        let fast_split = try_fast_discharge_goal(&split_goal);
        assert_eq!(fast_split.kind, FastDischargeKind::NotDischarged);
        let v_split = prove_qf_goal_fast(&split_goal);
        assert!(v_split.proven && v_split.checked);

        // Fast-discharged goal through `prove_qf_goal_fast` includes verified tree in `proof`
        let fast_goal = Goal::new(
            "fast_verdict",
            vec![
                C::lt(E::var("i"), E::var("n")),
                C::le(E::var("n"), E::var("i")),
            ],
        );
        let v_fast = prove_qf_goal_fast(&fast_goal);
        assert!(v_fast.proven && v_fast.checked);
        let proof = v_fast.proof.expect("fast verdict carries LawsProof with Tree");
        let tree = proof.trees.get("fast_verdict").expect("tree keyed by goal name");
        assert!(check(&fast_goal, tree));
    }

    #[test]
    fn determinism_across_repeated_runs() {
        let goal = Goal::new(
            "det_cycle",
            vec![
                C::le(E::konst(0), E::var("a")),
                C::lt(E::var("a"), E::var("b")),
                C::lt(E::var("b"), E::var("c")),
                C::le(E::var("c"), E::var("a")),
            ],
        );
        let first = try_fast_discharge_goal(&goal);
        assert!(first.solved && first.checked);
        for _ in 0..10 {
            assert_eq!(try_fast_discharge_goal(&goal), first);
        }
    }
}

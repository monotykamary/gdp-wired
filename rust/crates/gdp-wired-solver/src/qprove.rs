//! Rational goal tree prover (`grow_q`) and rational step-machine prover (`prove_q_machine`),
//! producing `Tree` certificates verified by the trusted rational kernel
//! (`gdp_wired_kernel::check_q_tree` / `check_q_machine`: rational Farkas refutation, no cuts, strict rows).
//!
//! 1:1 Rust port of `kernel/qprove.ts` and `core/rationals.ts`'s `proveQMachine`.

use crate::simplex::{Simplex, SimplexVerdict};
use crate::solver::{SolverVerdict, solve};
use gdp_wired_ir::{
    BigRat, Constraint, Lin, QC, QE, QGoal, QLaw, QMachine, QTreePair, Step, Tree, WorkBudget,
};
use gdp_wired_kernel::{
    Path, PathAtom, QRow, check_q_machine, check_q_tree, q_dec, q_dif, q_lin, q_linear,
    q_obligations, q_occurs_c, q_truth, try_q_leaf_rows,
};
use indexmap::IndexMap;
use serde::{Deserialize, Serialize};
use std::collections::HashSet;

/// Default maximum tree nodes explored by [`grow_q`].
pub const DEFAULT_MAX_Q_NODES: usize = 100_000;

/// Outcome of [`grow_q`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum QProveResult {
    Proven {
        tree: Tree,
        nodes: usize,
    },
    Sat {
        witness: IndexMap<String, BigRat>,
        path: Vec<(Lin, bool)>,
    },
    Unknown {
        why: String,
        nodes: usize,
    },
}

/// Outcome of [`prove_q_machine`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct QMachineResult {
    pub proven: bool,
    pub checked: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub goal: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub stuck: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub witness: Option<IndexMap<String, BigRat>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub why: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub trees: Option<IndexMap<String, QTreePair>>,
}

/// Verifies a rational proof tree certificate via the trusted kernel (`gdp_wired_kernel::check_q_tree`).
pub fn verify_q_tree(goal: &QGoal, tree: &Tree) -> bool {
    check_q_tree(goal, tree)
}

/// Verifies rational machine law certificates via the trusted kernel (`gdp_wired_kernel::check_q_machine`).
pub fn verify_q_machine(
    m: &QMachine,
    laws: &[QLaw],
    trees: &IndexMap<String, QTreePair>,
) -> bool {
    check_q_machine(m, laws, trees)
}

// -------------------------------------------------------------------------------------------------
// Open-atom discovery (`open_q`, 1:1 port of `kernel/qprove.ts`)
// -------------------------------------------------------------------------------------------------

fn push_open(row: &QRow, path: &Path, out: &mut Vec<Lin>) {
    if q_dec(path, row).is_none() {
        if let Some(lin) = q_lin(row) {
            out.push(lin);
        }
    }
}

fn open_e(e: &QE, path: &Path, out: &mut Vec<Lin>) {
    match e {
        QE::Var { .. } | QE::Const { .. } => {}
        QE::Mul { a, .. } => open_e(a, path, out),
        QE::Add { a, b } | QE::Sub { a, b } => {
            open_e(a, path, out);
            open_e(b, path, out);
        }
        QE::Min { a, b } | QE::Max { a, b } => {
            open_e(a, path, out);
            open_e(b, path, out);
            if let (Some(la), Some(lb)) = (q_linear(a, path), q_linear(b, path)) {
                push_open(&q_dif(&la, &lb), path, out);
            }
        }
        QE::If { c, then, els } => match q_truth(c, path) {
            None => open_c(c, path, out),
            Some(true) => open_e(then, path, out),
            Some(false) => open_e(els, path, out),
        },
    }
}

fn open_c(c: &QC, path: &Path, out: &mut Vec<Lin>) {
    match c {
        QC::Not { x } => open_c(x, path, out),
        QC::And { a, b } | QC::Or { a, b } => {
            open_c(a, path, out);
            open_c(b, path, out);
        }
        QC::Le { a, b } => {
            open_e(a, path, out);
            open_e(b, path, out);
            if let (Some(la), Some(lb)) = (q_linear(a, path), q_linear(b, path)) {
                push_open(&q_dif(&la, &lb), path, out);
            }
        }
        QC::Lt { a, b } => {
            open_e(a, path, out);
            open_e(b, path, out);
            if let (Some(la), Some(lb)) = (q_linear(a, path), q_linear(b, path)) {
                push_open(&q_dif(&lb, &la), path, out);
            }
        }
        QC::Eq { a, b } => {
            open_e(a, path, out);
            open_e(b, path, out);
            if let (Some(la), Some(lb)) = (q_linear(a, path), q_linear(b, path)) {
                push_open(&q_dif(&la, &lb), path, out);
                push_open(&q_dif(&lb, &la), path, out);
            }
        }
    }
}

fn open_h(c: &QC, path: &Path, out: &mut Vec<Lin>, pos: bool) {
    match c {
        QC::Not { x } => open_h(x, path, out, !pos),
        QC::And { a, b } => {
            if pos {
                open_h(a, path, out, true);
                open_h(b, path, out, true);
            } else if q_truth(a, path) == Some(true) {
                open_h(b, path, out, false);
            } else if q_truth(b, path) == Some(true) {
                open_h(a, path, out, false);
            } else {
                open_c(a, path, out);
                open_c(b, path, out);
            }
        }
        QC::Or { a, b } => {
            if !pos {
                open_h(a, path, out, false);
                open_h(b, path, out, false);
            } else if q_truth(a, path) == Some(false) {
                open_h(b, path, out, true);
            } else if q_truth(b, path) == Some(false) {
                open_h(a, path, out, true);
            } else {
                open_c(a, path, out);
                open_c(b, path, out);
            }
        }
        QC::Le { a, b } | QC::Lt { a, b } => {
            if q_linear(a, path).is_none() || q_linear(b, path).is_none() {
                open_e(a, path, out);
                open_e(b, path, out);
            }
        }
        QC::Eq { a, b } => {
            let (Some(la), Some(lb)) = (q_linear(a, path), q_linear(b, path)) else {
                open_e(a, path, out);
                open_e(b, path, out);
                return;
            };
            if !pos {
                let d1 = q_dif(&la, &lb);
                let d2 = q_dif(&lb, &la);
                if q_dec(path, &d1) != Some(true) && q_dec(path, &d2) != Some(true) {
                    push_open(&d1, path, out);
                }
            }
        }
    }
}

/// Returns the deduplicated list of open linear split atoms needed by `goal` under `path`.
pub fn open_q(goal: &QGoal, path: &Path) -> Vec<Lin> {
    let mut raw = Vec::new();
    if let Some((last, init)) = goal.hyps.split_last() {
        open_h(last, path, &mut raw, true);
        for h in init {
            open_h(h, path, &mut raw, true);
        }
    }
    let mut seen = HashSet::new();
    raw.into_iter()
        .filter(|lin| seen.insert(lin.canon()))
        .collect()
}

// -------------------------------------------------------------------------------------------------
// Rational proof-tree search (`grow_q`) and machine prover (`prove_q_machine`)
// -------------------------------------------------------------------------------------------------

enum NodeRefute {
    Steps(Vec<Step>),
    Verdict(SolverVerdict),
    Defer,
}

fn refute_node(
    rows: &[Constraint],
    sx: &mut Simplex,
    whole: bool,
    budget: &mut WorkBudget,
) -> NodeRefute {
    let mut lp = sx.load(rows);
    if matches!(lp, SimplexVerdict::Sat) {
        lp = sx.check(5_000);
    }
    if let SimplexVerdict::Conflict { rows: mut support } = lp {
        support.sort_unstable();
        support.dedup();
        let sub: Vec<Constraint> = support.iter().map(|&i| rows[i].clone()).collect();
        if let SolverVerdict::Refuted { steps } = solve(&sub, false, budget) {
            let remapped = steps
                .into_iter()
                .map(|s| match s {
                    Step::Input { index } => Step::Input {
                        index: support[index],
                    },
                    other => other,
                })
                .collect();
            return NodeRefute::Steps(remapped);
        }
    } else if !whole && matches!(lp, SimplexVerdict::Sat) {
        return NodeRefute::Defer;
    }

    match solve(rows, false, budget) {
        SolverVerdict::Refuted { steps } => NodeRefute::Steps(steps),
        other => NodeRefute::Verdict(other),
    }
}

/// Grows a rational proof tree for `goal`, using incremental Simplex over `ℚ` + exact rational FM (no cuts).
pub fn grow_q(goal: &QGoal, budget: &mut WorkBudget) -> QProveResult {
    grow_q_with_max_nodes(goal, DEFAULT_MAX_Q_NODES, budget)
}

/// Same as [`grow_q`], with an explicit node cap.
pub fn grow_q_with_max_nodes(
    goal: &QGoal,
    max_nodes: usize,
    budget: &mut WorkBudget,
) -> QProveResult {
    let mut nodes = 0usize;
    let mut sx = Simplex::new(false);
    let path = Path::new();
    grow_q_rec(goal, &path, max_nodes, &mut nodes, &mut sx, budget)
}

fn grow_q_rec(
    goal: &QGoal,
    path: &Path,
    max_nodes: usize,
    nodes: &mut usize,
    sx: &mut Simplex,
    budget: &mut WorkBudget,
) -> QProveResult {
    *nodes += 1;
    if *nodes > max_nodes {
        return QProveResult::Unknown {
            why: "nodes".to_string(),
            nodes: *nodes,
        };
    }
    let rows = match try_q_leaf_rows(goal, path) {
        Ok(r) => r,
        Err(why) => {
            return QProveResult::Unknown {
                why,
                nodes: *nodes,
            };
        }
    };
    if !budget.charge(1 + rows.len() as u64) {
        return QProveResult::Unknown {
            why: "budget".to_string(),
            nodes: *nodes,
        };
    }
    let open = open_q(goal, path);
    let r = refute_node(&rows, sx, open.is_empty(), budget);
    match r {
        NodeRefute::Steps(steps) => {
            return QProveResult::Proven {
                tree: Tree::Leaf {
                    leaf: steps,
                    squares: None,
                    products: None,
                },
                nodes: *nodes,
            };
        }
        NodeRefute::Verdict(verdict) if open.is_empty() => {
            if let SolverVerdict::Sat {
                rational: Some(rat),
                ..
            } = verdict
            {
                let path_vec = path.values().map(|a| (a.lin.clone(), a.holds)).collect();
                return QProveResult::Sat {
                    witness: rat,
                    path: path_vec,
                };
            }
            return QProveResult::Unknown {
                why: if budget.exhausted() {
                    "budget".to_string()
                } else {
                    "no split".to_string()
                },
                nodes: *nodes,
            };
        }
        NodeRefute::Verdict(_) | NodeRefute::Defer => {}
    }

    if open.is_empty() {
        return QProveResult::Unknown {
            why: "no split".to_string(),
            nodes: *nodes,
        };
    }

    let lin = open[0].clone();
    let key = lin.canon();

    let mut yes_path = path.clone();
    yes_path.insert(
        key.clone(),
        PathAtom {
            lin: lin.clone(),
            holds: true,
        },
    );
    let yes = grow_q_rec(goal, &yes_path, max_nodes, nodes, sx, budget);
    let yes_tree = match yes {
        QProveResult::Proven { tree, .. } => tree,
        other => return other,
    };

    let mut no_path = path.clone();
    no_path.insert(
        key,
        PathAtom {
            lin: lin.clone(),
            holds: false,
        },
    );
    let no = grow_q_rec(goal, &no_path, max_nodes, nodes, sx, budget);
    let no_tree = match no {
        QProveResult::Proven { tree, .. } => tree,
        other => return other,
    };

    QProveResult::Proven {
        tree: Tree::Split {
            split: lin,
            yes: Box::new(yes_tree),
            no: Box::new(no_tree),
        },
        nodes: *nodes,
    }
}

/// Proves a set of laws by induction on rational step machine `m`, returning kernel-checked `Tree` certificates.
pub fn prove_q_machine(
    m: &QMachine,
    laws: &[QLaw],
    budget: &mut WorkBudget,
) -> QMachineResult {
    let mut assigned: Vec<String> = m.inputs.clone();
    assigned.extend(m.state.keys().cloned());
    assigned.extend(m.step.keys().cloned());
    if let Some(pre) = &m.pre {
        if q_occurs_c(pre, &assigned) {
            return QMachineResult {
                proven: false,
                checked: false,
                goal: None,
                stuck: Some("refused".to_string()),
                witness: None,
                why: Some("precondition mentions input or state".to_string()),
                trees: None,
            };
        }
    }
    for law in laws {
        if q_occurs_c(&law.holds, &m.inputs) {
            return QMachineResult {
                proven: false,
                checked: false,
                goal: Some(law.name.clone()),
                stuck: Some("refused".to_string()),
                witness: None,
                why: Some("law mentions input".to_string()),
                trees: None,
            };
        }
    }

    let mut trees: IndexMap<String, QTreePair> = IndexMap::new();
    for law in laws {
        let goals = q_obligations(m, laws, law);
        let start_tree = match grow_q(&goals.start, budget) {
            QProveResult::Proven { tree, .. } => tree,
            QProveResult::Sat { witness, .. } => {
                return QMachineResult {
                    proven: false,
                    checked: false,
                    goal: Some(goals.start.name),
                    stuck: Some("sat".to_string()),
                    witness: Some(witness),
                    why: None,
                    trees: None,
                };
            }
            QProveResult::Unknown { why, .. } => {
                return QMachineResult {
                    proven: false,
                    checked: false,
                    goal: Some(goals.start.name),
                    stuck: Some("unknown".to_string()),
                    witness: None,
                    why: Some(why),
                    trees: None,
                };
            }
        };
        let step_tree = match grow_q(&goals.step, budget) {
            QProveResult::Proven { tree, .. } => tree,
            QProveResult::Sat { witness, .. } => {
                return QMachineResult {
                    proven: false,
                    checked: false,
                    goal: Some(goals.step.name),
                    stuck: Some("sat".to_string()),
                    witness: Some(witness),
                    why: None,
                    trees: None,
                };
            }
            QProveResult::Unknown { why, .. } => {
                return QMachineResult {
                    proven: false,
                    checked: false,
                    goal: Some(goals.step.name),
                    stuck: Some("unknown".to_string()),
                    witness: None,
                    why: Some(why),
                    trees: None,
                };
            }
        };
        trees.insert(
            law.name.clone(),
            QTreePair {
                start: start_tree,
                step: step_tree,
            },
        );
    }

    let checked = check_q_machine(m, laws, &trees);
    QMachineResult {
        proven: checked,
        checked,
        goal: None,
        stuck: None,
        witness: None,
        why: None,
        trees: Some(trees),
    }
}

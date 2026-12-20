//! k-induction search (untrusted search, kernel-verified via `gdp_wired_kernel::check_k_induction`).

use gdp_wired_ir::{Goal, Instances, KInduction, Law, Machine, StepProof, Tree, Verdict};
use gdp_wired_kernel::{
    Path, check_k_induction, check_laws, k_induction_start, k_induction_steps,
    step_law_obligations,
};
use gdp_wired_solver::{
    CdclOptions, CdclOutcome, ProveOptions, ProveOutcome, grow, grow_cdcl_with_dag, prove_laws,
};
use indexmap::IndexMap;

fn grow_kind_goal(g: &Goal, opts: &mut ProveOptions) -> ProveOutcome {
    if opts.use_cdcl {
        let cdcl_opts = CdclOptions {
            model_only: false,
            record_dag: true,
            ..CdclOptions::default()
        };
        match grow_cdcl_with_dag(g, &Path::new(), &mut opts.budget, &cdcl_opts) {
            CdclOutcome::Proved { tree, .. } => return ProveOutcome::Proved { tree },
            CdclOutcome::Sat { witness, .. } => return ProveOutcome::Sat { witness },
            CdclOutcome::Refuted { .. } | CdclOutcome::Unknown { .. } => {}
        }
    }
    grow(g, opts)
}

/// Proves `target` on `m` assuming invariants `laws` by k-induction for `k = 1..=max_k.min(64)`.
///
/// Every `proven == true && checked == true` verdict is strictly verified by
/// `gdp_wired_kernel::check_k_induction`.
pub fn prove_k_induction(
    m: &Machine,
    laws: &[Law],
    target: &Law,
    max_k: usize,
    opts: &mut ProveOptions,
) -> Verdict {
    prove_k_induction_with_k(m, laws, target, max_k, opts).0
}

/// Like `prove_k_induction`, also returning the smallest `k` that succeeded.
pub fn prove_k_induction_with_k(
    m: &Machine,
    laws: &[Law],
    target: &Law,
    max_k: usize,
    opts: &mut ProveOptions,
) -> (Verdict, Option<usize>) {
    let limit = max_k.min(64);
    if limit == 0 {
        return (
            Verdict::failed(
                Some(target.name.clone()),
                "refused",
                Some("k-induction requires max_k >= 1".into()),
                None,
            ),
            None,
        );
    }

    // Validate k-induction shape early
    if let Err(e) = k_induction_steps(
        m,
        &KInduction {
            law: target.clone(),
            k: 1,
        },
    ) {
        return (
            Verdict::failed(Some(target.name.clone()), "refused", Some(e), None),
            None,
        );
    }

    // Prove assumed laws once
    let base_v = prove_laws(m, laws, opts);
    if !base_v.proven || !base_v.checked {
        return (base_v, None);
    }
    let Some(base_proof) = base_v.proof else {
        return (
            Verdict::failed(
                Some(target.name.clone()),
                "unknown",
                Some("k-induction requires a safe-int LawsProof for assumed laws".into()),
                None,
            ),
            None,
        );
    };
    if !check_laws(m, laws, &base_proof) {
        return (
            Verdict::failed(
                Some(target.name.clone()),
                "unknown",
                Some("assumed laws failed check_laws".into()),
                None,
            ),
            None,
        );
    }

    // Prove start goal once
    let empty_inst = Instances::new();
    let start_goal = match k_induction_start(
        m,
        &KInduction {
            law: target.clone(),
            k: 1,
        },
        &empty_inst,
    ) {
        Ok(g) => g,
        Err(e) => {
            return (
                Verdict::failed(Some(target.name.clone()), "refused", Some(e), None),
                None,
            );
        }
    };

    let mut base_trees: IndexMap<String, Tree> = IndexMap::new();
    match grow_kind_goal(&start_goal, opts) {
        ProveOutcome::Proved { tree } => {
            base_trees.insert(start_goal.name, tree);
        }
        ProveOutcome::Sat { witness } => {
            return (
                Verdict::failed(
                    Some(start_goal.name),
                    "sat",
                    Some("k-induction target fails at start".into()),
                    Some(witness),
                ),
                None,
            );
        }
        ProveOutcome::Unknown { why } => {
            return (
                Verdict::failed(Some(start_goal.name), "unknown", Some(why), None),
                None,
            );
        }
    }

    let mut last_witness = None;
    let mut last_goal = Some(target.name.clone());

    for k in 1..=limit {
        let kl = KInduction {
            law: target.clone(),
            k,
        };
        let steps = match k_induction_steps(m, &kl) {
            Ok(s) => s,
            Err(e) => {
                return (
                    Verdict::failed(Some(target.name.clone()), "refused", Some(e), None),
                    None,
                );
            }
        };

        // Ensure all base cases 1..k-1 are proven (cached across k)
        for base_sl in &steps[..steps.len() - 1] {
            let mut gs = match step_law_obligations(m, laws, &empty_inst, base_sl) {
                Ok(gs) => gs,
                Err(e) => {
                    return (
                        Verdict::failed(Some(base_sl.name.clone()), "refused", Some(e), None),
                        None,
                    );
                }
            };
            let bg = gs.remove(0);
            if base_trees.contains_key(&bg.name) {
                continue;
            }
            match grow_kind_goal(&bg, opts) {
                ProveOutcome::Proved { tree } => {
                    base_trees.insert(bg.name, tree);
                }
                ProveOutcome::Sat { witness } => {
                    return (
                        Verdict::failed(
                            Some(bg.name),
                            "sat",
                            Some(format!(
                                "target violated from start at depth {}",
                                base_sl.steps.unwrap_or(1)
                            )),
                            Some(witness),
                        ),
                        None,
                    );
                }
                ProveOutcome::Unknown { why } => {
                    return (
                        Verdict::failed(Some(bg.name), "unknown", Some(why), None),
                        None,
                    );
                }
            }
        }

        // Check k-step inductive obligation
        let k_step_sl = steps.last().unwrap();
        let mut gs = match step_law_obligations(m, laws, &empty_inst, k_step_sl) {
            Ok(gs) => gs,
            Err(e) => {
                return (
                    Verdict::failed(Some(k_step_sl.name.clone()), "refused", Some(e), None),
                    None,
                );
            }
        };
        let kg = gs.remove(0);
        last_goal = Some(kg.name.clone());

        // Fast SAT check via model-only CDCL before building full proof tree
        if opts.use_cdcl {
            let fast_opts = CdclOptions {
                model_only: true,
                record_dag: false,
                ..CdclOptions::default()
            };
            match grow_cdcl_with_dag(&kg, &Path::new(), &mut opts.budget, &fast_opts) {
                CdclOutcome::Sat { witness, .. } => {
                    last_witness = Some(witness);
                    continue;
                }
                CdclOutcome::Unknown { .. } if opts.budget.exhausted() => {
                    return (
                        Verdict::failed(Some(kg.name), "unknown", Some("budget exhausted".into()), None),
                        None,
                    );
                }
                _ => {}
            }
        }

        match grow_kind_goal(&kg, opts) {
            ProveOutcome::Proved { tree } => {
                let mut all_trees = base_trees.clone();
                all_trees.insert(kg.name.clone(), tree);
                let step_proof = StepProof {
                    laws: base_proof.clone(),
                    instances: Instances::new(),
                    per_step: None,
                    trees: all_trees,
                };
                if check_k_induction(m, laws, &kl, &step_proof) {
                    let mut v = Verdict::proven_checked(Some(base_proof));
                    v.step_proof = Some(step_proof);
                    return (v, Some(k));
                }
                return (
                    Verdict::failed(
                        Some(kg.name),
                        "unknown",
                        Some("k-induction proof failed gdp_wired_kernel::check_k_induction".into()),
                        None,
                    ),
                    None,
                );
            }
            ProveOutcome::Sat { witness } => {
                last_witness = Some(witness);
            }
            ProveOutcome::Unknown { why } => {
                if opts.budget.exhausted() {
                    return (
                        Verdict::failed(Some(kg.name), "unknown", Some(why), None),
                        None,
                    );
                }
            }
        }
    }

    (
        Verdict::failed(
            last_goal,
            if last_witness.is_some() { "sat" } else { "unknown" },
            Some(format!("target not k-inductive up to k = {limit}")),
            last_witness,
        ),
        None,
    )
}

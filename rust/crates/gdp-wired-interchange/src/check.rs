//! Standalone certificate checker (1:1 Rust port of `interchange/check.ts`).
//!
//! Reads a JSON document with [`from_interchange`], guards reading fidelity with the `resolved` +
//! `same_json` round-trip check, and hands the certificate to `gdp_wired_kernel`'s exact trusted
//! entry points. Never panics on malformed or adversarial inputs.

use crate::format::{
    Certificate, GoalCert, QGoalCert, from_interchange, resolved, same_json, to_interchange,
};
use gdp_wired_ir::{Cyclic, Goal, Instances, Law, Machine, StepLaw, StepProof, Tree};
use gdp_wired_kernel::{
    check, check_dag_goal, check_k_induction, check_laws, check_q_machine, check_q_tree,
    check_recur, check_step_laws, descent_goal, fold_obligations, k_induction_start,
    k_induction_steps, liveness_parts, loop_obligations, main_goal, obligations, premise_goal,
    progress_obligations, q_obligations, recur_goal, refuse_cyclic, step_law_obligations,
};
use indexmap::IndexMap;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::panic::{AssertUnwindSafe, catch_unwind};

/// Verdict on a single claim (a law, step law, node, goal, or termination obligation).
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Claim {
    pub name: String,
    pub accepted: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub why: Option<String>,
}

/// Complete report for an interchange document.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Report {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub kind: Option<String>,
    pub accepted: bool,
    pub claims: Vec<Claim>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub malformed: Option<String>,
}

/// The trusted kernel entry point that decides each certificate kind (matches `interchange/check.ts`
/// and `docs/interchange.md`).
pub fn decided_by(kind: &str) -> &'static str {
    match kind {
        "goals" => "kernel.ts check",
        "dagGoals" => "dag-cert.ts checkDagGoal",
        "qgoals" => "kernel.ts checkQTree",
        "laws" => "kernel.ts checkLaws",
        "stepLaws" => "kernel.ts checkStepLaws",
        "kInduction" => "kernel.ts checkKInduction",
        "progress" => "kernel.ts checkLaws, progressObligations",
        "liveness" => "kernel.ts livenessParts, checkStepLaws",
        "loop" => "kernel.ts loopObligations",
        "recur" => "kernel.ts checkRecur",
        "fold" => "kernel.ts foldObligations",
        "cyclic" => "cyclic.ts refuseCyclic",
        "qmachine" => "kernel.ts checkQMachine",
        "termination" => "cyclic.ts refuseCyclic",
        _ => "the kernel",
    }
}

fn panic_message(payload: Box<dyn std::any::Any + Send>) -> String {
    if let Some(s) = payload.downcast_ref::<&str>() {
        (*s).to_string()
    } else if let Some(s) = payload.downcast_ref::<String>() {
        s.clone()
    } else {
        "kernel error".to_string()
    }
}

struct Attempt {
    ok: bool,
    why: Option<String>,
}

fn attempt_bool<F: FnOnce() -> Result<bool, String>>(f: F) -> Attempt {
    match catch_unwind(AssertUnwindSafe(f)) {
        Ok(Ok(ok)) => Attempt { ok, why: None },
        Ok(Err(e)) => Attempt {
            ok: false,
            why: Some(e),
        },
        Err(payload) => Attempt {
            ok: false,
            why: Some(panic_message(payload)),
        },
    }
}

fn tree_ok(g: &Goal, trees: &IndexMap<String, Tree>) -> bool {
    trees.get(&g.name).is_some_and(|t| check(g, t))
}

fn failing<F: FnOnce() -> Result<Vec<Goal>, String>>(
    goals: F,
    trees: &IndexMap<String, Tree>,
) -> Option<String> {
    let gs = match catch_unwind(AssertUnwindSafe(goals)) {
        Ok(Ok(gs)) => gs,
        Ok(Err(e)) => return Some(e),
        Err(payload) => return Some(panic_message(payload)),
    };
    let bad: Vec<String> = gs
        .iter()
        .filter(|g| !tree_ok(g, trees))
        .map(|g| {
            if trees.contains_key(&g.name) {
                format!("{}: its tree doesn't refute it", g.name)
            } else {
                format!("{}: no tree", g.name)
            }
        })
        .collect();
    if bad.is_empty() {
        None
    } else if bad.len() > 3 {
        Some(format!(
            "{}; and {} more",
            bad[..3].join("; "),
            bad.len() - 3
        ))
    } else {
        Some(bad.join("; "))
    }
}

fn all_claims<F: FnOnce() -> Option<String>>(
    names: Vec<String>,
    r: Attempt,
    why: F,
) -> Vec<Claim> {
    let labels = if names.is_empty() {
        vec!["(no claims)".to_string()]
    } else {
        names
    };
    let reason = if r.ok {
        None
    } else {
        Some(r.why.or_else(why).unwrap_or_else(|| "refused".to_string()))
    };
    labels
        .into_iter()
        .map(|name| Claim {
            name,
            accepted: r.ok,
            why: reason.clone(),
        })
        .collect()
}

fn inst_for<'a>(proof: &'a StepProof, name: &str) -> &'a Instances {
    proof
        .per_step
        .as_ref()
        .and_then(|ps| ps.get(name))
        .unwrap_or(&proof.instances)
}

/// Evaluates every claim of a decoded [`Certificate`] using `gdp_wired_kernel`.
pub fn check_certificate(c: &Certificate) -> Vec<Claim> {
    match c {
        Certificate::Goals { goals } => goals
            .iter()
            .map(|g| {
                let r = attempt_bool(|| Ok(check(&g.goal, &g.tree)));
                Claim {
                    name: g.goal.name.clone(),
                    accepted: r.ok,
                    why: if r.ok {
                        None
                    } else {
                        Some(
                            r.why
                                .unwrap_or_else(|| "the tree doesn't refute the goal".to_string()),
                        )
                    },
                }
            })
            .collect(),

        Certificate::DagGoals { goals } => goals
            .iter()
            .map(|g| {
                let r = attempt_bool(|| Ok(check_dag_goal(&g.goal, &g.dag)));
                Claim {
                    name: g.goal.name.clone(),
                    accepted: r.ok,
                    why: if r.ok {
                        None
                    } else {
                        Some(r.why.unwrap_or_else(|| {
                            "the dag certificate doesn't refute the goal".to_string()
                        }))
                    },
                }
            })
            .collect(),

        Certificate::QGoals { goals } => goals
            .iter()
            .map(|g| {
                let r = attempt_bool(|| Ok(check_q_tree(&g.goal, &g.tree)));
                Claim {
                    name: g.goal.name.clone(),
                    accepted: r.ok,
                    why: if r.ok {
                        None
                    } else {
                        Some(
                            r.why
                                .unwrap_or_else(|| "the tree doesn't refute the goal".to_string()),
                        )
                    },
                }
            })
            .collect(),

        Certificate::Laws {
            machine,
            laws,
            proof,
        } => {
            let names = laws.iter().map(|l| l.name.clone()).collect();
            let r = attempt_bool(|| Ok(check_laws(machine, laws, proof)));
            all_claims(names, r, || {
                failing(|| obligations(machine, laws, &proof.instances, None), &proof.trees)
            })
        }

        Certificate::StepLaws {
            machine,
            laws,
            step_laws,
            proof,
        } => {
            let names = laws
                .iter()
                .map(|l| l.name.clone())
                .chain(step_laws.iter().map(|s| s.name.clone()))
                .collect();
            let r = attempt_bool(|| Ok(check_step_laws(machine, laws, step_laws, proof)));
            all_claims(names, r, || {
                let mut merged = proof.laws.trees.clone();
                for (k, v) in &proof.trees {
                    merged.insert(k.clone(), v.clone());
                }
                failing(
                    || {
                        let mut gs = obligations(machine, laws, &proof.laws.instances, None)?;
                        for s in step_laws {
                            gs.extend(step_law_obligations(
                                machine,
                                laws,
                                inst_for(proof, &s.name),
                                s,
                            )?);
                        }
                        Ok(gs)
                    },
                    &merged,
                )
                .or_else(|| {
                    Some("a later step's names read before it (the zone condition)".to_string())
                })
            })
        }

        Certificate::KInduction {
            machine,
            laws,
            k_induction,
            proof,
        } => {
            let names = vec![k_induction.law.name.clone()];
            let r = attempt_bool(|| Ok(check_k_induction(machine, laws, k_induction, proof)));
            all_claims(names, r, || {
                failing(
                    || {
                        let start_name = format!("{} @start", k_induction.law.name);
                        let mut gs = vec![k_induction_start(
                            machine,
                            k_induction,
                            inst_for(proof, &start_name),
                        )?];
                        for s in k_induction_steps(machine, k_induction)? {
                            gs.extend(step_law_obligations(
                                machine,
                                laws,
                                inst_for(proof, &s.name),
                                &s,
                            )?);
                        }
                        Ok(gs)
                    },
                    &proof.trees,
                )
                .or_else(|| {
                    failing(
                        || obligations(machine, laws, &proof.laws.instances, None),
                        &proof.laws.trees,
                    )
                })
            })
        }

        Certificate::Liveness {
            machine,
            laws,
            liveness,
            proof,
            ..
        } => {
            let names = vec![liveness.name.clone()];
            let r = attempt_bool(|| {
                let parts = liveness_parts(machine, liveness)?;
                let mut sls = Vec::with_capacity(2 + parts.helps.len());
                sls.push(parts.stay);
                sls.push(parts.cover);
                sls.extend(parts.helps);
                Ok(check_step_laws(machine, laws, &sls, proof))
            });
            all_claims(names, r, || {
                failing(
                    || {
                        let parts = liveness_parts(machine, liveness)?;
                        let mut gs = Vec::new();
                        for s in std::iter::once(&parts.stay)
                            .chain(std::iter::once(&parts.cover))
                            .chain(parts.helps.iter())
                        {
                            gs.extend(step_law_obligations(
                                machine,
                                laws,
                                inst_for(proof, &s.name),
                                s,
                            )?);
                        }
                        Ok(gs)
                    },
                    &proof.trees,
                )
                .or_else(|| {
                    failing(
                        || obligations(machine, laws, &proof.laws.instances, None),
                        &proof.laws.trees,
                    )
                })
            })
        }

        Certificate::Progress {
            machine,
            laws,
            progress,
            instances,
            trees,
            laws_proof,
        } => {
            let Some(lp) = laws_proof else {
                return vec![Claim {
                    name: progress.name.clone(),
                    accepted: false,
                    why: Some(
                        "the laws it assumes have no proof in this document (lawsProof)"
                            .to_string(),
                    ),
                }];
            };
            let names = vec![progress.name.clone()];
            let r = attempt_bool(|| {
                if !check_laws(machine, laws, lp) {
                    return Ok(false);
                }
                let gs = progress_obligations(machine, laws, instances, progress)?;
                Ok(gs.iter().all(|g| tree_ok(g, trees)))
            });
            all_claims(names, r, || {
                failing(
                    || obligations(machine, laws, &lp.instances, None),
                    &lp.trees,
                )
                .or_else(|| {
                    failing(
                        || progress_obligations(machine, laws, instances, progress),
                        trees,
                    )
                })
            })
        }

        Certificate::Loop {
            loop_def,
            laws,
            rank,
            trees,
        } => {
            let names = std::iter::once(format!("{} halts", loop_def.name))
                .chain(laws.iter().map(|l| l.name.clone()))
                .collect();
            let r = attempt_bool(|| {
                let gs = loop_obligations(loop_def, laws, rank.as_slice())?;
                Ok(gs.iter().all(|g| tree_ok(g, trees)))
            });
            all_claims(names, r, || {
                failing(|| loop_obligations(loop_def, laws, rank.as_slice()), trees)
            })
        }

        Certificate::Fold { fold, laws, trees } => {
            let names = laws.iter().map(|l| l.name.clone()).collect();
            let r = attempt_bool(|| {
                let gs = fold_obligations(fold, laws)?;
                Ok(gs.iter().all(|g| tree_ok(g, trees)))
            });
            all_claims(names, r, || failing(|| fold_obligations(fold, laws), trees))
        }

        Certificate::Recur { loop_def, recur } => {
            let names = vec![format!("{} never ends", loop_def.name)];
            let r = attempt_bool(|| Ok(check_recur(loop_def, recur)));
            all_claims(names, r, || {
                let goal_res = catch_unwind(AssertUnwindSafe(|| {
                    recur_goal(loop_def, &recur.set, &recur.wit)
                }));
                match goal_res {
                    Ok(g) => {
                        let mut ts = IndexMap::new();
                        ts.insert(g.name.clone(), recur.tree.clone());
                        failing(|| Ok(vec![g]), &ts)
                            .or_else(|| Some("the start or the stem".to_string()))
                    }
                    Err(payload) => Some(panic_message(payload)),
                }
            })
        }

        Certificate::Cyclic { cyclic } => {
            let names = cyclic.nodes.iter().map(|n| n.name.clone()).collect();
            let r = attempt_bool(|| Ok(refuse_cyclic(cyclic).is_none()));
            all_claims(names, r, || {
                catch_unwind(AssertUnwindSafe(|| refuse_cyclic(cyclic)))
                    .unwrap_or_else(|payload| Some(panic_message(payload)))
            })
        }

        Certificate::QMachine {
            machine,
            laws,
            trees,
        } => {
            let names = laws.iter().map(|l| l.name.clone()).collect();
            let r = attempt_bool(|| Ok(check_q_machine(machine, laws, trees)));
            all_claims(names, r, || None)
        }

        Certificate::Termination { obligations, .. } => obligations
            .iter()
            .map(|o| {
                let r = attempt_bool(|| Ok(refuse_cyclic(&o.cyclic).is_none()));
                let why = if r.ok {
                    None
                } else {
                    Some(
                        r.why
                            .or_else(|| {
                                catch_unwind(AssertUnwindSafe(|| refuse_cyclic(&o.cyclic)))
                                    .unwrap_or_else(|payload| Some(panic_message(payload)))
                            })
                            .unwrap_or_else(|| "refused".to_string()),
                    )
                };
                Claim {
                    name: format!("{}: {}", o.function, o.law),
                    accepted: r.ok,
                    why,
                }
            })
            .collect(),
    }
}

/// Reads an interchange JSON document, runs the `resolved` + `same_json` round-trip fidelity guard,
/// and checks every claim in `gdp_wired_kernel`. Never panics.
pub fn check_document(doc: &Value) -> Report {
    let (cert, version, meta) = match from_interchange(doc) {
        Ok(x) => x,
        Err(e) => {
            return Report {
                kind: None,
                accepted: false,
                claims: Vec::new(),
                malformed: Some(e.0),
            };
        }
    };
    let roundtrip = match to_interchange(&cert, meta) {
        Ok(v) => v,
        Err(e) => {
            return Report {
                kind: None,
                accepted: false,
                claims: Vec::new(),
                malformed: Some(e.0),
            };
        }
    };
    let mut rt_resolved = resolved(&roundtrip);
    if let Some(obj) = rt_resolved.as_object_mut() {
        obj.insert("version".to_string(), Value::String(version));
    }
    let in_resolved = resolved(doc);
    if !same_json(&rt_resolved, &in_resolved) {
        return Report {
            kind: None,
            accepted: false,
            claims: Vec::new(),
            malformed: Some(
                "read back, the document is not the same (a field the format drops, or a value it changes)"
                    .to_string(),
            ),
        };
    }
    let claims = check_certificate(&cert);
    let accepted = claims.iter().all(|c| c.accepted);
    Report {
        kind: Some(cert.kind().to_string()),
        accepted,
        claims,
        malformed: None,
    }
}

fn pick_goals(goals: Vec<Goal>, trees: &IndexMap<String, Tree>) -> Vec<GoalCert> {
    goals
        .into_iter()
        .filter_map(|goal| {
            trees.get(&goal.name).cloned().map(|tree| GoalCert {
                goal,
                tree,
            })
        })
        .collect()
}

fn cyclic_goals(p: &Cyclic) -> Result<Vec<GoalCert>, String> {
    catch_unwind(AssertUnwindSafe(|| {
        let mut out = Vec::new();
        for n in &p.nodes {
            out.push(GoalCert {
                goal: main_goal(&p.facts, &p.nodes, n),
                tree: n.main.clone(),
            });
            for u in &n.uses {
                if let Some(m) = p.nodes.get(u.node) {
                    for (i, h) in m.hyps.iter().enumerate() {
                        if let Some(t) = u.premises.get(i) {
                            out.push(GoalCert {
                                goal: premise_goal(&p.facts, n, u, h, i),
                                tree: t.clone(),
                            });
                        }
                    }
                    if m.rank.len() == n.rank.len() {
                        out.push(GoalCert {
                            goal: descent_goal(&p.facts, n, u, m),
                            tree: u.descent.clone(),
                        });
                    }
                }
            }
        }
        out
    }))
    .map_err(panic_message)
}

fn step_goals(
    machine: &Machine,
    laws: &[Law],
    proof: &StepProof,
    sls: &[StepLaw],
) -> Result<Vec<GoalCert>, String> {
    let mut out = pick_goals(
        obligations(machine, laws, &proof.laws.instances, None)?,
        &proof.laws.trees,
    );
    let mut step_gs = Vec::new();
    for s in sls {
        step_gs.extend(step_law_obligations(
            machine,
            laws,
            inst_for(proof, &s.name),
            s,
        )?);
    }
    out.extend(pick_goals(step_gs, &proof.trees));
    Ok(out)
}

/// Fallible version of [`goals_of`]: extracts every kernel goal paired with its proof tree as a
/// `goals` or `qgoals` certificate (matching `interchange/check.ts`'s `goalsOf`).
pub fn try_goals_of(c: &Certificate) -> Result<Certificate, String> {
    match c {
        Certificate::Goals { .. } | Certificate::DagGoals { .. } | Certificate::QGoals { .. } => {
            Ok(c.clone())
        }

        Certificate::QMachine {
            machine,
            laws,
            trees,
        } => {
            let mut goals = Vec::new();
            for l in laws {
                if let Some(t) = trees.get(&l.name) {
                    let g = q_obligations(machine, laws, l);
                    goals.push(QGoalCert {
                        goal: g.start,
                        tree: t.start.clone(),
                    });
                    goals.push(QGoalCert {
                        goal: g.step,
                        tree: t.step.clone(),
                    });
                }
            }
            Ok(Certificate::QGoals { goals })
        }

        Certificate::Laws {
            machine,
            laws,
            proof,
        } => Ok(Certificate::Goals {
            goals: pick_goals(obligations(machine, laws, &proof.instances, None)?, &proof.trees),
        }),

        Certificate::StepLaws {
            machine,
            laws,
            step_laws,
            proof,
        } => Ok(Certificate::Goals {
            goals: step_goals(machine, laws, proof, step_laws)?,
        }),

        Certificate::Liveness {
            machine,
            laws,
            liveness,
            proof,
            ..
        } => {
            let parts = liveness_parts(machine, liveness)?;
            let mut sls = Vec::with_capacity(2 + parts.helps.len());
            sls.push(parts.stay);
            sls.push(parts.cover);
            sls.extend(parts.helps);
            Ok(Certificate::Goals {
                goals: step_goals(machine, laws, proof, &sls)?,
            })
        }

        Certificate::KInduction {
            machine,
            laws,
            k_induction,
            proof,
        } => {
            let start_name = format!("{} @start", k_induction.law.name);
            let start = k_induction_start(machine, k_induction, inst_for(proof, &start_name))?;
            let mut goals = pick_goals(vec![start], &proof.trees);
            let sls = k_induction_steps(machine, k_induction)?;
            goals.extend(step_goals(machine, laws, proof, &sls)?);
            Ok(Certificate::Goals { goals })
        }

        Certificate::Progress {
            machine,
            laws,
            progress,
            instances,
            trees,
            laws_proof,
        } => {
            let mut goals = Vec::new();
            if let Some(lp) = laws_proof {
                goals.extend(pick_goals(
                    obligations(machine, laws, &lp.instances, None)?,
                    &lp.trees,
                ));
            }
            goals.extend(pick_goals(
                progress_obligations(machine, laws, instances, progress)?,
                trees,
            ));
            Ok(Certificate::Goals { goals })
        }

        Certificate::Loop {
            loop_def,
            laws,
            rank,
            trees,
        } => Ok(Certificate::Goals {
            goals: pick_goals(loop_obligations(loop_def, laws, rank.as_slice())?, trees),
        }),

        Certificate::Fold { fold, laws, trees } => Ok(Certificate::Goals {
            goals: pick_goals(fold_obligations(fold, laws)?, trees),
        }),

        Certificate::Recur { loop_def, recur } => {
            let g = catch_unwind(AssertUnwindSafe(|| {
                recur_goal(loop_def, &recur.set, &recur.wit)
            }))
            .map_err(panic_message)?;
            Ok(Certificate::Goals {
                goals: vec![GoalCert {
                    goal: g,
                    tree: recur.tree.clone(),
                }],
            })
        }

        Certificate::Cyclic { cyclic } => Ok(Certificate::Goals {
            goals: cyclic_goals(cyclic)?,
        }),

        Certificate::Termination { obligations, .. } => {
            let mut goals = Vec::new();
            for o in obligations {
                goals.extend(cyclic_goals(&o.cyclic)?);
            }
            Ok(Certificate::Goals { goals })
        }
    }
}

/// Extracts every goal and proof tree of `c` as a `goals` (or `qgoals`) certificate, matching
/// `interchange/check.ts`'s `goalsOf`.
pub fn goals_of(c: &Certificate) -> Certificate {
    try_goals_of(c).unwrap_or_else(|_| match c {
        Certificate::QMachine { .. } | Certificate::QGoals { .. } => {
            Certificate::QGoals { goals: Vec::new() }
        }
        Certificate::DagGoals { .. } => Certificate::DagGoals { goals: Vec::new() },
        _ => Certificate::Goals { goals: Vec::new() },
    })
}

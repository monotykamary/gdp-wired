//! Closed-loop Counterexample-Guided Heuristic Learning (CEGHL) in native Rust.
//!
//! Demonstrates `gdp-wired` acting as a millisecond safety/invariant oracle in Rust:
//!   - Builds a parametric thermal + concurrency interlock controller (`RuleBuilder`)
//!   - Queries `gdp_wired_discover::prove_with_inference` + `gdp_wired_kernel::check_laws`
//!   - On failure, extracts a minimized counterexample via `find_bounded_run` + `minimize_run`,
//!     confirmed by the reference evaluator (`eval_law`, `step_state`)
//!   - Repairs the compact zero-NN heuristic policy, optimizes throughput while staying
//!     kernel-proven, and executes the winning controller as a fail-closed Rust runtime shield.
//!
//! Run:
//!   cd rust && cargo run -p gdp-wired --example verified_hl

use gdp_wired::discover::{
    BmcOptions, ProveOptions, find_bounded_run, minimize_run, prove_laws,
};
use gdp_wired::ir::{
    Counterexample, Env, Law, Machine, Request, RuleBuilder, allowed, eval_law, init_state,
    step_state, when,
};
use gdp_wired::kernel::check_laws;

const HEAT_PER_JOB: u64 = 3;
const MAX_BATCH: u64 = 4;

#[derive(Clone, Debug)]
struct ControllerPolicy {
    name: String,
    capacity_guard: bool,
    capacity_margin: u64,
    thermal_guard: bool,
    thermal_per_job: u64,
    thermal_reserve: u64,
    account_shed_on_deny: bool,
}

fn build_interlock(policy: &ControllerPolicy) -> (Machine, Vec<Law>) {
    let mut r = RuleBuilder::new(&policy.name);
    let capacity = r.param("capacity");
    let max_temp = r.param("max_temp");
    let cool_step = r.param("cool_step");
    r.pre(
        capacity
            .at_least(MAX_BATCH)
            .and(max_temp.at_least(12))
            .and(cool_step.at_least(1))
            .and(cool_step.at_most(&max_temp)),
    );

    let op = r.input("op"); // 0 = admit, 1 = complete, 2 = cool
    let batch = r.input("batch");
    r.assume(
        op.at_most(2)
            .and(batch.at_least(1))
            .and(batch.at_most(MAX_BATCH)),
    );

    let inflight = r.state("inflight", 0);
    let temp = r.state("temp", 0);
    let arrivals = r.state("arrivals", 0);
    let completed = r.state("completed", 0);
    let shed = r.state("shed", 0);

    let cap_ok = if policy.capacity_guard {
        (inflight.clone() + batch.clone() + policy.capacity_margin).at_most(&capacity)
    } else {
        batch.at_least(0)
    };
    let heat_est = if policy.thermal_per_job == 0 {
        temp.clone() + policy.thermal_reserve
    } else {
        temp.clone() + batch.clone().times(policy.thermal_per_job) + policy.thermal_reserve
    };
    let therm_ok = if policy.thermal_guard {
        heat_est.at_most(&max_temp)
    } else {
        batch.at_least(0)
    };

    let admit_ok = op.eq_to(0).and(cap_ok).and(therm_ok);
    let shed_it = op.eq_to(0).and(admit_ok.clone().not());
    let finish = op.eq_to(1).and(inflight.gt(0));
    let cooling = op.eq_to(2);

    let done = when(batch.at_most(&inflight), batch.clone(), inflight.clone());
    r.set_state(
        &inflight,
        when(
            admit_ok.clone(),
            inflight.clone() + batch.clone(),
            when(finish.clone(), inflight.clone() - done.clone(), inflight.clone()),
        ),
    );
    r.set_state(
        &temp,
        when(
            admit_ok.clone(),
            temp.clone() + batch.clone().times(HEAT_PER_JOB),
            when(cooling, temp.clone() - cool_step, temp.clone()),
        ),
    );
    r.set_state(
        &arrivals,
        when(
            admit_ok.clone().or(shed_it.clone()),
            arrivals.clone() + batch.clone(),
            arrivals.clone(),
        ),
    );
    r.set_state(
        &completed,
        when(finish, completed.clone() + done, completed.clone()),
    );
    let shed_cond = if policy.account_shed_on_deny {
        shed_it
    } else {
        shed_it.and(batch.eq_to(0))
    };
    r.set_state(&shed, when(shed_cond, shed.clone() + batch, shed.clone()));

    let laws = vec![
        r.law("within_capacity", inflight.at_most(&capacity)),
        r.law("no_thermal_runaway", temp.at_most(&max_temp)),
        r.law("request_conservation", (completed + inflight + shed).eq_to(&arrivals)),
    ];
    (r.build(), laws)
}

fn check_policy_kernel(policy: &ControllerPolicy) -> Result<(), (String, usize, u64, u64)> {
    let (m, laws) = build_interlock(policy);
    let mut popts = ProveOptions::default();
    let verdict = prove_laws(&m, &laws, &mut popts);
    if verdict.proven && verdict.checked {
        let ok = verdict
            .proof
            .as_ref()
            .is_none_or(|p| check_laws(&m, &laws, p));
        if ok {
            return Ok(());
        }
    }

    // Extract a minimized concrete counterexample via BMC + delta minimization,
    // skipping laws that already hold inductively so we never search a true law.
    let bmc_opts = BmcOptions {
        max_depth: 3,
        ..BmcOptions::default()
    };
    for law in &laws {
        let mut sopts = ProveOptions::default();
        let single = prove_laws(&m, std::slice::from_ref(law), &mut sopts);
        if single.proven && single.checked {
            continue;
        }
        if let Some(hit) = find_bounded_run(&m, law, &bmc_opts) {
            let cex = Counterexample {
                params: hit.params,
                trace: hit.trace,
                final_state: hit.final_state,
            };
            let mini = minimize_run(&m, law, &cex);
            // Replay minimized trace through the reference evaluator to extract exact step delta.
            let mut st = init_state(&m, &mini.params).expect("valid init state");
            let mut last_temp_delta = 0u64;
            let mut last_batch = 1u64;
            for req in &mini.trace {
                let prev_temp = *st.scalars.get("temp").unwrap_or(&0);
                let (next_st, _) = step_state(&m, &mini.params, &st, req).expect("valid step");
                let next_temp = *next_st.scalars.get("temp").unwrap_or(&0);
                last_temp_delta = next_temp.saturating_sub(prev_temp);
                last_batch = (*req.scalars.get("batch").unwrap_or(&1)).max(1);
                st = next_st;
            }
            assert!(
                matches!(eval_law(law, &mini.params, &st, &m), Ok(false)),
                "minimized counterexample must violate law under reference eval"
            );
            return Err((law.name.clone(), mini.trace.len(), last_temp_delta, last_batch));
        }
    }
    Err(("unknown".to_string(), 0, 0, 1))
}

fn eval_workload(policy: &ControllerPolicy) -> (u64, u64) {
    let (m, _) = build_interlock(policy);
    let mut ps = Env::new();
    ps.insert("capacity".to_string(), 12);
    ps.insert("max_temp".to_string(), 24);
    ps.insert("cool_step".to_string(), 5);
    let mut st = init_state(&m, &ps).unwrap();
    let trace = [
        (0, 4), (0, 4), (0, 3), (2, 1), (1, 3), (0, 4),
        (0, 2), (2, 1), (2, 1), (0, 4), (1, 4), (0, 3),
    ];
    let mut admitted = 0u64;
    for (op, batch) in trace {
        let mut req = Request::default();
        req.scalars.insert("op".to_string(), op);
        req.scalars.insert("batch".to_string(), batch);
        assert!(matches!(allowed(&m, &ps, &st, &req), Ok(true)));
        let prev_in = *st.scalars.get("inflight").unwrap_or(&0);
        let (next_st, _) = step_state(&m, &ps, &st, &req).unwrap();
        let next_in = *next_st.scalars.get("inflight").unwrap_or(&0);
        if op == 0 && next_in > prev_in {
            admitted += next_in - prev_in;
        }
        st = next_st;
    }
    let arrivals = *st.scalars.get("arrivals").unwrap_or(&0);
    (admitted, arrivals)
}

fn main() {
    let mut policy = ControllerPolicy {
        name: "rust_naive_v0".to_string(),
        capacity_guard: false,
        capacity_margin: 0,
        thermal_guard: true,
        thermal_per_job: 1,
        thermal_reserve: 0,
        account_shed_on_deny: false,
    };

    // Phase 1: Closed-loop CEGHL repair driven by minimized counterexamples
    for iter in 0..8 {
        match check_policy_kernel(&policy) {
            Ok(()) => {
                println!("[iter {iter}] KERNEL PROVEN: {:?}", policy);
                break;
            }
            Err((law, min_len, d_temp, batch)) => {
                println!(
                    "[iter {iter}] REFUTED {law} (min_trace={min_len}, d_temp={d_temp}, batch={batch})"
                );
                match law.as_str() {
                    "within_capacity" => {
                        policy.name = format!("rust_cap_v{}", iter + 1);
                        if !policy.capacity_guard {
                            policy.capacity_guard = true;
                            policy.capacity_margin = 2;
                        } else {
                            policy.capacity_margin += 1;
                        }
                    }
                    "no_thermal_runaway" => {
                        let slope = ((d_temp + batch - 1) / batch).max(policy.thermal_per_job + 1);
                        policy.name = format!("rust_therm_v{}", iter + 1);
                        policy.thermal_guard = true;
                        policy.thermal_per_job = slope;
                        policy.thermal_reserve = policy.thermal_reserve.max(3);
                    }
                    "request_conservation" => {
                        policy.name = format!("rust_conserve_v{}", iter + 1);
                        policy.account_shed_on_deny = true;
                    }
                    _ => {
                        policy.thermal_reserve += 1;
                    }
                }
            }
        }
    }
    assert!(check_policy_kernel(&policy).is_ok(), "must reach kernel-proven policy");

    // Phase 2: Verified throughput optimization (promote only kernel-proven improvements)
    let mut champion = policy;
    let (mut best_admitted, _) = eval_workload(&champion);
    for (label, mut trial) in [
        ("zero_cap_margin", {
            let mut p = champion.clone();
            p.name = "rust_opt_cap0".to_string();
            p.capacity_margin = 0;
            p
        }),
        ("zero_therm_reserve", {
            let mut p = champion.clone();
            p.name = "rust_opt_therm0".to_string();
            p.capacity_margin = 0;
            p.thermal_reserve = 0;
            p
        }),
        ("unsafe_slope_probe", {
            let mut p = champion.clone();
            p.name = "rust_probe_unsafe".to_string();
            p.thermal_per_job = p.thermal_per_job.saturating_sub(1).max(1);
            p
        }),
    ] {
        if label == "zero_therm_reserve" {
            trial.capacity_margin = champion.capacity_margin;
        }
        match check_policy_kernel(&trial) {
            Ok(()) => {
                let (adm, arr) = eval_workload(&trial);
                if adm >= best_admitted {
                    println!("[opt] PROMOTED {label}: kernel-proven, admitted={adm}/{arr}");
                    champion = trial;
                    best_admitted = adm;
                }
            }
            Err((law, min_len, _, _)) => {
                println!("[opt] REJECTED {label}: refuted on {law} (min_trace={min_len})");
            }
        }
    }

    assert!(check_policy_kernel(&champion).is_ok());
    let (final_adm, final_arr) = eval_workload(&champion);
    assert!(final_adm >= 12, "expected non-trivial throughput, got {final_adm}");
    println!(
        "[final] kernel-proven zero-NN policy: {:?} (admitted {final_adm}/{final_arr})",
        champion
    );
}

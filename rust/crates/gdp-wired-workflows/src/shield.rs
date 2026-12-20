//! Runtime Policy Shield (`PolicyShield`), JSONL audit trail, JSON-serializable snapshots,
//! and counterexample red-teaming (`red_team`) matching `core/shield.ts`.
//!
//! Nothing here is trusted: `PolicyShield::new` and `PolicyShield::from_verified` refuse any
//! policy whose `Verdict` does not satisfy `verdict.proven && verdict.checked`, and every
//! runtime decision evaluates directly through `gdp_wired_ir`'s reference semantics.

use gdp_wired_ir::{
    Env, Law, Machine, Request, State, StepLaw, Verdict, allowed, eval_law, init_state,
    request_env, search, step_state,
};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

/// Denial details returned when a policy flag rejects or disallows an action.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize, thiserror::Error)]
#[error("shield denied flag `{flag}`: {reason}")]
pub struct ShieldDenied {
    pub flag: String,
    pub reason: String,
}

/// Error returned when constructing a `PolicyShield`.
#[allow(clippy::large_enum_variant)]
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ShieldInitError {
    #[error("policy shield requires at least one law or step law")]
    NoLaws,
    #[error("policy `{name}` is unproven: {reason}")]
    Unproven {
        name: String,
        reason: String,
        verdict: Verdict,
    },
    #[error("failed to initialize machine state: {0}")]
    InitFailed(String),
}

/// Error returned by `PolicyShield::enforce`: either policy denial or the wrapped action error.
#[derive(Debug, Eq, PartialEq, thiserror::Error)]
pub enum ShieldError<E> {
    #[error(transparent)]
    Denied(#[from] ShieldDenied),
    #[error("guarded action failed: {0}")]
    Action(E),
}

impl<E> ShieldError<E> {
    pub fn is_denied(&self) -> bool {
        matches!(self, Self::Denied(_))
    }

    pub fn denied(&self) -> Option<&ShieldDenied> {
        match self {
            Self::Denied(d) => Some(d),
            Self::Action(_) => None,
        }
    }

    pub fn into_action(self) -> Option<E> {
        match self {
            Self::Action(e) => Some(e),
            Self::Denied(_) => None,
        }
    }
}

/// One admitted step recorded in the shield's audit log.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TraceEntry {
    pub step: usize,
    pub input: Request,
    pub flags: BTreeMap<String, bool>,
    pub granted: bool,
    pub state: State,
}

/// JSON-serializable runtime snapshot of a `PolicyShield`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ShieldSnapshot {
    pub machine_name: String,
    pub params: Env,
    pub state: State,
    pub step_count: usize,
}

impl ShieldSnapshot {
    pub fn to_json(&self) -> Result<String, serde_json::Error> {
        serde_json::to_string(self)
    }

    pub fn from_json(json: &str) -> Result<Self, serde_json::Error> {
        serde_json::from_str(json)
    }
}

/// Fail-closed runtime policy shield wrapping a proven `Machine`.
#[derive(Clone, Debug)]
pub struct PolicyShield {
    machine: Machine,
    params: Env,
    verdict: Verdict,
    initial_state: State,
    state: State,
    step_count: usize,
    trace: Vec<TraceEntry>,
}

impl PolicyShield {
    /// Verify `laws` and `step_laws` with `verify_fn` and construct a runtime shield.
    ///
    /// Refuses unless at least one law/step-law is provided AND `verdict.proven && verdict.checked`.
    #[allow(clippy::result_large_err)]
    pub fn new<F>(
        machine: Machine,
        params: Env,
        laws: Vec<Law>,
        step_laws: Vec<StepLaw>,
        verify_fn: F,
    ) -> Result<Self, ShieldInitError>
    where
        F: FnOnce(&Machine, &[Law], &[StepLaw]) -> Verdict,
    {
        if laws.is_empty() && step_laws.is_empty() {
            return Err(ShieldInitError::NoLaws);
        }
        let verdict = verify_fn(&machine, &laws, &step_laws);
        Self::from_verified(machine, params, verdict)
    }

    /// Construct a runtime shield from an already-computed `Verdict`.
    ///
    /// Still refuses unless `verdict.proven && verdict.checked`.
    #[allow(clippy::result_large_err)]
    pub fn from_verified(
        machine: Machine,
        params: Env,
        verdict: Verdict,
    ) -> Result<Self, ShieldInitError> {
        if !(verdict.proven && verdict.checked) {
            let reason = verdict
                .why
                .clone()
                .or_else(|| verdict.goal.clone())
                .unwrap_or_else(|| "verdict was not both proven and kernel-checked".to_string());
            return Err(ShieldInitError::Unproven {
                name: machine.name.clone(),
                reason,
                verdict,
            });
        }
        let initial_state = init_state(&machine, &params)
            .map_err(|e| ShieldInitError::InitFailed(e.to_string()))?;
        Ok(Self {
            machine,
            params,
            verdict,
            state: initial_state.clone(),
            initial_state,
            step_count: 0,
            trace: Vec::new(),
        })
    }

    pub fn machine(&self) -> &Machine {
        &self.machine
    }

    pub fn params(&self) -> &Env {
        &self.params
    }

    pub fn verdict(&self) -> &Verdict {
        &self.verdict
    }

    pub fn state(&self) -> &State {
        &self.state
    }

    pub fn trace(&self) -> &[TraceEntry] {
        &self.trace
    }

    fn has_flag(&self, flag: &str) -> bool {
        self.machine
            .step
            .flags
            .as_ref()
            .is_some_and(|f| f.contains_key(flag))
    }

    fn extract_flags(&self, env: &Env) -> BTreeMap<String, bool> {
        let mut out = BTreeMap::new();
        if let Some(flags) = &self.machine.step.flags {
            for name in flags.keys() {
                let v = env.get(&format!("?{name}")).copied().unwrap_or(0) != 0;
                out.insert(name.clone(), v);
            }
        }
        out
    }

    /// Side-effect-free check: returns `true` iff `flag` exists, `input` satisfies `assume`,
    /// and `flag` evaluates to `true` in the current state. Fails closed to `false`.
    pub fn check(&self, flag: &str, input: &Request) -> bool {
        if !self.has_flag(flag) {
            return false;
        }
        if !matches!(allowed(&self.machine, &self.params, &self.state, input), Ok(true)) {
            return false;
        }
        match request_env(&self.machine, &self.params, &self.state, input) {
            Ok(env) => env.get(&format!("?{flag}")).copied().unwrap_or(0) != 0,
            Err(_) => false,
        }
    }

    /// Enforce `flag` on `input`:
    /// - Rejects (without mutating state) if `flag` is unknown or `input` violates `assume`.
    /// - Steps the policy machine and records an audit `TraceEntry`.
    /// - Runs `action()` iff `flag` evaluated to `true`; otherwise returns `Err(ShieldError::Denied(..))`.
    pub fn enforce<T, E>(
        &mut self,
        flag: &str,
        input: &Request,
        action: impl FnOnce() -> Result<T, E>,
    ) -> Result<T, ShieldError<E>> {
        if !self.has_flag(flag) {
            return Err(ShieldError::Denied(ShieldDenied {
                flag: flag.to_string(),
                reason: format!("unknown flag `{flag}` on machine `{}`", self.machine.name),
            }));
        }

        match allowed(&self.machine, &self.params, &self.state, input) {
            Ok(true) => {}
            Ok(false) => {
                return Err(ShieldError::Denied(ShieldDenied {
                    flag: flag.to_string(),
                    reason: "request violated machine assumptions".to_string(),
                }));
            }
            Err(e) => {
                return Err(ShieldError::Denied(ShieldDenied {
                    flag: flag.to_string(),
                    reason: format!("failed to evaluate assumptions: {e}"),
                }));
            }
        }

        let (next_state, flags_env) =
            step_state(&self.machine, &self.params, &self.state, input).map_err(|e| {
                ShieldError::Denied(ShieldDenied {
                    flag: flag.to_string(),
                    reason: format!("failed to step policy machine: {e}"),
                })
            })?;

        let flags = self.extract_flags(&flags_env);
        let granted = flags.get(flag).copied().unwrap_or(false);

        self.state = next_state;
        self.step_count += 1;
        self.trace.push(TraceEntry {
            step: self.step_count,
            input: input.clone(),
            flags,
            granted,
            state: self.state.clone(),
        });

        if !granted {
            return Err(ShieldError::Denied(ShieldDenied {
                flag: flag.to_string(),
                reason: format!("flag `{flag}` evaluated to false"),
            }));
        }

        action().map_err(ShieldError::Action)
    }

    /// Capture a JSON-serializable snapshot of the shield's current state.
    pub fn snapshot(&self) -> ShieldSnapshot {
        ShieldSnapshot {
            machine_name: self.machine.name.clone(),
            params: self.params.clone(),
            state: self.state.clone(),
            step_count: self.step_count,
        }
    }

    /// Restore the shield's state from a previously captured `ShieldSnapshot`.
    pub fn restore(&mut self, snap: ShieldSnapshot) {
        self.state = snap.state;
        self.step_count = snap.step_count;
    }

    /// Export the initial header + all admitted steps in `trace::conform_trace`-compatible JSONL.
    pub fn to_trace_jsonl(&self) -> String {
        let mut lines = Vec::with_capacity(self.trace.len() + 1);
        let header = serde_json::json!({
            "params": &self.params,
            "init": &self.initial_state,
        });
        lines.push(header.to_string());
        for entry in &self.trace {
            if let Ok(line) = serde_json::to_string(entry) {
                lines.push(line);
            }
        }
        lines.join("\n")
    }
}

/// One counterexample attack discovered by `red_team`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RedTeamAttack {
    pub law: String,
    pub params: Env,
    pub trace: Vec<Request>,
    pub final_state: State,
}

/// Summary of counterexample red-teaming across all stated laws.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RedTeamReport {
    pub safe: bool,
    pub attacks: Vec<RedTeamAttack>,
}

fn replay_violates(m: &Machine, law: &Law, params: &Env, trace: &[Request]) -> Option<State> {
    let mut st = init_state(m, params).ok()?;
    for req in trace {
        if !matches!(allowed(m, params, &st, req), Ok(true)) {
            return None;
        }
        let (next, _) = step_state(m, params, &st, req).ok()?;
        st = next;
    }
    if matches!(eval_law(law, params, &st, m), Ok(false)) {
        Some(st)
    } else {
        None
    }
}

fn shrink_trace(m: &Machine, law: &Law, params: &Env, mut trace: Vec<Request>, mut final_state: State) -> (Vec<Request>, State) {
    // Greedy prefix/single-step drop pass for minimal concrete attack traces.
    let mut i = 0;
    while i < trace.len() {
        let mut candidate = trace.clone();
        candidate.remove(i);
        if let Some(st) = replay_violates(m, law, params, &candidate) {
            trace = candidate;
            final_state = st;
        } else {
            i += 1;
        }
    }
    (trace, final_state)
}

/// Run bounded counterexample search against every law in `laws`, returning concrete minimized
/// attack traces for any law that can be violated.
pub fn red_team(
    m: &Machine,
    laws: &[Law],
    max_steps: usize,
    max_runs: usize,
) -> RedTeamReport {
    let mut attacks = Vec::new();
    for law in laws {
        if let Some(cex) = search(m, law, max_steps, max_runs) {
            let (trace, final_state) =
                shrink_trace(m, law, &cex.params, cex.trace, cex.final_state);
            attacks.push(RedTeamAttack {
                law: law.name.clone(),
                params: cex.params,
                trace,
                final_state,
            });
        }
    }
    RedTeamReport {
        safe: attacks.is_empty(),
        attacks,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::trace::conform_trace;
    use gdp_wired_ir::{RuleBuilder, when};

    fn budget_rule() -> (Machine, Law) {
        let mut r = RuleBuilder::new("budget");
        let b = r.param("b");
        let c = r.input("c");
        let s = r.state("s", 0);
        r.pre(b.gt(0));
        r.assume(c.gt(0));
        let allow = r.flag("allow", (s.clone() + c.clone()).at_most(b.clone()));
        r.set_state(&s, when(allow, s.clone() + c, s.clone()));
        let law = r.law("within_budget", s.at_most(b));
        (r.build(), law)
    }

    #[test]
    fn shield_refuses_unproven_or_empty_laws() {
        let (m, law) = budget_rule();
        let params: Env = [("b".to_string(), 10)].into_iter().collect();

        // No laws -> refused
        let err0 = PolicyShield::new(m.clone(), params.clone(), vec![], vec![], |_, _, _| {
            Verdict::proven_checked(None)
        });
        assert!(matches!(err0, Err(ShieldInitError::NoLaws)));

        // Unchecked verdict -> refused
        let mut unchecked = Verdict::proven_checked(None);
        unchecked.checked = false;
        let err1 = PolicyShield::new(m.clone(), params.clone(), vec![law.clone()], vec![], |_, _, _| {
            unchecked
        });
        assert!(matches!(err1, Err(ShieldInitError::Unproven { .. })));

        // Unproven verdict -> refused
        let err2 = PolicyShield::from_verified(
            m,
            params,
            Verdict::failed(Some("within_budget".into()), "sat", Some("counterexample".into()), None),
        );
        assert!(matches!(err2, Err(ShieldInitError::Unproven { .. })));
    }

    #[test]
    fn shield_enforce_snapshot_restore_and_trace_conformance() {
        let (m, law) = budget_rule();
        let params: Env = [("b".to_string(), 10)].into_iter().collect();

        let mut shield = PolicyShield::new(
            m.clone(),
            params.clone(),
            vec![law.clone()],
            vec![],
            |_, _, _| Verdict::proven_checked(None),
        )
        .expect("verified shield");

        let req4 = Request::from_scalars([("c", 4)]);
        let req7 = Request::from_scalars([("c", 7)]);
        let req6 = Request::from_scalars([("c", 6)]);
        let req0 = Request::from_scalars([("c", 0)]);

        // Pure read-only check
        assert!(shield.check("allow", &req4));
        assert!(!shield.check("allow", &req0));
        assert!(!shield.check("nonexistent", &req4));
        assert_eq!(shield.state().scalars.get("s"), Some(&0));

        // Allowed action runs
        let res1: Result<&str, ShieldError<&str>> = shield.enforce("allow", &req4, || Ok("paid-4"));
        assert_eq!(res1, Ok("paid-4"));
        assert_eq!(shield.state().scalars.get("s"), Some(&4));

        // Capture JSON snapshot at s = 4
        let snap = shield.snapshot();
        let snap_json = snap.to_json().expect("serialize snapshot");
        let snap_roundtrip = ShieldSnapshot::from_json(&snap_json).expect("deserialize snapshot");
        assert_eq!(snap, snap_roundtrip);

        // Denied action (4 + 7 = 11 > 10) does not execute closure
        let mut ran = false;
        let res2: Result<(), ShieldError<&str>> = shield.enforce("allow", &req7, || {
            ran = true;
            Ok(())
        });
        assert!(!ran);
        assert!(matches!(res2, Err(ShieldError::Denied(ref d)) if d.flag == "allow"));
        assert_eq!(shield.state().scalars.get("s"), Some(&4));

        // Disallowed input (c = 0 violates assume c > 0) does not step or log
        let res_bad: Result<(), ShieldError<&str>> = shield.enforce("allow", &req0, || Ok(()));
        assert!(res_bad.unwrap_err().is_denied());
        assert_eq!(shield.trace().len(), 2);

        // Allowed action (4 + 6 = 10 <= 10) runs
        let res3: Result<u64, ShieldError<&str>> = shield.enforce("allow", &req6, || Ok(6));
        assert_eq!(res3, Ok(6));
        assert_eq!(shield.state().scalars.get("s"), Some(&10));

        // Export JSONL audit trace and verify with `conform_trace`!
        let jsonl = shield.to_trace_jsonl();
        let report = conform_trace(&m, &params, &jsonl, &[law]);
        assert!(report.ok, "conform_trace failed: {:?}", report.failure);
        assert_eq!(report.steps, 3);
        assert_eq!(report.final_state.as_ref().unwrap().scalars.get("s"), Some(&10));

        // Restore snapshot back to s = 4 and confirm check/state restored
        shield.restore(snap_roundtrip);
        assert_eq!(shield.state().scalars.get("s"), Some(&4));
        assert!(shield.check("allow", &req6));
    }

    #[test]
    fn red_team_finds_attack_on_broken_budget_and_passes_safe_budget() {
        let (safe_m, safe_law) = budget_rule();
        let safe_rep = red_team(&safe_m, &[safe_law], 5, 100);
        assert!(safe_rep.safe);
        assert!(safe_rep.attacks.is_empty());

        // Broken rule: checks `s < b` instead of `s + c <= b`
        let mut r = RuleBuilder::new("broken_budget");
        let b = r.param("b");
        let c = r.input("c");
        let s = r.state("s", 0);
        r.pre(b.gt(0));
        r.assume(c.gt(0));
        let allow = r.flag("allow", s.lt(&b));
        r.set_state(&s, when(allow, s.clone() + c, s.clone()));
        let broken_law = r.law("within_budget", s.at_most(b));
        let broken_m = r.build();

        let bad_rep = red_team(&broken_m, &[broken_law], 4, 200);
        assert!(!bad_rep.safe);
        assert_eq!(bad_rep.attacks.len(), 1);
        assert_eq!(bad_rep.attacks[0].law, "within_budget");
        assert_eq!(bad_rep.attacks[0].trace.len(), 1);
    }

    #[test]
    fn shield_map_based_tokens_snapshot_and_trace_conformance() {
        let mut r = RuleBuilder::new("one_time_tokens");
        let tok = r.input("tok");
        let used = r.map("used", 0);
        let allow = r.flag("allow", used.at(tok.clone()).eq_to(0));
        r.set_map(used.set(tok.clone(), when(allow, 1, used.at(tok))));
        let law = r.forall_law("used_is_bit", "k", used.at(gdp_wired_ir::Term::var("k")).at_most(1));
        let m = r.build();

        let mut shield = PolicyShield::from_verified(
            m.clone(),
            Env::new(),
            Verdict::proven_checked(None),
        )
        .expect("verified token shield");

        let t1 = Request::from_scalars([("tok", 42)]);
        let t2 = Request::from_scalars([("tok", 99)]);
        assert_eq!(shield.enforce("allow", &t1, || Ok::<_, ()>("ok-42")), Ok("ok-42"));
        let snap_json = shield.snapshot().to_json().unwrap();
        let snap = ShieldSnapshot::from_json(&snap_json).unwrap();

        // Replay of token 42 is denied
        assert!(shield.enforce("allow", &t1, || Ok::<_, ()>(())).unwrap_err().is_denied());
        // Fresh token 99 is allowed
        assert_eq!(shield.enforce("allow", &t2, || Ok::<_, ()>("ok-99")), Ok("ok-99"));

        // JSONL audit trace conforms cleanly with map state + forall law!
        let report = conform_trace(&m, &Env::new(), &shield.to_trace_jsonl(), &[law]);
        assert!(report.ok, "map trace failed: {:?}", report.failure);
        assert_eq!(report.steps, 3);

        // Restore back to snapshot where only token 42 was used (token 99 is fresh again)
        shield.restore(snap);
        assert!(!shield.check("allow", &t1));
        assert!(shield.check("allow", &t2));
    }
}

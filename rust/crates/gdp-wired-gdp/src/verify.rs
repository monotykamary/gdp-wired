//! Verification error ([`Unproven`]), [`ProofVerifier`] trait, and shared validation helpers.

use gdp_wired_ir::{
    eval_c, Env, Law, Machine, Request, State, StepLaw, Verdict, SAFE_MAX,
};
use std::fmt;

/// Error returned when a [`Guard`](crate::Guard) or [`Gate`](crate::Gate) cannot be
/// constructed because its laws were not proven and kernel-checked, carried disallowed
/// assumptions, or failed structural/precondition validation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Unproven {
    /// Human-readable description of what failed verification (machine/guard/gate name).
    pub what: String,
    /// Full proof verdict, including any counterexample `witness`, `goal`, `stuck`, `why`,
    /// or `assumes`.
    pub verdict: Verdict,
}

impl Unproven {
    /// Create a new [`Unproven`] error from a label and a failing [`Verdict`].
    pub fn new(what: impl Into<String>, verdict: Verdict) -> Self {
        Self { what: what.into(), verdict }
    }

    /// Create a refusal error (`stuck = "refused"`) for structural or precondition errors.
    pub(crate) fn refused(what: impl Into<String>, why: impl Into<String>) -> Self {
        Self {
            what: what.into(),
            verdict: Verdict::failed(None, "refused", Some(why.into()), None),
        }
    }
}

impl fmt::Display for Unproven {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.verdict.proven && self.verdict.checked && !self.verdict.assumes.is_empty() {
            return write!(
                f,
                "{}: proven, but relies on unverified assumptions ({})",
                self.what,
                self.verdict.assumes.join(", ")
            );
        }
        if self.verdict.proven && !self.verdict.checked {
            return write!(
                f,
                "{}: proven, but the kernel did not check the proof",
                self.what
            );
        }

        let mut parts: Vec<String> = Vec::new();
        if let Some(goal) = &self.verdict.goal {
            parts.push(format!("goal {goal}"));
        }
        if let Some(stuck) = &self.verdict.stuck {
            parts.push(stuck.clone());
        }
        if let Some(witness) = &self.verdict.witness {
            let pairs: Vec<String> = witness.iter().map(|(k, v)| format!("{k}={v}")).collect();
            parts.push(format!("counterexample: {{{}}}", pairs.join(", ")));
        }
        if let Some(why) = &self.verdict.why {
            parts.push(why.clone());
        }
        if parts.is_empty() {
            write!(f, "{}: not proven", self.what)
        } else {
            write!(f, "{}: not proven ({})", self.what, parts.join("; "))
        }
    }
}

impl std::error::Error for Unproven {}

/// Trait for pluggable proof engines that verify a [`Machine`]'s laws and step laws,
/// returning a kernel-checked [`Verdict`].
///
/// The top-level `gdp-wired` crate wires the default `gdp-wired-solver` + `gdp-wired-kernel`
/// verifier to this trait; callers may also supply custom verifiers (e.g., build-time
/// certificate checkers or domain-specific verifiers).
pub trait ProofVerifier {
    /// Verify invariant/decision `laws` for `machine`.
    fn verify_laws(&self, machine: &Machine, laws: &[Law]) -> Verdict {
        self.verify_steps(machine, laws, &[])
    }

    /// Verify invariant `laws` and multi-step `step_laws` for `machine`.
    fn verify_steps(&self, machine: &Machine, laws: &[Law], step_laws: &[StepLaw]) -> Verdict;
}

impl<F> ProofVerifier for F
where
    F: Fn(&Machine, &[Law], &[StepLaw]) -> Verdict,
{
    fn verify_steps(&self, machine: &Machine, laws: &[Law], step_laws: &[StepLaw]) -> Verdict {
        (self)(machine, laws, step_laws)
    }
}

/// Adapter wrapping a closure `Fn(&Machine, &[Law], &[StepLaw]) -> Verdict` as a
/// named [`ProofVerifier`].
#[derive(Clone, Copy, Debug)]
pub struct FnVerifier<F>(pub F);

impl<F> FnVerifier<F>
where
    F: Fn(&Machine, &[Law], &[StepLaw]) -> Verdict,
{
    /// Wrap a verifier closure with higher-ranked lifetime inference.
    #[inline]
    pub const fn new(f: F) -> Self {
        Self(f)
    }
}

impl<F> ProofVerifier for FnVerifier<F>
where
    F: Fn(&Machine, &[Law], &[StepLaw]) -> Verdict,
{
    fn verify_steps(&self, machine: &Machine, laws: &[Law], step_laws: &[StepLaw]) -> Verdict {
        (self.0)(machine, laws, step_laws)
    }
}

/// Maximum natural value representable in the safe integer domain (`2^53 - 1`).
const SAFE_MAX_U64: u64 = SAFE_MAX as u64;

#[inline]
pub(crate) fn is_env_safe(env: &Env) -> bool {
    env.values().all(|&v| v <= SAFE_MAX_U64)
}

#[inline]
pub(crate) fn is_request_safe(req: &Request) -> bool {
    req.scalars.values().all(|&v| v <= SAFE_MAX_U64)
        && req.maps.values().all(|cells| {
            cells
                .iter()
                .all(|(&k, &v)| k <= SAFE_MAX_U64 && v <= SAFE_MAX_U64)
        })
}

/// Validate that `flag` is declared in `machine.step.flags`.
pub(crate) fn validate_flag(what: &str, machine: &Machine, flag: &str) -> Result<(), Unproven> {
    let has_flag = machine
        .step
        .flags
        .as_ref()
        .is_some_and(|flags| flags.contains_key(flag));
    if !has_flag {
        return Err(Unproven::refused(
            what,
            format!("no flag `{flag}` declared on machine `{}`", machine.name),
        ));
    }
    Ok(())
}

/// Validate declared parameters (presence, safe integer bounds) and `machine.pre`.
pub(crate) fn validate_params_and_pre(
    what: &str,
    machine: &Machine,
    params: &Env,
) -> Result<(), Unproven> {
    for p in &machine.params {
        if !params.contains_key(p) {
            return Err(Unproven::refused(
                what,
                format!("missing required parameter `{p}`"),
            ));
        }
    }
    if !is_env_safe(params) {
        return Err(Unproven::refused(
            what,
            "parameter value exceeds safe integer bound 2^53 - 1",
        ));
    }
    if let Some(pre) = &machine.pre {
        match eval_c(pre, params, &State::default(), machine) {
            Ok(true) => {}
            Ok(false) => {
                return Err(Unproven::refused(
                    what,
                    "params do not satisfy machine precondition",
                ));
            }
            Err(err) => {
                return Err(Unproven::refused(
                    what,
                    format!("precondition evaluation failed: {err}"),
                ));
            }
        }
    }
    Ok(())
}

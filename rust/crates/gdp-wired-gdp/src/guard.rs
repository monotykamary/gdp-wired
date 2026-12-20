//! Stateless [`Guard`] matching `core/gdp.ts`'s `guard`.

use crate::proof::{Proof, ProofTag, Prover};
use crate::verify::{
    is_request_safe, validate_flag, validate_params_and_pre, ProofVerifier, Unproven,
};
use gdp_wired_ir::{allowed, init_state, request_env, Env, Law, Machine, Request, State, Verdict};
use std::fmt;

/// A stateless proven check that mints zero-sized [`Proof<Tag, Names>`] witnesses whenever
/// its declared `flag` holds for an allowed [`Request`].
///
/// Constructing a `Guard` refuses:
/// - empty `laws`,
/// - a `flag` not declared in `machine.step.flags`,
/// - any [`Verdict`] that is not `proven && checked && assumes.is_empty()`,
/// - missing/out-of-range parameters or a failing `machine.pre` precondition.
///
/// At runtime, [`Guard::mint`] **fails closed**: any request violating `machine.assume`,
/// exceeding the safe integer bound, causing an evaluation error, or evaluating `flag` to
/// false returns `None`.
pub struct Guard<Tag> {
    prover: Prover<Tag>,
    machine: Machine,
    flag: String,
    flag_key: String,
    params: Env,
    base_state: State,
    verdict: Verdict,
}

impl<Tag> Clone for Guard<Tag> {
    fn clone(&self) -> Self {
        Self {
            prover: self.prover,
            machine: self.machine.clone(),
            flag: self.flag.clone(),
            flag_key: self.flag_key.clone(),
            params: self.params.clone(),
            base_state: self.base_state.clone(),
            verdict: self.verdict.clone(),
        }
    }
}

impl<Tag> fmt::Debug for Guard<Tag> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Guard")
            .field("machine", &self.machine.name)
            .field("flag", &self.flag)
            .field("params", &self.params)
            .finish()
    }
}

impl<Tag> Guard<Tag> {
    /// Verify `laws` about `machine` via `verify` and construct a stateless [`Guard`].
    pub fn new<F>(
        prover: Prover<Tag>,
        machine: Machine,
        flag: impl Into<String>,
        params: Env,
        laws: Vec<Law>,
        verify: F,
    ) -> Result<Self, Unproven>
    where
        F: FnOnce(&Machine, &[Law]) -> Verdict,
    {
        let flag = flag.into();
        let what = format!("{}: guard `{flag}`", machine.name);

        if laws.is_empty() {
            return Err(Unproven::refused(
                what,
                "a guard requires at least one law to prove",
            ));
        }
        validate_flag(&what, &machine, &flag)?;

        let verdict = verify(&machine, &laws);
        if !(verdict.proven && verdict.checked && verdict.assumes.is_empty()) {
            return Err(Unproven::new(what, verdict));
        }

        validate_params_and_pre(&what, &machine, &params)?;
        let base_state = init_state(&machine, &params)
            .map_err(|err| Unproven::refused(&what, format!("failed to initialize state: {err}")))?;

        let flag_key = format!("?{flag}");
        Ok(Self {
            prover,
            machine,
            flag,
            flag_key,
            params,
            base_state,
            verdict,
        })
    }

    /// Construct a [`Guard`] using a [`ProofVerifier`] implementation.
    pub fn with_verifier<V: ProofVerifier + ?Sized>(
        prover: Prover<Tag>,
        machine: Machine,
        flag: impl Into<String>,
        params: Env,
        laws: Vec<Law>,
        verifier: &V,
    ) -> Result<Self, Unproven> {
        Self::new(prover, machine, flag, params, laws, |m, ls| {
            verifier.verify_laws(m, ls)
        })
    }

    /// Construct a [`Guard`] from a pre-computed kernel-checked [`Verdict`] (for example,
    /// a build-time or deserialized proof certificate).
    ///
    /// Still enforces every structural, precondition, and verdict check (`proven && checked
    /// && assumes.is_empty()`).
    pub fn from_verified(
        prover: Prover<Tag>,
        machine: Machine,
        flag: impl Into<String>,
        params: Env,
        laws: Vec<Law>,
        verdict: Verdict,
    ) -> Result<Self, Unproven> {
        Self::new(prover, machine, flag, params, laws, |_, _| verdict)
    }

    /// Evaluate `req` against the proven machine and mint a zero-sized [`Proof<Tag, Names>`]
    /// bound to `_about` iff `req` is allowed and the guard's flag evaluates to `1`.
    ///
    /// Fails closed (`None`) on any `assume` violation, out-of-range value, evaluation error,
    /// or false flag.
    #[inline]
    pub fn mint<Names>(&self, req: &Request, _about: Names) -> Option<Proof<Tag, Names>> {
        if !is_request_safe(req) {
            return None;
        }
        match allowed(&self.machine, &self.params, &self.base_state, req) {
            Ok(true) => {}
            _ => return None,
        }
        let env = request_env(&self.machine, &self.params, &self.base_state, req).ok()?;
        if env.get(&self.flag_key).copied() == Some(1) {
            Some(self.prover.mint_proof())
        } else {
            None
        }
    }

    /// Inspect the underlying [`Machine`].
    #[inline]
    pub fn machine(&self) -> &Machine {
        &self.machine
    }

    /// Name of the guarded flag.
    #[inline]
    pub fn flag(&self) -> &str {
        &self.flag
    }

    /// Fixed parameters bound to this guard.
    #[inline]
    pub fn params(&self) -> &Env {
        &self.params
    }

    /// Kernel-checked [`Verdict`] justifying this guard.
    #[inline]
    pub fn verdict(&self) -> &Verdict {
        &self.verdict
    }
}

impl<Tag: ProofTag> Guard<Tag> {
    /// Human-readable proof tag name (`Tag::NAME`).
    #[inline]
    pub const fn kind(&self) -> &'static str {
        Tag::NAME
    }
}

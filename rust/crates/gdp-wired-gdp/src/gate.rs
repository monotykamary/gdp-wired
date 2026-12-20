//! Stateful [`Gate`] matching `core/gdp.ts`'s `gate`.

use crate::proof::{Proof, ProofTag, Prover};
use crate::verify::{
    is_request_safe, validate_flag, validate_params_and_pre, ProofVerifier, Unproven,
};
use gdp_wired_ir::{allowed, init_state, step_state, Env, Law, Machine, Request, State, StepLaw, Verdict};
use indexmap::IndexMap;
use std::fmt;

/// A stateful proven rule runner that mints zero-sized [`Proof<Tag, Names>`] witnesses for
/// each allowed step in which its declared `flag` holds.
///
/// Constructing a `Gate` refuses:
/// - empty `laws` **and** empty `step_laws`,
/// - a `flag` not declared in `machine.step.flags`,
/// - any [`Verdict`] that is not `proven && checked`,
/// - missing/out-of-range parameters or a failing `machine.pre` precondition.
///
/// One `Gate` owns one run's [`State`] (deliberately `!Clone` so stateful proof capabilities
/// like one-time tokens cannot be accidentally forked in memory). To persist and resume across
/// requests/processes, save [`Gate::state`] and pass it as `initial_state` or call
/// [`Gate::restore_state`].
pub struct Gate<Tag> {
    prover: Prover<Tag>,
    machine: Machine,
    flag: String,
    flag_key: String,
    params: Env,
    state: State,
    verdict: Verdict,
}

impl<Tag> fmt::Debug for Gate<Tag> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Gate")
            .field("machine", &self.machine.name)
            .field("flag", &self.flag)
            .field("params", &self.params)
            .field("state", &self.state)
            .finish()
    }
}

impl<Tag> Gate<Tag> {
    /// Verify `laws` and `step_laws` about `machine` via `verify` and construct a stateful
    /// [`Gate`], starting from `initial_state` if provided or `init_state(&machine, &params)`.
    #[allow(clippy::too_many_arguments)]
    pub fn new<F>(
        prover: Prover<Tag>,
        machine: Machine,
        flag: impl Into<String>,
        params: Env,
        laws: Vec<Law>,
        step_laws: Vec<StepLaw>,
        initial_state: Option<State>,
        verify: F,
    ) -> Result<Self, Unproven>
    where
        F: FnOnce(&Machine, &[Law], &[StepLaw]) -> Verdict,
    {
        let flag = flag.into();
        let what = format!("{}: gate `{flag}`", machine.name);

        if laws.is_empty() && step_laws.is_empty() {
            return Err(Unproven::refused(
                what,
                "a gate requires at least one law or step law to prove",
            ));
        }
        validate_flag(&what, &machine, &flag)?;

        let verdict = verify(&machine, &laws, &step_laws);
        if !(verdict.proven && verdict.checked) {
            return Err(Unproven::new(what, verdict));
        }

        validate_params_and_pre(&what, &machine, &params)?;
        let state = match initial_state {
            Some(st) => st,
            None => init_state(&machine, &params).map_err(|err| {
                Unproven::refused(&what, format!("failed to initialize state: {err}"))
            })?,
        };

        let flag_key = format!("?{flag}");
        Ok(Self {
            prover,
            machine,
            flag,
            flag_key,
            params,
            state,
            verdict,
        })
    }

    /// Construct a [`Gate`] using a [`ProofVerifier`] implementation.
    #[allow(clippy::too_many_arguments)]
    pub fn with_verifier<V: ProofVerifier + ?Sized>(
        prover: Prover<Tag>,
        machine: Machine,
        flag: impl Into<String>,
        params: Env,
        laws: Vec<Law>,
        step_laws: Vec<StepLaw>,
        initial_state: Option<State>,
        verifier: &V,
    ) -> Result<Self, Unproven> {
        Self::new(
            prover,
            machine,
            flag,
            params,
            laws,
            step_laws,
            initial_state,
            |m, ls, sls| verifier.verify_steps(m, ls, sls),
        )
    }

    /// Construct a [`Gate`] from a pre-computed kernel-checked [`Verdict`] (for example,
    /// a build-time or deserialized proof certificate).
    ///
    /// Still enforces every structural, precondition, and verdict check (`proven && checked`).
    #[allow(clippy::too_many_arguments)]
    pub fn from_verified(
        prover: Prover<Tag>,
        machine: Machine,
        flag: impl Into<String>,
        params: Env,
        laws: Vec<Law>,
        step_laws: Vec<StepLaw>,
        initial_state: Option<State>,
        verdict: Verdict,
    ) -> Result<Self, Unproven> {
        Self::new(
            prover,
            machine,
            flag,
            params,
            laws,
            step_laws,
            initial_state,
            |_, _, _| verdict,
        )
    }

    /// Process a single `req` against the current state:
    ///
    /// - If `req` is disallowed (`assume` fails, pruned history order regresses, out-of-range
    ///   value, or evaluation error), **fails closed**: returns `None` and leaves `self.state`
    ///   untouched.
    /// - Otherwise, steps the machine via [`step_state`], updates `self.state`, and mints
    ///   `Some(Proof<Tag, Names>)` iff the gate's flag held (`?flag == 1`) in that step.
    pub fn request<Names>(&mut self, req: &Request, _about: Names) -> Option<Proof<Tag, Names>> {
        if !is_request_safe(req) {
            return None;
        }
        match allowed(&self.machine, &self.params, &self.state, req) {
            Ok(true) => {}
            _ => return None,
        }
        let (next_state, env) = step_state(&self.machine, &self.params, &self.state, req).ok()?;
        self.state = next_state;
        if env.get(&self.flag_key).copied() == Some(1) {
            Some(self.prover.mint_proof())
        } else {
            None
        }
    }

    /// Take an administrative/non-minting step (such as `issue` or `unlock`) without branding
    /// any values, returning `true` iff the request was allowed and the gate's flag held.
    ///
    /// Like [`Gate::request`], disallowed requests fail closed (`false`) and leave `self.state`
    /// untouched.
    pub fn step(&mut self, req: &Request) -> bool {
        self.request(req, ()).is_some()
    }

    /// Read the gate's current [`State`] (for inspection or persistence).
    #[inline]
    pub fn state(&self) -> &State {
        &self.state
    }

    /// Restore a previously persisted [`State`].
    #[inline]
    pub fn restore_state(&mut self, state: State) {
        self.state = state;
    }

    /// Read the current scalar state values (mirrors `core/gdp.ts`'s `gate.values()`).
    #[inline]
    pub fn values(&self) -> &IndexMap<String, u64> {
        &self.state.scalars
    }

    /// Inspect the underlying [`Machine`].
    #[inline]
    pub fn machine(&self) -> &Machine {
        &self.machine
    }

    /// Name of the gated flag.
    #[inline]
    pub fn flag(&self) -> &str {
        &self.flag
    }

    /// Fixed parameters bound to this gate.
    #[inline]
    pub fn params(&self) -> &Env {
        &self.params
    }

    /// Kernel-checked [`Verdict`] justifying this gate.
    #[inline]
    pub fn verdict(&self) -> &Verdict {
        &self.verdict
    }
}

impl<Tag: ProofTag> Gate<Tag> {
    /// Human-readable proof tag name (`Tag::NAME`).
    #[inline]
    pub const fn kind(&self) -> &'static str {
        Tag::NAME
    }
}

//! Untrusted discovery, invariant inference, k-induction, BMC, Craig interpolation (IMC),
//! cyclic proofs, loop ranking, liveness synthesis, nontermination recurrent sets,
//! existential witnessing, segment acceleration, counterexample minimization,
//! machine composition, relational two-run laws, and distributed environment lifting.
//!
//! SOUNDNESS INVARIANT: Nothing in this crate is trusted. Every proven verdict is verified by
//! `gdp_wired_kernel` (`check_laws`, `check_k_induction`, `refuse_cyclic`, `check_recur`,
//! `check_ghosted_laws`, `check`), and every counterexample / bounded / accelerated / minimized
//! run is replayed and confirmed against the reference evaluator (`init_state`, `allowed`,
//! `step_state`, `eval_law`).

pub mod accel;
pub mod bmc;
pub mod compose;
pub mod cycles;
pub mod cyclic;
pub mod exists;
pub mod infer;
pub mod interp;
pub mod kind;
pub mod live;
pub mod minimize;
pub mod nonterm;
pub mod relational;
pub mod system;
pub(crate) mod util;

pub use gdp_wired_solver::*;

pub use accel::{
    AcceleratedRun, AcceleratedSegment, find_accelerated_refutation, replay_accelerated,
};
pub use bmc::{BmcOptions, BoundedRun, confirm_bounded_run, find_bounded_run};
pub use compose::{ghost, interleave, product, refinement, steps_machine};
pub use cycles::find_rank;
pub use cyclic::{loop_to_cyclic, machine_to_cyclic, prove_cyclic};
pub use exists::prove_some;
pub use infer::{
    InferOptions, Inferred, InferredLaw, generate_candidates, infer_laws, prove_with_inference,
};
pub use interp::{extract_interpolant, imc_prove};
pub use kind::{prove_k_induction, prove_k_induction_with_k};
pub use live::find_leads_to;
pub use minimize::minimize_run;
pub use nonterm::find_never_ends;
pub use relational::{TwoRunSpec, agreement, isolation, noninterference, prove_two_runs};
pub use system::{EnvSpec, IsolationLevel, in_env};

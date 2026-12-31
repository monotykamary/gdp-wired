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
pub mod game_synth;
pub mod infer;
pub mod interp;
pub mod kind;
pub mod live;
pub mod minimize;
pub mod nonterm;
pub mod proof_reflex;
pub mod relational;
pub mod system;
pub(crate) mod util;

pub use gdp_wired_solver::*;

pub use accel::{
    AcceleratedRun, AcceleratedSegment, find_accelerated_refutation, replay_accelerated,
};
pub use bmc::{BmcOptions, BoundedRun, confirm_bounded_run, find_bounded_run};
pub use compose::{ghost, interleave, product, refinement, steps_machine};
pub use cyclic::{loop_to_cyclic, machine_to_cyclic, prove_cyclic};
pub use exists::prove_some;
pub use game_synth::{
    AdversaryCycle, EnergyCounterexample, EnergyInvariantVerdict, EnergySolution, KarpResult,
    MeanPayoffMethod, MeanPayoffSolution, NegativeCycle, ParityEdge, ParityGame, ParitySolution,
    ParityStats, Player, SuccinctMeasure, WeightedEdge, WeightedGame, compare_ordered_bits,
    compare_succinct_measure, extract_adversary_cycle, karp_min_cycle_mean, prog_succinct,
    solve_energy_game, solve_mean_payoff_game, solve_parity_game, synthesize_energy_invariant,
    synthesize_leads_to_with_games, synthesize_loop_nonterm_with_games,
    synthesize_loop_rank_with_games, verify_energy_solution, verify_mean_payoff_solution,
    verify_parity_solution,
};
pub use infer::{
    InferOptions, Inferred, InferredLaw, generate_candidates, infer_laws, prove_with_inference,
};
pub use interp::{extract_interpolant, imc_prove};
pub use kind::{prove_k_induction, prove_k_induction_with_k};
pub use minimize::minimize_run;
pub use nonterm::find_never_ends;
pub use proof_reflex::{
    ALL_COMPARISON_SHAPES, ALL_GUARD_TEMPLATES, ALL_KEY_ARITY_BUCKETS, CandidateFeatures,
    CandidateTuning, ComparisonShape, DistillOptions, GuardTemplate, GuardWeights, KeyArityBucket,
    KeyArityWeights, PROOF_REFLEX_SCHEMA, ProofReflexProvenance, ProofReflexTable,
    ProofTraceSummary, ShapeWeights, TreeTraceFeatures, active_proof_reflex_table,
    canonical_table_json, distill_proof_reflex_table, extract_dag_cert_features,
    extract_law_candidate_features, extract_tree_features, key_arity_bucket_of,
    parse_proof_reflex_table, proof_reflex_table_hash, score_candidate_features,
    score_law_candidate, set_active_proof_reflex_table, sha256_hex,
};
pub use relational::{TwoRunSpec, agreement, isolation, noninterference, prove_two_runs};
pub use system::{EnvSpec, IsolationLevel, in_env};

/// Synthesizes a linear, lexicographic, or game-theoretic (parity / amortized energy potential)
/// ranking function for `lp` under `laws`, strictly verified by `gdp_wired_solver::prove_loop`.
pub fn find_rank(
    lp: &gdp_wired_ir::Loop,
    laws: &[gdp_wired_ir::Law],
    opts: &mut gdp_wired_solver::ProveOptions,
) -> Option<Vec<gdp_wired_ir::E>> {
    if let Some(rank) = cycles::find_rank(lp, laws, opts) {
        return Some(rank);
    }
    if !opts.budget.exhausted() {
        return game_synth::synthesize_loop_rank_with_games(lp, laws, opts);
    }
    None
}

/// Synthesizes a liveness ranking function for `from ~> to`, falling back to parity / mean-payoff
/// game potential synthesis when standard term-rank search gets stuck. Strictly verified by
/// `gdp_wired_solver::prove_liveness`.
pub fn find_leads_to(
    m: &gdp_wired_ir::Machine,
    laws: &[gdp_wired_ir::Law],
    from: &gdp_wired_ir::C,
    to: &gdp_wired_ir::C,
    helpful: Vec<gdp_wired_ir::Helpful>,
    fairness: gdp_wired_ir::Fairness,
    opts: &mut gdp_wired_solver::ProveOptions,
) -> (gdp_wired_ir::Verdict, Option<Vec<gdp_wired_ir::E>>) {
    let (v, rank) = live::find_leads_to(m, laws, from, to, helpful.clone(), fairness, opts);
    if v.proven && v.checked {
        return (v, rank);
    }
    if !opts.budget.exhausted() {
        let (gv, grank) =
            game_synth::synthesize_leads_to_with_games(m, laws, from, to, helpful, fairness, opts);
        if gv.proven && gv.checked {
            return (gv, grank);
        }
    }
    (v, rank)
}

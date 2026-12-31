//! Trusted kernel for gdp-wired (exact 1:1 Rust port of `core/check.ts`,
//! `kernel/word-division.ts`, `kernel/kernel.ts`, and `kernel/cyclic.ts`).

pub mod big_kernel;
pub mod check;
pub mod counts_ghost;
pub mod cyclic;
pub mod dag_cert;
pub mod kernel;
pub mod obligations;
pub mod qkernel;
pub mod rup;
pub mod sos_leaf;
pub mod word_division;

pub use gdp_wired_ir::*;
pub use rup::*;

pub use big_kernel::{
    BigCellParts, BigPath, BigPathAtom, bcanon, bcanon_flip, cell_parts_big, check_big,
    check_big_at, check_laws_big, check_step_laws_big, decide_big, decided_big, facts_big,
    leaf_constraints_big, linear_big, truth_big, try_decided_big, try_facts_big,
    try_leaf_constraints_big, try_linear_big, try_truth_big, with_products_big,
};
pub use check::{check_refutation, check_refutation_big, check_witness, check_witness_big};
pub use counts_ghost::{
    Count, CountCert, CountDecl, CountInst, CountedGoal, CountedObligation, CountedProof,
    FrameCut, GhostMap, Ghosted, LemmaCut, LinCut, MapRead, MonoCut, check_counted,
    check_counted_laws, check_ghosted_laws, check_goal_lemmas, check_mc, count_hyp, count_hyps,
    counted_goal, counted_obligations, counted_ok, counts_scope, frame_active, frame_ok,
    frame_path, frame_rows, ghosted_machine, ghosted_ok, lemma_path, lin_active, lin_ok, lin_rows,
    mc_goal, mono_active, mono_ok, mono_rows, post_name, simp_c, simp_e, some_of_ghosts_ok,
    state_counts, truth_k, when_path, wit_fresh,
};
pub use cyclic::{
    base_hyps, check_cyclic, descent_goal, facts_avoid, inst_hyps, lex_lt, main_goal,
    premise_goal, refuse_cyclic, use_hyps,
};
pub use dag_cert::{
    DAG_CERT_FORMAT, DAG_CERT_VERSION, DagCert, DagCertNode, DagLit, check_dag_cert,
    check_dag_cert_json, check_dag_goal, dag_lit_key, decode_dag_cert_json, encode_dag_cert_json,
    tree_to_dag_cert,
};
pub use kernel::{
    CellParts, Path, PathAtom, atom_of, canon, canon_flip, cell_parts, check, check_at,
    column_term, decide, decided, factors_of, facts, is_cell, is_monomial, key_parts,
    leaf_constraints, linear, plain_map, snapshot_kernel_term_state, term_column, term_rows,
    truth, try_decided, try_facts, try_leaf_constraints, try_linear, try_term_rows, try_truth,
    tuple_and, tuple_eq, with_products,
};
pub use obligations::{
    EachParts, LivenessParts, MapSubst, RecurCase, RecurCases, Subst, SumParts, assumed, bound_of,
    case_goals, check_k_induction, check_laws, check_recur, check_recur_cases, check_step_laws,
    cover_goal, cross_free, each_parts, finite_bound, finite_law_bound, fold_obligations,
    fold_pinned, history_machine, k_induction_start, k_induction_steps, kernel_false_c,
    kernel_true_c, key_term, liveness_helpful, liveness_levels, liveness_parts, liveness_ranks,
    loop_liveness, loop_machine, loop_obligations, map_arities, natural, natural_c, obligations,
    pin_c, plain_key, plain_key_e, plain_of, progress_obligations, projected, projected_c,
    recur_goal, refuse_laws, scope, side_goals, state_name, step_law_obligations, step_zone,
    strongly, subst_c, subst_e, sum_covers, sum_machine, sum_parts, sum_runtime, try_subst_c,
    try_subst_e, witnesses_of,
};
pub use qkernel::{
    LF, QObligations, QRow, check_q_machine, check_q_tree, check_q_tree_at, q_dec, q_dif, q_facts,
    q_leaf_rows, q_lin, q_linear, q_obligations, q_occurs_c, q_occurs_e, q_subst_c, q_subst_e,
    q_true, q_truth, rat_norm, try_q_facts, try_q_leaf_rows, try_q_linear, try_q_truth,
};
pub use sos_leaf::{
    AffineForm, QuadImpliesCert, QuadPoly, SosCert, SosLeafData, SosTerm, SosTree, canon_poly,
    check_quad_implies, check_sos, check_sos_goal, check_sos_refute, check_sos_tree_at,
    combine_hyps, eval_affine, eval_quad, expand_sos_terms, mul_affine, quad_add, quad_scale,
    square_affine,
};
pub use word_division::{
    WordDivisionPart, WordDivisionSpec, has_word_division, has_word_division_c,
    has_word_division_e, has_word_division_fold, has_word_division_instances,
    has_word_division_law, has_word_division_machine, has_word_division_map_update,
    has_word_division_progress, has_word_division_step_law, parse_word_division_name,
    word_division_args, word_division_facts, word_division_key, word_division_name,
    word_division_value,
};

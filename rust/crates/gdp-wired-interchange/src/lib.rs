//! Interchange v1.0 / v1.1 / v1.2 JSON certificate codec and standalone checker
//! (1:1 Rust port of `interchange/format.ts`, `interchange/check.ts`, and `interchange/cli.ts`).

pub mod check;
pub mod format;

pub use check::{
    Claim, Report, check_certificate, check_document, decided_by, goals_of, try_goals_of,
};
pub use format::{
    Certificate, Columns, DagGoalCert, FORMAT, FormatError, GoalCert, KINDS, QGoalCert, Rank,
    VERSION, VERSIONS, dec_c, dec_dag_cert, dec_e, dec_law, dec_lin, dec_machine, dec_qc, dec_qe,
    dec_tree, enc_c, enc_dag_cert, enc_e, enc_law, enc_lin, enc_machine, enc_qc, enc_qe, enc_tree,
    from_interchange, resolved, same_json, to_interchange,
};

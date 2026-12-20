//! Trusted RUP/DRAT propositional refutation checker (~200 LOC, panic-free, zero solver trust).
//!
//! Verifies unsatisfiability proofs (`RupProof`) produced by an untrusted SAT solver against a
//! CNF formula using Reverse Unit Propagation (RUP) with 2-watched-literals propagation, plus an
//! independent SAT model checker (`check_sat_model`).

use serde::{Deserialize, Serialize};
use std::collections::HashMap;

/// Maximum variable index accepted by `check_rup` (guards against malformed OOM inputs).
const MAX_RUP_VARS: usize = 16_000_000;

/// DIMACS-style signed literal: `+v` for variable `v >= 1`, `-v` for `!v`.
/// Never `0` and never `i32::MIN`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct Lit(pub i32);

impl Lit {
    /// Returns `true` iff this literal is valid (neither `0` nor `i32::MIN`).
    #[inline]
    pub const fn is_valid(self) -> bool {
        self.0 != 0 && self.0 != i32::MIN
    }

    /// Returns the 1-based variable index if this literal is valid.
    #[inline]
    pub const fn var(self) -> Option<usize> {
        if self.is_valid() {
            Some(self.0.unsigned_abs() as usize)
        } else {
            None
        }
    }

    /// Returns the negated literal if valid.
    #[inline]
    pub const fn neg(self) -> Option<Lit> {
        if self.is_valid() {
            Some(Lit(-self.0))
        } else {
            None
        }
    }

    /// Returns `true` iff this is a positive literal (`+v`).
    #[inline]
    pub const fn is_pos(self) -> bool {
        self.0 > 0
    }

    /// Construct a positive literal `+var` (`1 <= var <= i32::MAX`).
    #[inline]
    pub const fn pos(var: usize) -> Option<Lit> {
        if var == 0 || var > i32::MAX as usize {
            None
        } else {
            Some(Lit(var as i32))
        }
    }

    /// Construct a negative literal `-var` (`1 <= var <= i32::MAX`).
    #[inline]
    pub const fn neg_var(var: usize) -> Option<Lit> {
        if var == 0 || var > i32::MAX as usize {
            None
        } else {
            Some(Lit(-(var as i32)))
        }
    }
}

/// A propositional clause (disjunction of signed literals).
pub type Clause = Vec<Lit>;

/// A single RUP/DRAT proof step: add a RUP-implied clause or delete an active clause.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum RupStep {
    Add(Clause),
    Delete(Clause),
}

/// A sequence of RUP/DRAT proof steps culminating in the empty clause `Add(vec![])`.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct RupProof {
    pub steps: Vec<RupStep>,
}

#[inline]
fn lit_index(lit: Lit) -> usize {
    ((lit.0.unsigned_abs() as usize) << 1) | usize::from(lit.0 < 0)
}

#[inline]
fn lit_val(assign: &[i8], lit: Lit) -> i8 {
    let v = assign[lit.0.unsigned_abs() as usize];
    if lit.0 > 0 { v } else { -v }
}

/// Enqueue `lit` as TRUE on `trail`. Returns `false` on contradiction.
#[inline]
fn enqueue(assign: &mut [i8], trail: &mut Vec<Lit>, lit: Lit) -> bool {
    let v = lit.0.unsigned_abs() as usize;
    let want: i8 = if lit.0 > 0 { 1 } else { -1 };
    let cur = assign[v];
    if cur == want {
        true
    } else if cur == -want {
        false
    } else {
        assign[v] = want;
        trail.push(lit);
        true
    }
}

/// Sort and deduplicate `clause`; returns `(canonical_clause, is_tautology)`.
fn canonicalize(clause: &[Lit]) -> (Vec<Lit>, bool) {
    let mut out = clause.to_vec();
    out.sort_unstable_by_key(|l| (l.0.unsigned_abs(), l.0 < 0));
    out.dedup();
    let taut = out.windows(2).any(|w| w[0].0 == -w[1].0);
    (out, taut)
}

struct RupChecker {
    clauses: Vec<Vec<Lit>>,
    alive: Vec<bool>,
    watches: Vec<Vec<usize>>,
    unit_clauses: Vec<(usize, Lit)>,
    empty_count: usize,
    by_key: HashMap<Vec<Lit>, Vec<usize>>,
    assign: Vec<i8>,
    trail: Vec<Lit>,
}

impl RupChecker {
    fn new(max_var: usize) -> Self {
        Self {
            clauses: Vec::new(),
            alive: Vec::new(),
            watches: vec![Vec::new(); (max_var + 1) * 2],
            unit_clauses: Vec::new(),
            empty_count: 0,
            by_key: HashMap::new(),
            assign: vec![0; max_var + 1],
            trail: Vec::new(),
        }
    }

    fn add_clause(&mut self, clause: &[Lit]) {
        let (canon, taut) = canonicalize(clause);
        if taut {
            return;
        }
        let cid = self.clauses.len();
        self.alive.push(true);
        self.by_key.entry(canon.clone()).or_default().push(cid);
        match canon.len() {
            0 => {
                self.empty_count += 1;
                self.clauses.push(canon);
            }
            1 => {
                self.unit_clauses.push((cid, canon[0]));
                self.clauses.push(canon);
            }
            _ => {
                self.watches[lit_index(canon[0])].push(cid);
                self.watches[lit_index(canon[1])].push(cid);
                self.clauses.push(canon);
            }
        }
    }

    fn delete_clause(&mut self, clause: &[Lit]) {
        let (canon, taut) = canonicalize(clause);
        if taut {
            return;
        }
        if let Some(ids) = self.by_key.get_mut(&canon) {
            if let Some(cid) = ids.pop() {
                self.alive[cid] = false;
                if canon.is_empty() {
                    self.empty_count = self.empty_count.saturating_sub(1);
                }
            }
        }
    }

    /// Check whether `clause` is RUP-implied by the currently active clauses.
    fn is_rup(&mut self, clause: &[Lit]) -> bool {
        if self.empty_count > 0 {
            return true;
        }
        let mut conflict = false;
        // Assume the negation of every literal in `clause`.
        for &lit in clause {
            if !enqueue(&mut self.assign, &mut self.trail, Lit(-lit.0)) {
                conflict = true;
                break;
            }
        }
        // Enqueue every active unit clause.
        if !conflict {
            for &(cid, u) in &self.unit_clauses {
                if self.alive[cid] && !enqueue(&mut self.assign, &mut self.trail, u) {
                    conflict = true;
                    break;
                }
            }
        }
        // Unit propagation to fixpoint using 2-watched literals.
        let mut qhead = 0;
        while !conflict && qhead < self.trail.len() {
            let p = self.trail[qhead];
            qhead += 1;
            let false_lit = Lit(-p.0);
            let widx = lit_index(false_lit);
            let mut list = std::mem::take(&mut self.watches[widx]);
            let mut i = 0;
            let mut j = 0;
            while i < list.len() {
                let cid = list[i];
                i += 1;
                if !self.alive[cid] {
                    continue;
                }
                let c = &mut self.clauses[cid];
                if c[0] == false_lit {
                    c.swap(0, 1);
                }
                if lit_val(&self.assign, c[0]) == 1 {
                    list[j] = cid;
                    j += 1;
                    continue;
                }
                let mut moved = false;
                for k in 2..c.len() {
                    if lit_val(&self.assign, c[k]) != -1 {
                        c.swap(1, k);
                        self.watches[lit_index(c[1])].push(cid);
                        moved = true;
                        break;
                    }
                }
                if moved {
                    continue;
                }
                list[j] = cid;
                j += 1;
                if !enqueue(&mut self.assign, &mut self.trail, c[0]) {
                    conflict = true;
                    break;
                }
            }
            while i < list.len() {
                list[j] = list[i];
                i += 1;
                j += 1;
            }
            list.truncate(j);
            self.watches[widx] = list;
        }
        // Undo all temporary assignments (2-watch invariants stay valid when all vars are 0).
        for &p in &self.trail {
            self.assign[p.0.unsigned_abs() as usize] = 0;
        }
        self.trail.clear();
        conflict
    }
}

/// Verify a RUP/DRAT unsatisfiability proof `proof` against `cnf`.
///
/// Returns `true` **iff**:
/// 1. Every literal in `cnf` and `proof` is valid (`!= 0`, `!= i32::MIN`) and within variable bounds.
/// 2. Every `RupStep::Add(c)` is RUP-implied by the currently active clauses.
/// 3. The proof derives the empty clause `RupStep::Add(vec![])`.
pub fn check_rup(cnf: &[Clause], proof: &RupProof) -> bool {
    let mut max_var: usize = 0;
    for clause in cnf {
        for &lit in clause {
            let Some(v) = lit.var() else {
                return false;
            };
            if v > MAX_RUP_VARS {
                return false;
            }
            if v > max_var {
                max_var = v;
            }
        }
    }
    for step in &proof.steps {
        let clause = match step {
            RupStep::Add(c) | RupStep::Delete(c) => c,
        };
        for &lit in clause {
            let Some(v) = lit.var() else {
                return false;
            };
            if v > max_var {
                return false;
            }
        }
    }

    let mut checker = RupChecker::new(max_var);
    for clause in cnf {
        checker.add_clause(clause);
    }
    for step in &proof.steps {
        match step {
            RupStep::Add(clause) => {
                if !checker.is_rup(clause) {
                    return false;
                }
                if clause.is_empty() {
                    return true;
                }
                checker.add_clause(clause);
            }
            RupStep::Delete(clause) => {
                checker.delete_clause(clause);
            }
        }
    }
    false
}

/// Independently check that a 1-indexed boolean assignment `model` (`model[v]` is the truth value
/// of DIMACS variable `v >= 1`; `model[0]` is unused) satisfies every clause in `cnf`.
///
/// Returns `false` if any literal is invalid, any variable is out of bounds for `model`, or any
/// clause is falsified.
pub fn check_sat_model(cnf: &[Clause], model: &[bool]) -> bool {
    for clause in cnf {
        let mut satisfied = false;
        for &lit in clause {
            let Some(v) = lit.var() else {
                return false;
            };
            let Some(&val) = model.get(v) else {
                return false;
            };
            if (lit.0 > 0 && val) || (lit.0 < 0 && !val) {
                satisfied = true;
            }
        }
        if !satisfied {
            return false;
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    fn cl(lits: &[i32]) -> Clause {
        lits.iter().copied().map(Lit).collect()
    }

    #[test]
    fn accepts_simple_contradiction_and_learned_clauses_with_deletions() {
        // (1 v 2) & (1 v -2) & (-1 v 2) & (-1 v -2) -> UNSAT
        let cnf = vec![cl(&[1, 2]), cl(&[1, -2]), cl(&[-1, 2]), cl(&[-1, -2])];
        let proof = RupProof {
            steps: vec![
                RupStep::Add(cl(&[1])),
                // Delete redundant original clauses (with swapped literal order and dup)
                RupStep::Delete(cl(&[2, 1, 2])),
                RupStep::Delete(cl(&[-2, 1])),
                RupStep::Add(cl(&[2])),
                RupStep::Add(cl(&[])),
            ],
        };
        assert!(check_rup(&cnf, &proof));
    }

    #[test]
    fn accepts_pigeonhole_3_into_2_unsat_proof() {
        // PHP(3, 2): 3 pigeons (p1,p2,p3), 2 holes (h1,h2)
        // Variables: p_{i,j} = 2*(i-1) + j -> 1..=6
        // At least one hole per pigeon:
        //   (1 v 2), (3 v 4), (5 v 6)
        // At most one pigeon per hole:
        //   (-1 v -3), (-1 v -5), (-3 v -5)
        //   (-2 v -4), (-2 v -6), (-4 v -6)
        let cnf = vec![
            cl(&[1, 2]),
            cl(&[3, 4]),
            cl(&[5, 6]),
            cl(&[-1, -3]),
            cl(&[-1, -5]),
            cl(&[-3, -5]),
            cl(&[-2, -4]),
            cl(&[-2, -6]),
            cl(&[-4, -6]),
        ];
        // Valid RUP derivation:
        // Assume -1, -3 -> (1 v 2) => 2, (3 v 4) => 4, (-2 v -4) conflict! So (1 v 3) is RUP.
        // Wait: (1 v 3) with (-1 v -3) doesn't yet force 5; better:
        // Add (-1): assume 1 => -3 (from -1,-3) => 4 (from 3,4), and -5 (from -1,-5) => 6 (from 5,6), conflict on (-4,-6)!
        // Add (2): assume -2 => 1 => conflict (since -1 is already active)!
        // Add (-4): assume 4 => conflict with (2) and (-2,-4)!
        // Add (3): assume -3 => 4 => conflict!
        // Add (-5): assume 5 => conflict with (3) and (-3,-5)!
        // Add (6): assume -6 => 5 => conflict!
        // Add ([]): 2 & 6 conflict on (-2,-6)!
        let proof = RupProof {
            steps: vec![
                RupStep::Add(cl(&[-1])),
                RupStep::Delete(cl(&[-3, -1])),
                RupStep::Add(cl(&[2])),
                RupStep::Add(cl(&[-4])),
                RupStep::Add(cl(&[3])),
                RupStep::Add(cl(&[-5])),
                RupStep::Add(cl(&[6])),
                RupStep::Add(cl(&[])),
            ],
        };
        assert!(check_rup(&cnf, &proof));
    }

    #[test]
    fn rejects_invalid_rup_step_missing_empty_clause_and_tampered_literals() {
        let cnf = vec![cl(&[1, 2]), cl(&[1, -2]), cl(&[-1, 2]), cl(&[-1, -2])];

        // Missing empty clause
        let incomplete = RupProof {
            steps: vec![RupStep::Add(cl(&[1])), RupStep::Add(cl(&[2]))],
        };
        assert!(!check_rup(&cnf, &incomplete));

        // Invalid RUP step on a SAT formula
        let sat_cnf = vec![cl(&[1, 2]), cl(&[-1, 2])];
        let bogus_step = RupProof {
            steps: vec![RupStep::Add(cl(&[-2])), RupStep::Add(cl(&[]))],
        };
        assert!(!check_rup(&sat_cnf, &bogus_step));

        // Tampered literal: Lit(0)
        let zero_lit = RupProof {
            steps: vec![RupStep::Add(cl(&[0])), RupStep::Add(cl(&[]))],
        };
        assert!(!check_rup(&cnf, &zero_lit));

        // Tampered literal: Lit(i32::MIN)
        let min_lit = RupProof {
            steps: vec![RupStep::Add(cl(&[i32::MIN])), RupStep::Add(cl(&[]))],
        };
        assert!(!check_rup(&cnf, &min_lit));

        // Out-of-bounds variable in proof
        let oob_lit = RupProof {
            steps: vec![RupStep::Add(cl(&[3])), RupStep::Add(cl(&[]))],
        };
        assert!(!check_rup(&cnf, &oob_lit));

        // Deleting a crucial clause before using it breaks RUP
        let deleted_needed = RupProof {
            steps: vec![
                RupStep::Delete(cl(&[-1, -2])),
                RupStep::Add(cl(&[1])),
                RupStep::Add(cl(&[])),
            ],
        };
        assert!(!check_rup(&cnf, &deleted_needed));

        // Invalid literal in CNF itself
        let bad_cnf = vec![cl(&[0, 1]), cl(&[-1])];
        let empty_proof = RupProof {
            steps: vec![RupStep::Add(cl(&[]))],
        };
        assert!(!check_rup(&bad_cnf, &empty_proof));
    }

    #[test]
    fn check_sat_model_validates_assignments_and_bounds() {
        let cnf = vec![cl(&[1, 2]), cl(&[-1, 2]), cl(&[-2, 3])];
        // Model: var1=false, var2=true, var3=true (1-indexed; slot 0 unused)
        assert!(check_sat_model(&cnf, &[false, false, true, true]));
        // var1=true, var2=true, var3=true also satisfies all clauses
        assert!(check_sat_model(&cnf, &[false, true, true, true]));
        // var2=true, var3=false falsifies (-2 v 3)
        assert!(!check_sat_model(&cnf, &[false, false, true, false]));
        // Too-short model rejected
        assert!(!check_sat_model(&cnf, &[false, false, true]));
        // Empty clause is never satisfiable
        assert!(!check_sat_model(&[cl(&[])], &[false, true]));
        // Empty CNF is trivially satisfiable
        assert!(check_sat_model(&[], &[]));
        // Invalid literal in CNF rejected even when another literal in same clause is true
        assert!(!check_sat_model(&[cl(&[1, 0])], &[false, true]));
        assert!(!check_sat_model(&[cl(&[1, i32::MIN])], &[false, true]));
    }

    #[test]
    fn edge_cases_empty_tautology_dup_clauses_and_lit_helpers() {
        // Lit helpers
        assert!(Lit::pos(0).is_none());
        assert!(Lit::neg_var(0).is_none());
        assert_eq!(Lit::pos(3), Some(Lit(3)));
        assert_eq!(Lit::neg_var(3), Some(Lit(-3)));
        assert_eq!(Lit(3).neg(), Some(Lit(-3)));
        assert!(Lit(3).is_pos());
        assert!(!Lit(-3).is_pos());
        assert!(!Lit(0).is_valid());
        assert!(!Lit(i32::MIN).is_valid());
        assert!(Lit(i32::MIN).neg().is_none());

        // Empty CNF with empty proof or Add([]) is rejected (SAT)
        assert!(!check_rup(&[], &RupProof { steps: vec![] }));
        assert!(!check_rup(&[], &RupProof { steps: vec![RupStep::Add(vec![])] }));

        // CNF containing empty clause directly
        assert!(check_rup(&[vec![]], &RupProof { steps: vec![RupStep::Add(vec![])] }));
        // Deleting the only empty clause makes it SAT again
        assert!(!check_rup(
            &[vec![]],
            &RupProof {
                steps: vec![RupStep::Delete(vec![]), RupStep::Add(vec![])],
            }
        ));

        // Duplicate literals in CNF clauses ([1, 1] & [-1, -1]) and tautology ([1, -1])
        let dup_cnf = vec![cl(&[1, -1]), cl(&[1, 1]), cl(&[-1, -1])];
        assert!(check_rup(&dup_cnf, &RupProof { steps: vec![RupStep::Add(vec![])] }));

        // Two copies of a clause: deleting ONE copy leaves the other copy active
        let multi_cnf = vec![cl(&[1, 2]), cl(&[2, 1]), cl(&[1, -2]), cl(&[-1, 2]), cl(&[-1, -2])];
        let proof_one_del = RupProof {
            steps: vec![
                RupStep::Delete(cl(&[1, 2])),
                RupStep::Add(cl(&[1])),
                RupStep::Add(cl(&[2])),
                RupStep::Add(cl(&[])),
            ],
        };
        assert!(check_rup(&multi_cnf, &proof_one_del));
    }
}

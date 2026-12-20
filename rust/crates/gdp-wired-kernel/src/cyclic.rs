//! Trusted cyclic proof checker (1:1 port of `kernel/cyclic.ts` and `Cyclic.lean`).

use crate::kernel::check;
use crate::obligations::{
    Subst, has_all_c, has_all_e, has_flag_c, has_flag_e, kernel_false_c, reads_key_c, subst_c,
    subst_e,
};
use gdp_wired_ir::{C, CInst, CNode, Cyclic, E, Fact, Goal, Use};
use indexmap::IndexMap;
use std::collections::HashSet;

/// Lexicographic `<` on natural rank tuples (matches `cyclic.ts`'s `lexLt` and `Cyclic.lean`'s `lexLtC`).
pub fn lex_lt(as_rank: &[E], bs_rank: &[E]) -> C {
    if as_rank.is_empty() || bs_rank.is_empty() {
        kernel_false_c()
    } else {
        C::or(vec![
            C::lt(as_rank[0].clone(), bs_rank[0].clone()),
            C::and(vec![
                C::eq(as_rank[0].clone(), bs_rank[0].clone()),
                lex_lt(&as_rank[1..], &bs_rank[1..]),
            ]),
        ])
    }
}

fn sub(s: &IndexMap<String, E>) -> Subst {
    Subst::vars_only(s.clone())
}

fn keyed(keys: &[String], at: &[E]) -> IndexMap<String, E> {
    keys.iter()
        .zip(at.iter())
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect()
}

pub fn inst_hyps(facts: &[Fact], insts: &[CInst]) -> Vec<C> {
    let mut out = Vec::new();
    for p in insts {
        if let Some(f) = facts.get(p.fact) {
            out.push(subst_c(&f.holds, &sub(&keyed(&f.keys, &p.at))));
        }
    }
    out
}

pub fn base_hyps(facts: &[Fact], n: &CNode) -> Vec<C> {
    let mut out = n.hyps.clone();
    out.extend(inst_hyps(facts, &n.insts));
    out
}

pub fn use_hyps(nodes: &[CNode], uses: &[Use]) -> Vec<C> {
    let mut out = Vec::new();
    for u in uses {
        if let Some(m) = nodes.get(u.node) {
            out.push(C::or(vec![
                C::not(u.guard.clone()),
                subst_c(&m.concl, &sub(&u.subst)),
            ]));
        }
    }
    out
}

pub fn main_goal(facts: &[Fact], nodes: &[CNode], n: &CNode) -> Goal {
    let mut hyps = base_hyps(facts, n);
    hyps.extend(use_hyps(nodes, &n.uses));
    hyps.push(C::not(n.concl.clone()));
    Goal::new(n.name.clone(), hyps)
}

pub fn premise_goal(facts: &[Fact], n: &CNode, u: &Use, c: &C, i: usize) -> Goal {
    let mut hyps = base_hyps(facts, n);
    hyps.push(u.guard.clone());
    hyps.push(C::not(subst_c(c, &sub(&u.subst))));
    Goal::new(
        format!("{}: use of node {}, its hypothesis {i}", n.name, u.node),
        hyps,
    )
}

pub fn descent_goal(facts: &[Fact], n: &CNode, u: &Use, m: &CNode) -> Goal {
    let mut hyps = base_hyps(facts, n);
    hyps.push(u.guard.clone());
    let s = sub(&u.subst);
    let m_rank: Vec<E> = m.rank.iter().map(|e| subst_e(e, &s)).collect();
    hyps.push(C::not(lex_lt(&m_rank, &n.rank)));
    Goal::new(
        format!("{}: use of node {}, its rank below", n.name, u.node),
        hyps,
    )
}

fn plain_c(c: &C) -> bool {
    !has_flag_c(c) && !has_all_c(c)
}

fn plain_e(e: &E) -> bool {
    !has_flag_e(e) && !has_all_e(e)
}

pub fn facts_avoid(facts: &[Fact], subst: &IndexMap<String, E>) -> bool {
    subst.keys().all(|v| {
        facts
            .iter()
            .all(|f| f.keys.iter().any(|k| k == v) || !reads_key_c(&f.holds, v))
    })
}

/// Returns the first reason why `p` is refused, or `None` when the cyclic proof checks completely.
pub fn refuse_cyclic(p: &Cyclic) -> Option<String> {
    let facts = &p.facts;
    let nodes = &p.nodes;
    let all_plain = facts.iter().all(|f| plain_c(&f.holds))
        && nodes.iter().all(|n| {
            n.hyps.iter().all(plain_c)
                && plain_c(&n.concl)
                && n.rank.iter().all(plain_e)
                && n.insts.iter().all(|ins| ins.at.iter().all(plain_e))
                && n.uses
                    .iter()
                    .all(|u| u.subst.values().all(plain_e) && plain_c(&u.guard))
        });
    if !all_plain {
        return Some("a flag or a quantifier (no cyclic proof reads one)".into());
    }
    for f in facts {
        let uniq: HashSet<&str> = f.keys.iter().map(|s| s.as_str()).collect();
        if uniq.len() != f.keys.len() {
            return Some(format!("fact {}: a key twice", f.name));
        }
    }
    for n in nodes {
        if !check(&main_goal(facts, nodes, n), &n.main) {
            return Some(format!("{}: its goal", n.name));
        }
        for (j, u) in n.uses.iter().enumerate() {
            let Some(m) = nodes.get(u.node) else {
                return Some(format!("{}: use {j} names no node", n.name));
            };
            if m.rank.len() != n.rank.len() {
                return Some(format!(
                    "{}: use {j} compares ranks of different lengths",
                    n.name
                ));
            }
            if !facts_avoid(facts, &u.subst) {
                return Some(format!(
                    "{}: use {j} assigns a variable a fact reads",
                    n.name
                ));
            }
            if m.hyps.len() != u.premises.len() {
                return Some(format!(
                    "{}: use {j} has {} premise trees for {} hypotheses",
                    n.name,
                    u.premises.len(),
                    m.hyps.len()
                ));
            }
            for (i, c) in m.hyps.iter().enumerate() {
                if !check(&premise_goal(facts, n, u, c, i), &u.premises[i]) {
                    return Some(format!(
                        "{}: use {j}, hypothesis {i} of {}",
                        n.name, m.name
                    ));
                }
            }
            if !check(&descent_goal(facts, n, u, m), &u.descent) {
                return Some(format!("{}: use {j} doesn't lower the rank", n.name));
            }
        }
    }
    None
}

pub fn check_cyclic(p: &Cyclic) -> bool {
    refuse_cyclic(p).is_none()
}

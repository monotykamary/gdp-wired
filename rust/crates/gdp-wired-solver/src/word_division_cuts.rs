//! Untrusted local carry-lemma cuts for 64-bit word-division goals (1:1 port of
//! `kernel/word-division-cuts.ts`).
//!
//! Avoids combining four 16-bit radix columns into an unsafe 2^64 intermediate by proving
//! `c_i = multiplicationCarry_i + additionCarry_i` one column at a time. Every branch and
//! the final tree are verified by `gdp_wired_kernel::check` / `check_at`.

use gdp_wired_ir::{C, E, Goal, Lin, Tree};
use gdp_wired_kernel::{
    Path, PathAtom, WordDivisionPart, canon, check, check_at, linear, parse_word_division_name,
    word_division_args, word_division_name,
};
use indexmap::IndexMap;
use std::collections::HashSet;

fn walk_c_for_word_div(c: &C, found: &mut Option<E>, modular: &mut bool, seen_c: &mut HashSet<C>, seen_e: &mut HashSet<E>) {
    if !seen_c.insert(c.clone()) {
        return;
    }
    match c {
        C::Flag { .. } => {}
        C::All { c: inner, .. } => walk_c_for_word_div(inner, found, modular, seen_c, seen_e),
        C::Not { x } => walk_c_for_word_div(x, found, modular, seen_c, seen_e),
        C::And { xs } | C::Or { xs } => {
            for y in xs {
                walk_c_for_word_div(y, found, modular, seen_c, seen_e);
            }
        }
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            walk_e_for_word_div(a, found, modular, seen_c, seen_e);
            walk_e_for_word_div(b, found, modular, seen_c, seen_e);
        }
    }
}

fn walk_e_for_word_div(e: &E, found: &mut Option<E>, modular: &mut bool, seen_c: &mut HashSet<C>, seen_e: &mut HashSet<E>) {
    if !seen_e.insert(e.clone()) {
        return;
    }
    match e {
        E::Var { .. } | E::Const { .. } => {}
        E::Get { map, key } => {
            if map == "mod$65536" {
                *modular = true;
            }
            if found.is_none() {
                if let Some(spec) = parse_word_division_name(map) {
                    if spec.width == 64 {
                        *found = Some(e.clone());
                    }
                }
            }
            walk_e_for_word_div(key, found, modular, seen_c, seen_e);
        }
        E::Mul { a, .. } | E::Proj { a, .. } => {
            walk_e_for_word_div(a, found, modular, seen_c, seen_e);
        }
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => {
            walk_e_for_word_div(a, found, modular, seen_c, seen_e);
            walk_e_for_word_div(b, found, modular, seen_c, seen_e);
        }
        E::If { c, then, els } => {
            walk_c_for_word_div(c, found, modular, seen_c, seen_e);
            walk_e_for_word_div(then, found, modular, seen_c, seen_e);
            walk_e_for_word_div(els, found, modular, seen_c, seen_e);
        }
    }
}

struct CutEntry {
    a: E,
    b: E,
    lin: Lin,
}

fn branch(p: &Path, lin: &Lin, holds: bool) -> Path {
    let mut out = p.clone();
    out.insert(
        canon(lin),
        PathAtom {
            lin: lin.clone(),
            holds,
        },
    );
    out
}

/// Attempts column-by-column carry cuts for 64-bit word division goals.
///
/// `prove(goal, path)` grows a proof tree for `goal` under `path`;
/// `widen(part, whole, tree, opaque, pp, wp)` widens a lemma tree onto `whole`.
pub fn word_division_cuts<P, W>(goal: &Goal, mut prove: P, mut widen: W) -> Option<Tree>
where
    P: FnMut(&Goal, &Path) -> Option<Tree>,
    W: FnMut(&Goal, &Goal, &Tree, &IndexMap<String, E>, &Path, &Path) -> Option<Tree>,
{
    let last_hyp = goal.hyps.last()?;
    let mut found = None;
    let mut modular = false;
    walk_c_for_word_div(
        last_hyp,
        &mut found,
        &mut modular,
        &mut HashSet::new(),
        &mut HashSet::new(),
    );
    let E::Get { key, .. } = found? else {
        return None;
    };
    if !modular {
        return None;
    }
    let args = word_division_args(&key, 64)?;
    if args.len() < 8 {
        return None;
    }

    let zero = E::konst(0);
    let sum_es = |xs: &[E]| -> E {
        xs.iter()
            .fold(zero.clone(), |acc, x| E::add(acc, x.clone()))
    };
    let get = |part: WordDivisionPart, i: usize| -> Option<E> {
        let name = word_division_name(64, part, i).ok()?;
        Some(E::get(name, (*key).clone()))
    };

    let empty_path = Path::new();
    let mut mp = zero.clone();
    let mut ap = zero.clone();
    let mut cuts: Vec<CutEntry> = Vec::with_capacity(4);

    for i in 0..4 {
        let mut col_terms = vec![mp.clone()];
        for j in 0..=i {
            col_terms.push(E::prod(
                get(WordDivisionPart::Q, j)?,
                args[4 + i - j].clone(),
            ));
        }
        let col = sum_es(&col_terms);
        let digit = E::get("mod$65536", col.clone());
        mp = E::get("div$65536", col);
        ap = E::get(
            "div$65536",
            sum_es(&[digit, get(WordDivisionPart::R, i)?, ap]),
        );
        let a = get(WordDivisionPart::C, i + 1)?;
        let b = sum_es(&[mp.clone(), ap.clone()]);
        let la = linear(&a, &empty_path)?;
        let lb = linear(&b, &empty_path)?;
        cuts.push(CutEntry {
            a,
            b,
            lin: la.sub(&lb),
        });
    }

    fn ordinary<P: FnMut(&Goal, &Path) -> Option<Tree>>(
        prove: &mut P,
        g: &Goal,
        p: &Path,
    ) -> Option<Tree> {
        let tree = prove(g, p)?;
        check_at(g, &tree, p).then_some(tree)
    }

    fn walk<P, W>(
        i: usize,
        p: &Path,
        cuts: &[CutEntry],
        goal: &Goal,
        prove: &mut P,
        widen: &mut W,
    ) -> Option<Tree>
    where
        P: FnMut(&Goal, &Path) -> Option<Tree>,
        W: FnMut(&Goal, &Goal, &Tree, &IndexMap<String, E>, &Path, &Path) -> Option<Tree>,
    {
        if i == cuts.len() {
            return ordinary(prove, goal, p);
        }
        let cut = &cuts[i];
        let l = &cut.lin;
        let neg = l.scale(-1);
        if p.contains_key(&canon(l))
            || p.contains_key(&canon(&neg))
            || l.terms.keys().all(|k| k == "1")
        {
            return None;
        }
        let mut part_hyps = goal.hyps[..goal.hyps.len().saturating_sub(1)].to_vec();
        part_hyps.push(C::not(C::eq(cut.a.clone(), cut.b.clone())));
        let part = Goal::new(format!("word carry {}", i + 1), part_hyps);
        let no_p = branch(p, l, false);
        let yes_p = branch(p, l, true);
        let low_p = branch(&yes_p, &neg, false);
        let eq_p = branch(&yes_p, &neg, true);

        let no = ordinary(prove, &part, &no_p)?;
        let low = ordinary(prove, &part, &low_p)?;
        let empty_opaque = IndexMap::new();
        let no_wide = widen(&part, goal, &no, &empty_opaque, &no_p, &no_p)?;
        let low_wide = widen(&part, goal, &low, &empty_opaque, &low_p, &low_p)?;
        let rest = walk(i + 1, &eq_p, cuts, goal, prove, widen)?;
        Some(Tree::Split {
            split: l.clone(),
            yes: Box::new(Tree::Split {
                split: neg,
                yes: Box::new(rest),
                no: Box::new(low_wide),
            }),
            no: Box::new(no_wide),
        })
    }

    let d = linear(&sum_es(&args[4..]), &empty_path)?;
    let nonzero = Lin::k(1).add(&d.scale(-1));
    let yes_p = branch(&empty_path, &nonzero, true);
    let no_p = branch(&empty_path, &nonzero, false);
    let yes = walk(0, &yes_p, &cuts, goal, &mut prove, &mut widen)?;
    let no = ordinary(&mut prove, goal, &no_p)?;
    let tree = Tree::Split {
        split: nonzero,
        yes: Box::new(yes),
        no: Box::new(no),
    };
    check(goal, &tree).then_some(tree)
}

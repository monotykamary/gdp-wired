//! Trusted exact-word division facts (1:1 port of `kernel/word-division.ts`).

use gdp_wired_ir::{
    C, E, Fold, Instances, Law, Machine, MapUpdate, Progress, SAFE_MAX, StepLaw, StepWhen,
};
use std::collections::HashSet;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum WordDivisionPart {
    Q,
    R,
    C,
}

impl WordDivisionPart {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Q => "q",
            Self::R => "r",
            Self::C => "c",
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub struct WordDivisionSpec {
    pub width: u8,
    pub part: WordDivisionPart,
    pub index: usize,
}

#[inline]
fn valid_width(width: u8) -> bool {
    matches!(width, 8 | 16 | 32 | 64)
}

#[inline]
fn limb_count(width: u8) -> usize {
    if width == 8 { 1 } else { (width / 16) as usize }
}

pub fn word_division_name(
    width: u8,
    part: WordDivisionPart,
    index: usize,
) -> Result<String, String> {
    if !valid_width(width) {
        return Err("invalid word division name".into());
    }
    let n = limb_count(width);
    let valid_idx = match part {
        WordDivisionPart::C => index >= 1 && index <= 2 * n,
        WordDivisionPart::Q | WordDivisionPart::R => index < n,
    };
    if !valid_idx {
        return Err("invalid word division name".into());
    }
    Ok(format!("worddiv${width}${}${index}", part.as_str()))
}

pub fn parse_word_division_name(name: &str) -> Option<WordDivisionSpec> {
    let rest = name.strip_prefix("worddiv$")?;
    let mut parts = rest.split('$');
    let width_s = parts.next()?;
    let part_s = parts.next()?;
    let index_s = parts.next()?;
    if parts.next().is_some() {
        return None;
    }
    let width: u8 = match width_s {
        "8" => 8,
        "16" => 16,
        "32" => 32,
        "64" => 64,
        _ => return None,
    };
    let part = match part_s {
        "q" => WordDivisionPart::Q,
        "r" => WordDivisionPart::R,
        "c" => WordDivisionPart::C,
        _ => return None,
    };
    // Match ^(0|[1-9][0-9]*)$
    if index_s.is_empty() || !index_s.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    if index_s.len() > 1 && index_s.starts_with('0') {
        return None;
    }
    let index: usize = index_s.parse().ok()?;
    let n = limb_count(width);
    let valid_idx = match part {
        WordDivisionPart::C => index >= 1 && index <= 2 * n,
        WordDivisionPart::Q | WordDivisionPart::R => index < n,
    };
    if valid_idx {
        Some(WordDivisionSpec { width, part, index })
    } else {
        None
    }
}

pub fn word_division_key(args: &[E]) -> Result<E, String> {
    if args.len() < 2 {
        return Err("word division key needs at least two arguments".into());
    }
    Ok(E::tuple(args))
}

pub fn word_division_args(key: &E, width: u8) -> Option<Vec<E>> {
    if !valid_width(width) {
        return None;
    }
    let count = 2 * limb_count(width);
    let mut args = Vec::with_capacity(count);
    let mut node = key;
    for _ in 1..count {
        match node {
            E::Tup { a, b } => {
                args.push((**a).clone());
                node = b;
            }
            _ => return None,
        }
    }
    if matches!(node, E::Tup { .. }) {
        return None;
    }
    args.push(node.clone());
    Some(args)
}

pub fn word_division_value(
    width: u8,
    part: WordDivisionPart,
    index: usize,
    values: &[u64],
) -> Result<u64, String> {
    if !valid_width(width) {
        return Err("invalid word division width".into());
    }
    let n = limb_count(width);
    let valid_idx = match part {
        WordDivisionPart::C => index >= 1 && index <= 2 * n,
        WordDivisionPart::Q | WordDivisionPart::R => index < n,
    };
    if !valid_idx {
        return Err("invalid word division index".into());
    }
    if values.len() != 2 * n {
        return Err("invalid word division arity".into());
    }
    let base: u128 = if width == 8 { 256 } else { 65536 };
    let mut digits = Vec::with_capacity(2 * n);
    for &value in values {
        if value > SAFE_MAX as u64 {
            return Err("invalid word division operand".into());
        }
        digits.push((value as u128) % base);
    }
    let mut a: u128 = 0;
    let mut b: u128 = 0;
    let mut power: u128 = 1;
    for i in 0..n {
        a += digits[i] * power;
        b += digits[n + i] * power;
        power *= base;
    }
    let q = a.checked_div(b).unwrap_or(0);
    let r = a.checked_rem(b).unwrap_or(0);
    match part {
        WordDivisionPart::Q | WordDivisionPart::R => {
            let num = if part == WordDivisionPart::Q { q } else { r };
            let divisor = base.pow(index as u32);
            Ok(((num / divisor) % base) as u64)
        }
        WordDivisionPart::C => {
            let mut carry: u128 = 0;
            for col in 0..index {
                let mut total = carry
                    + if col < n {
                        (r / base.pow(col as u32)) % base
                    } else {
                        0
                    };
                for j in 0..n {
                    if col >= j && col - j < n {
                        let k = col - j;
                        total += ((q / base.pow(j as u32)) % base) * digits[n + k];
                    }
                }
                carry = total / base;
            }
            Ok(carry as u64)
        }
    }
}

pub fn has_word_division_e(e: &E) -> bool {
    match e {
        E::Var { .. } | E::Const { .. } => false,
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => has_word_division_e(a) || has_word_division_e(b),
        E::Mul { a, .. } | E::Proj { a, .. } => has_word_division_e(a),
        E::If { c, then, els } => {
            has_word_division_c(c) || has_word_division_e(then) || has_word_division_e(els)
        }
        E::Get { map, key } => map.starts_with("worddiv$") || has_word_division_e(key),
    }
}

pub fn has_word_division_c(c: &C) -> bool {
    match c {
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            has_word_division_e(a) || has_word_division_e(b)
        }
        C::And { xs } | C::Or { xs } => xs.iter().any(has_word_division_c),
        C::Not { x } => has_word_division_c(x),
        C::Flag { .. } => false,
        C::All { c, witness, .. } => {
            has_word_division_c(c) || witness.as_deref().is_some_and(has_word_division_e)
        }
    }
}

pub fn has_word_division(hyps: &[C]) -> bool {
    hyps.iter().any(has_word_division_c)
}

pub fn has_word_division_map_update(w: &MapUpdate) -> bool {
    match w {
        MapUpdate::Point { key, value } => has_word_division_e(key) || has_word_division_e(value),
        MapUpdate::Each { value, .. } => has_word_division_e(value),
    }
}

pub fn has_word_division_law(l: &Law) -> bool {
    has_word_division_c(&l.holds)
        || l.stated.as_ref().is_some_and(has_word_division_c)
        || l.witness.as_ref().is_some_and(|w| {
            w.terms
                .as_ref()
                .is_some_and(|t| t.values().any(has_word_division_e))
                || w.ghost.as_ref().is_some_and(|g| {
                    g.values()
                        .any(|d| has_word_division_e(&d.start) || has_word_division_e(&d.step))
                })
        })
        || l.ex.as_ref().is_some_and(|ex| {
            has_word_division_c(&ex.body)
                || ex
                    .sub
                    .as_ref()
                    .is_some_and(|s| s.values().any(has_word_division_e))
                || ex.map.as_ref().is_some_and(|m| has_word_division_e(&m.at))
        })
}

pub fn has_word_division_instances(inst: &Instances) -> bool {
    inst.values().any(|es| es.iter().any(has_word_division_e))
}

pub fn has_word_division_machine(m: &Machine) -> bool {
    m.state.values().any(has_word_division_e)
        || m.step
            .flags
            .as_ref()
            .is_some_and(|fs| fs.values().any(has_word_division_c))
        || m.step
            .state
            .as_ref()
            .is_some_and(|st| st.values().any(has_word_division_e))
        || m.step
            .maps
            .as_ref()
            .is_some_and(|ms| ms.values().any(has_word_division_map_update))
        || m.pre.as_ref().is_some_and(has_word_division_c)
        || m.assume.as_ref().is_some_and(has_word_division_c)
        || m.primitive_failure.as_ref().is_some_and(has_word_division_c)
        || m.history.as_ref().is_some_and(|h| {
            has_word_division_c(&h.keep)
                || h.sums.values().any(has_word_division_e)
                || h.queries.values().any(has_word_division_e)
                || h.relations.as_ref().is_some_and(|rs| {
                    rs.iter()
                        .any(|r| has_word_division_c(&r.when) || has_word_division_c(&r.holds))
                })
                || h.prune
                    .as_ref()
                    .is_some_and(|p| has_word_division_e(&p.after))
        })
        || m.sums.as_ref().is_some_and(|ss| {
            ss.values().any(|s| {
                has_word_division_e(&s.term) || s.reset.as_ref().is_some_and(has_word_division_c)
            })
        })
        || m.counts.as_ref().is_some_and(|cs| {
            cs.values()
                .any(|c| has_word_division_e(&c.below) || has_word_division_e(&c.body))
        })
        || m.facts
            .as_ref()
            .is_some_and(|fs| fs.iter().any(has_word_division_law))
        || m.leasts.as_ref().is_some_and(|ls| {
            ls.values().any(|l| {
                has_word_division_c(&l.filter)
                    || l.by.iter().any(|b| {
                        has_word_division_e(&b.e)
                            || b.neg.as_ref().is_some_and(has_word_division_e)
                    })
            })
        })
}

pub fn has_word_division_step_law(sl: &StepLaw) -> bool {
    has_word_division_c(&sl.then)
        || sl.when.as_ref().is_some_and(|w| match w {
            StepWhen::One(c) => has_word_division_c(c),
            StepWhen::Many(cs) => cs.iter().any(has_word_division_c),
        })
}

pub fn has_word_division_progress(p: &Progress) -> bool {
    has_word_division_c(&p.when)
        || has_word_division_c(&p.then)
        || p.request.values().any(has_word_division_e)
}

pub fn has_word_division_fold(f: &Fold) -> bool {
    f.leaf.values().any(has_word_division_e)
        || f.node.values().any(has_word_division_e)
        || f.pre.as_ref().is_some_and(has_word_division_c)
        || f.assume.as_ref().is_some_and(has_word_division_c)
}

fn add_left_from_zero(xs: &[E]) -> E {
    xs.iter()
        .fold(E::konst(0), |acc, x| E::add(acc, x.clone()))
}

fn digit_lex(a: &[E], b: &[E], strict: bool) -> C {
    let mut alternatives = Vec::new();
    for i in (0..a.len()).rev() {
        let mut conj = Vec::new();
        for j in 0..(a.len() - i - 1) {
            conj.push(C::eq(a[i + 1 + j].clone(), b[i + 1 + j].clone()));
        }
        conj.push(C::lt(a[i].clone(), b[i].clone()));
        alternatives.push(C::and(conj));
    }
    if !strict {
        alternatives.push(C::and(
            a.iter()
                .zip(b.iter())
                .map(|(x, y)| C::eq(x.clone(), y.clone()))
                .collect(),
        ));
    }
    C::or(alternatives)
}

fn emit_facts_for_key(
    spec: WordDivisionSpec,
    key: &E,
    args: &[E],
    keys_seen: &mut HashSet<(u8, E)>,
    out: &mut Vec<C>,
) {
    if !keys_seen.insert((spec.width, key.clone())) {
        return;
    }
    let n = limb_count(spec.width);
    let base: u64 = if spec.width == 8 { 256 } else { 65536 };
    let a = &args[0..n];
    let b = &args[n..2 * n];
    let get = |part: WordDivisionPart, i: usize| -> E {
        E::get(
            word_division_name(spec.width, part, i).expect("valid spec"),
            key.clone(),
        )
    };
    let q: Vec<E> = (0..n).map(|i| get(WordDivisionPart::Q, i)).collect();
    let r: Vec<E> = (0..n).map(|i| get(WordDivisionPart::R, i)).collect();
    let c: Vec<E> = (0..=2 * n)
        .map(|i| {
            if i == 0 {
                E::konst(0)
            } else {
                get(WordDivisionPart::C, i)
            }
        })
        .collect();

    for x in q.iter().chain(r.iter()) {
        out.push(C::lt(x.clone(), E::konst(base)));
    }
    for ci in &c[1..=2 * n] {
        out.push(C::le(ci.clone(), E::konst((n as u64) * base)));
    }

    let mut dom_parts: Vec<C> = args
        .iter()
        .map(|x| C::lt(x.clone(), E::konst(base)))
        .collect();
    dom_parts.push(C::or(
        b.iter().map(|x| C::lt(E::konst(0), x.clone())).collect(),
    ));
    let domain = C::and(dom_parts);
    let mut guarded = |fact: C| {
        out.push(C::or(vec![C::not(domain.clone()), fact]));
    };

    for i in 0..2 * n {
        let mut columns: Vec<E> = vec![c[i].clone()];
        if i < n {
            columns.push(r[i].clone());
        }
        for j in 0..n {
            if i >= j && i - j < n {
                columns.push(E::prod(q[j].clone(), b[i - j].clone()));
            }
        }
        let lhs = add_left_from_zero(&columns);
        let rhs = add_left_from_zero(&[
            if i < n { a[i].clone() } else { E::konst(0) },
            E::mul(base, c[i + 1].clone()),
        ]);
        guarded(C::eq(lhs, rhs));
    }

    guarded(C::eq(c[n].clone(), E::konst(0)));
    guarded(digit_lex(&r, b, true));
    guarded(digit_lex(&q, a, false));

    let mut b_one_parts = vec![C::eq(b[0].clone(), E::konst(1))];
    for x in &b[1..] {
        b_one_parts.push(C::eq(x.clone(), E::konst(0)));
    }
    let b_one = C::and(b_one_parts);
    let mut id_parts: Vec<C> = q
        .iter()
        .zip(a.iter())
        .map(|(x, y)| C::eq(x.clone(), y.clone()))
        .collect();
    id_parts.extend(r.iter().map(|x| C::eq(x.clone(), E::konst(0))));
    guarded(C::or(vec![C::not(b_one), C::and(id_parts)]));
}

fn visit_e_facts(e: &E, keys_seen: &mut HashSet<(u8, E)>, out: &mut Vec<C>) {
    match e {
        E::Var { .. } | E::Const { .. } => {}
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => {
            visit_e_facts(a, keys_seen, out);
            visit_e_facts(b, keys_seen, out);
        }
        E::Mul { a, .. } | E::Proj { a, .. } => {
            visit_e_facts(a, keys_seen, out);
        }
        E::If { c, then, els } => {
            visit_c_facts(c, keys_seen, out);
            visit_e_facts(then, keys_seen, out);
            visit_e_facts(els, keys_seen, out);
        }
        E::Get { map, key } => {
            if let Some(spec) = parse_word_division_name(map) {
                if let Some(args) = word_division_args(key, spec.width) {
                    emit_facts_for_key(spec, key, &args, keys_seen, out);
                }
            }
            visit_e_facts(key, keys_seen, out);
        }
    }
}

fn visit_c_facts(c: &C, keys_seen: &mut HashSet<(u8, E)>, out: &mut Vec<C>) {
    match c {
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            visit_e_facts(a, keys_seen, out);
            visit_e_facts(b, keys_seen, out);
        }
        C::And { xs } | C::Or { xs } => {
            for x in xs {
                visit_c_facts(x, keys_seen, out);
            }
        }
        C::Not { x } => visit_c_facts(x, keys_seen, out),
        C::Flag { .. } => {}
        C::All { c, witness, .. } => {
            visit_c_facts(c, keys_seen, out);
            if let Some(w) = witness {
                visit_e_facts(w, keys_seen, out);
            }
        }
    }
}

/// Generates kernel-trusted word-division axioms for every distinct `worddiv$...` call in `terms`.
pub fn word_division_facts(terms: &[C]) -> Vec<C> {
    let mut out = Vec::new();
    let mut keys_seen = HashSet::new();
    for c in terms {
        visit_c_facts(c, &mut keys_seen, &mut out);
    }
    out
}

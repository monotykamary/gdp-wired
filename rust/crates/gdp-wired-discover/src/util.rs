//! Shared AST, evaluation, simplification, and pretty-printing utilities for `gdp-wired-discover`.

use gdp_wired_ir::{
    C, E, Env, EvalError, Law, Lin, Loop, Machine, MapUpdate, Request, SAFE_MAX, SeededRng, State,
    allowed, eval_c, eval_e, init_state, step_state,
};
use gdp_wired_kernel::{Subst, column_term, kernel_false_c, kernel_true_c, subst_c};
use indexmap::IndexMap;
use std::collections::{BTreeMap, BTreeSet};

/// True if `c` is syntactically a tautological truth constant (`and []` or `c1 <= c2` with `c1 <= c2`).
pub fn is_true_c(c: &C) -> bool {
    match c {
        C::And { xs } => xs.is_empty(),
        C::Le { a, b } => matches!(
            (a.as_ref(), b.as_ref()),
            (E::Const { value: va }, E::Const { value: vb }) if va <= vb
        ),
        C::Lt { a, b } => matches!(
            (a.as_ref(), b.as_ref()),
            (E::Const { value: va }, E::Const { value: vb }) if va < vb
        ),
        C::Eq { a, b } => matches!(
            (a.as_ref(), b.as_ref()),
            (E::Const { value: va }, E::Const { value: vb }) if va == vb
        ),
        _ => false,
    }
}

/// True if `c` is syntactically a constant falsehood (`or []` or `0 < 0` or `c1 <= c2` with `c1 > c2`).
pub fn is_false_c(c: &C) -> bool {
    match c {
        C::Or { xs } => xs.is_empty(),
        C::Lt { a, b } => matches!(
            (a.as_ref(), b.as_ref()),
            (E::Const { value: va }, E::Const { value: vb }) if va >= vb
        ),
        C::Le { a, b } => matches!(
            (a.as_ref(), b.as_ref()),
            (E::Const { value: va }, E::Const { value: vb }) if va > vb
        ),
        C::Eq { a, b } => matches!(
            (a.as_ref(), b.as_ref()),
            (E::Const { value: va }, E::Const { value: vb }) if va != vb
        ),
        _ => false,
    }
}

/// Constant-folding simplification of a term `E`.
pub fn simp_e_const(e: &E) -> E {
    match e {
        E::Var { .. } | E::Const { .. } => e.clone(),
        E::Add { a, b } => {
            let a = simp_e_const(a);
            let b = simp_e_const(b);
            match (&a, &b) {
                (E::Const { value: 0 }, _) => b,
                (_, E::Const { value: 0 }) => a,
                (E::Const { value: va }, E::Const { value: vb }) => {
                    let s = (*va as u128) + (*vb as u128);
                    if s <= SAFE_MAX as u128 {
                        E::konst(s as u64)
                    } else {
                        E::add(a, b)
                    }
                }
                _ => E::add(a, b),
            }
        }
        E::Sub { a, b } => {
            let a = simp_e_const(a);
            let b = simp_e_const(b);
            match (&a, &b) {
                (_, E::Const { value: 0 }) => a,
                (E::Const { value: 0 }, _) => E::konst(0),
                (E::Const { value: va }, E::Const { value: vb }) => E::konst(va.saturating_sub(*vb)),
                _ if a == b => E::konst(0),
                _ => E::sub(a, b),
            }
        }
        E::Mul { k, a } => {
            let a = simp_e_const(a);
            if *k == 0 {
                E::konst(0)
            } else if *k == 1 {
                a
            } else if let E::Const { value: va } = a {
                let p = (*k as u128) * (va as u128);
                if p <= SAFE_MAX as u128 {
                    E::konst(p as u64)
                } else {
                    E::mul(*k, E::konst(va))
                }
            } else {
                E::mul(*k, a)
            }
        }
        E::Prod { a, b } => {
            let a = simp_e_const(a);
            let b = simp_e_const(b);
            match (&a, &b) {
                (E::Const { value: 0 }, _) | (_, E::Const { value: 0 }) => E::konst(0),
                (E::Const { value: 1 }, _) => b,
                (_, E::Const { value: 1 }) => a,
                (E::Const { value: va }, E::Const { value: vb }) => {
                    let p = (*va as u128) * (*vb as u128);
                    if p <= SAFE_MAX as u128 {
                        E::konst(p as u64)
                    } else {
                        E::prod(a, b)
                    }
                }
                (E::Const { value: va }, _) => E::mul(*va, b),
                (_, E::Const { value: vb }) => E::mul(*vb, a),
                _ => E::prod(a, b),
            }
        }
        E::Min { a, b } => {
            let a = simp_e_const(a);
            let b = simp_e_const(b);
            if a == b {
                return a;
            }
            match (&a, &b) {
                (E::Const { value: va }, E::Const { value: vb }) => E::konst((*va).min(*vb)),
                _ => E::min(a, b),
            }
        }
        E::Max { a, b } => {
            let a = simp_e_const(a);
            let b = simp_e_const(b);
            if a == b {
                return a;
            }
            match (&a, &b) {
                (E::Const { value: va }, E::Const { value: vb }) => E::konst((*va).max(*vb)),
                _ => E::max(a, b),
            }
        }
        E::If { c, then, els } => {
            let c = simp_c_const(c);
            let t = simp_e_const(then);
            let f = simp_e_const(els);
            if is_true_c(&c) {
                t
            } else if is_false_c(&c) {
                f
            } else if t == f {
                t
            } else {
                E::ite(c, t, f)
            }
        }
        E::Get { map, key } => E::get(map.clone(), simp_e_const(key)),
        E::Tup { a, b } => E::tup(simp_e_const(a), simp_e_const(b)),
        E::Proj { k, a } => E::proj(*k, simp_e_const(a)),
    }
}

/// Constant-folding & deduplicating simplification of a condition `C`.
pub fn simp_c_const(c: &C) -> C {
    match c {
        C::Lt { a, b } => {
            let a = simp_e_const(a);
            let b = simp_e_const(b);
            if a == b {
                return kernel_false_c();
            }
            if let (E::Const { value: va }, E::Const { value: vb }) = (&a, &b) {
                return if va < vb { kernel_true_c() } else { kernel_false_c() };
            }
            C::lt(a, b)
        }
        C::Le { a, b } => {
            let a = simp_e_const(a);
            let b = simp_e_const(b);
            if a == b {
                return kernel_true_c();
            }
            if let (E::Const { value: va }, E::Const { value: vb }) = (&a, &b) {
                return if va <= vb { kernel_true_c() } else { kernel_false_c() };
            }
            C::le(a, b)
        }
        C::Eq { a, b } => {
            let a = simp_e_const(a);
            let b = simp_e_const(b);
            if a == b {
                return kernel_true_c();
            }
            if let (E::Const { value: va }, E::Const { value: vb }) = (&a, &b) {
                return if va == vb { kernel_true_c() } else { kernel_false_c() };
            }
            C::eq(a, b)
        }
        C::Not { x } => {
            let x = simp_c_const(x);
            if is_true_c(&x) {
                kernel_false_c()
            } else if is_false_c(&x) {
                kernel_true_c()
            } else if let C::Not { x: inner } = x {
                *inner
            } else {
                C::not(x)
            }
        }
        C::And { xs } => {
            let mut out = Vec::new();
            for x in xs {
                let y = simp_c_const(x);
                if is_false_c(&y) {
                    return kernel_false_c();
                }
                if is_true_c(&y) {
                    continue;
                }
                match y {
                    C::And { xs: inner } => {
                        for z in inner {
                            if !out.contains(&z) {
                                out.push(z);
                            }
                        }
                    }
                    other => {
                        if !out.contains(&other) {
                            out.push(other);
                        }
                    }
                }
            }
            match out.len() {
                0 => kernel_true_c(),
                1 => out.pop().unwrap(),
                _ => C::and(out),
            }
        }
        C::Or { xs } => {
            let mut out = Vec::new();
            for x in xs {
                let y = simp_c_const(x);
                if is_true_c(&y) {
                    return kernel_true_c();
                }
                if is_false_c(&y) {
                    continue;
                }
                match y {
                    C::Or { xs: inner } => {
                        for z in inner {
                            if !out.contains(&z) {
                                out.push(z);
                            }
                        }
                    }
                    other => {
                        if !out.contains(&other) {
                            out.push(other);
                        }
                    }
                }
            }
            match out.len() {
                0 => kernel_false_c(),
                1 => out.pop().unwrap(),
                _ => C::or(out),
            }
        }
        C::Flag { .. } => c.clone(),
        C::All {
            key,
            keys,
            c: body,
            witness,
            finite,
        } => C::All {
            key: key.clone(),
            keys: keys.clone(),
            c: Box::new(simp_c_const(body)),
            witness: witness.clone(),
            finite: finite.clone(),
        },
    }
}

/// Converts a linear inequality `lin <= 0` over naturals into a kernel condition `pos <= neg`.
pub fn lin_to_c(lin: &Lin) -> C {
    let mut pos: Vec<E> = Vec::new();
    let mut neg: Vec<E> = Vec::new();
    for (name, coef) in lin.iter_js_order() {
        if name == "1" || coef == 0 {
            continue;
        }
        let term = if name.starts_with('⟦') {
            column_term(name).unwrap_or_else(|| E::var(name))
        } else {
            E::var(name)
        };
        let mag = coef.unsigned_abs();
        let scaled = if mag == 1 { term } else { E::mul(mag, term) };
        if coef > 0 {
            pos.push(scaled);
        } else {
            neg.push(scaled);
        }
    }
    let c = -lin.constant();
    if c > 0 {
        neg.push(E::konst(c as u64));
    } else if c < 0 {
        pos.push(E::konst((-c) as u64));
    }
    let sum = |xs: Vec<E>| -> E {
        xs.into_iter()
            .reduce(E::add)
            .unwrap_or_else(|| E::konst(0))
    };
    C::le(sum(pos), sum(neg))
}

/// Collects all variable names occurring in `e`.
pub fn collect_vars_e(e: &E, out: &mut BTreeSet<String>) {
    match e {
        E::Var { name } => {
            out.insert(name.clone());
        }
        E::Const { .. } => {}
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => {
            collect_vars_e(a, out);
            collect_vars_e(b, out);
        }
        E::Mul { a, .. } | E::Proj { a, .. } | E::Get { key: a, .. } => collect_vars_e(a, out),
        E::If { c, then, els } => {
            collect_vars_c(c, out);
            collect_vars_e(then, out);
            collect_vars_e(els, out);
        }
    }
}

/// Collects all free variable names occurring in `c`.
pub fn collect_vars_c(c: &C, out: &mut BTreeSet<String>) {
    match c {
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            collect_vars_e(a, out);
            collect_vars_e(b, out);
        }
        C::And { xs } | C::Or { xs } => {
            for x in xs {
                collect_vars_c(x, out);
            }
        }
        C::Not { x } => collect_vars_c(x, out),
        C::Flag { .. } => {}
        C::All {
            key,
            keys,
            c: body,
            witness,
            ..
        } => {
            let mut inner = BTreeSet::new();
            collect_vars_c(body, &mut inner);
            inner.remove(key);
            if let Some(ks) = keys {
                for k in ks {
                    inner.remove(k);
                }
            }
            out.extend(inner);
            if let Some(w) = witness {
                collect_vars_e(w, out);
            }
        }
    }
}

/// Collects all small constants appearing in `e`.
pub fn collect_consts_e(e: &E, out: &mut BTreeSet<u64>) {
    match e {
        E::Const { value } => {
            if *value <= 1_000_000 {
                out.insert(*value);
            }
        }
        E::Var { .. } => {}
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => {
            collect_consts_e(a, out);
            collect_consts_e(b, out);
        }
        E::Mul { k, a } => {
            if *k <= 1_000_000 {
                out.insert(*k);
            }
            collect_consts_e(a, out);
        }
        E::Proj { a, .. } | E::Get { key: a, .. } => collect_consts_e(a, out),
        E::If { c, then, els } => {
            collect_consts_c(c, out);
            collect_consts_e(then, out);
            collect_consts_e(els, out);
        }
    }
}

/// Collects all small constants appearing in `c`.
pub fn collect_consts_c(c: &C, out: &mut BTreeSet<u64>) {
    match c {
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            collect_consts_e(a, out);
            collect_consts_e(b, out);
        }
        C::And { xs } | C::Or { xs } => {
            for x in xs {
                collect_consts_c(x, out);
            }
        }
        C::Not { x } => collect_consts_c(x, out),
        C::Flag { .. } => {}
        C::All { c: body, .. } => collect_consts_c(body, out),
    }
}

/// Collects constants from a `Machine` and slice of `Law`s.
pub fn machine_constants(m: &Machine, laws: &[Law]) -> Vec<u64> {
    let mut out: BTreeSet<u64> = [0, 1, 2].into_iter().collect();
    for e in m.state.values() {
        collect_consts_e(e, &mut out);
    }
    if let Some(st) = &m.step.state {
        for e in st.values() {
            collect_consts_e(e, &mut out);
        }
    }
    if let Some(fl) = &m.step.flags {
        for c in fl.values() {
            collect_consts_c(c, &mut out);
        }
    }
    if let Some(ms) = &m.step.maps {
        for w in ms.values() {
            match w {
                MapUpdate::Point { key, value } => {
                    collect_consts_e(key, &mut out);
                    collect_consts_e(value, &mut out);
                }
                MapUpdate::Each { value, .. } => collect_consts_e(value, &mut out),
            }
        }
    }
    if let Some(pre) = &m.pre {
        collect_consts_c(pre, &mut out);
    }
    if let Some(assume) = &m.assume {
        collect_consts_c(assume, &mut out);
    }
    for l in laws {
        collect_consts_c(&l.holds, &mut out);
    }
    out.into_iter().collect()
}

/// Collects constants from a `Loop`.
pub fn loop_constants(lp: &Loop, laws: &[Law]) -> Vec<u64> {
    let mut out: BTreeSet<u64> = [0, 1, 2].into_iter().collect();
    for e in lp.state.values() {
        collect_consts_e(e, &mut out);
    }
    for e in lp.body.values() {
        collect_consts_e(e, &mut out);
    }
    collect_consts_c(&lp.cond, &mut out);
    if let Some(pre) = &lp.pre {
        collect_consts_c(pre, &mut out);
    }
    if let Some(assume) = &lp.assume {
        collect_consts_c(assume, &mut out);
    }
    for l in laws {
        collect_consts_c(&l.holds, &mut out);
    }
    out.into_iter().collect()
}

/// Collects all comparison pairs `(a, b)` inside `c` (ignoring any containing flags or quantifiers).
pub fn comparisons_in_c(c: &C, out: &mut Vec<(E, E)>) {
    match c {
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            out.push(((**a).clone(), (**b).clone()));
            comparisons_in_e(a, out);
            comparisons_in_e(b, out);
        }
        C::And { xs } | C::Or { xs } => {
            for x in xs {
                comparisons_in_c(x, out);
            }
        }
        C::Not { x } => comparisons_in_c(x, out),
        C::Flag { .. } | C::All { .. } => {}
    }
}

pub fn comparisons_in_e(e: &E, out: &mut Vec<(E, E)>) {
    match e {
        E::Var { .. } | E::Const { .. } => {}
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => {
            comparisons_in_e(a, out);
            comparisons_in_e(b, out);
        }
        E::Mul { a, .. } | E::Proj { a, .. } | E::Get { key: a, .. } => comparisons_in_e(a, out),
        E::If { c, then, els } => {
            comparisons_in_c(c, out);
            comparisons_in_e(then, out);
            comparisons_in_e(els, out);
        }
    }
}

/// Returns whether `e` contains any variable in `names`.
pub fn mentions_any_e(e: &E, names: &[String]) -> bool {
    let mut vars = BTreeSet::new();
    collect_vars_e(e, &mut vars);
    names.iter().any(|n| vars.contains(n))
}

/// Returns whether `c` contains any variable in `names`.
pub fn mentions_any_c(c: &C, names: &[String]) -> bool {
    let mut vars = BTreeSet::new();
    collect_vars_c(c, &mut vars);
    names.iter().any(|n| vars.contains(n))
}

/// Returns whether `e` has any `C::Flag` or `C::All` inside it.
pub fn is_plain_e(e: &E) -> bool {
    match e {
        E::Var { .. } | E::Const { .. } => true,
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => is_plain_e(a) && is_plain_e(b),
        E::Mul { a, .. } | E::Proj { a, .. } | E::Get { key: a, .. } => is_plain_e(a),
        E::If { c, then, els } => is_plain_c(c) && is_plain_e(then) && is_plain_e(els),
    }
}

pub fn is_plain_c(c: &C) -> bool {
    match c {
        C::Flag { .. } | C::All { .. } => false,
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => is_plain_e(a) && is_plain_e(b),
        C::And { xs } | C::Or { xs } => xs.iter().all(is_plain_c),
        C::Not { x } => is_plain_c(x),
    }
}

/// Returns a fresh identifier starting with `base` that is not in `used`.
pub fn fresh_name(base: &str, used: &BTreeSet<String>) -> String {
    if !used.contains(base) {
        return base.to_string();
    }
    let mut i = 1usize;
    loop {
        let cand = format!("{base}${i}");
        if !used.contains(&cand) {
            return cand;
        }
        i += 1;
    }
}

/// Collects all declared names of `m` (params, inputs, state, maps, input_maps, fns, flags).
pub fn declared_names(m: &Machine) -> BTreeSet<String> {
    let mut s = BTreeSet::new();
    s.extend(m.params.iter().cloned());
    s.extend(m.inputs.iter().cloned());
    s.extend(m.state.keys().cloned());
    if let Some(ms) = &m.maps {
        s.extend(ms.keys().cloned());
    }
    if let Some(im) = &m.input_maps {
        s.extend(im.iter().cloned());
    }
    if let Some(fns) = &m.fns {
        s.extend(fns.keys().cloned());
    }
    if let Some(fl) = &m.step.flags {
        s.extend(fl.keys().cloned());
    }
    s
}

/// Inlines all non-quantified step flags of `m` into a substitution map `flag -> C`.
pub fn inline_flag_map(m: &Machine) -> IndexMap<String, C> {
    let mut out: IndexMap<String, C> = IndexMap::new();
    if let Some(flags) = &m.step.flags {
        for (name, cond) in flags {
            if matches!(cond, C::All { .. }) {
                continue;
            }
            let sub = Subst {
                vars: IndexMap::new(),
                maps: IndexMap::new(),
                flags: out.clone(),
            };
            let inlined = subst_c(cond, &sub);
            out.insert(name.clone(), inlined);
        }
    }
    out
}

/// Evaluates a loop expression `e` against an environment `env`.
pub fn eval_loop_e(e: &E, env: &Env) -> Result<u64, EvalError> {
    let empty_st = State::default();
    let empty_m = Machine::default();
    eval_e(e, env, &empty_st, &empty_m)
}

/// Evaluates a loop condition `c` against an environment `env`.
pub fn eval_loop_c(c: &C, env: &Env) -> Result<bool, EvalError> {
    let empty_st = State::default();
    let empty_m = Machine::default();
    eval_c(c, env, &empty_st, &empty_m)
}

/// Initializes a `Loop` environment from `params`. Returns `None` if `pre` fails or eval overflows.
pub fn init_loop_env(lp: &Loop, params: &Env) -> Option<Env> {
    if let Some(pre) = &lp.pre {
        if !matches!(eval_loop_c(pre, params), Ok(true)) {
            return None;
        }
    }
    let mut env = params.clone();
    for (name, init_e) in &lp.state {
        let v = eval_loop_e(init_e, params).ok()?;
        env.insert(name.clone(), v);
    }
    Some(env)
}

/// Steps a `Loop` one turn with `inputs`. Returns `None` if `!cond`, `!assume`, or overflow.
pub fn step_loop_env(lp: &Loop, state_env: &Env, inputs: &Env) -> Option<Env> {
    let mut at = state_env.clone();
    for inp in &lp.inputs {
        let v = inputs.get(inp).copied().unwrap_or(0);
        at.insert(inp.clone(), v);
    }
    if !matches!(eval_loop_c(&lp.cond, &at), Ok(true)) {
        return None;
    }
    if let Some(assume) = &lp.assume {
        if !matches!(eval_loop_c(assume, &at), Ok(true)) {
            return None;
        }
    }
    let mut next = state_env.clone();
    for (name, body_e) in &lp.body {
        let v = eval_loop_e(body_e, &at).ok()?;
        next.insert(name.clone(), v);
    }
    Some(next)
}

/// Samples reachable `(params, state)` pairs of `m` via deterministic seeded random runs.
pub fn sample_machine_states(
    m: &Machine,
    laws: &[Law],
    max_runs: usize,
    max_steps: usize,
    seed: u32,
) -> Vec<(Env, State)> {
    let mut pool_set: BTreeSet<u64> = [0, 1, 2, 3, 5, 10].into_iter().collect();
    for c in machine_constants(m, laws) {
        if c <= 1000 {
            pool_set.insert(c);
            if c > 0 {
                pool_set.insert(c - 1);
            }
            pool_set.insert(c + 1);
        }
    }
    let pool: Vec<u64> = pool_set.into_iter().collect();
    let mut rng = SeededRng::new(seed);
    let mut samples: Vec<(Env, State)> = Vec::new();
    let max_samples = 600usize;

    for run_idx in 0..max_runs {
        if samples.len() >= max_samples {
            break;
        }
        let mut params = Env::new();
        for p in &m.params {
            let v = if run_idx < 4 {
                (run_idx as u64) * 2
            } else {
                pool[rng.next_below(pool.len() as u64) as usize]
            };
            params.insert(p.clone(), v);
        }
        let Ok(mut st) = init_state(m, &params) else {
            continue;
        };
        samples.push((params.clone(), st.clone()));
        for _ in 0..max_steps {
            if samples.len() >= max_samples {
                break;
            }
            let mut stepped = false;
            for _attempt in 0..6 {
                let mut req = Request::default();
                for inp in &m.inputs {
                    let v = pool[rng.next_below(pool.len() as u64) as usize];
                    req.scalars.insert(inp.clone(), v);
                }
                if let Some(imaps) = &m.input_maps {
                    for im in imaps {
                        let mut cells = BTreeMap::new();
                        let count = rng.next_below(3);
                        for _ in 0..count {
                            let k = rng.next_below(4);
                            let v = rng.next_below(2);
                            cells.insert(k, v);
                        }
                        req.maps.insert(im.clone(), cells);
                    }
                }
                if !matches!(allowed(m, &params, &st, &req), Ok(true)) {
                    continue;
                }
                if let Ok((next, _)) = step_state(m, &params, &st, &req) {
                    st = next;
                    samples.push((params.clone(), st.clone()));
                    stepped = true;
                    break;
                }
            }
            if !stepped {
                break;
            }
        }
    }
    samples
}

/// Human-readable formatting for `E`.
pub fn pretty_e(e: &E) -> String {
    match e {
        E::Var { name } => name.clone(),
        E::Const { value } => value.to_string(),
        E::Add { a, b } => format!("({} + {})", pretty_e(a), pretty_e(b)),
        E::Sub { a, b } => format!("({} - {})", pretty_e(a), pretty_e(b)),
        E::Mul { k, a } => format!("{k}*{}", pretty_e(a)),
        E::Prod { a, b } => format!("({} * {})", pretty_e(a), pretty_e(b)),
        E::Min { a, b } => format!("min({}, {})", pretty_e(a), pretty_e(b)),
        E::Max { a, b } => format!("max({}, {})", pretty_e(a), pretty_e(b)),
        E::If { c, then, els } => {
            format!("if {} then {} else {}", pretty_c(c), pretty_e(then), pretty_e(els))
        }
        E::Get { map, key } => format!("{map}[{}]", pretty_e(key)),
        E::Tup { a, b } => format!("({}, {})", pretty_e(a), pretty_e(b)),
        E::Proj { k, a } => format!("proj{k}({})", pretty_e(a)),
    }
}

/// Human-readable formatting for `C`.
pub fn pretty_c(c: &C) -> String {
    match c {
        C::Lt { a, b } => format!("{} < {}", pretty_e(a), pretty_e(b)),
        C::Le { a, b } => format!("{} <= {}", pretty_e(a), pretty_e(b)),
        C::Eq { a, b } => format!("{} == {}", pretty_e(a), pretty_e(b)),
        C::And { xs } => {
            if xs.is_empty() {
                "true".into()
            } else {
                xs.iter().map(pretty_c).collect::<Vec<_>>().join(" && ")
            }
        }
        C::Or { xs } => {
            if xs.is_empty() {
                "false".into()
            } else {
                xs.iter().map(pretty_c).collect::<Vec<_>>().join(" || ")
            }
        }
        C::Not { x } => format!("!({})", pretty_c(x)),
        C::Flag { name } => format!("?{name}"),
        C::All { key, c, .. } => format!("forall {key}. {}", pretty_c(c)),
    }
}

/// Renames variables inside `c` via a map `ren`.
pub fn rename_vars_c(c: &C, ren: &IndexMap<String, String>) -> C {
    let vars: IndexMap<String, E> = ren
        .iter()
        .map(|(k, v)| (k.clone(), E::var(v.clone())))
        .collect();
    subst_c(c, &Subst::vars_only(vars))
}

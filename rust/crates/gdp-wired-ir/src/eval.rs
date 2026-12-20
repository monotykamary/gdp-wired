//! Reference semantics evaluator (`eval_e`, `eval_c`, `interpret`, `search`, `watch`)
//! matching `core/machine.ts` and `core/watch.ts`.

use crate::ast::{C, DirectFn, E, FnDef, Law, Machine, MapUpdate};
use crate::lin::SAFE_MAX;
use indexmap::IndexMap;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use thiserror::Error;

#[derive(Debug, Error, Clone, PartialEq, Eq)]
pub enum EvalError {
    #[error("no value for variable `{0}`")]
    MissingVar(String),
    #[error("no map `{0}`")]
    MissingMap(String),
    #[error("value exceeded safe integer bound 2^53 - 1")]
    Overflow,
    #[error("invalid natural value: {0}")]
    InvalidNatural(String),
    #[error("invalid machine: {0}")]
    InvalidMachine(String),
    #[error("unsupported function `{0}` without direct evaluator")]
    UnsupportedFn(String),
}

/// Exact repo LCG matching `core/machine.ts`: `x' = (1103515245 * x + 12345) & 0x7fffffff`.
#[inline]
pub fn lcg(x: u32) -> u32 {
    x.wrapping_mul(1_103_515_245).wrapping_add(12_345) & 0x7fff_ffff
}

#[derive(Clone, Debug)]
pub struct SeededRng {
    state: u32,
}

impl SeededRng {
    pub fn new(seed: u32) -> Self {
        Self { state: seed & 0x7fff_ffff }
    }

    pub fn next_below(&mut self, k: u64) -> u64 {
        self.state = lcg(self.state);
        if k == 0 {
            return 0;
        }
        ((self.state as u128 * k as u128) >> 31) as u64
    }
}

/// Cantor pairing matching `core/machine.ts`'s `cpair`.
pub fn cpair(a: u64, b: u64) -> Result<u64, EvalError> {
    let s = (a as u128) + (b as u128);
    let tri = if s.is_multiple_of(2) { (s / 2) * (s + 1) } else { s * s.div_ceil(2) };
    let v = tri + (b as u128);
    if v > SAFE_MAX as u128 {
        return Err(EvalError::Overflow);
    }
    Ok(v as u64)
}

/// Inverse Cantor pairing matching `core/machine.ts`'s `cunpair`.
pub fn cunpair(z: u64) -> (u64, u64) {
    let tri = |s: u128| if s.is_multiple_of(2) { (s / 2) * (s + 1) } else { s * s.div_ceil(2) };
    let z128 = z as u128;
    let mut s = (((8.0 * (z as f64) + 1.0).sqrt() - 1.0) / 2.0).floor() as u128;
    while s > 0 && tri(s) > z128 {
        s -= 1;
    }
    while tri(s + 1) <= z128 {
        s += 1;
    }
    let b = z128 - tri(s);
    ((s - b) as u64, b as u64)
}

pub type Env = BTreeMap<String, u64>;

#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct State {
    pub scalars: IndexMap<String, u64>,
    pub maps: IndexMap<String, BTreeMap<u64, u64>>,
    #[serde(default)]
    pub defaults: IndexMap<String, u64>,
    #[serde(default)]
    pub history: Vec<Env>,
    #[serde(default)]
    pub last: Option<u64>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Request {
    pub scalars: BTreeMap<String, u64>,
    #[serde(default)]
    pub maps: BTreeMap<String, BTreeMap<u64, u64>>,
}

impl Request {
    pub fn from_scalars<I, K>(iter: I) -> Self
    where
        I: IntoIterator<Item = (K, u64)>,
        K: Into<String>,
    {
        Self {
            scalars: iter.into_iter().map(|(k, v)| (k.into(), v)).collect(),
            maps: BTreeMap::new(),
        }
    }
}

#[inline]
fn exact_u64(v: u128) -> Result<u64, EvalError> {
    if v > SAFE_MAX as u128 {
        Err(EvalError::Overflow)
    } else {
        Ok(v as u64)
    }
}

fn eval_direct_fn(d: &DirectFn, args: &[u64]) -> Result<u64, EvalError> {
    match d {
        DirectFn::Div { divisor } => Ok(args[0] / *divisor),
        DirectFn::Mod { divisor } => Ok(args[0] % *divisor),
        DirectFn::Const { value } => Ok(*value),
        DirectFn::Recur { name: _, args: arg_names, zero, next, uses } => {
            let x_val = args[0];
            let mut env = Env::new();
            for (an, &av) in arg_names.iter().zip(args.iter().skip(1)) {
                env.insert(an.clone(), av);
            }
            let m = Machine { fns: Some(uses.clone()), ..Machine::default() };
            let empty_st = State::default();
            let mut cur = eval_e(zero, &env, &empty_st, &m)?;
            for step_x in 0..x_val {
                env.insert("x".to_string(), step_x);
                env.insert("prev".to_string(), cur);
                cur = eval_e(next, &env, &empty_st, &m)?;
            }
            Ok(cur)
        }
    }
}

fn eval_fn(name: &str, f: &FnDef, key: u64) -> Result<u64, EvalError> {
    if let Some(d) = &f.direct {
        return eval_direct_fn(d, &[key]);
    }
    // Recognize built-in arithmetic div$k / mod$k automatically
    if let Some(rest) = name.strip_prefix("div$") {
        if let Ok(k) = rest.parse::<u64>() {
            if k >= 1 {
                return Ok(key / k);
            }
        }
    }
    if let Some(rest) = name.strip_prefix("mod$") {
        if let Ok(k) = rest.parse::<u64>() {
            if k >= 1 {
                return Ok(key % k);
            }
        }
    }
    Err(EvalError::UnsupportedFn(name.to_string()))
}

pub fn eval_e(e: &E, env: &Env, st: &State, m: &Machine) -> Result<u64, EvalError> {
    match e {
        E::Var { name } => env
            .get(name)
            .or_else(|| st.scalars.get(name))
            .copied()
            .ok_or_else(|| EvalError::MissingVar(name.clone())),
        E::Const { value } => exact_u64(*value as u128),
        E::Add { a, b } => {
            let av = eval_e(a, env, st, m)? as u128;
            let bv = eval_e(b, env, st, m)? as u128;
            exact_u64(av + bv)
        }
        E::Sub { a, b } => {
            let av = eval_e(a, env, st, m)?;
            let bv = eval_e(b, env, st, m)?;
            Ok(av.saturating_sub(bv))
        }
        E::Mul { k, a } => {
            let av = eval_e(a, env, st, m)? as u128;
            exact_u64((*k as u128) * av)
        }
        E::Prod { a, b } => {
            let av = eval_e(a, env, st, m)? as u128;
            let bv = eval_e(b, env, st, m)? as u128;
            exact_u64(av * bv)
        }
        E::Min { a, b } => Ok(eval_e(a, env, st, m)?.min(eval_e(b, env, st, m)?)),
        E::Max { a, b } => Ok(eval_e(a, env, st, m)?.max(eval_e(b, env, st, m)?)),
        E::If { c, then, els } => {
            if eval_c(c, env, st, m)? {
                eval_e(then, env, st, m)
            } else {
                eval_e(els, env, st, m)
            }
        }
        E::Tup { a, b } => cpair(eval_e(a, env, st, m)?, eval_e(b, env, st, m)?),
        E::Proj { k, a } => {
            let (p0, p1) = cunpair(eval_e(a, env, st, m)?);
            Ok(if *k == 0 { p0 } else { p1 })
        }
        E::Get { map, key } => {
            let k = eval_e(key, env, st, m)?;
            if let Some(fns) = &m.fns {
                if let Some(f) = fns.get(map) {
                    return eval_fn(map, f, k);
                }
            }
            if let Some(rest) = map.strip_prefix("div$") {
                if let Ok(d) = rest.parse::<u64>() {
                    if d >= 1 {
                        return Ok(k / d);
                    }
                }
            }
            if let Some(rest) = map.strip_prefix("mod$") {
                if let Ok(d) = rest.parse::<u64>() {
                    if d >= 1 {
                        return Ok(k % d);
                    }
                }
            }
            if let Some(cells) = st.maps.get(map) {
                if let Some(&v) = cells.get(&k) {
                    return Ok(v);
                }
            }
            if let Some(&def) = st.defaults.get(map) {
                return Ok(def);
            }
            if let Some(maps) = &m.maps {
                if let Some(&def) = maps.get(map) {
                    return Ok(def);
                }
            }
            if m.input_maps.as_ref().is_some_and(|im| im.iter().any(|x| x == map)) {
                return Ok(0);
            }
            Err(EvalError::MissingMap(map.clone()))
        }
    }
}

fn collect_keys_for_all(st: &State) -> Vec<u64> {
    let mut keys = BTreeSet::new();
    let mut past = 0u64;
    keys.insert(0);
    for cells in st.maps.values() {
        for &k in cells.keys() {
            keys.insert(k);
            if k + 1 > past {
                past = k + 1;
            }
        }
    }
    keys.insert(past);
    keys.into_iter().collect()
}

pub fn eval_c(c: &C, env: &Env, st: &State, m: &Machine) -> Result<bool, EvalError> {
    match c {
        C::Lt { a, b } => Ok(eval_e(a, env, st, m)? < eval_e(b, env, st, m)?),
        C::Le { a, b } => Ok(eval_e(a, env, st, m)? <= eval_e(b, env, st, m)?),
        C::Eq { a, b } => Ok(eval_e(a, env, st, m)? == eval_e(b, env, st, m)?),
        C::And { xs } => {
            for x in xs {
                if !eval_c(x, env, st, m)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        C::Or { xs } => {
            for x in xs {
                if eval_c(x, env, st, m)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        C::Not { x } => Ok(!eval_c(x, env, st, m)?),
        C::Flag { name } => {
            let fkey = format!("?{name}");
            if let Some(&v) = env.get(&fkey) {
                return Ok(v != 0);
            }
            if let Some(flags) = &m.step.flags {
                if let Some(fc) = flags.get(name) {
                    return eval_c(fc, env, st, m);
                }
            }
            Err(EvalError::MissingVar(fkey))
        }
        C::All { key, keys, c: body, finite, .. } => {
            let bound: Vec<u64> = if let Some(fin_var) = finite {
                let lim = env
                    .get(fin_var)
                    .or_else(|| st.scalars.get(fin_var))
                    .copied()
                    .ok_or_else(|| EvalError::MissingVar(fin_var.clone()))?;
                (0..lim).collect()
            } else {
                collect_keys_for_all(st)
            };
            let mut names = vec![key.clone()];
            if let Some(ks) = keys {
                names.extend(ks.iter().cloned());
            }
            fn check_rec(
                idx: usize,
                names: &[String],
                bound: &[u64],
                body: &C,
                env: &mut Env,
                st: &State,
                m: &Machine,
            ) -> Result<bool, EvalError> {
                if idx == names.len() {
                    return eval_c(body, env, st, m);
                }
                let prev = env.get(&names[idx]).copied();
                for &k in bound {
                    env.insert(names[idx].clone(), k);
                    if !check_rec(idx + 1, names, bound, body, env, st, m)? {
                        if let Some(p) = prev {
                            env.insert(names[idx].clone(), p);
                        } else {
                            env.remove(&names[idx]);
                        }
                        return Ok(false);
                    }
                }
                if let Some(p) = prev {
                    env.insert(names[idx].clone(), p);
                } else {
                    env.remove(&names[idx]);
                }
                Ok(true)
            }
            let mut env2 = env.clone();
            check_rec(0, &names, &bound, body, &mut env2, st, m)
        }
    }
}

/// Initialize a `Machine` at concrete `params`.
pub fn init_state(m: &Machine, params: &Env) -> Result<State, EvalError> {
    if let Some(pre) = &m.pre {
        if !eval_c(pre, params, &State::default(), m)? {
            return Err(EvalError::InvalidMachine("precondition failed".into()));
        }
    }
    let mut scalars = IndexMap::new();
    let mut maps = IndexMap::new();
    let mut defaults = IndexMap::new();
    if let Some(ms) = &m.maps {
        for (name, &init_v) in ms {
            maps.insert(name.clone(), BTreeMap::new());
            defaults.insert(name.clone(), init_v);
        }
    }
    let temp_st = State {
        scalars: IndexMap::new(),
        maps: maps.clone(),
        defaults: defaults.clone(),
        history: Vec::new(),
        last: None,
    };
    for (name, expr) in &m.state {
        let v = eval_e(expr, params, &temp_st, m)?;
        scalars.insert(name.clone(), v);
    }
    if let Some(sums) = &m.sums {
        for name in sums.keys() {
            scalars.insert(name.clone(), 0);
        }
    }
    if let Some(hist) = &m.history {
        for name in hist.sums.keys() {
            scalars.insert(name.clone(), 0);
        }
    }
    Ok(State { scalars, maps, defaults, history: Vec::new(), last: None })
}

/// Build the evaluation environment for a single request (params + inputs + flags).
pub fn request_env(m: &Machine, params: &Env, st: &State, req: &Request) -> Result<Env, EvalError> {
    let mut env = params.clone();
    for inp in &m.inputs {
        let v = req.scalars.get(inp).copied().unwrap_or(0);
        env.insert(inp.clone(), v);
    }
    // Attach carried input maps temporarily onto a view of state when evaluating flags
    let mut view_st = st.clone();
    if let Some(imaps) = &m.input_maps {
        for im in imaps {
            let cells = req.maps.get(im).cloned().unwrap_or_default();
            view_st.maps.insert(im.clone(), cells);
            view_st.defaults.insert(im.clone(), 0);
        }
    }
    if let Some(flags) = &m.step.flags {
        for (fname, fc) in flags {
            let b = eval_c(fc, &env, &view_st, m)?;
            env.insert(format!("?{fname}"), u64::from(b));
        }
    }
    Ok(env)
}

/// Returns whether a request satisfies `m.assume` (and history prune monotonicity if present).
pub fn allowed(m: &Machine, params: &Env, st: &State, req: &Request) -> Result<bool, EvalError> {
    let env = request_env(m, params, st, req)?;
    if let Some(assume) = &m.assume {
        let mut view_st = st.clone();
        if let Some(imaps) = &m.input_maps {
            for im in imaps {
                let cells = req.maps.get(im).cloned().unwrap_or_default();
                view_st.maps.insert(im.clone(), cells);
                view_st.defaults.insert(im.clone(), 0);
            }
        }
        if !eval_c(assume, &env, &view_st, m)? {
            return Ok(false);
        }
    }
    if let Some(hist) = &m.history {
        if let Some(prune) = &hist.prune {
            let ord = env.get(&prune.order).copied().unwrap_or(0);
            if let Some(last) = st.last {
                if ord < last {
                    return Ok(false);
                }
            }
        }
    }
    Ok(true)
}

/// Execute one step of `m`, returning `(next_state, flags_env)`.
pub fn step_state(
    m: &Machine,
    params: &Env,
    st: &State,
    req: &Request,
) -> Result<(State, Env), EvalError> {
    let env = request_env(m, params, st, req)?;
    let mut view_st = st.clone();
    if let Some(imaps) = &m.input_maps {
        for im in imaps {
            let cells = req.maps.get(im).cloned().unwrap_or_default();
            view_st.maps.insert(im.clone(), cells);
            view_st.defaults.insert(im.clone(), 0);
        }
    }
    let mut next = st.clone();
    if let Some(step_state_map) = &m.step.state {
        for (name, expr) in step_state_map {
            let v = eval_e(expr, &env, &view_st, m)?;
            next.scalars.insert(name.clone(), v);
        }
    }
    if let Some(step_maps) = &m.step.maps {
        for (mname, upd) in step_maps {
            match upd {
                MapUpdate::Point { key, value } => {
                    let k = eval_e(key, &env, &view_st, m)?;
                    let v = eval_e(value, &env, &view_st, m)?;
                    next.maps.entry(mname.clone()).or_default().insert(k, v);
                }
                MapUpdate::Each { each, value } => {
                    let keys = collect_keys_for_all(&view_st);
                    let default_key = *keys.last().unwrap_or(&0);
                    let mut e2 = env.clone();
                    e2.insert(each.clone(), default_key);
                    let new_def = eval_e(value, &e2, &view_st, m)?;
                    let mut new_cells = BTreeMap::new();
                    for &k in &keys[..keys.len().saturating_sub(1)] {
                        e2.insert(each.clone(), k);
                        let nv = eval_e(value, &e2, &view_st, m)?;
                        if nv != new_def {
                            new_cells.insert(k, nv);
                        }
                    }
                    next.maps.insert(mname.clone(), new_cells);
                    next.defaults.insert(mname.clone(), new_def);
                }
            }
        }
    }
    // Recompute declared sums if present
    if let Some(sums) = &m.sums {
        for (sname, sum_def) in sums {
            let reset = match &sum_def.reset {
                Some(rc) => eval_c(rc, &env, &view_st, m)?,
                None => false,
            };
            if reset {
                next.scalars.insert(sname.clone(), 0);
            } else {
                let mut total = 0u128;
                let mut keys = BTreeSet::new();
                for cells in next.maps.values() {
                    for &k in cells.keys() {
                        keys.insert(k);
                    }
                }
                let mut e2 = env.clone();
                for k in keys {
                    e2.insert(sum_def.key.clone(), k);
                    total += eval_e(&sum_def.term, &e2, &next, m)? as u128;
                }
                next.scalars.insert(sname.clone(), exact_u64(total)?);
            }
        }
    }
    Ok((next, env))
}

/// Evaluate whether a `Law` holds at concrete `(params, st)`.
pub fn eval_law(law: &Law, params: &Env, st: &State, m: &Machine) -> Result<bool, EvalError> {
    if let Some(fk) = &law.forall {
        let all_c = C::All {
            key: fk.clone(),
            keys: law.keys.clone(),
            c: Box::new(law.holds.clone()),
            witness: None,
            finite: law.finite.clone(),
        };
        eval_c(&all_c, params, st, m)
    } else {
        eval_c(&law.holds, params, st, m)
    }
}

/// A concrete counterexample trace breaking a law from the start.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Counterexample {
    pub params: Env,
    pub trace: Vec<Request>,
    pub final_state: State,
}

/// Bounded counterexample search from the start (BFS over small values + randomized fuzz runs).
pub fn search(m: &Machine, law: &Law, max_steps: usize, max_runs: usize) -> Option<Counterexample> {
    // Collect small interesting constants appearing in the machine + law
    let mut vals: BTreeSet<u64> = [0, 1, 2, 3, 5, 10].into_iter().collect();
    fn collect_consts_e(e: &E, vals: &mut BTreeSet<u64>) {
        match e {
            E::Const { value } => {
                if *value <= 1000 {
                    vals.insert(*value);
                    if *value > 0 {
                        vals.insert(*value - 1);
                    }
                    vals.insert(*value + 1);
                }
            }
            E::Add { a, b }
            | E::Sub { a, b }
            | E::Min { a, b }
            | E::Max { a, b }
            | E::Prod { a, b }
            | E::Tup { a, b } => {
                collect_consts_e(a, vals);
                collect_consts_e(b, vals);
            }
            E::Mul { k, a } => {
                if *k <= 1000 {
                    vals.insert(*k);
                }
                collect_consts_e(a, vals);
            }
            E::If { c, then, els } => {
                collect_consts_c(c, vals);
                collect_consts_e(then, vals);
                collect_consts_e(els, vals);
            }
            E::Get { key, .. } | E::Proj { a: key, .. } => collect_consts_e(key, vals),
            E::Var { .. } => {}
        }
    }
    fn collect_consts_c(c: &C, vals: &mut BTreeSet<u64>) {
        match c {
            C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
                collect_consts_e(a, vals);
                collect_consts_e(b, vals);
            }
            C::And { xs } | C::Or { xs } => {
                for x in xs {
                    collect_consts_c(x, vals);
                }
            }
            C::Not { x } => collect_consts_c(x, vals),
            C::All { c, .. } => collect_consts_c(c, vals),
            C::Flag { .. } => {}
        }
    }
    for e in m.state.values() {
        collect_consts_e(e, &mut vals);
    }
    if let Some(st) = &m.step.state {
        for e in st.values() {
            collect_consts_e(e, &mut vals);
        }
    }
    if let Some(fl) = &m.step.flags {
        for c in fl.values() {
            collect_consts_c(c, &mut vals);
        }
    }
    if let Some(pre) = &m.pre {
        collect_consts_c(pre, &mut vals);
    }
    if let Some(assume) = &m.assume {
        collect_consts_c(assume, &mut vals);
    }
    collect_consts_c(&law.holds, &mut vals);
    let pool: Vec<u64> = vals.into_iter().collect();

    // Small exhaustive 1-step & 2-step pass on tiny domains {0, 1, 2} first for crisp minimal traces
    let tiny = [0u64, 1, 2];
    if m.params.len() <= 3 && m.inputs.len() <= 3 {
        let p_combos = 3usize.pow(m.params.len() as u32);
        let i_combos = 3usize.pow(m.inputs.len() as u32);
        for pc in 0..p_combos {
            let mut params = Env::new();
            let mut x = pc;
            for p in &m.params {
                params.insert(p.clone(), tiny[x % 3]);
                x /= 3;
            }
            let Ok(st0) = init_state(m, &params) else { continue };
            if matches!(eval_law(law, &params, &st0, m), Ok(false)) {
                return Some(Counterexample { params, trace: Vec::new(), final_state: st0 });
            }
            if max_steps == 0 {
                continue;
            }
            for ic in 0..i_combos {
                let mut req = Request::default();
                let mut y = ic;
                for inp in &m.inputs {
                    req.scalars.insert(inp.clone(), tiny[y % 3]);
                    y /= 3;
                }
                if !matches!(allowed(m, &params, &st0, &req), Ok(true)) {
                    continue;
                }
                if let Ok((st1, _)) = step_state(m, &params, &st0, &req) {
                    if matches!(eval_law(law, &params, &st1, m), Ok(false)) {
                        return Some(Counterexample {
                            params,
                            trace: vec![req],
                            final_state: st1,
                        });
                    }
                }
            }
        }
    }

    // Randomized multi-step search using exact LCG
    let mut rng = SeededRng::new(12345);
    for _ in 0..max_runs {
        let mut params = Env::new();
        for p in &m.params {
            let v = pool[rng.next_below(pool.len() as u64) as usize];
            params.insert(p.clone(), v);
        }
        let Ok(mut st) = init_state(m, &params) else { continue };
        if matches!(eval_law(law, &params, &st, m), Ok(false)) {
            return Some(Counterexample { params, trace: Vec::new(), final_state: st });
        }
        let mut trace = Vec::new();
        for _ in 0..max_steps {
            let mut req = Request::default();
            for inp in &m.inputs {
                let v = pool[rng.next_below(pool.len() as u64) as usize];
                req.scalars.insert(inp.clone(), v);
            }
            if !matches!(allowed(m, &params, &st, &req), Ok(true)) {
                continue;
            }
            let Ok((next, _)) = step_state(m, &params, &st, &req) else { break };
            trace.push(req);
            st = next;
            if matches!(eval_law(law, &params, &st, m), Ok(false)) {
                return Some(Counterexample { params, trace, final_state: st });
            }
        }
    }
    None
}

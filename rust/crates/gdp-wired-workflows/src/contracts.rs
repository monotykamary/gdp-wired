//! Modular assume-guarantee compositional contracts (`gdp-wired/contracts`).
//!
//! Each provider machine proves a small interface [`Contract`] (guarantees over exported
//! shared scalars/maps, optionally assuming `rely` invariants) once in isolation via
//! [`prove_contract`]. Downstream consumer machines prove their own laws via
//! [`prove_with_contracts`] against a contract-abstracted machine where provider internals are
//! erased and provider turns are replaced by arbitrary environment updates constrained solely by
//! the assumed contract guarantees.
//!
//! Zero new trusted code: every check is discharged by `gdp_wired_solver::prove_laws` and
//! verified by `gdp_wired_kernel::check_laws`.

use gdp_wired_ir::{C, E, Law, Machine, MapUpdate, StepDef, Verdict};
use gdp_wired_solver::{ProveOptions, prove_laws};
use indexmap::{IndexMap, IndexSet};

/// Modular assume-guarantee contract over shared scalar state and shared maps.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Contract {
    pub name: String,
    pub shared_state: Vec<String>,
    pub shared_maps: Vec<String>,
    /// Invariants this module relies on from its environment / peer modules.
    pub rely: Vec<Law>,
    /// Invariants this module guarantees over its shared state and maps.
    pub guarantee: Vec<Law>,
}

/// Kernel-checked verification certificate for a single [`Contract`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ContractCertificate {
    pub contract: String,
    pub proven: bool,
    pub checked: bool,
    pub verdict: Verdict,
}

// --- AST helpers ---------------------------------------------------------------------------------

fn collect_free_e(
    e: &E,
    bound: &IndexSet<String>,
    vars: &mut IndexSet<String>,
    maps: &mut IndexSet<String>,
    flags: &mut IndexSet<String>,
) {
    match e {
        E::Const { .. } => {}
        E::Var { name } => {
            let base = name.strip_suffix('\'').unwrap_or(name);
            if !bound.contains(base) {
                vars.insert(base.to_string());
            }
        }
        E::Get { map, key } => {
            let base = map.strip_suffix('\'').unwrap_or(map);
            maps.insert(base.to_string());
            collect_free_e(key, bound, vars, maps, flags);
        }
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => {
            collect_free_e(a, bound, vars, maps, flags);
            collect_free_e(b, bound, vars, maps, flags);
        }
        E::Mul { a, .. } | E::Proj { a, .. } => collect_free_e(a, bound, vars, maps, flags),
        E::If { c, then, els } => {
            collect_free_c(c, bound, vars, maps, flags);
            collect_free_e(then, bound, vars, maps, flags);
            collect_free_e(els, bound, vars, maps, flags);
        }
    }
}

fn collect_free_c(
    c: &C,
    bound: &IndexSet<String>,
    vars: &mut IndexSet<String>,
    maps: &mut IndexSet<String>,
    flags: &mut IndexSet<String>,
) {
    match c {
        C::Flag { name } => {
            flags.insert(name.clone());
        }
        C::Not { x } => collect_free_c(x, bound, vars, maps, flags),
        C::And { xs } | C::Or { xs } => {
            for y in xs {
                collect_free_c(y, bound, vars, maps, flags);
            }
        }
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            collect_free_e(a, bound, vars, maps, flags);
            collect_free_e(b, bound, vars, maps, flags);
        }
        C::All { c: body, .. } => {
            let mut next = bound.clone();
            for bk in c.bound_keys() {
                next.insert(bk);
            }
            collect_free_c(body, &next, vars, maps, flags);
        }
    }
}

fn free_in_law(law: &Law) -> (IndexSet<String>, IndexSet<String>, IndexSet<String>) {
    let mut bound = IndexSet::new();
    if let Some(f) = &law.forall {
        bound.insert(f.clone());
    }
    if let Some(ks) = &law.keys {
        for k in ks {
            bound.insert(k.clone());
        }
    }
    let mut vars = IndexSet::new();
    let mut maps = IndexSet::new();
    let mut flags = IndexSet::new();
    collect_free_c(&law.holds, &bound, &mut vars, &mut maps, &mut flags);
    (vars, maps, flags)
}

fn subst_vars_e(e: &E, map: &IndexMap<String, E>) -> E {
    match e {
        E::Const { .. } => e.clone(),
        E::Var { name } => map.get(name).cloned().unwrap_or_else(|| e.clone()),
        E::Add { a, b } => E::add(subst_vars_e(a, map), subst_vars_e(b, map)),
        E::Sub { a, b } => E::sub(subst_vars_e(a, map), subst_vars_e(b, map)),
        E::Min { a, b } => E::min(subst_vars_e(a, map), subst_vars_e(b, map)),
        E::Max { a, b } => E::max(subst_vars_e(a, map), subst_vars_e(b, map)),
        E::Prod { a, b } => E::prod(subst_vars_e(a, map), subst_vars_e(b, map)),
        E::Mul { k, a } => E::mul(*k, subst_vars_e(a, map)),
        E::If { c, then, els } => E::ite(
            subst_vars_c(c, map),
            subst_vars_e(then, map),
            subst_vars_e(els, map),
        ),
        E::Get { map: mp, key } => E::get(mp.clone(), subst_vars_e(key, map)),
        E::Tup { a, b } => E::tup(subst_vars_e(a, map), subst_vars_e(b, map)),
        E::Proj { k, a } => E::proj(*k, subst_vars_e(a, map)),
    }
}

fn subst_vars_c(c: &C, map: &IndexMap<String, E>) -> C {
    match c {
        C::Flag { .. } => c.clone(),
        C::Not { x } => C::not(subst_vars_c(x, map)),
        C::And { xs } => C::and(xs.iter().map(|y| subst_vars_c(y, map)).collect()),
        C::Or { xs } => C::or(xs.iter().map(|y| subst_vars_c(y, map)).collect()),
        C::Lt { a, b } => C::lt(subst_vars_e(a, map), subst_vars_e(b, map)),
        C::Le { a, b } => C::le(subst_vars_e(a, map), subst_vars_e(b, map)),
        C::Eq { a, b } => C::eq(subst_vars_e(a, map), subst_vars_e(b, map)),
        C::All {
            key,
            keys,
            c: body,
            witness,
            finite,
        } => {
            let bound = c.bound_keys();
            let mut inner = IndexMap::new();
            for (k, v) in map {
                if !bound.iter().any(|b| b == k) {
                    inner.insert(k.clone(), v.clone());
                }
            }
            C::All {
                key: key.clone(),
                keys: keys.clone(),
                c: Box::new(subst_vars_c(body, &inner)),
                witness: witness.as_ref().map(|w| Box::new(subst_vars_e(w, &inner))),
                finite: finite.clone(),
            }
        }
    }
}

fn machine_declared_names(m: &Machine) -> IndexSet<String> {
    let mut used = IndexSet::new();
    for p in &m.params {
        used.insert(p.clone());
    }
    for i in &m.inputs {
        used.insert(i.clone());
    }
    for s in m.state.keys() {
        used.insert(s.clone());
    }
    if let Some(ms) = &m.maps {
        for mp in ms.keys() {
            used.insert(mp.clone());
        }
    }
    if let Some(im) = &m.input_maps {
        for mp in im {
            used.insert(mp.clone());
        }
    }
    if let Some(fs) = &m.step.flags {
        for f in fs.keys() {
            used.insert(f.clone());
        }
    }
    if let Some(fns) = &m.fns {
        for f in fns.keys() {
            used.insert(f.clone());
        }
    }
    used
}

fn fresh_name(base: &str, used: &IndexSet<String>) -> String {
    if !used.contains(base) {
        return base.to_string();
    }
    let mut i = 0usize;
    loop {
        let cand = format!("{base}{i}");
        if !used.contains(&cand) {
            return cand;
        }
        i += 1;
    }
}

fn conjoin_opt(prev: Option<C>, next: C) -> Option<C> {
    Some(match prev {
        Some(p) => C::and(vec![p, next]),
        None => next,
    })
}

/// Add a `Law` as an assumption on `m`:
/// - Param-only unquantified laws go into `m.pre` (available at both `@start` and `@step`).
/// - State/map unquantified laws go into `m.assume`.
/// - Quantified (`forall`) laws become quantified flags in `m.step.flags` referenced by `m.assume`.
pub(crate) fn add_law_assumption(m: &mut Machine, law: &Law, prefix: &str, idx: usize) {
    let (vars, maps, flags) = free_in_law(law);
    if law.forall.is_none() && law.keys.as_ref().is_none_or(|ks| ks.is_empty()) {
        let param_set: IndexSet<&str> = m.params.iter().map(|s| s.as_str()).collect();
        let param_only = maps.is_empty()
            && flags.is_empty()
            && vars.iter().all(|v| param_set.contains(v.as_str()));
        if param_only {
            m.pre = conjoin_opt(m.pre.take(), law.holds.clone());
        } else {
            m.assume = conjoin_opt(m.assume.take(), law.holds.clone());
        }
        return;
    }

    let Some(first_key) = &law.forall else {
        m.assume = conjoin_opt(m.assume.take(), law.holds.clone());
        return;
    };

    let mut used = machine_declared_names(m);
    let mut rename_binders: IndexMap<String, E> = IndexMap::new();
    let new_first = if used.contains(first_key) {
        let fk = fresh_name(&format!("{first_key}$q"), &used);
        used.insert(fk.clone());
        rename_binders.insert(first_key.clone(), E::var(&fk));
        fk
    } else {
        used.insert(first_key.clone());
        first_key.clone()
    };

    let new_keys = law.keys.as_ref().map(|ks| {
        ks.iter()
            .map(|k| {
                if used.contains(k) {
                    let nk = fresh_name(&format!("{k}$q"), &used);
                    used.insert(nk.clone());
                    rename_binders.insert(k.clone(), E::var(&nk));
                    nk
                } else {
                    used.insert(k.clone());
                    k.clone()
                }
            })
            .collect::<Vec<_>>()
    });

    let body = if rename_binders.is_empty() {
        law.holds.clone()
    } else {
        subst_vars_c(&law.holds, &rename_binders)
    };

    let flag_name = fresh_name(&format!("{prefix}${idx}"), &used);
    let q_cond = C::All {
        key: new_first,
        keys: new_keys,
        c: Box::new(body),
        witness: None,
        finite: law.finite.clone(),
    };
    m.step
        .flags
        .get_or_insert_with(IndexMap::new)
        .insert(flag_name.clone(), q_cond);
    m.assume = conjoin_opt(m.assume.take(), C::flag(flag_name));
}

fn instantiate_post_invariant(
    law: &Law,
    scalar_next: &IndexMap<String, E>,
    map_next: &IndexMap<String, (E, E)>,
) -> Vec<C> {
    fn rw_e(
        e: &E,
        scalar_next: &IndexMap<String, E>,
        map_next: &IndexMap<String, (E, E)>,
    ) -> E {
        match e {
            E::Const { .. } => e.clone(),
            E::Var { name } => scalar_next.get(name).cloned().unwrap_or_else(|| e.clone()),
            E::Get { map, key } => {
                let k = rw_e(key, scalar_next, map_next);
                if let Some((uk, uv)) = map_next.get(map) {
                    E::ite(C::eq(k.clone(), uk.clone()), uv.clone(), E::get(map.clone(), k))
                } else {
                    E::get(map.clone(), k)
                }
            }
            E::Mul { k, a } => E::mul(*k, rw_e(a, scalar_next, map_next)),
            E::Proj { k, a } => E::proj(*k, rw_e(a, scalar_next, map_next)),
            E::Add { a, b } => E::add(
                rw_e(a, scalar_next, map_next),
                rw_e(b, scalar_next, map_next),
            ),
            E::Sub { a, b } => E::sub(
                rw_e(a, scalar_next, map_next),
                rw_e(b, scalar_next, map_next),
            ),
            E::Min { a, b } => E::min(
                rw_e(a, scalar_next, map_next),
                rw_e(b, scalar_next, map_next),
            ),
            E::Max { a, b } => E::max(
                rw_e(a, scalar_next, map_next),
                rw_e(b, scalar_next, map_next),
            ),
            E::Prod { a, b } => E::prod(
                rw_e(a, scalar_next, map_next),
                rw_e(b, scalar_next, map_next),
            ),
            E::Tup { a, b } => E::tup(
                rw_e(a, scalar_next, map_next),
                rw_e(b, scalar_next, map_next),
            ),
            E::If { c, then, els } => E::ite(
                rw_c(c, scalar_next, map_next),
                rw_e(then, scalar_next, map_next),
                rw_e(els, scalar_next, map_next),
            ),
        }
    }
    fn rw_c(
        c: &C,
        scalar_next: &IndexMap<String, E>,
        map_next: &IndexMap<String, (E, E)>,
    ) -> C {
        match c {
            C::Flag { .. } => c.clone(),
            C::Not { x } => C::not(rw_c(x, scalar_next, map_next)),
            C::And { xs } => C::and(
                xs.iter()
                    .map(|y| rw_c(y, scalar_next, map_next))
                    .collect(),
            ),
            C::Or { xs } => C::or(
                xs.iter()
                    .map(|y| rw_c(y, scalar_next, map_next))
                    .collect(),
            ),
            C::Lt { a, b } => C::lt(
                rw_e(a, scalar_next, map_next),
                rw_e(b, scalar_next, map_next),
            ),
            C::Le { a, b } => C::le(
                rw_e(a, scalar_next, map_next),
                rw_e(b, scalar_next, map_next),
            ),
            C::Eq { a, b } => C::eq(
                rw_e(a, scalar_next, map_next),
                rw_e(b, scalar_next, map_next),
            ),
            C::All {
                key,
                keys,
                c: body,
                witness,
                finite,
            } => C::All {
                key: key.clone(),
                keys: keys.clone(),
                c: Box::new(rw_c(body, scalar_next, map_next)),
                witness: witness
                    .as_ref()
                    .map(|w| Box::new(rw_e(w, scalar_next, map_next))),
                finite: finite.clone(),
            },
        }
    }

    if law.forall.is_none() && law.keys.as_ref().is_none_or(|ks| ks.is_empty()) {
        return vec![rw_c(&law.holds, scalar_next, map_next)];
    }
    if law.keys.as_ref().is_some_and(|ks| !ks.is_empty()) {
        return Vec::new();
    }
    let Some(binder) = &law.forall else {
        return Vec::new();
    };
    let (_, touched_maps, _) = free_in_law(law);
    let mut out = Vec::new();
    for mp in touched_maps {
        if let Some((uk, _)) = map_next.get(&mp) {
            let mut sub = IndexMap::new();
            sub.insert(binder.clone(), uk.clone());
            let inst = subst_vars_c(&law.holds, &sub);
            out.push(rw_c(&inst, scalar_next, map_next));
        }
    }
    out
}

fn push_unique_law(out: &mut Vec<Law>, used_names: &mut IndexSet<String>, mut law: Law) {
    if !used_names.insert(law.name.clone()) {
        let base = law.name.clone();
        let mut i = 2usize;
        loop {
            let cand = format!("{base}#{i}");
            if used_names.insert(cand.clone()) {
                law.name = cand;
                break;
            }
            i += 1;
        }
    }
    out.push(law);
}

/// Prove that `m` satisfies every law in `own_laws` and `contract.guarantee` under
/// `contract.rely`, returning a kernel-checked [`ContractCertificate`].
pub fn prove_contract(
    m: &Machine,
    contract: &Contract,
    own_laws: &[Law],
    opts: &mut ProveOptions,
) -> ContractCertificate {
    // Validate that all declared shared scalars/maps exist on the provider machine.
    for s in &contract.shared_state {
        if !m.state.contains_key(s) && !m.params.iter().any(|p| p == s) {
            let v = Verdict::failed(
                None,
                "refused",
                Some(format!(
                    "prove_contract({}, {}): machine is missing shared scalar \"{s}\"",
                    m.name, contract.name
                )),
                None,
            );
            return ContractCertificate {
                contract: contract.name.clone(),
                proven: false,
                checked: false,
                verdict: v,
            };
        }
    }
    for mp in &contract.shared_maps {
        if !m.maps.as_ref().is_some_and(|ms| ms.contains_key(mp)) {
            let v = Verdict::failed(
                None,
                "refused",
                Some(format!(
                    "prove_contract({}, {}): machine is missing shared map \"{mp}\"",
                    m.name, contract.name
                )),
                None,
            );
            return ContractCertificate {
                contract: contract.name.clone(),
                proven: false,
                checked: false,
                verdict: v,
            };
        }
    }

    let mut checked_m = m.clone();
    for (idx, r) in contract.rely.iter().enumerate() {
        add_law_assumption(&mut checked_m, r, "rely", idx);
    }

    let mut laws_to_prove = Vec::new();
    let mut used_names = IndexSet::new();
    for l in own_laws {
        push_unique_law(&mut laws_to_prove, &mut used_names, l.clone());
    }
    for g in &contract.guarantee {
        push_unique_law(&mut laws_to_prove, &mut used_names, g.clone());
    }

    let verdict = prove_laws(&checked_m, &laws_to_prove, opts);
    let ok = verdict.proven && verdict.checked;
    ContractCertificate {
        contract: contract.name.clone(),
        proven: ok,
        checked: ok,
        verdict,
    }
}

/// Prove `own_laws` on consumer machine `m` assuming only the modular contracts in `assumed`
/// (never flattening any provider's private state or transitions).
///
/// Sound by simulation: on turn 0 `m` takes a step; on turn `i` (`1..=assumed.len()`), the
/// abstract environment updates contract `i`'s `shared_state` and `shared_maps` to arbitrary
/// values satisfying `assumed[i - 1].guarantee`. Every obligation is kernel-checked via
/// `gdp_wired_kernel::check_laws`.
pub fn prove_with_contracts(
    m: &Machine,
    assumed: &[Contract],
    own_laws: &[Law],
    opts: &mut ProveOptions,
) -> Verdict {
    if assumed.is_empty() {
        return prove_laws(m, own_laws, opts);
    }

    // 1) Check ownership disjointness and ensure consumer `m` does not mutate contract-owned symbols.
    let mut owned_scalars: IndexMap<String, String> = IndexMap::new();
    let mut owned_maps: IndexMap<String, String> = IndexMap::new();

    for c in assumed {
        for s in &c.shared_state {
            if let Some(prev) = owned_scalars.get(s) {
                return Verdict::failed(
                    None,
                    "refused",
                    Some(format!(
                        "scalar \"{s}\" exported by multiple contracts ({prev}, {})",
                        c.name
                    )),
                    None,
                );
            }
            if let Some(upd) = m.step.state.as_ref().and_then(|st| st.get(s)) {
                if *upd != E::var(s) {
                    return Verdict::failed(
                        None,
                        "refused",
                        Some(format!(
                            "consumer \"{}\" mutates contract-owned scalar \"{s}\" (owned by \"{}\")",
                            m.name, c.name
                        )),
                        None,
                    );
                }
            }
            owned_scalars.insert(s.clone(), c.name.clone());
        }
        for mp in &c.shared_maps {
            if let Some(prev) = owned_maps.get(mp) {
                return Verdict::failed(
                    None,
                    "refused",
                    Some(format!(
                        "map \"{mp}\" exported by multiple contracts ({prev}, {})",
                        c.name
                    )),
                    None,
                );
            }
            if m.step.maps.as_ref().is_some_and(|ms| ms.contains_key(mp)) {
                return Verdict::failed(
                    None,
                    "refused",
                    Some(format!(
                        "consumer \"{}\" mutates contract-owned map \"{mp}\" (owned by \"{}\")",
                        m.name, c.name
                    )),
                    None,
                );
            }
            owned_maps.insert(mp.clone(), c.name.clone());
        }
    }

    // 2) Build the contract-abstracted machine M_abs.
    let mut used = machine_declared_names(m);
    for s in owned_scalars.keys() {
        used.insert(s.clone());
    }
    for mp in owned_maps.keys() {
        used.insert(mp.clone());
    }

    let turn_var = fresh_name("ag$turn", &used);
    used.insert(turn_var.clone());

    let mut abs_params: IndexSet<String> = m.params.iter().cloned().collect();
    let mut abs_inputs: IndexSet<String> = m.inputs.iter().cloned().collect();
    abs_inputs.insert(turn_var.clone());

    let mut abs_state: IndexMap<String, E> = m.state.clone();
    for s in owned_scalars.keys() {
        abs_state.entry(s.clone()).or_insert_with(|| E::konst(0));
    }
    let mut abs_maps: IndexMap<String, u64> = m.maps.clone().unwrap_or_default();
    for mp in owned_maps.keys() {
        abs_maps.entry(mp.clone()).or_insert(0);
    }

    // Add any free parameter referenced in assumed contract guarantees that is not a state/map/input.
    for c in assumed {
        for g in &c.guarantee {
            let (vars, _, _) = free_in_law(g);
            for v in vars {
                if !abs_state.contains_key(&v)
                    && !abs_maps.contains_key(&v)
                    && !abs_inputs.contains(&v)
                {
                    abs_params.insert(v);
                }
            }
        }
    }

    let mut abs_step_state: IndexMap<String, E> = IndexMap::new();
    let mut abs_step_maps: IndexMap<String, MapUpdate> = IndexMap::new();
    let mut turn_assumes: Vec<C> = vec![C::le(E::var(&turn_var), E::konst(assumed.len() as u64))];

    // Consumer turn (turn == 0)
    let is_consumer_turn = C::eq(E::var(&turn_var), E::konst(0));
    if let Some(a) = &m.assume {
        turn_assumes.push(C::or(vec![C::not(is_consumer_turn.clone()), a.clone()]));
    }
    for s in m.state.keys() {
        if owned_scalars.contains_key(s) {
            continue;
        }
        let upd = m
            .step
            .state
            .as_ref()
            .and_then(|st| st.get(s))
            .cloned()
            .unwrap_or_else(|| E::var(s));
        abs_step_state.insert(
            s.clone(),
            E::ite(is_consumer_turn.clone(), upd, E::var(s)),
        );
    }
    if let Some(ms) = &m.step.maps {
        for (mp, upd) in ms {
            let guarded = match upd {
                MapUpdate::Point { key, value } => MapUpdate::Point {
                    key: key.clone(),
                    value: E::ite(
                        is_consumer_turn.clone(),
                        value.clone(),
                        E::get(mp.clone(), key.clone()),
                    ),
                },
                MapUpdate::Each { each, value } => MapUpdate::Each {
                    each: each.clone(),
                    value: E::ite(
                        is_consumer_turn.clone(),
                        value.clone(),
                        E::get(mp.clone(), E::var(each)),
                    ),
                },
            };
            abs_step_maps.insert(mp.clone(), guarded);
        }
    }

    // Provider contract turns (turn == 1..=assumed.len())
    let mut contract_laws: Vec<Law> = Vec::new();
    let mut rely_laws: Vec<Law> = Vec::new();

    for (idx, c) in assumed.iter().enumerate() {
        let turn_idx = (idx + 1) as u64;
        let is_turn = C::eq(E::var(&turn_var), E::konst(turn_idx));
        let mut scalar_next: IndexMap<String, E> = IndexMap::new();
        let mut map_next: IndexMap<String, (E, E)> = IndexMap::new();

        for s in &c.shared_state {
            let next_in = fresh_name(&format!("ag${idx}_{s}"), &used);
            used.insert(next_in.clone());
            abs_inputs.insert(next_in.clone());
            scalar_next.insert(s.clone(), E::var(&next_in));
            abs_step_state.insert(
                s.clone(),
                E::ite(is_turn.clone(), E::var(&next_in), E::var(s)),
            );
        }
        for mp in &c.shared_maps {
            let k_in = fresh_name(&format!("ag${idx}_{mp}_k"), &used);
            used.insert(k_in.clone());
            let v_in = fresh_name(&format!("ag${idx}_{mp}_v"), &used);
            used.insert(v_in.clone());
            abs_inputs.insert(k_in.clone());
            abs_inputs.insert(v_in.clone());
            map_next.insert(mp.clone(), (E::var(&k_in), E::var(&v_in)));
            abs_step_maps.insert(
                mp.clone(),
                MapUpdate::Point {
                    key: E::var(&k_in),
                    value: E::ite(
                        is_turn.clone(),
                        E::var(&v_in),
                        E::get(mp.clone(), E::var(&k_in)),
                    ),
                },
            );
        }

        let mut turn_constraints: Vec<C> = Vec::new();
        for inv in &c.guarantee {
            contract_laws.push(Law {
                name: format!("contract:{}:{}", c.name, inv.name),
                ..inv.clone()
            });
            turn_constraints.extend(instantiate_post_invariant(inv, &scalar_next, &map_next));
        }

        // Check whether any `rely` law on `c` is owned by `m` (mentions only `m`'s symbols, not
        // contract-owned symbols); if so, `m` must discharge it as part of composition!
        for r in &c.rely {
            let (rvars, rmaps, _) = free_in_law(r);
            let touches_contract = rvars.iter().any(|v| owned_scalars.contains_key(v))
                || rmaps.iter().any(|mp| owned_maps.contains_key(mp));
            let in_scope = rvars
                .iter()
                .all(|v| abs_params.contains(v) || abs_state.contains_key(v))
                && rmaps.iter().all(|mp| abs_maps.contains_key(mp));
            if !touches_contract && in_scope {
                rely_laws.push(Law {
                    name: format!("rely:{}:{}", c.name, r.name),
                    ..r.clone()
                });
            }
        }

        if !turn_constraints.is_empty() {
            let rhs = if turn_constraints.len() == 1 {
                turn_constraints.remove(0)
            } else {
                C::and(turn_constraints)
            };
            turn_assumes.push(C::or(vec![C::not(is_turn), rhs]));
        }
    }

    let abstract_machine = Machine {
        name: format!(
            "{} [with {}]",
            m.name,
            assumed
                .iter()
                .map(|c| c.name.as_str())
                .collect::<Vec<_>>()
                .join(", ")
        ),
        params: abs_params.into_iter().collect(),
        inputs: abs_inputs.into_iter().collect(),
        state: abs_state,
        maps: (!abs_maps.is_empty()).then_some(abs_maps),
        input_maps: m.input_maps.clone(),
        step: StepDef {
            flags: m.step.flags.clone(),
            state: (!abs_step_state.is_empty()).then_some(abs_step_state),
            maps: (!abs_step_maps.is_empty()).then_some(abs_step_maps),
        },
        pre: m.pre.clone(),
        assume: Some(C::and(turn_assumes)),
        fns: m.fns.clone(),
        facts: m.facts.clone(),
        ..Machine::default()
    };

    // 3) Prove contract invariants + discharged relies + consumer own_laws on M_abs.
    let mut all_laws = Vec::new();
    let mut used_law_names = IndexSet::new();
    for l in contract_laws {
        push_unique_law(&mut all_laws, &mut used_law_names, l);
    }
    for l in rely_laws {
        push_unique_law(&mut all_laws, &mut used_law_names, l);
    }
    for l in own_laws {
        push_unique_law(&mut all_laws, &mut used_law_names, l.clone());
    }

    prove_laws(&abstract_machine, &all_laws, opts)
}

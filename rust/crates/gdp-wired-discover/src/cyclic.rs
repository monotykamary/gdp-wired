//! Cyclic proof construction and verification (`machine_to_cyclic`, `loop_to_cyclic`, `prove_cyclic`).
//!
//! Nothing here is trusted: every `Cyclic` proof returned by `machine_to_cyclic` / `loop_to_cyclic`
//! and every `proven: true` verdict from `prove_cyclic` is strictly verified by
//! `gdp_wired_kernel::refuse_cyclic(&cyclic).is_none()`.

use crate::util::{inline_flag_map, is_plain_c, is_plain_e};
use gdp_wired_ir::{
    C, CInst, CNode, Cyclic, E, Fact, Instances, Law, Loop, Machine, MapUpdate, StepLaw, StepWhen,
    Tree, Use, Verdict,
};
use gdp_wired_kernel::{
    MapSubst, Subst, descent_goal, kernel_true_c, liveness_parts, loop_liveness, loop_machine,
    loop_obligations, main_goal, plain_of, premise_goal, refuse_cyclic, subst_c, subst_e,
};
use gdp_wired_solver::{ProveOptions, ProveOutcome, grow, prove_laws, prove_loop};
use indexmap::IndexMap;
use std::collections::HashSet;

fn var(name: &str) -> E {
    E::var(name)
}

fn k(v: u64) -> E {
    E::konst(v)
}

fn less1(e: E) -> E {
    E::sub(e, k(1))
}

fn pair_time_key(u: E, key: E) -> E {
    E::add(u, E::prod(key, var("O$")))
}

fn trace_at(m: &Machine, u: E) -> Subst {
    let mut vars = IndexMap::new();
    for s in m.state.keys() {
        vars.insert(s.clone(), E::get(format!("{s}@"), u.clone()));
    }
    for inp in &m.inputs {
        vars.insert(inp.clone(), E::get(format!("{inp}@"), u.clone()));
    }
    let mut maps = IndexMap::new();
    if let Some(ms) = &m.maps {
        for mp in ms.keys() {
            let mp_at = format!("{mp}@");
            let u_c = u.clone();
            maps.insert(
                mp.clone(),
                MapSubst::new(move |key: E| E::get(mp_at.clone(), pair_time_key(u_c.clone(), key))),
            );
        }
    }
    if let Some(ims) = &m.input_maps {
        for mp in ims {
            let mp_at = format!("{mp}@");
            let u_c = u.clone();
            maps.insert(
                mp.clone(),
                MapSubst::new(move |key: E| E::get(mp_at.clone(), pair_time_key(u_c.clone(), key))),
            );
        }
    }
    Subst {
        vars,
        maps,
        flags: IndexMap::new(),
    }
}

fn replace_read_key_e(e: &E, from: &E, to: &E) -> E {
    match e {
        E::Get { map, key } if key.as_ref() == from => E::get(map.clone(), to.clone()),
        E::Get { map, key } => E::get(map.clone(), replace_read_key_e(key, from, to)),
        E::Var { .. } | E::Const { .. } => e.clone(),
        E::Add { a, b } => E::add(replace_read_key_e(a, from, to), replace_read_key_e(b, from, to)),
        E::Sub { a, b } => E::sub(replace_read_key_e(a, from, to), replace_read_key_e(b, from, to)),
        E::Min { a, b } => E::min(replace_read_key_e(a, from, to), replace_read_key_e(b, from, to)),
        E::Max { a, b } => E::max(replace_read_key_e(a, from, to), replace_read_key_e(b, from, to)),
        E::Prod { a, b } => {
            E::prod(replace_read_key_e(a, from, to), replace_read_key_e(b, from, to))
        }
        E::Tup { a, b } => E::tup(replace_read_key_e(a, from, to), replace_read_key_e(b, from, to)),
        E::Mul { k: c, a } => E::mul(*c, replace_read_key_e(a, from, to)),
        E::Proj { k: p, a } => E::proj(*p, replace_read_key_e(a, from, to)),
        E::If { c, then, els } => E::ite(
            replace_read_key_c(c, from, to),
            replace_read_key_e(then, from, to),
            replace_read_key_e(els, from, to),
        ),
    }
}

fn replace_read_key_c(c: &C, from: &E, to: &E) -> C {
    match c {
        C::Lt { a, b } => C::lt(replace_read_key_e(a, from, to), replace_read_key_e(b, from, to)),
        C::Le { a, b } => C::le(replace_read_key_e(a, from, to), replace_read_key_e(b, from, to)),
        C::Eq { a, b } => C::eq(replace_read_key_e(a, from, to), replace_read_key_e(b, from, to)),
        C::And { xs } => C::and(xs.iter().map(|x| replace_read_key_c(x, from, to)).collect()),
        C::Or { xs } => C::or(xs.iter().map(|x| replace_read_key_c(x, from, to)).collect()),
        C::Not { x } => C::not(replace_read_key_c(x, from, to)),
        C::Flag { .. } | C::All { .. } => c.clone(),
    }
}

fn law_keys(l: &Law) -> Vec<String> {
    let mut ks = Vec::new();
    if let Some(fk) = &l.forall {
        ks.push(fk.clone());
    }
    if let Some(extra) = &l.keys {
        ks.extend(extra.iter().cloned());
    }
    ks
}

fn inst_tuples(inst: &Instances, l: &Law) -> Vec<Vec<E>> {
    let ks = law_keys(l);
    if ks.is_empty() {
        return vec![Vec::new()];
    }
    let Some(flat) = inst.get(&l.name) else {
        return Vec::new();
    };
    let n = ks.len();
    flat.chunks_exact(n).map(|ch| ch.to_vec()).collect()
}

/// Collects all `(map_name, key_expr)` pairs read at time `t_expr` inside `c`.
fn collect_map_reads_at_c(c: &C, t_expr: &E, map_names: &HashSet<String>, out: &mut Vec<(String, E)>) {
    fn walk_e(e: &E, t_expr: &E, map_names: &HashSet<String>, out: &mut Vec<(String, E)>) {
        match e {
            E::Get { map, key } => {
                if let Some(base) = map.strip_suffix('@') {
                    if map_names.contains(base) {
                        if let E::Add { a, b } = key.as_ref() {
                            if a.as_ref() == t_expr {
                                if let E::Prod { a: cell_key, b: om } = b.as_ref() {
                                    if om.as_ref() == &var("O$") {
                                        let entry = (base.to_string(), (**cell_key).clone());
                                        if !out.contains(&entry) {
                                            out.push(entry);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                walk_e(key, t_expr, map_names, out);
            }
            E::Var { .. } | E::Const { .. } => {}
            E::Add { a, b }
            | E::Sub { a, b }
            | E::Min { a, b }
            | E::Max { a, b }
            | E::Prod { a, b }
            | E::Tup { a, b } => {
                walk_e(a, t_expr, map_names, out);
                walk_e(b, t_expr, map_names, out);
            }
            E::Mul { a, .. } | E::Proj { a, .. } => walk_e(a, t_expr, map_names, out),
            E::If { c, then, els } => {
                collect_map_reads_at_c(c, t_expr, map_names, out);
                walk_e(then, t_expr, map_names, out);
                walk_e(els, t_expr, map_names, out);
            }
        }
    }
    match c {
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            walk_e(a, t_expr, map_names, out);
            walk_e(b, t_expr, map_names, out);
        }
        C::And { xs } | C::Or { xs } => {
            for x in xs {
                collect_map_reads_at_c(x, t_expr, map_names, out);
            }
        }
        C::Not { x } => collect_map_reads_at_c(x, t_expr, map_names, out),
        C::Flag { .. } | C::All { .. } => {}
    }
}

struct MachineFacts {
    facts: Vec<Fact>,
    start_idx: usize,
    step_idx: usize,
    map_indices: IndexMap<String, (usize, usize, usize)>, // (start, step, nat)
    state_nat_indices: IndexMap<String, usize>,
    params_nat_idx: usize,
    fn_fact_indices: IndexMap<String, usize>,
}

fn build_machine_facts(m: &Machine) -> Option<MachineFacts> {
    if m.step
        .flags
        .as_ref()
        .is_some_and(|fs| fs.values().any(|c| matches!(c, C::All { .. })))
    {
        return None;
    }
    let flag_map = inline_flag_map(m);
    let flag_sub = Subst {
        vars: IndexMap::new(),
        maps: IndexMap::new(),
        flags: flag_map,
    };
    let inline_e = |e: &E| subst_e(e, &flag_sub);
    let inline_c = |c: &C| subst_c(c, &flag_sub);

    let u = var("u$");
    let big_t = var("T$");
    let key = var("k$");
    let prev = less1(u.clone());
    let at_prev = trace_at(m, prev.clone());
    let start_guard = C::le(u.clone(), k(0));
    let step_guard = C::and(vec![C::le(k(1), u.clone()), C::le(u.clone(), big_t)]);

    let mut facts: Vec<Fact> = Vec::new();

    // Fact 0: start
    let mut start_eqs = vec![kernel_true_c()];
    for (s, init_e) in &m.state {
        start_eqs.push(C::eq(E::get(format!("{s}@"), u.clone()), init_e.clone()));
    }
    let start_idx = facts.len();
    facts.push(Fact {
        name: format!("{}: start", m.name),
        keys: vec!["u$".into()],
        holds: C::implies(start_guard.clone(), C::and(start_eqs)),
    });

    // Fact 1: step
    let mut step_eqs = vec![kernel_true_c()];
    if let Some(assume) = &m.assume {
        step_eqs.push(subst_c(&inline_c(assume), &at_prev));
    }
    for s in m.state.keys() {
        let upd = m
            .step
            .state
            .as_ref()
            .and_then(|st| st.get(s))
            .map(inline_e)
            .unwrap_or_else(|| var(s));
        step_eqs.push(C::eq(
            E::get(format!("{s}@"), u.clone()),
            subst_e(&upd, &at_prev),
        ));
    }
    let step_idx = facts.len();
    facts.push(Fact {
        name: format!("{}: step", m.name),
        keys: vec!["u$".into()],
        holds: C::implies(step_guard.clone(), C::and(step_eqs)),
    });

    // Map facts
    let mut map_indices = IndexMap::new();
    if let Some(ms) = &m.maps {
        for (mp, &init_v) in ms {
            let cell_u = E::get(format!("{mp}@"), pair_time_key(u.clone(), key.clone()));
            let cell_prev = E::get(format!("{mp}@"), pair_time_key(prev.clone(), key.clone()));
            let next_expr = match m.step.maps.as_ref().and_then(|sm| sm.get(mp)) {
                None => cell_prev.clone(),
                Some(MapUpdate::Each { each, value }) => {
                    let mut s_each = IndexMap::new();
                    s_each.insert(each.clone(), key.clone());
                    let v1 = subst_e(&inline_e(value), &Subst::vars_only(s_each));
                    subst_e(&v1, &at_prev)
                }
                Some(MapUpdate::Point {
                    key: wk,
                    value: wv,
                }) => {
                    let wk_i = inline_e(wk);
                    let wv_i = replace_read_key_e(&inline_e(wv), &wk_i, &key);
                    E::ite(
                        C::eq(key.clone(), subst_e(&wk_i, &at_prev)),
                        subst_e(&wv_i, &at_prev),
                        cell_prev.clone(),
                    )
                }
            };
            let s_idx = facts.len();
            facts.push(Fact {
                name: format!("{}: {mp} at start", m.name),
                keys: vec!["u$".into(), "k$".into()],
                holds: C::implies(start_guard.clone(), C::eq(cell_u.clone(), k(init_v))),
            });
            let st_idx = facts.len();
            facts.push(Fact {
                name: format!("{}: {mp} at step", m.name),
                keys: vec!["u$".into(), "k$".into()],
                holds: C::implies(step_guard.clone(), C::eq(cell_u.clone(), next_expr)),
            });
            let nat_idx = facts.len();
            facts.push(Fact {
                name: format!("{}: {mp} natural", m.name),
                keys: vec!["u$".into(), "k$".into()],
                holds: C::le(k(0), cell_u),
            });
            map_indices.insert(mp.clone(), (s_idx, st_idx, nat_idx));
        }
    }

    // State variable naturals
    let mut state_nat_indices = IndexMap::new();
    for s in m.state.keys() {
        let idx = facts.len();
        facts.push(Fact {
            name: format!("{}: {s} natural", m.name),
            keys: vec!["u$".into()],
            holds: C::le(k(0), E::get(format!("{s}@"), u.clone())),
        });
        state_nat_indices.insert(s.clone(), idx);
    }

    // Params naturals
    let mut param_nats = vec![kernel_true_c()];
    for p in &m.params {
        param_nats.push(C::le(k(0), var(p)));
    }
    let params_nat_idx = facts.len();
    facts.push(Fact {
        name: format!("{}: params natural", m.name),
        keys: Vec::new(),
        holds: C::and(param_nats),
    });

    // Machine facts (functions)
    let mut fn_fact_indices = IndexMap::new();
    if let Some(mfacts) = &m.facts {
        for fl in mfacts {
            if !is_plain_c(&fl.holds) {
                return None;
            }
            let idx = facts.len();
            facts.push(Fact {
                name: fl.name.clone(),
                keys: law_keys(fl),
                holds: fl.holds.clone(),
            });
            fn_fact_indices.insert(fl.name.clone(), idx);
        }
    }

    Some(MachineFacts {
        facts,
        start_idx,
        step_idx,
        map_indices,
        state_nat_indices,
        params_nat_idx,
        fn_fact_indices,
    })
}

struct NodeDraft {
    name: String,
    hyps: Vec<C>,
    concl: C,
    rank: Vec<E>,
    insts: Vec<CInst>,
    uses: Vec<(usize, IndexMap<String, E>, C)>,
}

fn solve_cyclic_drafts(
    facts: Vec<Fact>,
    drafts: Vec<NodeDraft>,
    opts: &mut ProveOptions,
) -> Option<Cyclic> {
    // Build skeleton nodes (with dummy main/premises/descent) so `main_goal` can read each node's `concl` and `hyps`.
    let dummy_tree = Tree::Leaf {
        leaf: Vec::new(),
        squares: None,
        products: None,
    };
    let skeleton: Vec<CNode> = drafts
        .iter()
        .map(|d| CNode {
            name: d.name.clone(),
            hyps: d.hyps.clone(),
            concl: d.concl.clone(),
            rank: d.rank.clone(),
            insts: d.insts.clone(),
            uses: d
                .uses
                .iter()
                .map(|(node, subst, guard)| Use {
                    node: *node,
                    subst: subst.clone(),
                    guard: guard.clone(),
                    premises: Vec::new(),
                    descent: dummy_tree.clone(),
                })
                .collect(),
            main: dummy_tree.clone(),
        })
        .collect();

    let mut nodes: Vec<CNode> = Vec::with_capacity(skeleton.len());
    for sk in &skeleton {
        let mg = main_goal(&facts, &skeleton, sk);
        let ProveOutcome::Proved { tree: main_tree } = grow(&mg, opts) else {
            return None;
        };

        let mut solved_uses = Vec::with_capacity(sk.uses.len());
        for u in &sk.uses {
            let target = skeleton.get(u.node)?;
            let mut premises = Vec::with_capacity(target.hyps.len());
            for (hi, hc) in target.hyps.iter().enumerate() {
                let pg = premise_goal(&facts, sk, u, hc, hi);
                let ProveOutcome::Proved { tree: pt } = grow(&pg, opts) else {
                    return None;
                };
                premises.push(pt);
            }
            let dg = descent_goal(&facts, sk, u, target);
            let ProveOutcome::Proved { tree: dt } = grow(&dg, opts) else {
                return None;
            };
            solved_uses.push(Use {
                node: u.node,
                subst: u.subst.clone(),
                guard: u.guard.clone(),
                premises,
                descent: dt,
            });
        }

        nodes.push(CNode {
            name: sk.name.clone(),
            hyps: sk.hyps.clone(),
            concl: sk.concl.clone(),
            rank: sk.rank.clone(),
            insts: sk.insts.clone(),
            uses: solved_uses,
            main: main_tree,
        });
    }

    let cyclic = Cyclic { facts, nodes };
    if refuse_cyclic(&cyclic).is_none() {
        Some(cyclic)
    } else {
        None
    }
}

fn build_law_drafts(
    m: &Machine,
    laws: &[Law],
    instances: &IndexMap<String, Instances>,
    mf: &MachineFacts,
    rank_len: usize,
) -> Option<Vec<NodeDraft>> {
    let t = var("t$");
    let big_t = var("T$");
    let prev_t = less1(t.clone());
    let at_t = trace_at(m, t.clone());
    let at_prev = trace_at(m, prev_t.clone());
    let has_maps = !mf.map_indices.is_empty();
    let map_set: HashSet<String> = mf.map_indices.keys().cloned().collect();

    // Map fresh key names `k#` back to the node's own `k`
    let mut fresh_back = IndexMap::new();
    for l in laws {
        for key in law_keys(l) {
            fresh_back.insert(format!("{key}#"), var(&key));
        }
    }
    let fresh_sub = Subst::vars_only(fresh_back);

    let mut drafts = Vec::with_capacity(laws.len());
    for l in laws {
        if !is_plain_c(&l.holds) {
            return None;
        }
        let mut hyps = Vec::new();
        if let Some(pre) = &m.pre {
            hyps.push(pre.clone());
        }
        hyps.push(C::le(t.clone(), big_t.clone()));
        if has_maps {
            hyps.push(C::lt(big_t.clone(), var("O$")));
        }

        let concl = subst_c(&l.holds, &at_t);
        let rank = if rank_len == 1 {
            vec![t.clone()]
        } else {
            vec![t.clone(), k(1)]
        };

        let empty_inst = Instances::new();
        let inst = instances.get(&l.name).unwrap_or(&empty_inst);

        // Uses: each law l_j at t - 1 (guarded by 1 <= t)
        let mut uses = Vec::new();
        for (j, lj) in laws.iter().enumerate() {
            let ks = law_keys(lj);
            let tuples = inst_tuples(inst, lj);
            for tup in tuples {
                let mut sub = IndexMap::new();
                sub.insert("t$".to_string(), prev_t.clone());
                for (kn, term) in ks.iter().zip(tup.iter()) {
                    let t_clean = subst_e(term, &fresh_sub);
                    sub.insert(kn.clone(), subst_e(&t_clean, &at_prev));
                }
                uses.push((j, sub, C::le(k(1), t.clone())));
            }
        }

        // Fact instantiations: start(t), step(t), map facts at (t, key), state nats(t), params nat, fn facts
        let mut insts = vec![
            CInst {
                fact: mf.start_idx,
                at: vec![t.clone()],
            },
            CInst {
                fact: mf.step_idx,
                at: vec![t.clone()],
            },
        ];
        if has_maps {
            let mut reads = Vec::new();
            collect_map_reads_at_c(&concl, &t, &map_set, &mut reads);
            for (mp, cell_k) in reads {
                if let Some(&(si, sti, ni)) = mf.map_indices.get(&mp) {
                    insts.push(CInst {
                        fact: si,
                        at: vec![t.clone(), cell_k.clone()],
                    });
                    insts.push(CInst {
                        fact: sti,
                        at: vec![t.clone(), cell_k.clone()],
                    });
                    insts.push(CInst {
                        fact: ni,
                        at: vec![t.clone(), cell_k],
                    });
                }
            }
        }
        for &ni in mf.state_nat_indices.values() {
            insts.push(CInst {
                fact: ni,
                at: vec![t.clone()],
            });
        }
        insts.push(CInst {
            fact: mf.params_nat_idx,
            at: Vec::new(),
        });
        if let Some(mfacts) = &m.facts {
            for fl in mfacts {
                if let Some(&fi) = mf.fn_fact_indices.get(&fl.name) {
                    for tup in inst_tuples(inst, fl) {
                        let at_args: Vec<E> = tup
                            .iter()
                            .map(|e| subst_e(&subst_e(e, &fresh_sub), &at_prev))
                            .collect();
                        insts.push(CInst {
                            fact: fi,
                            at: at_args,
                        });
                    }
                }
            }
        }

        drafts.push(NodeDraft {
            name: format!("{}: {}", m.name, l.name),
            hyps,
            concl,
            rank,
            insts,
            uses,
        });
    }
    Some(drafts)
}

/// Translates a proven `(m, laws)` invariant proof into a `Cyclic` proof graph and strictly
/// verifies it with `gdp_wired_kernel::refuse_cyclic(&cyclic).is_none()`.
pub fn machine_to_cyclic(m: &Machine, laws: &[Law], opts: &mut ProveOptions) -> Option<Cyclic> {
    let v = prove_laws(m, laws, opts);
    if !v.proven || !v.checked {
        return None;
    }
    let instances = v
        .proof
        .map(|p| p.instances)
        .unwrap_or_default();
    let plain = plain_of(m).ok()?;
    let mf = build_machine_facts(&plain)?;
    let drafts = build_law_drafts(&plain, laws, &instances, &mf, 1)?;
    solve_cyclic_drafts(mf.facts, drafts, opts)
}

/// Translates a terminating `Loop` proof (`lp`, `laws`, `rank`) into a `Cyclic` proof graph and
/// strictly verifies it with `gdp_wired_kernel::refuse_cyclic(&cyclic).is_none()`.
pub fn loop_to_cyclic(
    lp: &Loop,
    laws: &[Law],
    rank: &[E],
    opts: &mut ProveOptions,
) -> Option<Cyclic> {
    if !rank.iter().all(is_plain_e) {
        return None;
    }
    loop_obligations(lp, laws, rank).ok()?;
    let lv = prove_loop(lp, laws, rank, opts);
    if !lv.proven || !lv.checked {
        return None;
    }

    let m = loop_machine(lp);
    let parts = liveness_parts(&m, &loop_liveness(lp, rank.to_vec())).ok()?;
    let mf = build_machine_facts(&m)?;

    // Nodes 0..L: loop invariants at time `t`, rank `[t, 1]`
    let empty_inst_map: IndexMap<String, Instances> = laws
        .iter()
        .map(|l| (l.name.clone(), Instances::new()))
        .collect();
    let mut drafts = build_law_drafts(&m, laws, &empty_inst_map, &mf, 2)?;

    // Nodes L..L+S: loop liveness step laws (stay, cover, helps) at rank `[t, 2]`
    let t = var("t$");
    let big_t = var("T$");
    let prev_t = less1(t.clone());
    let at_prev = trace_at(&m, prev_t.clone());
    let at_t = trace_at(&m, t.clone());

    let mut step_vars = at_prev.vars.clone();
    for s in m.state.keys() {
        step_vars.insert(format!("{s}'"), at_t.vars[s].clone());
    }
    let step_sub = Subst::vars_only(step_vars);

    let step_laws: Vec<StepLaw> = std::iter::once(parts.stay)
        .chain(std::iter::once(parts.cover))
        .chain(parts.helps)
        .collect();

    for sl in step_laws {
        let mut hyps = Vec::new();
        if let Some(pre) = &m.pre {
            hyps.push(pre.clone());
        }
        hyps.push(C::le(k(1), t.clone()));
        hyps.push(C::le(t.clone(), big_t.clone()));
        if let Some(w) = &sl.when {
            match w {
                StepWhen::One(c) => hyps.push(subst_c(c, &at_prev)),
                StepWhen::Many(cs) => {
                    if let Some(c0) = cs.first() {
                        hyps.push(subst_c(c0, &at_prev));
                    }
                }
            }
        }
        let concl = subst_c(&sl.then, &step_sub);
        let mut insts = vec![
            CInst {
                fact: mf.step_idx,
                at: vec![t.clone()],
            },
            CInst {
                fact: mf.params_nat_idx,
                at: Vec::new(),
            },
        ];
        for &ni in mf.state_nat_indices.values() {
            insts.push(CInst {
                fact: ni,
                at: vec![prev_t.clone()],
            });
            insts.push(CInst {
                fact: ni,
                at: vec![t.clone()],
            });
        }
        let mut uses = Vec::new();
        for j in 0..laws.len() {
            let mut sub = IndexMap::new();
            sub.insert("t$".to_string(), prev_t.clone());
            uses.push((j, sub, kernel_true_c()));
        }
        drafts.push(NodeDraft {
            name: format!("{}: {}", lp.name, sl.name),
            hyps,
            concl,
            rank: vec![t.clone(), k(2)],
            insts,
            uses,
        });
    }

    solve_cyclic_drafts(mf.facts, drafts, opts)
}

/// Strictly verifies a `Cyclic` proof graph using `gdp_wired_kernel::refuse_cyclic`.
pub fn prove_cyclic(c: &Cyclic) -> Verdict {
    match refuse_cyclic(c) {
        None => Verdict::proven_checked(None),
        Some(reason) => Verdict::failed(None, "refused", Some(reason), None),
    }
}

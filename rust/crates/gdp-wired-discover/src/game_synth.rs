//! Untrusted Parity Game + Mean-Payoff / Energy Game synthesis engine (`game_synth`).
//!
//! SOUNDNESS INVARIANT: Nothing in this module is trusted. Every proven liveness, loop termination,
//! inductive energy invariant, or nontermination witness is strictly verified by `gdp_wired_kernel`
//! via `prove_liveness`, `prove_loop`, `prove_laws`, `check_recur`, or concrete reference-evaluator
//! replay (`init_state`, `allowed`, `step_state`).
//!
//! Contents:
//! 1. Quasi-Polynomial Parity Game Solver (Jurdziński–Lazić 2017 succinct ordered-tree progress
//!    measures, n^{O(log d)}), primal + dual positional strategies, dense lexicographic rank
//!    extraction, adversary cycle extraction, and O(|E|) solution certificate verification.
//! 2. Exact Energy Game Solver (Brim et al. 2011 small energy progress measures over `BigInt`) and
//!    Exact Mean-Payoff Game Solver (Karp minimum cycle-mean + exact `BigRat` Policy Iteration +
//!    guaranteed exact Farey/bisection over the Energy Oracle) with LP-potential certificates.
//! 3. Synthesis bridges for `Machine` liveness (`synthesize_leads_to_with_games`), `Loop`
//!    termination (`synthesize_loop_rank_with_games`) and nontermination
//!    (`synthesize_loop_nonterm_with_games`), and token-bucket / credit-flow energy invariants
//!    (`synthesize_energy_invariant`).

use crate::infer::{InferOptions, infer_laws};
use crate::util::{
    collect_vars_e, comparisons_in_c, comparisons_in_e, eval_loop_c, eval_loop_e, init_loop_env,
    inline_flag_map, is_plain_c, is_plain_e, loop_constants, machine_constants, mentions_any_c,
    mentions_any_e, pretty_c, pretty_e, simp_c_const, simp_e_const, step_loop_env,
};
use gdp_wired_ir::{
    BigInt, BigRat, C, E, Env, Fairness, Helpful, Law, Liveness, Loop, Machine, MapUpdate, Recur,
    Request, SeededRng, State, Verdict, allowed, eval_c, eval_e, eval_law, init_state, step_state,
};
use gdp_wired_kernel::{
    Subst, check_recur, kernel_true_c, liveness_helpful, loop_machine, plain_of, recur_goal,
    subst_c, subst_e,
};
use gdp_wired_solver::{ProveOptions, ProveOutcome, grow, prove_laws, prove_liveness, prove_loop};
use indexmap::IndexMap;
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

// =================================================================================================
// 1. QUASI-POLYNOMIAL PARITY GAME SOLVER (Jurdziński–Lazić Succinct Progress Measures)
// =================================================================================================

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum Player {
    /// Player 0 (Even / System / Scheduler): wins iff max priority occurring infinitely often is even.
    Even = 0,
    /// Player 1 (Odd / Adversary / Environment): wins iff max priority occurring infinitely often is odd.
    Odd = 1,
}

impl Player {
    pub fn flip(self) -> Self {
        match self {
            Player::Even => Player::Odd,
            Player::Odd => Player::Even,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ParityEdge {
    pub from: usize,
    pub to: usize,
}

#[derive(Clone, Debug)]
pub struct ParityGame {
    pub num_vertices: usize,
    pub owner: Vec<Player>,
    pub priority: Vec<u32>,
    pub edges: Vec<ParityEdge>,
}

/// Leaf of the Jurdziński–Lazić universal ordered tree `T_{h, μ}` (tuple of `h` bitstrings of
/// total length `<= μ`, ordered highest odd priority to lowest odd priority), or `Top`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SuccinctMeasure {
    Leaf(Vec<String>),
    Top,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AdversaryCycle {
    pub stem: Vec<usize>,
    pub cycle: Vec<usize>,
    pub max_priority: u32,
}

#[derive(Clone, Debug)]
pub struct ParityStats {
    pub lifts: usize,
    pub height: usize,
    pub bit_budget: usize,
    pub max_priority: u32,
}

#[derive(Clone, Debug)]
pub struct ParitySolution {
    pub winners: Vec<Player>,
    pub winning_even: Vec<usize>,
    pub winning_odd: Vec<usize>,
    pub strategy_even: BTreeMap<usize, usize>,
    pub strategy_odd: BTreeMap<usize, usize>,
    pub measure_even: Vec<SuccinctMeasure>,
    pub measure_odd: Vec<SuccinctMeasure>,
    pub lex_ranks_even: BTreeMap<usize, Vec<u64>>,
    pub adversary_cycle: Option<AdversaryCycle>,
    pub stats: ParityStats,
}

/// In-order binary tree order on `{0, 1}^*`: `0·s ≺ ε ≺ 1·t`.
pub fn compare_ordered_bits(a: &str, b: &str) -> Ordering {
    let ab = a.as_bytes();
    let bb = b.as_bytes();
    let len = ab.len().min(bb.len());
    for i in 0..len {
        if ab[i] != bb[i] {
            return ab[i].cmp(&bb[i]);
        }
    }
    match ab.len().cmp(&bb.len()) {
        Ordering::Equal => Ordering::Equal,
        Ordering::Less => {
            if bb[ab.len()] == b'0' {
                Ordering::Greater
            } else {
                Ordering::Less
            }
        }
        Ordering::Greater => {
            if ab[bb.len()] == b'0' {
                Ordering::Less
            } else {
                Ordering::Greater
            }
        }
    }
}

pub fn compare_succinct_measure(a: &SuccinctMeasure, b: &SuccinctMeasure) -> Ordering {
    match (a, b) {
        (SuccinctMeasure::Top, SuccinctMeasure::Top) => Ordering::Equal,
        (SuccinctMeasure::Top, _) => Ordering::Greater,
        (_, SuccinctMeasure::Top) => Ordering::Less,
        (SuccinctMeasure::Leaf(va), SuccinctMeasure::Leaf(vb)) => {
            for (sa, sb) in va.iter().zip(vb.iter()) {
                let c = compare_ordered_bits(sa, sb);
                if c != Ordering::Equal {
                    return c;
                }
            }
            Ordering::Equal
        }
    }
}

fn compare_truncated(
    a: &SuccinctMeasure,
    b: &SuccinctMeasure,
    prio: u32,
    height: usize,
) -> Ordering {
    match (a, b) {
        (SuccinctMeasure::Top, SuccinctMeasure::Top) => Ordering::Equal,
        (SuccinctMeasure::Top, _) => Ordering::Greater,
        (_, SuccinctMeasure::Top) => Ordering::Less,
        (SuccinctMeasure::Leaf(va), SuccinctMeasure::Leaf(vb)) => {
            let keep = height.saturating_sub((prio / 2) as usize);
            for i in 0..keep {
                let c = compare_ordered_bits(&va[i], &vb[i]);
                if c != Ordering::Equal {
                    return c;
                }
            }
            Ordering::Equal
        }
    }
}

fn bottom_measure(height: usize, bit_budget: usize) -> SuccinctMeasure {
    if height == 0 {
        return SuccinctMeasure::Leaf(Vec::new());
    }
    let mut out = vec![String::new(); height];
    out[0] = "0".repeat(bit_budget);
    SuccinctMeasure::Leaf(out)
}

/// Computes the least succinct measure `m' >=_{prio} m` (strictly `>_{prio}` when `prio` is odd)
/// in `T_{height, bit_budget} ∪ {Top}`.
pub fn prog_succinct(
    m: &SuccinctMeasure,
    prio: u32,
    height: usize,
    bit_budget: usize,
) -> SuccinctMeasure {
    let SuccinctMeasure::Leaf(v) = m else {
        return SuccinctMeasure::Top;
    };
    if height == 0 {
        return SuccinctMeasure::Leaf(Vec::new());
    }
    let keep = height.saturating_sub((prio / 2) as usize);
    if prio % 2 == 0 {
        if keep >= height {
            return SuccinctMeasure::Leaf(v.clone());
        }
        let used: usize = v[..keep].iter().map(|s| s.len()).sum();
        let rem = bit_budget.saturating_sub(used);
        let mut out = vec![String::new(); height];
        for i in 0..keep {
            out[i] = v[i].clone();
        }
        out[keep] = "0".repeat(rem);
        return SuccinctMeasure::Leaf(out);
    }

    // Odd priority: carry from lowest kept component `keep - 1` up to `0`.
    for c in (0..keep).rev() {
        let used_prefix: usize = v[..=c].iter().map(|s| s.len()).sum();
        let rem = bit_budget.saturating_sub(used_prefix);
        let s = &v[c];
        if rem > 0 {
            let mut out = vec![String::new(); height];
            for j in 0..c {
                out[j] = v[j].clone();
            }
            let mut next_s = String::with_capacity(s.len() + rem);
            next_s.push_str(s);
            next_s.push('1');
            for _ in 0..(rem - 1) {
                next_s.push('0');
            }
            out[c] = next_s;
            return SuccinctMeasure::Leaf(out);
        }
        if let Some(last_zero) = s.rfind('0') {
            let next_s = s[..last_zero].to_string();
            let new_rem = s.len() - last_zero;
            let mut out = vec![String::new(); height];
            for j in 0..c {
                out[j] = v[j].clone();
            }
            out[c] = next_s;
            if c + 1 < height {
                out[c + 1] = "0".repeat(new_rem);
            }
            return SuccinctMeasure::Leaf(out);
        }
    }
    SuccinctMeasure::Top
}

fn compress_priorities(priorities: &[u32]) -> (Vec<u32>, u32) {
    if priorities.is_empty() {
        return (Vec::new(), 0);
    }
    let uniq: BTreeSet<u32> = priorities.iter().copied().collect();
    let mut map = HashMap::new();
    let mut cur = 0u32;
    let mut first = true;
    for p in uniq {
        if first {
            cur = if p % 2 == 0 { 0 } else { 1 };
            first = false;
        } else if (p & 1) != (cur & 1) {
            cur += 1;
        }
        map.insert(p, cur);
    }
    let compressed = priorities.iter().map(|p| map[p]).collect();
    (compressed, cur)
}

fn solve_parity_one_side(
    n: usize,
    owner: &[Player],
    compressed_prio: &[u32],
    max_prio: u32,
    adj: &[Vec<usize>],
    rev: &[Vec<usize>],
    max_lifts: usize,
) -> (Vec<SuccinctMeasure>, BTreeMap<usize, usize>, usize, usize, usize) {
    let height = ((max_prio + 1) / 2) as usize;
    let bit_budget = if n <= 1 {
        0
    } else {
        (usize::BITS - 1 - n.leading_zeros()) as usize
    };
    let bot = bottom_measure(height, bit_budget);
    let mut measure: Vec<SuccinctMeasure> = (0..n)
        .map(|v| {
            if adj[v].is_empty() && owner[v] == Player::Even {
                SuccinctMeasure::Top
            } else {
                bot.clone()
            }
        })
        .collect();

    let mut in_queue = vec![false; n];
    let mut queue = VecDeque::new();
    let enqueue = |v: usize, in_q: &mut [bool], q: &mut VecDeque<usize>, m: &[SuccinctMeasure]| {
        if !in_q[v] && m[v] != SuccinctMeasure::Top {
            in_q[v] = true;
            q.push_back(v);
        }
    };
    for v in 0..n {
        if measure[v] == SuccinctMeasure::Top {
            for &p in &rev[v] {
                enqueue(p, &mut in_queue, &mut queue, &measure);
            }
        } else if compressed_prio[v] % 2 == 1 {
            enqueue(v, &mut in_queue, &mut queue, &measure);
        }
    }
    for v in 0..n {
        enqueue(v, &mut in_queue, &mut queue, &measure);
    }

    let mut lifts = 0usize;
    while let Some(v) = queue.pop_front() {
        if lifts >= max_lifts {
            break;
        }
        in_queue[v] = false;
        if measure[v] == SuccinctMeasure::Top || adj[v].is_empty() {
            continue;
        }
        let p = compressed_prio[v];
        let mut best = prog_succinct(&measure[adj[v][0]], p, height, bit_budget);
        for &to in &adj[v][1..] {
            let cand = prog_succinct(&measure[to], p, height, bit_budget);
            let better = match owner[v] {
                Player::Even => compare_succinct_measure(&cand, &best) == Ordering::Less,
                Player::Odd => compare_succinct_measure(&cand, &best) == Ordering::Greater,
            };
            if better {
                best = cand;
            }
        }
        if compare_succinct_measure(&best, &measure[v]) == Ordering::Greater {
            measure[v] = best;
            lifts += 1;
            for &pred in &rev[v] {
                enqueue(pred, &mut in_queue, &mut queue, &measure);
            }
        }
    }

    let mut strategy0 = BTreeMap::new();
    for v in 0..n {
        if measure[v] == SuccinctMeasure::Top || owner[v] != Player::Even || adj[v].is_empty() {
            continue;
        }
        let p = compressed_prio[v];
        let mut best_to = adj[v][0];
        let mut best_m = prog_succinct(&measure[best_to], p, height, bit_budget);
        for &to in &adj[v][1..] {
            let cand = prog_succinct(&measure[to], p, height, bit_budget);
            if compare_succinct_measure(&cand, &best_m) == Ordering::Less {
                best_m = cand;
                best_to = to;
            }
        }
        strategy0.insert(v, best_to);
    }

    (measure, strategy0, lifts, height, bit_budget)
}

fn dense_lex_ranks(measure: &[SuccinctMeasure], height: usize) -> BTreeMap<usize, Vec<u64>> {
    let mut out = BTreeMap::new();
    if height == 0 {
        for (v, m) in measure.iter().enumerate() {
            if *m != SuccinctMeasure::Top {
                out.insert(v, vec![0]);
            }
        }
        return out;
    }
    let mut tables: Vec<HashMap<String, u64>> = Vec::with_capacity(height);
    for c in 0..height {
        let mut vals: Vec<String> = measure
            .iter()
            .filter_map(|m| match m {
                SuccinctMeasure::Leaf(vec) => Some(vec[c].clone()),
                SuccinctMeasure::Top => None,
            })
            .collect();
        vals.sort_by(|a, b| compare_ordered_bits(a, b));
        vals.dedup();
        let tab: HashMap<String, u64> = vals
            .into_iter()
            .enumerate()
            .map(|(i, s)| (s, i as u64))
            .collect();
        tables.push(tab);
    }
    for (v, m) in measure.iter().enumerate() {
        if let SuccinctMeasure::Leaf(vec) = m {
            let tuple: Vec<u64> = (0..height).map(|c| tables[c][&vec[c]]).collect();
            out.insert(v, tuple);
        }
    }
    out
}

pub fn extract_adversary_cycle(
    game: &ParityGame,
    winning_odd: &[usize],
    strategy_odd: &BTreeMap<usize, usize>,
    start_vertex: Option<usize>,
) -> Option<AdversaryCycle> {
    if winning_odd.is_empty() {
        return None;
    }
    let in_w1: HashSet<usize> = winning_odd.iter().copied().collect();
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); game.num_vertices];
    for e in &game.edges {
        if in_w1.contains(&e.from) && in_w1.contains(&e.to) {
            adj[e.from].push(e.to);
        }
    }

    let mut roots: Vec<usize> = Vec::new();
    if let Some(sv) = start_vertex {
        if in_w1.contains(&sv) {
            roots.push(sv);
        }
    }
    for &v in winning_odd {
        if Some(v) != start_vertex {
            roots.push(v);
        }
    }

    for root in roots {
        let mut path = Vec::new();
        let mut pos = HashMap::new();
        let mut cur = Some(root);
        while let Some(u) = cur {
            if let Some(&idx) = pos.get(&u) {
                let cycle = path[idx..].to_vec();
                let max_priority = cycle.iter().map(|&v| game.priority[v]).max().unwrap_or(0);
                if max_priority % 2 == 1 {
                    return Some(AdversaryCycle {
                        stem: path[..idx].to_vec(),
                        cycle,
                        max_priority,
                    });
                }
                break;
            }
            pos.insert(u, path.len());
            path.push(u);
            cur = match game.owner[u] {
                Player::Odd => strategy_odd.get(&u).copied(),
                Player::Even => adj[u].first().copied(),
            };
        }
    }
    None
}

/// Solves a finite 2-player max-even parity game via Jurdziński–Lazić succinct progress measures.
pub fn solve_parity_game(game: &ParityGame) -> ParitySolution {
    let n = game.num_vertices;
    if n == 0 {
        return ParitySolution {
            winners: Vec::new(),
            winning_even: Vec::new(),
            winning_odd: Vec::new(),
            strategy_even: BTreeMap::new(),
            strategy_odd: BTreeMap::new(),
            measure_even: Vec::new(),
            measure_odd: Vec::new(),
            lex_ranks_even: BTreeMap::new(),
            adversary_cycle: None,
            stats: ParityStats {
                lifts: 0,
                height: 0,
                bit_budget: 0,
                max_priority: 0,
            },
        };
    }

    let max_lifts = 500_000usize;
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut rev: Vec<Vec<usize>> = vec![Vec::new(); n];
    for e in &game.edges {
        if e.from < n && e.to < n && !adj[e.from].contains(&e.to) {
            adj[e.from].push(e.to);
            rev[e.to].push(e.from);
        }
    }

    let (compressed, max_prio) = compress_priorities(&game.priority);
    let (measure_even, strategy_even, lifts0, height, bit_budget) =
        solve_parity_one_side(n, &game.owner, &compressed, max_prio, &adj, &rev, max_lifts);

    let mut winners = Vec::with_capacity(n);
    let mut winning_even = Vec::new();
    let mut winning_odd = Vec::new();
    for v in 0..n {
        if measure_even[v] == SuccinctMeasure::Top {
            winners.push(Player::Odd);
            winning_odd.push(v);
        } else {
            winners.push(Player::Even);
            winning_even.push(v);
        }
    }

    let mut strategy_odd = BTreeMap::new();
    let mut measure_odd = vec![SuccinctMeasure::Top; n];
    let mut total_lifts = lifts0;

    if !winning_odd.is_empty() {
        let m1 = winning_odd.len();
        let idx_of: HashMap<usize, usize> =
            winning_odd.iter().enumerate().map(|(i, &v)| (v, i)).collect();
        let dual_owner: Vec<Player> = winning_odd.iter().map(|&v| game.owner[v].flip()).collect();
        let dual_orig_prio: Vec<u32> = winning_odd.iter().map(|&v| game.priority[v] + 1).collect();
        let (d_comp, d_max) = compress_priorities(&dual_orig_prio);
        let mut d_adj = vec![Vec::new(); m1];
        let mut d_rev = vec![Vec::new(); m1];
        for &v in &winning_odd {
            let iv = idx_of[&v];
            for &to in &adj[v] {
                if let Some(&ito) = idx_of.get(&to) {
                    d_adj[iv].push(ito);
                    d_rev[ito].push(iv);
                }
            }
        }
        let (d_meas, d_strat, d_lifts, _, _) =
            solve_parity_one_side(m1, &dual_owner, &d_comp, d_max, &d_adj, &d_rev, max_lifts);
        total_lifts += d_lifts;
        for (i, &orig_v) in winning_odd.iter().enumerate() {
            measure_odd[orig_v] = d_meas[i].clone();
            if let Some(&to_i) = d_strat.get(&i) {
                strategy_odd.insert(orig_v, winning_odd[to_i]);
            }
        }
    }

    let lex_ranks_even = dense_lex_ranks(&measure_even, height);
    let adversary_cycle = extract_adversary_cycle(game, &winning_odd, &strategy_odd, None);

    ParitySolution {
        winners,
        winning_even,
        winning_odd,
        strategy_even,
        strategy_odd,
        measure_even,
        measure_odd,
        lex_ranks_even,
        adversary_cycle,
        stats: ParityStats {
            lifts: total_lifts,
            height,
            bit_budget,
            max_priority: game.priority.iter().copied().max().unwrap_or(0),
        },
    }
}

/// Independent O(|E|) verifier for a parity game solution certificate.
pub fn verify_parity_solution(game: &ParityGame, sol: &ParitySolution) -> Result<(), String> {
    let n = game.num_vertices;
    if sol.winners.len() != n {
        return Err("winner vector length mismatch".into());
    }
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    for e in &game.edges {
        adj[e.from].push(e.to);
    }
    let (compressed, max_prio) = compress_priorities(&game.priority);
    let height = ((max_prio + 1) / 2) as usize;

    let dual_orig: Vec<u32> = sol.winning_odd.iter().map(|&u| game.priority[u] + 1).collect();
    let (d_comp, d_max) = compress_priorities(&dual_orig);
    let d_height = ((d_max + 1) / 2) as usize;
    let d_prio_of: HashMap<usize, u32> = sol
        .winning_odd
        .iter()
        .enumerate()
        .map(|(i, &u)| (u, d_comp[i]))
        .collect();

    for v in 0..n {
        match sol.winners[v] {
            Player::Even => {
                if sol.measure_even[v] == SuccinctMeasure::Top {
                    return Err(format!("v={v} in W0 has Top measure"));
                }
                let p = compressed[v];
                if game.owner[v] == Player::Even {
                    let Some(&to) = sol.strategy_even.get(&v) else {
                        return Err(format!("v={v} in W0 missing σ0 move"));
                    };
                    if !adj[v].contains(&to) || sol.winners[to] != Player::Even {
                        return Err(format!("σ0({v})={to} invalid or leaves W0"));
                    }
                    let cmp = compare_truncated(&sol.measure_even[v], &sol.measure_even[to], p, height);
                    if (p % 2 == 1 && cmp != Ordering::Greater) || (p % 2 == 0 && cmp == Ordering::Less) {
                        return Err(format!("progress inequality fails on σ0({v})->{to}"));
                    }
                } else {
                    for &to in &adj[v] {
                        if sol.winners[to] != Player::Even {
                            return Err(format!("adversary move {v}->{to} leaves W0"));
                        }
                        let cmp = compare_truncated(&sol.measure_even[v], &sol.measure_even[to], p, height);
                        if (p % 2 == 1 && cmp != Ordering::Greater) || (p % 2 == 0 && cmp == Ordering::Less) {
                            return Err(format!("progress inequality fails on {v}->{to}"));
                        }
                    }
                }
            }
            Player::Odd => {
                if sol.measure_odd[v] == SuccinctMeasure::Top {
                    return Err(format!("v={v} in W1 has Top dual measure"));
                }
                let dp = d_prio_of[&v];
                if game.owner[v] == Player::Odd {
                    let Some(&to) = sol.strategy_odd.get(&v) else {
                        return Err(format!("v={v} in W1 missing σ1 move"));
                    };
                    if !adj[v].contains(&to) || sol.winners[to] != Player::Odd {
                        return Err(format!("σ1({v})={to} invalid or leaves W1"));
                    }
                    let cmp = compare_truncated(&sol.measure_odd[v], &sol.measure_odd[to], dp, d_height);
                    if (dp % 2 == 1 && cmp != Ordering::Greater) || (dp % 2 == 0 && cmp == Ordering::Less) {
                        return Err(format!("dual progress inequality fails on σ1({v})->{to}"));
                    }
                } else {
                    for &to in &adj[v] {
                        if sol.winners[to] != Player::Odd {
                            return Err(format!("Even move {v}->{to} escapes W1"));
                        }
                        let cmp = compare_truncated(&sol.measure_odd[v], &sol.measure_odd[to], dp, d_height);
                        if (dp % 2 == 1 && cmp != Ordering::Greater) || (dp % 2 == 0 && cmp == Ordering::Less) {
                            return Err(format!("dual progress inequality fails on {v}->{to}"));
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

// =================================================================================================
// 2. EXACT MEAN-PAYOFF & ENERGY GAME SOLVER
// =================================================================================================

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WeightedEdge {
    pub from: usize,
    pub to: usize,
    pub weight: i64,
}

#[derive(Clone, Debug)]
pub struct WeightedGame {
    pub num_vertices: usize,
    pub owner: Vec<Player>,
    pub edges: Vec<WeightedEdge>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NegativeCycle {
    pub vertices: Vec<usize>,
    pub edges: Vec<WeightedEdge>,
    pub total_weight: BigInt,
    pub mean: BigRat,
}

#[derive(Clone, Debug)]
pub struct EnergySolution {
    pub winners: Vec<Player>,
    pub winning_even: Vec<usize>,
    pub winning_odd: Vec<usize>,
    /// Minimum sufficient initial credit `c(v) ∈ ℕ` for `v ∈ W0`, `None` for `v ∈ W1`.
    pub min_credit: Vec<Option<BigInt>>,
    pub strategy_even: BTreeMap<usize, usize>,
    pub strategy_odd: BTreeMap<usize, usize>,
    pub negative_cycle: Option<NegativeCycle>,
    pub lifts: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MeanPayoffMethod {
    PolicyIteration,
    EnergyBinarySearch,
}

#[derive(Clone, Debug)]
pub struct MeanPayoffSolution {
    pub values: Vec<BigRat>,
    pub strategy_even: BTreeMap<usize, usize>,
    pub strategy_odd: BTreeMap<usize, usize>,
    pub potentials_even: BTreeMap<usize, BigInt>,
    pub scale_q: BigInt,
    pub method: MeanPayoffMethod,
    pub negative_cycle: Option<NegativeCycle>,
    pub iterations: usize,
    pub energy_calls: usize,
}

#[derive(Clone, Debug)]
pub struct KarpResult {
    pub mean: BigRat,
    pub cycle_vertices: Vec<usize>,
    pub cycle_edges: Vec<WeightedEdge>,
    pub potential: Vec<BigInt>,
    pub scale_q: BigInt,
}

fn tarjan_scc(n: usize, adj: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let mut index = vec![usize::MAX; n];
    let mut low = vec![0usize; n];
    let mut on_stack = vec![false; n];
    let mut stack = Vec::new();
    let mut comps = Vec::new();
    let mut next = 0usize;

    #[allow(clippy::too_many_arguments)]
    fn dfs(
        u: usize,
        adj: &[Vec<usize>],
        index: &mut [usize],
        low: &mut [usize],
        on_stack: &mut [bool],
        stack: &mut Vec<usize>,
        comps: &mut Vec<Vec<usize>>,
        next: &mut usize,
    ) {
        let idx = *next;
        *next += 1;
        index[u] = idx;
        low[u] = idx;
        stack.push(u);
        on_stack[u] = true;
        for &v in &adj[u] {
            if index[v] == usize::MAX {
                dfs(v, adj, index, low, on_stack, stack, comps, next);
                low[u] = low[u].min(low[v]);
            } else if on_stack[v] {
                low[u] = low[u].min(index[v]);
            }
        }
        if low[u] == index[u] {
            let mut comp = Vec::new();
            loop {
                let w = stack.pop().unwrap();
                on_stack[w] = false;
                comp.push(w);
                if w == u {
                    break;
                }
            }
            comps.push(comp);
        }
    }

    for u in 0..n {
        if index[u] == usize::MAX {
            dfs(u, adj, &mut index, &mut low, &mut on_stack, &mut stack, &mut comps, &mut next);
        }
    }
    comps
}

/// Exact O(n·m) Karp minimum cycle-mean algorithm with exact tight-edge cycle extraction and
/// integer LP-dual potential certificate.
pub fn karp_min_cycle_mean(num_vertices: usize, edges: &[WeightedEdge]) -> Option<KarpResult> {
    if num_vertices == 0 || edges.is_empty() {
        return None;
    }
    let mut adj_idx = vec![Vec::new(); num_vertices];
    for e in edges {
        if e.from < num_vertices && e.to < num_vertices {
            adj_idx[e.from].push(e.to);
        }
    }
    let comps = tarjan_scc(num_vertices, &adj_idx);
    let mut global_best: Option<KarpResult> = None;

    for comp in comps {
        let local_idx: HashMap<usize, usize> =
            comp.iter().enumerate().map(|(i, &v)| (v, i)).collect();
        let mut local_edges = Vec::new();
        for e in edges {
            if let (Some(&u), Some(&v)) = (local_idx.get(&e.from), local_idx.get(&e.to)) {
                local_edges.push((u, v, BigInt::from(e.weight), e.clone()));
            }
        }
        if local_edges.is_empty() {
            continue;
        }
        let k = comp.len();
        let mut dp: Vec<Vec<Option<BigInt>>> = vec![vec![None; k]; k + 1];
        for v in 0..k {
            dp[0][v] = Some(BigInt::zero());
        }
        for t in 1..=k {
            for (u, v, w, _) in &local_edges {
                let Some(ref pu) = dp[t - 1][*u] else {
                    continue;
                };
                let cand = pu + w;
                let replace = match &dp[t][*v] {
                    None => true,
                    Some(cur) => cand < *cur,
                };
                if replace {
                    dp[t][*v] = Some(cand);
                }
            }
        }

        let mut comp_mean: Option<BigRat> = None;
        for v in 0..k {
            let Some(ref dk) = dp[k][v] else { continue };
            let mut max_ratio: Option<BigRat> = None;
            for t in 0..k {
                let Some(ref dt) = dp[t][v] else { continue };
                let ratio = BigRat::new(dk - dt, BigInt::from((k - t) as i64));
                if max_ratio.as_ref().is_none_or(|m| ratio > *m) {
                    max_ratio = Some(ratio);
                }
            }
            if let Some(mr) = max_ratio {
                if comp_mean.as_ref().is_none_or(|cm| mr < *cm) {
                    comp_mean = Some(mr);
                }
            }
        }
        let Some(mean) = comp_mean else { continue };
        if global_best.as_ref().is_some_and(|b| mean >= b.mean) {
            continue;
        }

        // Exact integer potential via Bellman-Ford on w'(e) = q*w(e) - p >= 0.
        let p_num = mean.num.clone();
        let q_den = mean.den.clone();
        let mut dist = vec![BigInt::zero(); k];
        for _ in 0..k {
            let mut changed = false;
            for (u, v, w, _) in &local_edges {
                let rw = &(&q_den * w) - &p_num;
                let cand = &dist[*u] + &rw;
                if cand < dist[*v] {
                    dist[*v] = cand;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }

        let mut tight_adj: Vec<Vec<(usize, WeightedEdge)>> = vec![Vec::new(); k];
        for (u, v, w, orig) in &local_edges {
            let rw = &(&q_den * w) - &p_num;
            if &dist[*u] + &rw == dist[*v] {
                tight_adj[*u].push((*v, orig.clone()));
            }
        }

        let mut color = vec![0u8; k];
        let mut stack_v = Vec::new();
        let mut stack_e = Vec::new();
        let mut cycle_vertices = Vec::new();
        let mut cycle_edges = Vec::new();

        #[allow(clippy::too_many_arguments)]
        fn find_cycle(
            u: usize,
            comp: &[usize],
            tight_adj: &[Vec<(usize, WeightedEdge)>],
            color: &mut [u8],
            stack_v: &mut Vec<usize>,
            stack_e: &mut Vec<WeightedEdge>,
            cycle_v: &mut Vec<usize>,
            cycle_e: &mut Vec<WeightedEdge>,
        ) -> bool {
            color[u] = 1;
            stack_v.push(u);
            for (to, orig) in &tight_adj[u] {
                if color[*to] == 1 {
                    let idx = stack_v.iter().position(|x| x == to).unwrap();
                    *cycle_v = stack_v[idx..].iter().map(|&li| comp[li]).collect();
                    let mut ce = stack_e[idx..].to_vec();
                    ce.push(orig.clone());
                    *cycle_e = ce;
                    return true;
                }
                if color[*to] == 0 {
                    stack_e.push(orig.clone());
                    if find_cycle(*to, comp, tight_adj, color, stack_v, stack_e, cycle_v, cycle_e) {
                        return true;
                    }
                    stack_e.pop();
                }
            }
            stack_v.pop();
            color[u] = 2;
            false
        }

        for u in 0..k {
            if color[u] == 0 && cycle_vertices.is_empty() {
                find_cycle(
                    u,
                    &comp,
                    &tight_adj,
                    &mut color,
                    &mut stack_v,
                    &mut stack_e,
                    &mut cycle_vertices,
                    &mut cycle_edges,
                );
            }
        }

        let mut full_pot = vec![BigInt::zero(); num_vertices];
        for (i, &orig_v) in comp.iter().enumerate() {
            full_pot[orig_v] = dist[i].clone();
        }
        global_best = Some(KarpResult {
            mean,
            cycle_vertices,
            cycle_edges,
            potential: full_pot,
            scale_q: q_den,
        });
    }

    global_best
}

fn solve_energy_big(
    n: usize,
    owner: &[Player],
    edges: &[(usize, usize, BigInt)],
    max_lifts: usize,
) -> (Vec<Player>, Vec<Option<BigInt>>, BTreeMap<usize, usize>, usize) {
    let mut adj: Vec<Vec<(usize, BigInt)>> = vec![Vec::new(); n];
    let mut rev: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (u, v, w) in edges {
        if *u < n && *v < n {
            adj[*u].push((*v, w.clone()));
            if !rev[*v].contains(u) {
                rev[*v].push(*u);
            }
        }
    }

    let mut credit_cap = BigInt::zero();
    for v in 0..n {
        let mut worst = BigInt::zero();
        for (_, w) in &adj[v] {
            let neg_w = -w;
            if neg_w > worst {
                worst = neg_w;
            }
        }
        credit_cap = &credit_cap + &worst;
    }

    let req = |val: &Option<BigInt>, w: &BigInt| -> Option<BigInt> {
        let v = val.as_ref()?;
        let need = v - w;
        if need > credit_cap {
            None
        } else if need.is_negative() {
            Some(BigInt::zero())
        } else {
            Some(need)
        }
    };
    let cmp_c = |a: &Option<BigInt>, b: &Option<BigInt>| -> Ordering {
        match (a, b) {
            (None, None) => Ordering::Equal,
            (None, Some(_)) => Ordering::Greater,
            (Some(_), None) => Ordering::Less,
            (Some(x), Some(y)) => x.cmp(y),
        }
    };

    let mut credit: Vec<Option<BigInt>> = (0..n)
        .map(|v| {
            if adj[v].is_empty() && owner[v] == Player::Even {
                None
            } else {
                Some(BigInt::zero())
            }
        })
        .collect();

    let mut in_q = vec![false; n];
    let mut queue = VecDeque::new();
    let enq = |v: usize, iq: &mut [bool], q: &mut VecDeque<usize>, cr: &[Option<BigInt>]| {
        if !iq[v] && cr[v].is_some() {
            iq[v] = true;
            q.push_back(v);
        }
    };
    for v in 0..n {
        if credit[v].is_none() {
            for &p in &rev[v] {
                enq(p, &mut in_q, &mut queue, &credit);
            }
        } else if adj[v].iter().any(|(_, w)| w.is_negative()) {
            enq(v, &mut in_q, &mut queue, &credit);
        }
    }
    for v in 0..n {
        enq(v, &mut in_q, &mut queue, &credit);
    }

    let mut lifts = 0usize;
    while let Some(v) = queue.pop_front() {
        if lifts >= max_lifts {
            break;
        }
        in_q[v] = false;
        if credit[v].is_none() || adj[v].is_empty() {
            continue;
        }
        let mut best = req(&credit[adj[v][0].0], &adj[v][0].1);
        for (to, w) in &adj[v][1..] {
            let cand = req(&credit[*to], w);
            let better = match owner[v] {
                Player::Even => cmp_c(&cand, &best) == Ordering::Less,
                Player::Odd => cmp_c(&cand, &best) == Ordering::Greater,
            };
            if better {
                best = cand;
            }
        }
        if cmp_c(&best, &credit[v]) == Ordering::Greater {
            credit[v] = best;
            lifts += 1;
            for &p in &rev[v] {
                enq(p, &mut in_q, &mut queue, &credit);
            }
        }
    }

    let winners: Vec<Player> = credit
        .iter()
        .map(|c| if c.is_some() { Player::Even } else { Player::Odd })
        .collect();
    let mut strategy0 = BTreeMap::new();
    for v in 0..n {
        if credit[v].is_none() || owner[v] != Player::Even || adj[v].is_empty() {
            continue;
        }
        let mut best_to = adj[v][0].0;
        let mut best_req = req(&credit[best_to], &adj[v][0].1);
        for (to, w) in &adj[v][1..] {
            let r = req(&credit[*to], w);
            if cmp_c(&r, &best_req) == Ordering::Less {
                best_req = r;
                best_to = *to;
            }
        }
        strategy0.insert(v, best_to);
    }

    (winners, credit, strategy0, lifts)
}

/// Solves a 2-player Energy Game (threshold 0) using exact `BigInt` progress measures.
pub fn solve_energy_game(game: &WeightedGame) -> EnergySolution {
    let n = game.num_vertices;
    if n == 0 {
        return EnergySolution {
            winners: Vec::new(),
            winning_even: Vec::new(),
            winning_odd: Vec::new(),
            min_credit: Vec::new(),
            strategy_even: BTreeMap::new(),
            strategy_odd: BTreeMap::new(),
            negative_cycle: None,
            lifts: 0,
        };
    }
    let big_edges: Vec<(usize, usize, BigInt)> = game
        .edges
        .iter()
        .map(|e| (e.from, e.to, BigInt::from(e.weight)))
        .collect();
    let (winners, min_credit, strategy_even, mut lifts) =
        solve_energy_big(n, &game.owner, &big_edges, 500_000);

    let mut winning_even = Vec::new();
    let mut winning_odd = Vec::new();
    for (v, &w) in winners.iter().enumerate() {
        match w {
            Player::Even => winning_even.push(v),
            Player::Odd => winning_odd.push(v),
        }
    }

    let mut strategy_odd = BTreeMap::new();
    let mut negative_cycle = None;

    if !winning_odd.is_empty() {
        let m1 = winning_odd.len();
        let idx_of: HashMap<usize, usize> =
            winning_odd.iter().enumerate().map(|(i, &v)| (v, i)).collect();
        let dual_owner: Vec<Player> = winning_odd.iter().map(|&v| game.owner[v].flip()).collect();
        let m1_big = BigInt::from(m1 as i64);
        let one = BigInt::one();
        let mut dual_edges = Vec::new();
        for e in &game.edges {
            if let (Some(&iu), Some(&iv)) = (idx_of.get(&e.from), idx_of.get(&e.to)) {
                let w = &(&m1_big * &BigInt::from(-e.weight)) - &one;
                dual_edges.push((iu, iv, w));
            }
        }
        let (_, _, d_strat, d_lifts) = solve_energy_big(m1, &dual_owner, &dual_edges, 500_000);
        lifts += d_lifts;
        for (i, &orig_v) in winning_odd.iter().enumerate() {
            if game.owner[orig_v] == Player::Odd {
                if let Some(&to_i) = d_strat.get(&i) {
                    strategy_odd.insert(orig_v, winning_odd[to_i]);
                }
            }
        }

        let mut induced = Vec::new();
        for &v in &winning_odd {
            if game.owner[v] == Player::Odd {
                if let Some(&to) = strategy_odd.get(&v) {
                    if let Some(best) = game
                        .edges
                        .iter()
                        .filter(|e| e.from == v && e.to == to)
                        .min_by_key(|e| e.weight)
                    {
                        induced.push(best.clone());
                    }
                }
            } else {
                for e in &game.edges {
                    if e.from == v && idx_of.contains_key(&e.to) {
                        induced.push(e.clone());
                    }
                }
            }
        }
        if let Some(karp) = karp_min_cycle_mean(n, &induced) {
            if karp.mean.is_negative() && !karp.cycle_edges.is_empty() {
                let total_weight = karp
                    .cycle_edges
                    .iter()
                    .fold(BigInt::zero(), |acc, e| &acc + &BigInt::from(e.weight));
                negative_cycle = Some(NegativeCycle {
                    vertices: karp.cycle_vertices,
                    edges: karp.cycle_edges,
                    total_weight,
                    mean: karp.mean,
                });
            }
        }
    }

    EnergySolution {
        winners,
        winning_even,
        winning_odd,
        min_credit,
        strategy_even,
        strategy_odd,
        negative_cycle,
        lifts,
    }
}

pub fn verify_energy_solution(game: &WeightedGame, sol: &EnergySolution) -> Result<(), String> {
    for v in 0..game.num_vertices {
        if sol.winners[v] != Player::Even {
            continue;
        }
        let Some(ref cv) = sol.min_credit[v] else {
            return Err(format!("v={v} in W0 missing credit"));
        };
        if cv.is_negative() {
            return Err(format!("v={v} has negative credit"));
        }
        if game.owner[v] == Player::Even {
            let Some(&to) = sol.strategy_even.get(&v) else {
                return Err(format!("v={v} in W0 missing σ0"));
            };
            let Some(edge) = game
                .edges
                .iter()
                .filter(|e| e.from == v && e.to == to)
                .max_by_key(|e| e.weight)
            else {
                return Err(format!("σ0({v})->{to} not an edge"));
            };
            let Some(ref cto) = sol.min_credit[to] else {
                return Err(format!("σ0({v})->{to} leaves W0"));
            };
            if &(cv + &BigInt::from(edge.weight)) < cto {
                return Err(format!("energy inequality fails on σ0({v})->{to}"));
            }
        } else {
            for e in game.edges.iter().filter(|e| e.from == v) {
                let Some(ref cto) = sol.min_credit[e.to] else {
                    return Err(format!("adversary edge {v}->{} leaves W0", e.to));
                };
                if &(cv + &BigInt::from(e.weight)) < cto {
                    return Err(format!("energy inequality fails on {v}->{}", e.to));
                }
            }
        }
    }
    Ok(())
}

fn evaluate_fixed_strategy_even(
    n: usize,
    owner: &[Player],
    adj: &[Vec<WeightedEdge>],
    sigma0: &BTreeMap<usize, WeightedEdge>,
) -> Option<(Vec<BigRat>, Vec<BigRat>, BTreeMap<usize, usize>)> {
    let mut induced_adj: Vec<Vec<WeightedEdge>> = vec![Vec::new(); n];
    let mut adj_idx: Vec<Vec<usize>> = vec![Vec::new(); n];
    for u in 0..n {
        if owner[u] == Player::Even {
            let e = sigma0.get(&u)?;
            induced_adj[u].push(e.clone());
            adj_idx[u].push(e.to);
        } else {
            if adj[u].is_empty() {
                return None;
            }
            for e in &adj[u] {
                induced_adj[u].push(e.clone());
                adj_idx[u].push(e.to);
            }
        }
    }

    let comps = tarjan_scc(n, &adj_idx);
    let mut comp_of = vec![0usize; n];
    for (cid, comp) in comps.iter().enumerate() {
        for &v in comp {
            comp_of[v] = cid;
        }
    }

    let mut g: Vec<Option<BigRat>> = vec![None; n];
    let mut h: Vec<Option<BigRat>> = vec![None; n];
    let mut sigma1 = BTreeMap::new();

    for (cid, comp) in comps.iter().enumerate() {
        let mut internal_edges = Vec::new();
        let mut exit_edges = Vec::new();
        for &u in comp {
            for e in &induced_adj[u] {
                if comp_of[e.to] == cid {
                    internal_edges.push(e.clone());
                } else {
                    exit_edges.push(e.clone());
                }
            }
        }

        let mut g_out: Option<BigRat> = None;
        for e in &exit_edges {
            let gv = g[e.to].as_ref()?;
            if g_out.as_ref().is_none_or(|go| gv < go) {
                g_out = Some(gv.clone());
            }
        }

        let mut karp_opt = None;
        if !internal_edges.is_empty() {
            let lmap: HashMap<usize, usize> =
                comp.iter().enumerate().map(|(i, &v)| (v, i)).collect();
            let remapped: Vec<WeightedEdge> = internal_edges
                .iter()
                .map(|e| WeightedEdge {
                    from: lmap[&e.from],
                    to: lmap[&e.to],
                    weight: e.weight,
                })
                .collect();
            if let Some(mut k) = karp_min_cycle_mean(comp.len(), &remapped) {
                k.cycle_vertices = k.cycle_vertices.into_iter().map(|i| comp[i]).collect();
                k.cycle_edges = k
                    .cycle_edges
                    .into_iter()
                    .map(|e| WeightedEdge {
                        from: comp[e.from],
                        to: comp[e.to],
                        weight: e.weight,
                    })
                    .collect();
                karp_opt = Some(k);
            }
        }

        let g_c = match (&karp_opt, &g_out) {
            (Some(k), Some(go)) => k.mean.clone().min(go.clone()),
            (Some(k), None) => k.mean.clone(),
            (None, Some(go)) => go.clone(),
            (None, None) => return None,
        };
        for &u in comp {
            g[u] = Some(g_c.clone());
        }

        let k = comp.len();
        let use_exit = g_out.as_ref().is_some_and(|go| *go == g_c);
        if use_exit {
            for &u in comp {
                for e in exit_edges.iter().filter(|e| e.from == u) {
                    if g[e.to].as_ref() != Some(&g_c) {
                        continue;
                    }
                    let hv = h[e.to].as_ref()?;
                    let cand = BigRat::from_int(e.weight).sub(&g_c).add(hv);
                    if h[u].as_ref().is_none_or(|cur| cand < *cur) {
                        h[u] = Some(cand);
                        if owner[u] == Player::Odd {
                            sigma1.insert(u, e.to);
                        }
                    }
                }
            }
            for _ in 0..k {
                let mut changed = false;
                for e in &internal_edges {
                    let Some(hv) = h[e.to].clone() else { continue };
                    let cand = BigRat::from_int(e.weight).sub(&g_c).add(&hv);
                    if h[e.from].as_ref().is_none_or(|cur| cand < *cur) {
                        h[e.from] = Some(cand);
                        if owner[e.from] == Player::Odd {
                            sigma1.insert(e.from, e.to);
                        }
                        changed = true;
                    }
                }
                if !changed {
                    break;
                }
            }
        } else if let Some(karp) = karp_opt {
            if karp.cycle_vertices.is_empty() {
                return None;
            }
            let mut root_idx = 0usize;
            for i in 1..karp.cycle_vertices.len() {
                if karp.cycle_vertices[i] < karp.cycle_vertices[root_idx] {
                    root_idx = i;
                }
            }
            let root = karp.cycle_vertices[root_idx];
            h[root] = Some(BigRat::zero());
            if owner[root] == Player::Odd {
                sigma1.insert(root, karp.cycle_edges[root_idx].to);
            }
            for _ in 0..k {
                let mut changed = false;
                for e in &internal_edges {
                    let Some(hv) = h[e.to].clone() else { continue };
                    let cand = BigRat::from_int(e.weight).sub(&g_c).add(&hv);
                    if h[e.from].as_ref().is_none_or(|cur| cand < *cur) {
                        h[e.from] = Some(cand);
                        if owner[e.from] == Player::Odd {
                            sigma1.insert(e.from, e.to);
                        }
                        changed = true;
                    }
                }
                if !changed {
                    break;
                }
            }
            for &u in comp {
                if owner[u] == Player::Odd && !sigma1.contains_key(&u) {
                    let mut best: Option<(usize, BigRat)> = None;
                    for e in &induced_adj[u] {
                        if g[e.to].as_ref() != Some(&g_c) {
                            continue;
                        }
                        let hv = h[e.to].as_ref()?;
                        let val = BigRat::from_int(e.weight).sub(&g_c).add(hv);
                        if best.as_ref().is_none_or(|(_, b)| val < *b) {
                            best = Some((e.to, val));
                        }
                    }
                    if let Some((to, _)) = best {
                        sigma1.insert(u, to);
                    }
                }
            }
        } else {
            return None;
        }
    }

    let g_vec: Option<Vec<BigRat>> = g.into_iter().collect();
    let h_vec: Option<Vec<BigRat>> = h.into_iter().collect();
    Some((g_vec?, h_vec?, sigma1))
}

fn check_bellman_optimality(
    n: usize,
    owner: &[Player],
    adj: &[Vec<WeightedEdge>],
    g: &[BigRat],
    h: &[BigRat],
) -> bool {
    for u in 0..n {
        let gu = &g[u];
        let hu = &h[u];
        let mut has_eq = false;
        for e in &adj[u] {
            let gv = &g[e.to];
            let hv = &h[e.to];
            match owner[u] {
                Player::Even => {
                    match gv.cmp(gu) {
                        Ordering::Greater => return false,
                        Ordering::Equal => {
                            let rhs = BigRat::from_int(e.weight).sub(gu).add(hv);
                            match rhs.cmp(hu) {
                                Ordering::Greater => return false,
                                Ordering::Equal => has_eq = true,
                                Ordering::Less => {}
                            }
                        }
                        Ordering::Less => {}
                    }
                }
                Player::Odd => {
                    match gv.cmp(gu) {
                        Ordering::Less => return false,
                        Ordering::Equal => {
                            let rhs = BigRat::from_int(e.weight).sub(gu).add(hv);
                            match rhs.cmp(hu) {
                                Ordering::Less => return false,
                                Ordering::Equal => has_eq = true,
                                Ordering::Greater => {}
                            }
                        }
                        Ordering::Greater => {}
                    }
                }
            }
        }
        if !has_eq {
            return false;
        }
    }
    true
}

fn lcm_big(a: &BigInt, b: &BigInt) -> BigInt {
    let g = a.gcd(b);
    &(a / &g) * b
}

fn extract_integer_potentials(
    n: usize,
    values: &[BigRat],
    h: &[BigRat],
) -> (BTreeMap<usize, BigInt>, BigInt) {
    let mut lcm = BigInt::one();
    for v in 0..n {
        lcm = lcm_big(&lcm, &values[v].den);
        lcm = lcm_big(&lcm, &h[v].den);
    }
    let mut raw = Vec::with_capacity(n);
    let mut min_p: Option<BigInt> = None;
    for hv in h.iter().take(n) {
        let p = -(&hv.num * &(&lcm / &hv.den));
        if min_p.as_ref().is_none_or(|m| p < *m) {
            min_p = Some(p.clone());
        }
        raw.push(p);
    }
    let shift = min_p.unwrap_or_else(BigInt::zero);
    let mut potentials = BTreeMap::new();
    for (v, p) in raw.into_iter().enumerate() {
        potentials.insert(v, &p - &shift);
    }
    (potentials, lcm)
}

fn unique_rational_in_interval(lo: &BigRat, hi: &BigRat, max_den: i64) -> BigRat {
    if lo == hi {
        return lo.clone();
    }
    for d in 1..=max_den.max(1) {
        let db = BigInt::from(d);
        let num_lo = &lo.num * &db;
        let p = if !num_lo.is_negative() {
            let (q, r) = num_lo.div_rem(&lo.den);
            if r.is_zero() { q } else { &q + &BigInt::one() }
        } else {
            let (q, _) = (-num_lo).div_rem(&lo.den);
            -q
        };
        let cand = BigRat::new(p, db);
        if cand >= *lo && cand <= *hi {
            return cand;
        }
    }
    lo.clone()
}

fn extract_neg_cycle_from_mpg(
    n: usize,
    owner: &[Player],
    adj: &[Vec<WeightedEdge>],
    values: &[BigRat],
    strategy1: &BTreeMap<usize, usize>,
) -> Option<NegativeCycle> {
    let neg_verts: HashSet<usize> = (0..n).filter(|&v| values[v].is_negative()).collect();
    if neg_verts.is_empty() {
        return None;
    }
    let mut induced = Vec::new();
    for &v in &neg_verts {
        if owner[v] == Player::Odd {
            if let Some(&to) = strategy1.get(&v) {
                if let Some(e) = adj[v].iter().find(|x| x.to == to) {
                    if neg_verts.contains(&e.to) {
                        induced.push(e.clone());
                    }
                }
            }
        } else {
            for e in &adj[v] {
                if neg_verts.contains(&e.to) {
                    induced.push(e.clone());
                }
            }
        }
    }
    let karp = karp_min_cycle_mean(n, &induced)?;
    if !karp.mean.is_negative() || karp.cycle_edges.is_empty() {
        return None;
    }
    let total_weight = karp
        .cycle_edges
        .iter()
        .fold(BigInt::zero(), |acc, e| &acc + &BigInt::from(e.weight));
    Some(NegativeCycle {
        vertices: karp.cycle_vertices,
        edges: karp.cycle_edges,
        total_weight,
        mean: karp.mean,
    })
}

/// Solves a 2-player Mean-Payoff Game exactly over `ℚ` (exact Policy Iteration + guaranteed exact
/// Energy-Oracle binary-search fallback) and extracts certified integer LP potentials.
pub fn solve_mean_payoff_game(game: &WeightedGame) -> MeanPayoffSolution {
    let n = game.num_vertices;
    if n == 0 {
        return MeanPayoffSolution {
            values: Vec::new(),
            strategy_even: BTreeMap::new(),
            strategy_odd: BTreeMap::new(),
            potentials_even: BTreeMap::new(),
            scale_q: BigInt::one(),
            method: MeanPayoffMethod::PolicyIteration,
            negative_cycle: None,
            iterations: 0,
            energy_calls: 0,
        };
    }

    // Deduplicate parallel edges by owner dominance.
    let mut dom_adj: Vec<Vec<WeightedEdge>> = vec![Vec::new(); n];
    for u in 0..n {
        let mut best: BTreeMap<usize, WeightedEdge> = BTreeMap::new();
        for e in game.edges.iter().filter(|e| e.from == u && e.to < n) {
            match best.get(&e.to) {
                None => {
                    best.insert(e.to, e.clone());
                }
                Some(prev) => {
                    let take = match game.owner[u] {
                        Player::Even => e.weight > prev.weight,
                        Player::Odd => e.weight < prev.weight,
                    };
                    if take {
                        best.insert(e.to, e.clone());
                    }
                }
            }
        }
        dom_adj[u] = best.into_values().collect();
    }

    let mut sigma0: BTreeMap<usize, WeightedEdge> = BTreeMap::new();
    for u in 0..n {
        if game.owner[u] == Player::Even {
            if let Some(best) = dom_adj[u].iter().max_by_key(|e| e.weight) {
                sigma0.insert(u, best.clone());
            }
        }
    }

    let max_iter = (4 * n).max(64);
    let mut seen_policies: HashSet<Vec<Option<usize>>> = HashSet::new();
    let mut iterations = 0usize;

    while iterations < max_iter {
        let pkey: Vec<Option<usize>> = (0..n).map(|u| sigma0.get(&u).map(|e| e.to)).collect();
        if !seen_policies.insert(pkey) {
            break;
        }
        let Some((g, h, sigma1)) = evaluate_fixed_strategy_even(n, &game.owner, &dom_adj, &sigma0)
        else {
            break;
        };

        let mut improved = false;
        for u in 0..n {
            if game.owner[u] != Player::Even {
                continue;
            }
            let cur = sigma0[&u].clone();
            let mut best_edge = cur.clone();
            let mut best_g = g[u].clone();
            let mut best_h = h[u].clone();
            for e in &dom_adj[u] {
                let gv = &g[e.to];
                match gv.cmp(&best_g) {
                    Ordering::Greater => {
                        best_g = gv.clone();
                        best_h = BigRat::from_int(e.weight).sub(gv).add(&h[e.to]);
                        best_edge = e.clone();
                    }
                    Ordering::Equal => {
                        let cand_h = BigRat::from_int(e.weight).sub(&best_g).add(&h[e.to]);
                        if cand_h > best_h {
                            best_h = cand_h;
                            best_edge = e.clone();
                        }
                    }
                    Ordering::Less => {}
                }
            }
            if best_edge != cur {
                sigma0.insert(u, best_edge);
                improved = true;
            }
        }

        if !improved && check_bellman_optimality(n, &game.owner, &dom_adj, &g, &h) {
            let strat0_map: BTreeMap<usize, usize> =
                sigma0.iter().map(|(&u, e)| (u, e.to)).collect();
            let (potentials_even, scale_q) = extract_integer_potentials(n, &g, &h);
            let negative_cycle = extract_neg_cycle_from_mpg(n, &game.owner, &dom_adj, &g, &sigma1);
            return MeanPayoffSolution {
                values: g,
                strategy_even: strat0_map,
                strategy_odd: sigma1,
                potentials_even,
                scale_q,
                method: MeanPayoffMethod::PolicyIteration,
                negative_cycle,
                iterations: iterations + 1,
                energy_calls: 0,
            };
        }
        iterations += 1;
    }

    // Guaranteed exact fallback: interval bisection + Farey rounding over Energy Game Oracle.
    let mut max_abs_w: i64 = 0;
    let mut flat_edges: Vec<(usize, usize, BigInt)> = Vec::new();
    for u in 0..n {
        for e in &dom_adj[u] {
            max_abs_w = max_abs_w.max(e.weight.saturating_abs());
            flat_edges.push((u, e.to, BigInt::from(e.weight)));
        }
    }
    let mut energy_calls = 0usize;
    let max_den = n.max(1) as i64;
    let eps = BigRat::new(BigInt::one(), BigInt::from(2 * max_den * max_den));
    let mut lo = vec![BigRat::from_int(-max_abs_w); n];
    let mut hi = vec![BigRat::from_int(max_abs_w); n];
    let half = BigRat::new(BigInt::one(), BigInt::from(2i64));

    for _ in 0..200 {
        let mut pick: Option<usize> = None;
        let mut max_span = BigRat::zero();
        for v in 0..n {
            let span = hi[v].sub(&lo[v]);
            if span > max_span {
                max_span = span;
                pick = Some(v);
            }
        }
        let Some(pv) = pick else { break };
        if max_span < eps {
            break;
        }
        let mid = lo[pv].add(&hi[pv]).mul(&half);
        energy_calls += 1;
        let rew: Vec<(usize, usize, BigInt)> = flat_edges
            .iter()
            .map(|(u, v, w)| (*u, *v, &(&mid.den * w) - &mid.num))
            .collect();
        let (winners, _, _, _) = solve_energy_big(n, &game.owner, &rew, 500_000);
        for v in 0..n {
            if winners[v] == Player::Even {
                if mid > lo[v] {
                    lo[v] = mid.clone();
                }
            } else if mid < hi[v] {
                hi[v] = mid.clone();
            }
        }
    }

    let values: Vec<BigRat> = (0..n)
        .map(|v| unique_rational_in_interval(&lo[v], &hi[v], max_den))
        .collect();
    let mut scale_q = BigInt::one();
    for val in &values {
        scale_q = lcm_big(&scale_q, &val.den);
    }

    let mut strategy_even = BTreeMap::new();
    let mut strategy_odd = BTreeMap::new();
    let mut potentials_even = BTreeMap::new();

    let distinct: BTreeSet<BigRat> = values.iter().cloned().collect();
    for val in distinct {
        let cls: Vec<usize> = (0..n).filter(|&v| values[v] == val).collect();
        let cls_set: HashSet<usize> = cls.iter().copied().collect();
        let idx_of: HashMap<usize, usize> = cls.iter().enumerate().map(|(i, &v)| (v, i)).collect();
        let m = cls.len();
        let cls_owner: Vec<Player> = cls.iter().map(|&v| game.owner[v]).collect();
        let scaled_val = &val.num * &(&scale_q / &val.den);

        let mut p_edges = Vec::new();
        for &u in &cls {
            let iu = idx_of[&u];
            for e in &dom_adj[u] {
                if cls_set.contains(&e.to) {
                    let w = &(&scale_q * &BigInt::from(e.weight)) - &scaled_val;
                    p_edges.push((iu, idx_of[&e.to], w));
                } else if game.owner[u] == Player::Even && values[e.to] > val {
                    strategy_even.insert(u, e.to);
                    p_edges.push((iu, iu, BigInt::zero()));
                }
            }
        }
        energy_calls += 1;
        let (_, p_cred, p_strat, _) = solve_energy_big(m, &cls_owner, &p_edges, 500_000);
        for (i, &orig_v) in cls.iter().enumerate() {
            if game.owner[orig_v] == Player::Even && !strategy_even.contains_key(&orig_v) {
                if let Some(&to_i) = p_strat.get(&i) {
                    strategy_even.insert(orig_v, cls[to_i]);
                }
            }
            potentials_even.insert(orig_v, p_cred[i].clone().unwrap_or_else(BigInt::zero));
        }

        let d_owner: Vec<Player> = cls.iter().map(|&v| game.owner[v].flip()).collect();
        let mut d_edges = Vec::new();
        for &u in &cls {
            let iu = idx_of[&u];
            for e in &dom_adj[u] {
                if cls_set.contains(&e.to) {
                    let w = &scaled_val - &(&scale_q * &BigInt::from(e.weight));
                    d_edges.push((iu, idx_of[&e.to], w));
                } else if game.owner[u] == Player::Odd && values[e.to] < val {
                    strategy_odd.insert(u, e.to);
                    d_edges.push((iu, iu, BigInt::zero()));
                }
            }
        }
        energy_calls += 1;
        let (_, _, d_strat, _) = solve_energy_big(m, &d_owner, &d_edges, 500_000);
        for (i, &orig_v) in cls.iter().enumerate() {
            if game.owner[orig_v] == Player::Odd && !strategy_odd.contains_key(&orig_v) {
                if let Some(&to_i) = d_strat.get(&i) {
                    strategy_odd.insert(orig_v, cls[to_i]);
                }
            }
        }
    }

    let negative_cycle = extract_neg_cycle_from_mpg(n, &game.owner, &dom_adj, &values, &strategy_odd);
    MeanPayoffSolution {
        values,
        strategy_even,
        strategy_odd,
        potentials_even,
        scale_q,
        method: MeanPayoffMethod::EnergyBinarySearch,
        negative_cycle,
        iterations,
        energy_calls,
    }
}

pub fn verify_mean_payoff_solution(
    game: &WeightedGame,
    sol: &MeanPayoffSolution,
) -> Result<(), String> {
    if sol.values.len() != game.num_vertices {
        return Err("values length mismatch".into());
    }
    for u in 0..game.num_vertices {
        let gu = &sol.values[u];
        let Some(phi_u) = sol.potentials_even.get(&u) else {
            return Err(format!("missing potential at v={u}"));
        };
        let (q_factor, rem) = sol.scale_q.div_rem(&gu.den);
        if !rem.is_zero() {
            return Err(format!("scale_q not divisible by denominator at v={u}"));
        }
        let scaled_g = &gu.num * &q_factor;

        let check_edge = |e: &WeightedEdge, who: &str| -> Result<(), String> {
            let gv = &sol.values[e.to];
            match gv.cmp(gu) {
                Ordering::Less => Err(format!("{who} move {u}->{} drops value", e.to)),
                Ordering::Equal => {
                    let phi_v = &sol.potentials_even[&e.to];
                    let lhs = &(&(&sol.scale_q * &BigInt::from(e.weight)) + phi_u) - phi_v;
                    if lhs < scaled_g {
                        Err(format!("potential inequality fails on {who} {u}->{}", e.to))
                    } else {
                        Ok(())
                    }
                }
                Ordering::Greater => Ok(()),
            }
        };

        if game.owner[u] == Player::Even {
            let Some(&to) = sol.strategy_even.get(&u) else {
                return Err(format!("missing σ0 at v={u}"));
            };
            let Some(edge) = game
                .edges
                .iter()
                .filter(|e| e.from == u && e.to == to)
                .max_by_key(|e| e.weight)
            else {
                return Err(format!("σ0({u})->{to} not an edge"));
            };
            check_edge(edge, "σ0")?;
        } else {
            for e in game.edges.iter().filter(|e| e.from == u) {
                check_edge(e, "adversary")?;
            }
        }
    }
    Ok(())
}

// =================================================================================================
// 3. GDP-WIRED SYNTHESIS BRIDGES (KERNEL-CHECKED LIVENESS, LOOP RANKS, ENERGY LAWS & NONTERM)
// =================================================================================================

fn is_const_e(e: &E) -> bool {
    match e {
        E::Const { .. } => true,
        E::Var { .. } | E::Get { .. } => false,
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => is_const_e(a) && is_const_e(b),
        E::Mul { a, .. } | E::Proj { a, .. } => is_const_e(a),
        E::If { c, then, els } => is_const_c(c) && is_const_e(then) && is_const_e(els),
    }
}

fn is_const_c(c: &C) -> bool {
    match c {
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => is_const_e(a) && is_const_e(b),
        C::And { xs } | C::Or { xs } => xs.iter().all(is_const_c),
        C::Not { x } => is_const_c(x),
        C::Flag { .. } | C::All { .. } => false,
    }
}

fn ast_size_e(e: &E) -> usize {
    match e {
        E::Var { .. } | E::Const { .. } => 1,
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => 1 + ast_size_e(a) + ast_size_e(b),
        E::Mul { a, .. } | E::Proj { a, .. } | E::Get { key: a, .. } => 1 + ast_size_e(a),
        E::If { c, then, els } => 1 + ast_size_c(c) + ast_size_e(then) + ast_size_e(els),
    }
}

fn ast_size_c(c: &C) -> usize {
    match c {
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => 1 + ast_size_e(a) + ast_size_e(b),
        C::And { xs } | C::Or { xs } => 1 + xs.iter().map(ast_size_c).sum::<usize>(),
        C::Not { x } => 1 + ast_size_c(x),
        C::Flag { .. } => 1,
        C::All { c: body, .. } => 1 + ast_size_c(body),
    }
}

fn has_state_or_map_access_e(e: &E, state_set: &HashSet<String>, map_set: &HashSet<String>) -> bool {
    match e {
        E::Var { name } => state_set.contains(name),
        E::Const { .. } => false,
        E::Get { map, key } => map_set.contains(map) || has_state_or_map_access_e(key, state_set, map_set),
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => {
            has_state_or_map_access_e(a, state_set, map_set)
                || has_state_or_map_access_e(b, state_set, map_set)
        }
        E::Mul { a, .. } | E::Proj { a, .. } => has_state_or_map_access_e(a, state_set, map_set),
        E::If { c, then, els } => {
            has_state_or_map_access_c(c, state_set, map_set)
                || has_state_or_map_access_e(then, state_set, map_set)
                || has_state_or_map_access_e(els, state_set, map_set)
        }
    }
}

fn has_state_or_map_access_c(c: &C, state_set: &HashSet<String>, map_set: &HashSet<String>) -> bool {
    match c {
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            has_state_or_map_access_e(a, state_set, map_set)
                || has_state_or_map_access_e(b, state_set, map_set)
        }
        C::And { xs } | C::Or { xs } => xs.iter().any(|x| has_state_or_map_access_c(x, state_set, map_set)),
        C::Not { x } => has_state_or_map_access_c(x, state_set, map_set),
        C::Flag { .. } | C::All { .. } => false,
    }
}

fn guard_vars_in_c(c: &C, state_set: &HashSet<String>, out: &mut HashSet<String>) {
    match c {
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            let mut vs = BTreeSet::new();
            collect_vars_e(a, &mut vs);
            collect_vars_e(b, &mut vs);
            for v in vs {
                if state_set.contains(&v) {
                    out.insert(v);
                }
            }
        }
        C::And { xs } | C::Or { xs } => {
            for x in xs {
                guard_vars_in_c(x, state_set, out);
            }
        }
        C::Not { x } => guard_vars_in_c(x, state_set, out),
        C::Flag { .. } | C::All { .. } => {}
    }
}

fn guard_vars_in_e(e: &E, state_set: &HashSet<String>, out: &mut HashSet<String>) {
    match e {
        E::Var { .. } | E::Const { .. } => {}
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => {
            guard_vars_in_e(a, state_set, out);
            guard_vars_in_e(b, state_set, out);
        }
        E::Mul { a, .. } | E::Proj { a, .. } | E::Get { key: a, .. } => {
            guard_vars_in_e(a, state_set, out);
        }
        E::If { c, then, els } => {
            guard_vars_in_c(c, state_set, out);
            guard_vars_in_e(then, state_set, out);
            guard_vars_in_e(els, state_set, out);
        }
    }
}

/// Canonicalizes an atomic comparison predicate over ℕ so equivalent guards and exact negations
/// collapse to one canonical representative (e.g. `0 < x`, `1 <= x`, `x <= 0`, `x < 1` -> `x = 0`;
/// `x < 3`, `3 <= x`, `x <= 2` -> `x <= 2`; `a < b` -> `b <= a`).
pub fn canonicalize_predicate(raw: &C) -> Option<C> {
    let mut cur = raw;
    while let C::Not { x } = cur {
        cur = x;
    }
    match cur {
        C::Eq { a, b } => {
            if !is_plain_e(a) || !is_plain_e(b) {
                return None;
            }
            let a = simp_e_const(a);
            let b = simp_e_const(b);
            if (is_const_e(&a) && is_const_e(&b)) || a == b {
                return None;
            }
            let (a, b) = match (&a, &b) {
                (E::Const { .. }, _) if !matches!(b, E::Const { .. }) => (b, a),
                (_, E::Const { .. }) => (a, b),
                _ => {
                    let ka = serde_json::to_string(&a).unwrap_or_default();
                    let kb = serde_json::to_string(&b).unwrap_or_default();
                    if ka > kb { (b, a) } else { (a, b) }
                }
            };
            Some(C::eq(a, b))
        }
        C::Lt { a, b } => {
            if !is_plain_e(a) || !is_plain_e(b) {
                return None;
            }
            let a = simp_e_const(a);
            let b = simp_e_const(b);
            if (is_const_e(&a) && is_const_e(&b)) || a == b {
                return None;
            }
            if matches!(a, E::Const { value: 0 }) {
                return Some(C::eq(b, E::konst(0)));
            }
            if let E::Const { value: vb } = b {
                return match vb {
                    0 => None,
                    1 => Some(C::eq(a, E::konst(0))),
                    _ => Some(C::le(a, E::konst(vb - 1))),
                };
            }
            if let E::Const { value: va } = a {
                return Some(C::le(b, E::konst(va)));
            }
            // Over ℕ: a < b <=> !(b <= a)
            Some(C::le(b, a))
        }
        C::Le { a, b } => {
            if !is_plain_e(a) || !is_plain_e(b) {
                return None;
            }
            let a = simp_e_const(a);
            let b = simp_e_const(b);
            if (is_const_e(&a) && is_const_e(&b)) || a == b {
                return None;
            }
            if let E::Const { value: vb } = b {
                return if vb == 0 {
                    Some(C::eq(a, E::konst(0)))
                } else {
                    Some(C::le(a, E::konst(vb)))
                };
            }
            if let E::Const { value: va } = a {
                return match va {
                    0 => None,
                    1 => Some(C::eq(b, E::konst(0))),
                    _ => Some(C::le(b, E::konst(va - 1))),
                };
            }
            Some(C::le(a, b))
        }
        _ => None,
    }
}

fn collect_atomic_preds_c(
    c: &C,
    score: usize,
    excluded_inputs: &[String],
    state_set: &HashSet<String>,
    map_set: &HashSet<String>,
    out: &mut HashMap<String, (C, usize)>,
) {
    match c {
        C::Flag { .. } | C::All { .. } => {}
        C::Not { x } => collect_atomic_preds_c(x, score, excluded_inputs, state_set, map_set, out),
        C::And { xs } | C::Or { xs } => {
            for x in xs {
                collect_atomic_preds_c(x, score, excluded_inputs, state_set, map_set, out);
            }
        }
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            collect_atomic_preds_e(a, score, excluded_inputs, state_set, map_set, out);
            collect_atomic_preds_e(b, score, excluded_inputs, state_set, map_set, out);
            let Some(canon) = canonicalize_predicate(c) else {
                return;
            };
            if !is_plain_c(&canon)
                || mentions_any_c(&canon, excluded_inputs)
                || !has_state_or_map_access_c(&canon, state_set, map_set)
            {
                return;
            }
            let Ok(key) = serde_json::to_string(&canon) else {
                return;
            };
            out.entry(key)
                .and_modify(|(_, s)| {
                    if score < *s {
                        *s = score;
                    }
                })
                .or_insert((canon, score));
        }
    }
}

fn collect_atomic_preds_e(
    e: &E,
    score: usize,
    excluded_inputs: &[String],
    state_set: &HashSet<String>,
    map_set: &HashSet<String>,
    out: &mut HashMap<String, (C, usize)>,
) {
    match e {
        E::Var { .. } | E::Const { .. } => {}
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => {
            collect_atomic_preds_e(a, score, excluded_inputs, state_set, map_set, out);
            collect_atomic_preds_e(b, score, excluded_inputs, state_set, map_set, out);
        }
        E::Mul { a, .. } | E::Proj { a, .. } | E::Get { key: a, .. } => {
            collect_atomic_preds_e(a, score, excluded_inputs, state_set, map_set, out);
        }
        E::If { c, then, els } => {
            collect_atomic_preds_c(c, score, excluded_inputs, state_set, map_set, out);
            collect_atomic_preds_e(then, score, excluded_inputs, state_set, map_set, out);
            collect_atomic_preds_e(els, score, excluded_inputs, state_set, map_set, out);
        }
    }
}

/// Mines state-only atomic threshold/guard predicates from a `Machine`'s step branches, inlined
/// step flags, laws, assume, and optional liveness `from`/`to`/`helpful`.
pub fn mine_predicates_machine(
    m: &Machine,
    laws: &[Law],
    from: Option<&C>,
    to: Option<&C>,
    helpful: Option<&[(C, IndexMap<String, E>)]>,
) -> Vec<C> {
    let flag_map = inline_flag_map(m);
    let flag_sub = Subst {
        vars: IndexMap::new(),
        maps: IndexMap::new(),
        flags: flag_map.clone(),
    };
    let state_set: HashSet<String> = m.state.keys().cloned().collect();
    let map_set: HashSet<String> = m
        .maps
        .as_ref()
        .map(|ms| ms.keys().cloned().collect())
        .unwrap_or_default();
    let mut excluded_inputs = m.inputs.clone();
    if let Some(im) = &m.input_maps {
        excluded_inputs.extend(im.iter().cloned());
    }
    let mut out: HashMap<String, (C, usize)> = HashMap::new();

    for cond in flag_map.values() {
        collect_atomic_preds_c(cond, 10, &excluded_inputs, &state_set, &map_set, &mut out);
    }
    if let Some(st_map) = &m.step.state {
        for e in st_map.values() {
            let inlined = subst_e(e, &flag_sub);
            collect_atomic_preds_e(&inlined, 10, &excluded_inputs, &state_set, &map_set, &mut out);
        }
    }
    if let Some(m_map) = &m.step.maps {
        for mu in m_map.values() {
            let val_e = match mu {
                MapUpdate::Point { value, .. } => value,
                MapUpdate::Each { value, .. } => value,
            };
            let inlined = subst_e(val_e, &flag_sub);
            collect_atomic_preds_e(&inlined, 10, &excluded_inputs, &state_set, &map_set, &mut out);
        }
    }
    if let Some(fr) = from {
        collect_atomic_preds_c(fr, 20, &excluded_inputs, &state_set, &map_set, &mut out);
    }
    if let Some(t) = to {
        collect_atomic_preds_c(t, 20, &excluded_inputs, &state_set, &map_set, &mut out);
    }
    if let Some(hp) = helpful {
        for (w, hreq) in hp {
            collect_atomic_preds_c(w, 20, &excluded_inputs, &state_set, &map_set, &mut out);
            let hsub = Subst {
                vars: hreq.clone(),
                maps: IndexMap::new(),
                flags: flag_map.clone(),
            };
            if let Some(st_map) = &m.step.state {
                for e in st_map.values() {
                    let se = subst_e(e, &hsub);
                    collect_atomic_preds_e(&se, 18, &excluded_inputs, &state_set, &map_set, &mut out);
                }
            }
            if let Some(ass) = &m.assume {
                let sa = subst_c(ass, &hsub);
                collect_atomic_preds_c(&sa, 25, &excluded_inputs, &state_set, &map_set, &mut out);
            }
        }
    }
    for law in laws {
        if law.forall.is_none() {
            collect_atomic_preds_c(&law.holds, 30, &excluded_inputs, &state_set, &map_set, &mut out);
        }
    }
    if let Some(ass) = &m.assume {
        let sa = subst_c(ass, &flag_sub);
        collect_atomic_preds_c(&sa, 30, &excluded_inputs, &state_set, &map_set, &mut out);
    }
    for s in m.state.keys() {
        let z = C::eq(E::var(s.clone()), E::konst(0));
        collect_atomic_preds_c(&z, 40, &excluded_inputs, &state_set, &map_set, &mut out);
    }

    let mut list: Vec<(C, usize, usize, String)> = out
        .into_iter()
        .map(|(k, (p, sc))| {
            let sz = ast_size_c(&p);
            (p, sc, sz, k)
        })
        .collect();
    list.sort_by(|a, b| a.1.cmp(&b.1).then(a.2.cmp(&b.2)).then(a.3.cmp(&b.3)));
    list.into_iter().map(|(p, _, _, _)| p).collect()
}

/// Mines state-only atomic threshold/guard predicates from a `Loop`'s body branches, `cond`,
/// `assume`, and `laws`.
pub fn mine_predicates_loop(lp: &Loop, laws: &[Law]) -> Vec<C> {
    let state_set: HashSet<String> = lp.state.keys().cloned().collect();
    let empty_maps: HashSet<String> = HashSet::new();
    let mut out: HashMap<String, (C, usize)> = HashMap::new();

    for e in lp.body.values() {
        collect_atomic_preds_e(e, 10, &lp.inputs, &state_set, &empty_maps, &mut out);
    }
    collect_atomic_preds_c(&lp.cond, 20, &lp.inputs, &state_set, &empty_maps, &mut out);
    for law in laws {
        if law.forall.is_none() {
            collect_atomic_preds_c(&law.holds, 30, &lp.inputs, &state_set, &empty_maps, &mut out);
        }
    }
    if let Some(ass) = &lp.assume {
        collect_atomic_preds_c(ass, 30, &lp.inputs, &state_set, &empty_maps, &mut out);
    }
    for s in lp.state.keys() {
        let z = C::eq(E::var(s.clone()), E::konst(0));
        collect_atomic_preds_c(&z, 40, &lp.inputs, &state_set, &empty_maps, &mut out);
    }

    let mut list: Vec<(C, usize, usize, String)> = out
        .into_iter()
        .map(|(k, (p, sc))| {
            let sz = ast_size_c(&p);
            (p, sc, sz, k)
        })
        .collect();
    list.sort_by(|a, b| a.1.cmp(&b.1).then(a.2.cmp(&b.2)).then(a.3.cmp(&b.3)));
    list.into_iter().map(|(p, _, _, _)| p).collect()
}

/// Lifts a potential table `(mask, value)` over predicate bitmasks `preds` into a compact,
/// don't-care-minimized decision tree `E` using single atomic predicate `if` branches.
pub fn build_predicate_tree_e(preds: &[C], entries: &[(u64, u64)]) -> E {
    if entries.is_empty() {
        return E::konst(0);
    }
    let first_val = entries[0].1;
    if entries.iter().all(|&(_, v)| v == first_val) {
        return E::konst(first_val);
    }
    let mut best_bit: Option<usize> = None;
    let mut best_score = usize::MAX;
    for i in 0..preds.len() {
        let bit = 1u64 << i;
        let mut t_vals: HashSet<u64> = HashSet::new();
        let mut f_vals: HashSet<u64> = HashSet::new();
        for &(mask, val) in entries {
            if (mask & bit) != 0 {
                t_vals.insert(val);
            } else {
                f_vals.insert(val);
            }
        }
        if t_vals.is_empty() || f_vals.is_empty() {
            continue;
        }
        let mut score = (t_vals.len() + f_vals.len()) * 100 + i;
        if t_vals.len() == 1 {
            score = score.saturating_sub(50);
        }
        if f_vals.len() == 1 {
            score = score.saturating_sub(50);
        }
        if score < best_score {
            best_score = score;
            best_bit = Some(i);
        }
    }
    let Some(bi) = best_bit else {
        return E::konst(first_val);
    };
    let bit = 1u64 << bi;
    let t_side: Vec<(u64, u64)> = entries.iter().copied().filter(|&(m, _)| (m & bit) != 0).collect();
    let f_side: Vec<(u64, u64)> = entries.iter().copied().filter(|&(m, _)| (m & bit) == 0).collect();
    let te = build_predicate_tree_e(preds, &t_side);
    let fe = build_predicate_tree_e(preds, &f_side);
    if te == fe {
        te
    } else {
        simp_e_const(&E::ite(preds[bi].clone(), te, fe))
    }
}

fn eval_mask<F: Fn(&C) -> Option<bool>>(preds: &[C], eval_p: F) -> Option<u64> {
    let mut mask = 0u64;
    for (i, p) in preds.iter().enumerate() {
        let b = eval_p(p)?;
        if b {
            mask |= 1u64 << i;
        }
    }
    Some(mask)
}

fn predicate_sig<S, F: Fn(&C, &S) -> Option<bool>>(
    p: &C,
    states: &[S],
    eval_p: &F,
) -> Option<(Vec<bool>, Vec<bool>, bool)> {
    let lim = states.len().min(160);
    let mut sig = Vec::with_capacity(lim);
    let mut comp = Vec::with_capacity(lim);
    let mut has_t = false;
    let mut has_f = false;
    for s in states.iter().take(lim) {
        let b = eval_p(p, s)?;
        if b {
            has_t = true;
        } else {
            has_f = true;
        }
        sig.push(b);
        comp.push(!b);
    }
    Some((sig, comp, has_t && has_f))
}

fn select_initial_predicates<S, F: Fn(&C, &S) -> Option<bool>>(
    pool: &[C],
    states: &[S],
    eval_p: &F,
    max_init: usize,
    deprioritize: &[String],
) -> Vec<C> {
    let mut seen: HashSet<Vec<bool>> = HashSet::new();
    let mut primary = Vec::new();
    let mut secondary = Vec::new();
    for p in pool {
        let Some((sig, comp, varies)) = predicate_sig(p, states, eval_p) else {
            continue;
        };
        if !varies || seen.contains(&sig) || seen.contains(&comp) {
            continue;
        }
        seen.insert(sig);
        if !deprioritize.is_empty() && mentions_any_c(p, deprioritize) {
            secondary.push(p.clone());
        } else {
            primary.push(p.clone());
        }
    }
    let mut chosen = if primary.is_empty() { secondary } else { primary };
    chosen.truncate(max_init);
    chosen
}

#[allow(clippy::too_many_arguments)]
fn refine_predicate<S, FE, FV>(
    active_preds: &[C],
    pred_pool: &[C],
    conflict_pairs: &[(S, S)],
    all_states: &[S],
    eval_p: &FE,
    val_var: &FV,
    state_vars: &[String],
    params: &[String],
    guard_vars: &HashSet<String>,
    avoid_vars: &[String],
) -> Option<C>
where
    FE: Fn(&C, &S) -> Option<bool>,
    FV: Fn(&str, &S) -> Option<u64>,
{
    if conflict_pairs.is_empty() {
        return None;
    }
    let active_keys: HashSet<String> = active_preds
        .iter()
        .filter_map(|p| serde_json::to_string(p).ok())
        .collect();
    let mut active_sigs: HashSet<Vec<bool>> = HashSet::new();
    for ap in active_preds {
        if let Some((sig, comp, _)) = predicate_sig(ap, all_states, eval_p) {
            active_sigs.insert(sig);
            active_sigs.insert(comp);
        }
    }

    let is_novel = |p: &C| -> bool {
        let Ok(k) = serde_json::to_string(p) else {
            return false;
        };
        if active_keys.contains(&k) {
            return false;
        }
        let Some((sig, comp, varies)) = predicate_sig(p, all_states, eval_p) else {
            return false;
        };
        varies && !active_sigs.contains(&sig) && !active_sigs.contains(&comp)
    };

    let split_count = |p: &C| -> i64 {
        let mut cnt = 0i64;
        for (sa, sb) in conflict_pairs {
            if let (Some(a), Some(b)) = (eval_p(p, sa), eval_p(p, sb)) {
                if a != b {
                    cnt += 1;
                }
            }
        }
        cnt
    };

    // 1. Unused mined predicates from the rule's AST / flags / laws.
    let mut best_pool: Option<(C, i64)> = None;
    for (idx, p) in pred_pool.iter().enumerate() {
        if !is_novel(p) {
            continue;
        }
        let splits = split_count(p);
        if splits == 0 {
            continue;
        }
        let avoid_pen = if !avoid_vars.is_empty() && mentions_any_c(p, avoid_vars) {
            -400
        } else {
            0
        };
        let score = splits * 1000 + avoid_pen - (idx as i64) * 5 - (ast_size_c(p) as i64);
        if best_pool.as_ref().is_none_or(|(_, bs)| score > *bs) {
            best_pool = Some((p.clone(), score));
        }
    }
    if let Some((p, _)) = best_pool {
        return Some(p);
    }

    // 2. Synthesize distinguishing threshold / param-relative / relational boundary predicate.
    let mut var_range: HashMap<String, i64> = HashMap::new();
    let sample_lim = all_states.len().min(160);
    for x in state_vars {
        let mut lo = u64::MAX;
        let mut hi = 0u64;
        for s in all_states.iter().take(sample_lim) {
            if let Some(v) = val_var(x, s) {
                lo = lo.min(v);
                hi = hi.max(v);
            }
        }
        var_range.insert(
            x.clone(),
            if lo <= hi { (hi - lo).min(1000) as i64 } else { 1000 },
        );
    }

    let mut synth_cands: HashMap<String, (C, i64)> = HashMap::new();
    let mut add_cand = |raw: C, bonus: i64| {
        let Some(p) = canonicalize_predicate(&raw) else {
            return;
        };
        if !is_novel(&p) {
            return;
        }
        let splits = split_count(&p);
        if splits == 0 {
            return;
        }
        let Ok(key) = serde_json::to_string(&p) else {
            return;
        };
        let score = splits * 1000 + bonus - (ast_size_c(&p) as i64);
        synth_cands
            .entry(key)
            .and_modify(|(_, bs)| {
                if score > *bs {
                    *bs = score;
                }
            })
            .or_insert((p, score));
    };

    for (sa, sb) in conflict_pairs.iter().take(16) {
        for x in state_vars {
            let (Some(va), Some(vb)) = (val_var(x, sa), val_var(x, sb)) else {
                continue;
            };
            if va == vb {
                continue;
            }
            let g_bonus = if guard_vars.contains(x) { 1000 } else { 0 };
            let a_pen = if avoid_vars.contains(x) { -600 } else { 0 };
            let range_pen = (var_range.get(x).copied().unwrap_or(100) * 4).min(300);
            let lo_val = va.min(vb);
            if lo_val <= 24 {
                add_cand(
                    C::le(E::var(x.clone()), E::konst(lo_val)),
                    g_bonus + a_pen - (lo_val as i64) * 15 - range_pen,
                );
            }
            for pm in params {
                if val_var(pm, sa).is_none() || val_var(pm, sb).is_none() {
                    continue;
                }
                add_cand(C::le(E::var(x.clone()), E::var(pm.clone())), g_bonus + a_pen + 120);
                add_cand(C::le(E::var(pm.clone()), E::var(x.clone())), g_bonus + a_pen + 120);
                add_cand(
                    C::le(E::var(x.clone()), E::add(E::var(pm.clone()), E::konst(1))),
                    g_bonus + a_pen + 60,
                );
                add_cand(
                    C::le(E::var(pm.clone()), E::add(E::var(x.clone()), E::konst(1))),
                    g_bonus + a_pen + 60,
                );
            }
        }
        for i in 0..state_vars.len().min(6) {
            for j in (i + 1)..state_vars.len().min(6) {
                let (x, y) = (&state_vars[i], &state_vars[j]);
                if let (Some(xa), Some(ya), Some(xb), Some(yb)) = (
                    val_var(x, sa),
                    val_var(y, sa),
                    val_var(x, sb),
                    val_var(y, sb),
                ) {
                    if (xa <= ya) != (xb <= yb) {
                        let gb = if guard_vars.contains(x) || guard_vars.contains(y) {
                            500
                        } else {
                            0
                        };
                        add_cand(C::le(E::var(x.clone()), E::var(y.clone())), gb);
                    }
                }
            }
        }
    }

    synth_cands
        .into_values()
        .max_by_key(|(_, sc)| *sc)
        .map(|(p, _)| p)
}

fn build_mode_table_e(mode_expr: &E, entries: &[(u64, u64)]) -> E {
    if entries.is_empty() {
        return E::konst(0);
    }
    let mut sorted = entries.to_vec();
    sorted.sort_by_key(|&(m, _)| m);
    if sorted.iter().all(|&(_, v)| v == sorted[0].1) {
        return E::konst(sorted[0].1);
    }
    let mut acc = E::konst(sorted.last().unwrap().1);
    for &(m_val, r_val) in sorted[..sorted.len() - 1].iter().rev() {
        if matches!(acc, E::Const { value } if value == r_val) {
            continue;
        }
        acc = E::ite(C::eq(mode_expr.clone(), E::konst(m_val)), E::konst(r_val), acc);
    }
    simp_e_const(&acc)
}

fn synthesize_amortized_potential(
    num_modes: usize,
    transitions: &[(usize, usize, i64, bool)],
    max_q: i64,
) -> Option<(u64, Vec<u64>)> {
    if num_modes == 0 || transitions.is_empty() {
        return None;
    }
    let owner = vec![Player::Odd; num_modes];
    let mut cand_qs: Vec<i64> = vec![1, 2, 3, 4, 5, 6];
    if transitions.iter().all(|&(_, _, _, ml)| ml) {
        let mpg_edges: Vec<WeightedEdge> = transitions
            .iter()
            .map(|&(u, v, d, _)| WeightedEdge {
                from: u,
                to: v,
                weight: -d,
            })
            .collect();
        let mpg = solve_mean_payoff_game(&WeightedGame {
            num_vertices: num_modes,
            owner: owner.clone(),
            edges: mpg_edges,
        });
        if mpg.values.iter().all(|v| v.is_positive()) {
            if let Some(den) = mpg.scale_q.to_i64() {
                if (1..=32).contains(&den) && !cand_qs.contains(&den) {
                    cand_qs.insert(0, den);
                }
            }
        }
    }
    for q in 1..=max_q {
        if !cand_qs.contains(&q) {
            cand_qs.push(q);
        }
    }

    for q in cand_qs {
        let e_edges: Vec<(usize, usize, BigInt)> = transitions
            .iter()
            .map(|&(u, v, d, ml)| {
                let w = q * (-d) - if ml { 1 } else { 0 };
                (u, v, BigInt::from(w))
            })
            .collect();
        let (winners, credits, _, _) = solve_energy_big(num_modes, &owner, &e_edges, 100_000);
        if winners.iter().all(|&w| w == Player::Even) {
            let mut phi = Vec::with_capacity(num_modes);
            let mut ok_size = true;
            for c in credits {
                let Some(val) = c.and_then(|b| b.to_u64()) else {
                    ok_size = false;
                    break;
                };
                if val > 10_000 {
                    ok_size = false;
                    break;
                }
                phi.push(val);
            }
            if ok_size
                && transitions.iter().all(|&(u, v, d, ml)| {
                    q * d + (phi[v] as i64) <= (phi[u] as i64) - if ml { 1 } else { 0 }
                })
            {
                return Some((q as u64, phi));
            }
        }
    }
    None
}

#[derive(Clone, Debug)]
struct LiveSampleStep {
    params: Env,
    before: State,
    after: State,
    req: Request,
    must_lower: bool,
}

fn is_pending_m(from: &C, to: &C, params: &Env, st: &State, m: &Machine) -> bool {
    matches!(eval_c(from, params, st, m), Ok(true))
        && matches!(eval_c(to, params, st, m), Ok(false))
}

/// Untrusted game-theoretic liveness synthesis (Parity + Mean-Payoff/Energy) verified strictly by
/// `gdp_wired_solver::prove_liveness`.
pub fn synthesize_leads_to_with_games(
    m: &Machine,
    laws: &[Law],
    from: &C,
    to: &C,
    helpful: Vec<Helpful>,
    fairness: Fairness,
    opts: &mut ProveOptions,
) -> (Verdict, Option<Vec<E>>) {
    let make_lv = |rank: Vec<E>, levels: Option<Vec<usize>>| Liveness {
        name: format!("{} leads to", m.name),
        from: from.clone(),
        to: to.clone(),
        rank,
        request: None,
        helpful: Some(helpful.clone()),
        fairness: Some(fairness),
        levels,
    };

    let probe = make_lv(vec![E::konst(0)], None);
    let Ok(helpful_pairs) = liveness_helpful(&probe) else {
        return (
            Verdict::failed(Some(probe.name), "refused", Some("invalid helpful requests".into()), None),
            None,
        );
    };
    let Ok(plain) = plain_of(m) else {
        return (
            Verdict::failed(Some(probe.name), "refused", Some("plain_of failed".into()), None),
            None,
        );
    };

    // Sample pending-to-pending and pending-to-`to` transitions.
    let mut pool_set: BTreeSet<u64> = [0, 1, 2, 3, 5].into_iter().collect();
    for c in machine_constants(&plain, laws) {
        if c <= 200 {
            pool_set.insert(c);
            if c > 0 {
                pool_set.insert(c - 1);
            }
            pool_set.insert(c + 1);
        }
    }
    let pool: Vec<u64> = pool_set.into_iter().collect();
    let mut rng = SeededRng::new(43);
    let mut steps: Vec<LiveSampleStep> = Vec::new();
    let mut reaching_to: Vec<(Env, State)> = Vec::new();
    let mut finishes: HashSet<usize> = HashSet::new();
    let mut handoffs: Vec<(Vec<usize>, Vec<usize>)> = Vec::new();

    let record_step = |params: &Env,
                       st: &State,
                       pick_h: Option<usize>,
                       rng: &mut SeededRng,
                       steps: &mut Vec<LiveSampleStep>,
                       reaching_to: &mut Vec<(Env, State)>,
                       finishes: &mut HashSet<usize>,
                       handoffs: &mut Vec<(Vec<usize>, Vec<usize>)>|
     -> Option<State> {
        let mut req = Request::default();
        for inp in &plain.inputs {
            req.scalars
                .insert(inp.clone(), pool[rng.next_below(pool.len() as u64) as usize]);
        }
        if let Some(hi) = pick_h {
            for (k_in, term) in &helpful_pairs[hi].1 {
                if let Ok(v) = eval_e(term, params, st, &plain) {
                    req.scalars.insert(k_in.clone(), v);
                }
            }
        }
        if !matches!(allowed(&plain, params, st, &req), Ok(true)) {
            return None;
        }
        let (next, _) = step_state(&plain, params, st, &req).ok()?;
        if is_pending_m(from, to, params, st, &plain) {
            let was: Vec<bool> = helpful_pairs
                .iter()
                .map(|(w, _)| matches!(eval_c(w, params, st, &plain), Ok(true)))
                .collect();
            let now: Vec<bool> = helpful_pairs
                .iter()
                .map(|(w, _)| matches!(eval_c(w, params, &next, &plain), Ok(true)))
                .collect();
            let taken: Vec<usize> = helpful_pairs
                .iter()
                .enumerate()
                .filter(|(i, (_, hreq))| {
                    was[*i]
                        && hreq.iter().all(|(k_in, term)| {
                            eval_e(term, params, st, &plain).ok() == req.scalars.get(k_in).copied()
                        })
                })
                .map(|(i, _)| i)
                .collect();
            if is_pending_m(from, to, params, &next, &plain) {
                let left_region = was.iter().zip(now.iter()).any(|(&a, &b)| a && !b);
                let must_lower = match fairness {
                    Fairness::Weak => !taken.is_empty() || left_region,
                    Fairness::Strong => !taken.is_empty() && helpful_pairs.len() == 1,
                };
                if fairness == Fairness::Strong {
                    let to_regs: Vec<usize> = now
                        .iter()
                        .enumerate()
                        .filter(|(_, b)| **b)
                        .map(|(i, _)| i)
                        .collect();
                    handoffs.push((taken, to_regs));
                }
                steps.push(LiveSampleStep {
                    params: params.clone(),
                    before: st.clone(),
                    after: next.clone(),
                    req,
                    must_lower,
                });
            } else if matches!(eval_c(to, params, &next, &plain), Ok(true)) {
                for i in taken {
                    finishes.insert(i);
                }
                reaching_to.push((params.clone(), st.clone()));
            }
        }
        Some(next)
    };

    let draw_valid_params_m = |rng: &mut SeededRng| -> Option<Env> {
        for _ in 0..16 {
            let mut params = Env::new();
            for p in &plain.params {
                params.insert(p.clone(), pool[rng.next_below(pool.len() as u64) as usize]);
            }
            if let Some(pre) = &plain.pre {
                if !matches!(eval_c(pre, &params, &State::default(), &plain), Ok(true)) {
                    continue;
                }
            }
            return Some(params);
        }
        None
    };

    for _ in 0..48 {
        if steps.len() >= 220 {
            break;
        }
        let Some(params) = draw_valid_params_m(&mut rng) else {
            continue;
        };
        let Ok(mut st) = init_state(&plain, &params) else {
            continue;
        };
        for _ in 0..30 {
            if steps.len() >= 220 {
                break;
            }
            let active: Vec<usize> = helpful_pairs
                .iter()
                .enumerate()
                .filter(|(_, (w, _))| matches!(eval_c(w, &params, &st, &plain), Ok(true)))
                .map(|(i, _)| i)
                .collect();
            let pick = if !active.is_empty() && rng.next_below(2) == 1 {
                Some(active[rng.next_below(active.len() as u64) as usize])
            } else {
                None
            };
            if let Some(next) = record_step(
                &params,
                &st,
                pick,
                &mut rng,
                &mut steps,
                &mut reaching_to,
                &mut finishes,
                &mut handoffs,
            ) {
                st = next;
            } else if let Some(next) = record_step(
                &params,
                &st,
                None,
                &mut rng,
                &mut steps,
                &mut reaching_to,
                &mut finishes,
                &mut handoffs,
            ) {
                st = next;
            } else {
                break;
            }
        }
    }

    for _ in 0..300 {
        if steps.len() >= 320 {
            break;
        }
        let Some(params) = draw_valid_params_m(&mut rng) else {
            continue;
        };
        let mut st = State::default();
        for s in plain.state.keys() {
            st.scalars
                .insert(s.clone(), pool[rng.next_below(pool.len() as u64) as usize]);
        }
        if let Some(ms) = &plain.maps {
            for (mp, &def) in ms {
                st.maps.insert(mp.clone(), BTreeMap::new());
                st.defaults.insert(mp.clone(), def);
            }
        }
        if !is_pending_m(from, to, &params, &st, &plain)
            || !laws
                .iter()
                .all(|l| matches!(eval_law(l, &params, &st, &plain), Ok(true)))
        {
            continue;
        }
        let active: Vec<usize> = helpful_pairs
            .iter()
            .enumerate()
            .filter(|(_, (w, _))| matches!(eval_c(w, &params, &st, &plain), Ok(true)))
            .map(|(i, _)| i)
            .collect();
        let pick = if !active.is_empty() && rng.next_below(2) == 1 {
            Some(active[rng.next_below(active.len() as u64) as usize])
        } else {
            None
        };
        record_step(
            &params,
            &st,
            pick,
            &mut rng,
            &mut steps,
            &mut reaching_to,
            &mut finishes,
            &mut handoffs,
        );
    }

    if steps.is_empty() {
        return (
            Verdict::failed(Some(probe.name), "unknown", Some("game-synth: no steps sampled".into()), None),
            None,
        );
    }

    // Compute strong-fairness region levels via parity game if needed.
    let levels: Option<Vec<usize>> = if fairness == Fairness::Strong {
        let h_len = helpful_pairs.len();
        let sink = h_len;
        let mut pg_edges = vec![ParityEdge { from: sink, to: sink }];
        for i in 0..h_len {
            if finishes.contains(&i) {
                pg_edges.push(ParityEdge { from: i, to: sink });
            }
        }
        for (fr, tos) in &handoffs {
            for &i in fr {
                for &j in tos {
                    if i != j {
                        pg_edges.push(ParityEdge { from: i, to: j });
                    }
                }
            }
        }
        let pg = ParityGame {
            num_vertices: h_len + 1,
            owner: vec![Player::Even; h_len + 1],
            priority: (0..=h_len).map(|i| if i == sink { 2 } else { 1 }).collect(),
            edges: pg_edges,
        };
        let psol = solve_parity_game(&pg);
        let lv: Vec<usize> = if psol.winning_even.len() == h_len + 1 {
            let raw: Vec<usize> = (0..h_len)
                .map(|i| psol.lex_ranks_even.get(&i).and_then(|v| v.first()).copied().unwrap_or(h_len as u64) as usize)
                .collect();
            let top = raw.iter().copied().max().unwrap_or(0);
            raw.into_iter().map(|r| top - r).collect()
        } else {
            let mut dist = vec![h_len; h_len];
            for i in 0..h_len {
                if finishes.contains(&i) {
                    dist[i] = 0;
                }
            }
            for _ in 0..h_len {
                for (fr, tos) in &handoffs {
                    for &i in fr {
                        for &j in tos {
                            dist[i] = dist[i].min(dist[j] + 1);
                        }
                    }
                }
            }
            dist.into_iter().map(|d| h_len - d).collect()
        };
        // Update `must_lower` using computed levels.
        for (idx, (fr, tos)) in handoffs.iter().enumerate() {
            if idx < steps.len() {
                steps[idx].must_lower = fr.iter().any(|&i| !tos.iter().any(|&j| lv[i] < lv[j]));
            }
        }
        Some(lv)
    } else {
        None
    };

    // Candidate mode variables and numeric observables.
    let state_vars: Vec<String> = plain.state.keys().cloned().collect();
    let mut observables: Vec<E> = Vec::new();
    let mut obs_seen = HashSet::new();
    let mut push_obs = |e: E| {
        let e = simp_e_const(&e);
        if matches!(e, E::Const { .. }) || !is_plain_e(&e) || mentions_any_e(&e, &plain.inputs) {
            return;
        }
        if let Ok(k) = serde_json::to_string(&e) {
            if obs_seen.insert(k) {
                observables.push(e);
            }
        }
    };
    for s in &state_vars {
        push_obs(E::var(s.clone()));
        for p in &plain.params {
            push_obs(E::sub(E::var(p.clone()), E::var(s.clone())));
            push_obs(E::sub(E::add(E::var(p.clone()), E::konst(1)), E::var(s.clone())));
        }
    }
    let mut comps = Vec::new();
    comparisons_in_c(from, &mut comps);
    comparisons_in_c(to, &mut comps);
    if let Some(st_map) = &plain.step.state {
        for e in st_map.values() {
            comparisons_in_e(e, &mut comps);
        }
    }
    for (w, req) in &helpful_pairs {
        comparisons_in_c(w, &mut comps);
        let sub = Subst::vars_only(req.clone());
        if let Some(st_map) = &plain.step.state {
            let mut sc = Vec::new();
            for e in st_map.values() {
                comparisons_in_e(e, &mut sc);
            }
            for (a, b) in sc {
                comps.push((subst_e(&a, &sub), subst_e(&b, &sub)));
            }
        }
    }
    for (a, b) in comps {
        if !mentions_any_e(&a, &plain.inputs) && !mentions_any_e(&b, &plain.inputs) {
            push_obs(E::sub(b.clone(), a.clone()));
            push_obs(E::sub(a.clone(), b.clone()));
            push_obs(E::sub(E::add(b, E::konst(1)), a));
        }
    }
    for i in 0..state_vars.len().min(5) {
        for j in (i + 1)..state_vars.len().min(5) {
            push_obs(E::add(
                E::var(state_vars[i].clone()),
                E::var(state_vars[j].clone()),
            ));
        }
    }
    for i in 0..state_vars.len().min(4) {
        for j in (i + 1)..state_vars.len().min(4) {
            let xi = E::var(state_vars[i].clone());
            let xj = E::var(state_vars[j].clone());
            push_obs(E::add(E::mul(2, xi.clone()), xj.clone()));
            push_obs(E::add(xi.clone(), E::mul(2, xj.clone())));
            push_obs(E::add(E::mul(3, xi.clone()), xj.clone()));
            push_obs(E::add(xi, E::mul(3, xj)));
        }
    }

    let mut tried: HashSet<String> = HashSet::new();
    let mut best_rank: Option<Vec<E>> = None;
    let mut last_verdict = Verdict::failed(
        Some(probe.name.clone()),
        "unknown",
        Some("game-synth: no rank verified".into()),
        None,
    );

    for _round in 0..4 {
        if opts.budget.exhausted() {
            break;
        }
        let mut learned = false;

        for mv in &state_vars {
            let mode_expr = E::var(mv.clone());
            let mut mode_vals_set = BTreeSet::new();
            let mut ok_mode = true;
            for st in &steps {
                let (Ok(a), Ok(b)) = (
                    eval_e(&mode_expr, &st.params, &st.before, &plain),
                    eval_e(&mode_expr, &st.params, &st.after, &plain),
                ) else {
                    ok_mode = false;
                    break;
                };
                mode_vals_set.insert(a);
                mode_vals_set.insert(b);
            }
            for (ps, st) in &reaching_to {
                if let Ok(a) = eval_e(&mode_expr, ps, st, &plain) {
                    mode_vals_set.insert(a);
                }
            }
            if !ok_mode || mode_vals_set.len() < 2 || mode_vals_set.len() > 24 {
                continue;
            }
            let mode_vals: Vec<u64> = mode_vals_set.into_iter().collect();
            let idx_of: HashMap<u64, usize> =
                mode_vals.iter().enumerate().map(|(i, &v)| (v, i)).collect();
            let k_modes = mode_vals.len();

            let mut cands: Vec<Vec<E>> = Vec::new();

            // 1. Parity game over mode transitions
            let sink = k_modes;
            let mut p_owner: Vec<Player> = (0..=k_modes)
                .map(|i| if i == sink { Player::Even } else { Player::Odd })
                .collect();
            let mut p_prio: Vec<u32> = (0..=k_modes).map(|i| if i == sink { 2 } else { 0 }).collect();
            let mut p_edges = vec![ParityEdge { from: sink, to: sink }];
            let mut seen_e = HashSet::new();
            let mut has_ml = false;
            for st in &steps {
                let a = eval_e(&mode_expr, &st.params, &st.before, &plain).unwrap();
                let b = eval_e(&mode_expr, &st.params, &st.after, &plain).unwrap();
                let (u, v) = (idx_of[&a], idx_of[&b]);
                if !seen_e.insert((u, v, st.must_lower)) {
                    continue;
                }
                if st.must_lower {
                    has_ml = true;
                    let mid = p_owner.len();
                    p_owner.push(Player::Odd);
                    p_prio.push(1);
                    p_edges.push(ParityEdge { from: u, to: mid });
                    p_edges.push(ParityEdge { from: mid, to: v });
                } else {
                    p_edges.push(ParityEdge { from: u, to: v });
                }
            }
            for (ps, st) in &reaching_to {
                if let Ok(a) = eval_e(&mode_expr, ps, st, &plain) {
                    if let Some(&u) = idx_of.get(&a) {
                        p_edges.push(ParityEdge { from: u, to: sink });
                    }
                }
            }
            for u in 0..k_modes {
                if !p_edges.iter().any(|e| e.from == u) {
                    p_edges.push(ParityEdge { from: u, to: sink });
                }
            }
            if has_ml {
                let psol = solve_parity_game(&ParityGame {
                    num_vertices: p_owner.len(),
                    owner: p_owner,
                    priority: p_prio,
                    edges: p_edges,
                });
                if (0..k_modes).all(|u| psol.winners[u] == Player::Even) {
                    let dim = psol.lex_ranks_even.get(&0).map(|v| v.len()).unwrap_or(1);
                    let rank: Vec<E> = (0..dim)
                        .map(|d| {
                            let entries: Vec<(u64, u64)> = mode_vals
                                .iter()
                                .enumerate()
                                .map(|(u, &mval)| (mval, psol.lex_ranks_even[&u][d]))
                                .collect();
                            build_mode_table_e(&mode_expr, &entries)
                        })
                        .collect();
                    cands.push(rank);
                }
            }

            // 2. Mean-Payoff / Energy amortized potential `q·obs + Φ(mode)`
            for obs in &observables {
                if obs == &mode_expr {
                    continue;
                }
                let mut edge_map: HashMap<(usize, usize, bool), i64> = HashMap::new();
                let mut ok_obs = true;
                for st in &steps {
                    let (Ok(va), Ok(vb)) = (
                        eval_e(obs, &st.params, &st.before, &plain),
                        eval_e(obs, &st.params, &st.after, &plain),
                    ) else {
                        ok_obs = false;
                        break;
                    };
                    let delta = (vb as i64) - (va as i64);
                    let a = eval_e(&mode_expr, &st.params, &st.before, &plain).unwrap();
                    let b = eval_e(&mode_expr, &st.params, &st.after, &plain).unwrap();
                    let key = (idx_of[&a], idx_of[&b], st.must_lower);
                    edge_map
                        .entry(key)
                        .and_modify(|d| {
                            if delta > *d {
                                *d = delta;
                            }
                        })
                        .or_insert(delta);
                }
                if !ok_obs || edge_map.is_empty() {
                    continue;
                }
                let trans: Vec<(usize, usize, i64, bool)> = edge_map
                    .into_iter()
                    .map(|((u, v, ml), d)| (u, v, d, ml))
                    .collect();
                if let Some((q, phi)) = synthesize_amortized_potential(k_modes, &trans, 8) {
                    let entries: Vec<(u64, u64)> = mode_vals
                        .iter()
                        .enumerate()
                        .map(|(u, &mval)| (mval, phi[u]))
                        .collect();
                    let mode_phi = build_mode_table_e(&mode_expr, &entries);
                    let scaled = if q == 1 {
                        obs.clone()
                    } else {
                        E::mul(q, obs.clone())
                    };
                    cands.push(vec![simp_e_const(&E::add(scaled, mode_phi))]);
                }
            }

            for rank in cands {
                let key = serde_json::to_string(&rank).unwrap_or_default();
                if !tried.insert(key) {
                    continue;
                }
                if best_rank.is_none() {
                    best_rank = Some(rank.clone());
                }
                let lv = make_lv(rank.clone(), levels.clone());
                let v = prove_liveness(m, laws, &lv, opts);
                if v.proven && v.checked {
                    return (v, Some(rank));
                }
                if let Some(ref w) = v.witness {
                    // Add witness transition to `steps` for CEGIS refinement.
                    let mut ps = Env::new();
                    for p in &plain.params {
                        ps.insert(p.clone(), w.get(p).copied().unwrap_or(0).max(0) as u64);
                    }
                    let mut st = State::default();
                    for s in plain.state.keys() {
                        st.scalars
                            .insert(s.clone(), w.get(s).copied().unwrap_or(0).max(0) as u64);
                    }
                    let mut req = Request::default();
                    for inp in &plain.inputs {
                        req.scalars
                            .insert(inp.clone(), w.get(inp).copied().unwrap_or(0).max(0) as u64);
                    }
                    if is_pending_m(from, to, &ps, &st, &plain)
                        && matches!(allowed(&plain, &ps, &st, &req), Ok(true))
                    {
                        if let Ok((next, _)) = step_state(&plain, &ps, &st, &req) {
                            if is_pending_m(from, to, &ps, &next, &plain) {
                                let is_help = v
                                    .goal
                                    .as_deref()
                                    .is_some_and(|g| g.contains("helpful request"));
                                steps.push(LiveSampleStep {
                                    params: ps,
                                    before: st,
                                    after: next,
                                    req,
                                    must_lower: is_help,
                                });
                                learned = true;
                            }
                        }
                    }
                }
                last_verdict = v;
                if learned {
                    break;
                }
            }
            if learned {
                break;
            }
        }
        if !learned {
            break;
        }
    }

    // --- Predicate-Abstracted Finite Mode Game + Spurious-Cycle CEGAR Refinement (Machine) ---
    let pred_pool = mine_predicates_machine(&plain, laws, Some(from), Some(to), Some(&helpful_pairs));
    let state_set: HashSet<String> = state_vars.iter().cloned().collect();
    let param_set: HashSet<String> = plain.params.iter().cloned().collect();
    let mut g_vars: HashSet<String> = HashSet::new();
    let mut g_params_set: HashSet<String> = HashSet::new();
    let flag_map = inline_flag_map(&plain);
    let flag_sub = Subst {
        vars: IndexMap::new(),
        maps: IndexMap::new(),
        flags: flag_map.clone(),
    };
    for cond in flag_map.values() {
        guard_vars_in_c(cond, &state_set, &mut g_vars);
        guard_vars_in_c(cond, &param_set, &mut g_params_set);
    }
    if let Some(st_map) = &plain.step.state {
        for e in st_map.values() {
            let inlined = subst_e(e, &flag_sub);
            guard_vars_in_e(&inlined, &state_set, &mut g_vars);
            guard_vars_in_e(&inlined, &param_set, &mut g_params_set);
        }
    }
    guard_vars_in_c(from, &param_set, &mut g_params_set);
    guard_vars_in_c(to, &param_set, &mut g_params_set);
    let g_params: Vec<String> = plain
        .params
        .iter()
        .filter(|p| g_params_set.contains(*p))
        .cloned()
        .collect();
    let eval_pred_m = |p: &C, s: &(Env, State)| -> Option<bool> { eval_c(p, &s.0, &s.1, &plain).ok() };
    let val_var_m = |name: &str, s: &(Env, State)| -> Option<u64> {
        s.0.get(name).or_else(|| s.1.scalars.get(name)).copied()
    };
    let collect_sample_m_states = |cur_steps: &[LiveSampleStep]| -> Vec<(Env, State)> {
        let mut out = Vec::new();
        for st in cur_steps {
            out.push((st.params.clone(), st.before.clone()));
            if out.len() < 180 {
                out.push((st.params.clone(), st.after.clone()));
            }
        }
        for (ps, st) in &reaching_to {
            if out.len() < 200 {
                out.push((ps.clone(), st.clone()));
            }
        }
        out
    };
    let max_preds = 7usize;
    let max_cegar_rounds = 6usize;
    let mut active_preds = select_initial_predicates(
        &pred_pool,
        &collect_sample_m_states(&steps),
        &eval_pred_m,
        4.min(max_preds),
        &[],
    );

    for cegar_round in 0..=max_cegar_rounds {
        if opts.budget.exhausted() {
            break;
        }
        if active_preds.is_empty() && !pred_pool.is_empty() {
            active_preds.push(pred_pool[0].clone());
        }
        let mut mask_set: BTreeSet<u64> = BTreeSet::new();
        let mut proj_steps: Vec<(u64, u64, usize)> = Vec::new();
        let mut proj_ok = true;
        for (idx, st) in steps.iter().enumerate() {
            let (Some(a), Some(b)) = (
                eval_mask(&active_preds, |p| eval_c(p, &st.params, &st.before, &plain).ok()),
                eval_mask(&active_preds, |p| eval_c(p, &st.params, &st.after, &plain).ok()),
            ) else {
                proj_ok = false;
                break;
            };
            mask_set.insert(a);
            mask_set.insert(b);
            proj_steps.push((a, b, idx));
        }
        for (ps, st) in &reaching_to {
            if let Some(a) = eval_mask(&active_preds, |p| eval_c(p, ps, st, &plain).ok()) {
                mask_set.insert(a);
            }
        }
        if !proj_ok || mask_set.is_empty() || mask_set.len() > 48 {
            break;
        }

        let masks: Vec<u64> = mask_set.into_iter().collect();
        let idx_of: HashMap<u64, usize> = masks.iter().enumerate().map(|(i, &m)| (m, i)).collect();
        let k_modes = masks.len();
        let lift_phi = |vals: &[u64]| -> E {
            let entries: Vec<(u64, u64)> = masks
                .iter()
                .enumerate()
                .map(|(u, &mk)| (mk, vals.get(u).copied().unwrap_or(0)))
                .collect();
            build_predicate_tree_e(&active_preds, &entries)
        };

        let mut cands: Vec<Vec<E>> = Vec::new();
        let mut parity_adv_masks: Option<Vec<u64>> = None;

        // 1. Abstract Parity Game over predicate-tuple modes
        let sink = k_modes;
        let mut p_owner: Vec<Player> = (0..=k_modes)
            .map(|i| if i == sink { Player::Even } else { Player::Odd })
            .collect();
        let mut p_prio: Vec<u32> = (0..=k_modes).map(|i| if i == sink { 2 } else { 0 }).collect();
        let mut p_edges = vec![ParityEdge { from: sink, to: sink }];
        let mut seen_pe = HashSet::new();
        let mut has_ml = false;
        for &(fm, tm, sidx) in &proj_steps {
            let st = &steps[sidx];
            let (u, v) = (idx_of[&fm], idx_of[&tm]);
            if !seen_pe.insert((u, v, st.must_lower)) {
                continue;
            }
            if st.must_lower {
                has_ml = true;
                let mid = p_owner.len();
                p_owner.push(Player::Odd);
                p_prio.push(1);
                p_edges.push(ParityEdge { from: u, to: mid });
                p_edges.push(ParityEdge { from: mid, to: v });
            } else {
                p_edges.push(ParityEdge { from: u, to: v });
            }
        }
        for (ps, st) in &reaching_to {
            if let Some(a) = eval_mask(&active_preds, |p| eval_c(p, ps, st, &plain).ok()) {
                if let Some(&u) = idx_of.get(&a) {
                    p_edges.push(ParityEdge { from: u, to: sink });
                }
            }
        }
        for u in 0..k_modes {
            if !p_edges.iter().any(|e| e.from == u) {
                p_edges.push(ParityEdge { from: u, to: sink });
            }
        }
        let mut pure_pred_parity: Option<Vec<E>> = None;
        if has_ml {
            let psol = solve_parity_game(&ParityGame {
                num_vertices: p_owner.len(),
                owner: p_owner,
                priority: p_prio,
                edges: p_edges,
            });
            if (0..k_modes).all(|u| psol.winners[u] == Player::Even) {
                let dim = psol.lex_ranks_even.get(&0).map(|v| v.len()).unwrap_or(1);
                let rank: Vec<E> = (0..dim)
                    .map(|d| {
                        let vals: Vec<u64> = (0..k_modes).map(|u| psol.lex_ranks_even[&u][d]).collect();
                        lift_phi(&vals)
                    })
                    .collect();
                pure_pred_parity = Some(rank.clone());
                cands.push(rank);
            } else if let Some(ref cyc) = psol.adversary_cycle {
                let cm: Vec<u64> = cyc
                    .cycle
                    .iter()
                    .filter(|&&v| v < k_modes)
                    .map(|&v| masks[v])
                    .collect();
                if !cm.is_empty() {
                    parity_adv_masks = Some(cm);
                }
            }
        }

        // 2. Abstract Mean-Payoff / Energy Amortized Potential + Lexicographic Secondary Observable
        let mut best_obs_cycle: Option<(E, Vec<u64>, i64)> = None;
        let sec_obs_len = observables.len().min(8);
        for obs in &observables {
            let mut edge_map: HashMap<(usize, usize, bool), i64> = HashMap::new();
            let mut ok_obs = true;
            let mut neg_cnt = 0i64;
            let mut ml_cnt = 0i64;
            for &(fm, tm, sidx) in &proj_steps {
                let st = &steps[sidx];
                let (Ok(va), Ok(vb)) = (
                    eval_e(obs, &st.params, &st.before, &plain),
                    eval_e(obs, &st.params, &st.after, &plain),
                ) else {
                    ok_obs = false;
                    break;
                };
                let delta = (vb as i64) - (va as i64);
                if st.must_lower {
                    ml_cnt += 1;
                    if delta < 0 {
                        neg_cnt += 1;
                    }
                }
                let key = (idx_of[&fm], idx_of[&tm], st.must_lower);
                edge_map
                    .entry(key)
                    .and_modify(|d| {
                        if delta > *d {
                            *d = delta;
                        }
                    })
                    .or_insert(delta);
            }
            if !ok_obs || edge_map.is_empty() {
                continue;
            }
            let trans: Vec<(usize, usize, i64, bool)> = edge_map
                .into_iter()
                .map(|((u, v, ml), d)| (u, v, d, ml))
                .collect();
            if let Some((q, phi)) = synthesize_amortized_potential(k_modes, &trans, 10) {
                let scaled = if q == 1 { obs.clone() } else { E::mul(q, obs.clone()) };
                cands.push(vec![simp_e_const(&E::add(scaled, lift_phi(&phi)))]);
            } else if neg_cnt > 0 {
                // Lexicographic secondary observable `[q·obs + Φ(predicates), obs2]`
                for obs2 in &observables[..sec_obs_len] {
                    if obs2 == obs {
                        continue;
                    }
                    let mut lex_map: HashMap<(usize, usize, bool), i64> = HashMap::new();
                    let mut ok2 = true;
                    let mut helped2 = false;
                    for &(fm, tm, sidx) in &proj_steps {
                        let st = &steps[sidx];
                        let (Ok(va), Ok(vb), Ok(v2a), Ok(v2b)) = (
                            eval_e(obs, &st.params, &st.before, &plain),
                            eval_e(obs, &st.params, &st.after, &plain),
                            eval_e(obs2, &st.params, &st.before, &plain),
                            eval_e(obs2, &st.params, &st.after, &plain),
                        ) else {
                            ok2 = false;
                            break;
                        };
                        let delta = (vb as i64) - (va as i64);
                        let inner_ok = if st.must_lower { v2b < v2a } else { v2b <= v2a };
                        if st.must_lower && inner_ok && delta >= 0 {
                            helped2 = true;
                        }
                        let outer_ml = !inner_ok;
                        let key = (idx_of[&fm], idx_of[&tm], outer_ml);
                        lex_map
                            .entry(key)
                            .and_modify(|d| {
                                if delta > *d {
                                    *d = delta;
                                }
                            })
                            .or_insert(delta);
                    }
                    if !ok2 || !helped2 {
                        continue;
                    }
                    let ltrans: Vec<(usize, usize, i64, bool)> = lex_map
                        .into_iter()
                        .map(|((u, v, ml), d)| (u, v, d, ml))
                        .collect();
                    if let Some((q, phi)) = synthesize_amortized_potential(k_modes, &ltrans, 8) {
                        let scaled = if q == 1 { obs.clone() } else { E::mul(q, obs.clone()) };
                        let outer = simp_e_const(&E::add(scaled, lift_phi(&phi)));
                        cands.push(vec![outer, obs2.clone()]);
                    }
                }

                // Extract abstract negative-energy adversary cycle for spurious-cycle CEGAR.
                let esol = solve_energy_game(&WeightedGame {
                    num_vertices: k_modes,
                    owner: vec![Player::Odd; k_modes],
                    edges: trans
                        .iter()
                        .map(|&(u, v, d, ml)| WeightedEdge {
                            from: u,
                            to: v,
                            weight: 2 * (-d) - if ml { 1 } else { 0 },
                        })
                        .collect(),
                });
                if let Some(ref neg) = esol.negative_cycle {
                    if !neg.vertices.is_empty() {
                        let sc = (neg_cnt * 1000) / ml_cnt.max(1) - (ast_size_e(obs) as i64) * 10;
                        if best_obs_cycle.as_ref().is_none_or(|(_, _, bsc)| sc > *bsc) {
                            let cm: Vec<u64> = neg.vertices.iter().map(|&v| masks[v]).collect();
                            best_obs_cycle = Some((obs.clone(), cm, sc));
                        }
                    }
                }
            }
        }
        if let Some(ref pr) = pure_pred_parity {
            for obs in &observables[..observables.len().min(6)] {
                let mut hybrid = pr.clone();
                hybrid.push(obs.clone());
                cands.push(hybrid);
            }
        }

        let mut learned_wit = false;
        let mut last_wit: Option<LiveSampleStep> = None;
        for rank in cands {
            if opts.budget.exhausted() {
                break;
            }
            let key = serde_json::to_string(&rank).unwrap_or_default();
            if !tried.insert(key) {
                continue;
            }
            best_rank = Some(rank.clone());
            let lv = make_lv(rank.clone(), levels.clone());
            let v = prove_liveness(m, laws, &lv, opts);
            if v.proven && v.checked {
                return (v, Some(rank));
            }
            if let Some(ref w) = v.witness {
                let mut ps = Env::new();
                for p in &plain.params {
                    ps.insert(p.clone(), w.get(p).copied().unwrap_or(0).max(0) as u64);
                }
                let mut st = State::default();
                for s in plain.state.keys() {
                    st.scalars
                        .insert(s.clone(), w.get(s).copied().unwrap_or(0).max(0) as u64);
                }
                let mut req = Request::default();
                for inp in &plain.inputs {
                    req.scalars
                        .insert(inp.clone(), w.get(inp).copied().unwrap_or(0).max(0) as u64);
                }
                if is_pending_m(from, to, &ps, &st, &plain)
                    && matches!(allowed(&plain, &ps, &st, &req), Ok(true))
                {
                    if let Ok((next, _)) = step_state(&plain, &ps, &st, &req) {
                        if is_pending_m(from, to, &ps, &next, &plain) {
                            let is_help = v
                                .goal
                                .as_deref()
                                .is_some_and(|g| g.contains("helpful request"));
                            let rec = LiveSampleStep {
                                params: ps,
                                before: st,
                                after: next,
                                req,
                                must_lower: is_help,
                            };
                            last_wit = Some(rec.clone());
                            steps.push(rec);
                            learned_wit = true;
                        }
                    }
                }
            }
            last_verdict = v;
            if learned_wit {
                break;
            }
        }

        if cegar_round >= max_cegar_rounds || active_preds.len() >= max_preds {
            if !learned_wit {
                break;
            }
            continue;
        }

        // Spurious-cycle concrete replay + predicate refinement
        let mut conflict_pairs: Vec<((Env, State), (Env, State))> = Vec::new();
        let mut avoid_vars: Vec<String> = Vec::new();
        let state_key_m = |st: &State| -> Vec<u64> {
            state_vars
                .iter()
                .map(|n| st.scalars.get(n).copied().unwrap_or(0))
                .collect()
        };

        let replay_m_cycle = |cyc_masks: &[u64],
                              target_obs: Option<&E>,
                              conflicts: &mut Vec<((Env, State), (Env, State))>| {
            if cyc_masks.is_empty() {
                return;
            }
            let clen = cyc_masks.len();
            let mut edge_wits: HashMap<(u64, u64), Vec<usize>> = HashMap::new();
            for &(fm, tm, sidx) in &proj_steps {
                edge_wits.entry((fm, tm)).or_default().push(sidx);
            }
            if let Some(obs) = target_obs {
                for arr in edge_wits.values_mut() {
                    arr.sort_by(|&a, &b| {
                        let da = eval_e(obs, &steps[a].params, &steps[a].after, &plain)
                            .unwrap_or(0) as i64
                            - eval_e(obs, &steps[a].params, &steps[a].before, &plain).unwrap_or(0)
                                as i64;
                        let db = eval_e(obs, &steps[b].params, &steps[b].after, &plain)
                            .unwrap_or(0) as i64
                            - eval_e(obs, &steps[b].params, &steps[b].before, &plain).unwrap_or(0)
                                as i64;
                        db.cmp(&da)
                    });
                }
            }
            let first_wits = edge_wits
                .get(&(cyc_masks[0], cyc_masks[1 % clen]))
                .cloned()
                .unwrap_or_default();
            for &seed_idx in first_wits.iter().take(4) {
                let ps = steps[seed_idx].params.clone();
                let mut cur = steps[seed_idx].before.clone();
                let mut prev_slot: HashMap<usize, State> = HashMap::new();
                let mut stuck = false;
                for _lap in 0..10 {
                    if stuck {
                        break;
                    }
                    let lap_start_obs = target_obs
                        .and_then(|o| eval_e(o, &ps, &cur, &plain).ok())
                        .map(|v| v as i64);
                    for j in 0..clen {
                        let fm = cyc_masks[j];
                        let tm = cyc_masks[(j + 1) % clen];
                        if let Some(prev) = prev_slot.get(&j) {
                            if state_key_m(prev) != state_key_m(&cur) {
                                conflicts.push(((ps.clone(), prev.clone()), (ps.clone(), cur.clone())));
                            }
                        }
                        prev_slot.insert(j, cur.clone());

                        let wits = edge_wits.get(&(fm, tm)).cloned().unwrap_or_default();
                        let mut cand_reqs: Vec<Request> =
                            wits.iter().take(6).map(|&i| steps[i].req.clone()).collect();
                        for (_, hreq) in &helpful_pairs {
                            let mut r = Request::default();
                            for inp in &plain.inputs {
                                r.scalars.insert(inp.clone(), 0);
                            }
                            let mut ok = true;
                            for (k_in, term) in hreq {
                                if let Ok(val) = eval_e(term, &ps, &cur, &plain) {
                                    r.scalars.insert(k_in.clone(), val);
                                } else {
                                    ok = false;
                                    break;
                                }
                            }
                            if ok {
                                cand_reqs.push(r);
                            }
                        }
                        let mut chosen: Option<(State, i64)> = None;
                        for req in &cand_reqs {
                            if !matches!(allowed(&plain, &ps, &cur, req), Ok(true)) {
                                continue;
                            }
                            let Ok((next, _)) = step_state(&plain, &ps, &cur, req) else {
                                continue;
                            };
                            if !is_pending_m(from, to, &ps, &next, &plain) {
                                continue;
                            }
                            if eval_mask(&active_preds, |p| eval_c(p, &ps, &next, &plain).ok())
                                != Some(tm)
                            {
                                continue;
                            }
                            let delta = target_obs
                                .map(|o| {
                                    eval_e(o, &ps, &next, &plain).unwrap_or(0) as i64
                                        - eval_e(o, &ps, &cur, &plain).unwrap_or(0) as i64
                                })
                                .unwrap_or(0);
                            if chosen.as_ref().is_none_or(|(_, bd)| delta > *bd) {
                                chosen = Some((next, delta));
                            }
                        }
                        if let Some((next, _)) = chosen {
                            cur = next;
                        } else {
                            for &wi in wits.iter().take(3) {
                                conflicts.push((
                                    (ps.clone(), cur.clone()),
                                    (steps[wi].params.clone(), steps[wi].before.clone()),
                                ));
                            }
                            stuck = true;
                            break;
                        }
                    }
                    if !stuck {
                        if let (Some(o), Some(s_obs)) = (target_obs, lap_start_obs) {
                            if let Ok(e_obs) = eval_e(o, &ps, &cur, &plain) {
                                if (e_obs as i64) < s_obs {
                                    for &wi in first_wits.iter().take(2) {
                                        conflicts.push((
                                            (ps.clone(), cur.clone()),
                                            (steps[wi].params.clone(), steps[wi].before.clone()),
                                        ));
                                    }
                                    break;
                                }
                            }
                        }
                    }
                }
            }
        };

        if let Some((ref obs, ref cm, _)) = best_obs_cycle {
            if let E::Var { name } = obs {
                avoid_vars.push(name.clone());
            }
            replay_m_cycle(cm, Some(obs), &mut conflict_pairs);
        }
        if conflict_pairs.is_empty() {
            if let Some(ref cm) = parity_adv_masks {
                replay_m_cycle(cm, None, &mut conflict_pairs);
            }
        }
        if let Some(ref lw) = last_wit {
            if let (Some(wm), Some(wt)) = (
                eval_mask(&active_preds, |p| eval_c(p, &lw.params, &lw.before, &plain).ok()),
                eval_mask(&active_preds, |p| eval_c(p, &lw.params, &lw.after, &plain).ok()),
            ) {
                for &(fm, tm, sidx) in &proj_steps {
                    if fm == wm && (tm != wt || steps[sidx].must_lower != lw.must_lower) {
                        conflict_pairs.push((
                            (lw.params.clone(), lw.before.clone()),
                            (steps[sidx].params.clone(), steps[sidx].before.clone()),
                        ));
                        if conflict_pairs.len() >= 6 {
                            break;
                        }
                    }
                }
            }
        }

        let all_m_states = collect_sample_m_states(&steps);
        if let Some(p_new) = refine_predicate(
            &active_preds,
            &pred_pool,
            &conflict_pairs,
            &all_m_states,
            &eval_pred_m,
            &val_var_m,
            &state_vars,
            &g_params,
            &g_vars,
            &avoid_vars,
        ) {
            active_preds.push(p_new);
            continue;
        }
        if !learned_wit {
            break;
        }
    }

    // Fallback: infer inductive helper invariants and re-verify best game rank.
    if let Some(ref rank) = best_rank {
        if !opts.budget.exhausted() {
            let inf_opts = InferOptions {
                prove_opts: opts.clone(),
                ..InferOptions::default()
            };
            let inf = infer_laws(m, laws, &inf_opts);
            if !inf.laws.is_empty() {
                let mut combined = laws.to_vec();
                combined.extend(inf.laws);
                let lv = make_lv(rank.clone(), levels);
                let v = prove_liveness(m, &combined, &lv, opts);
                if v.proven && v.checked {
                    return (v, Some(rank.clone()));
                }
                last_verdict = v;
            }
        }
    }

    (last_verdict, None)
}

/// Untrusted game-theoretic loop ranking synthesis (`q·obs + Φ(mode)` amortized potentials +
/// parity mode ranks), verified strictly via `gdp_wired_solver::prove_loop`.
pub fn synthesize_loop_rank_with_games(
    lp: &Loop,
    laws: &[Law],
    opts: &mut ProveOptions,
) -> Option<Vec<E>> {
    let mut pool_set: BTreeSet<u64> = [0, 1, 2, 3, 5, 8].into_iter().collect();
    for c in loop_constants(lp, laws) {
        if c <= 200 {
            pool_set.insert(c);
            if c > 0 {
                pool_set.insert(c - 1);
            }
            pool_set.insert(c + 1);
        }
    }
    let pool: Vec<u64> = pool_set.into_iter().collect();
    let mut rng = SeededRng::new(67);
    let mut edges: Vec<(Env, Env, Env, bool)> = Vec::new();
    let mut reached_starts: Vec<Env> = Vec::new();

    let draw_valid_params_l = |rng: &mut SeededRng| -> Option<Env> {
        for _ in 0..16 {
            let mut params = Env::new();
            for p in &lp.params {
                params.insert(p.clone(), pool[rng.next_below(pool.len() as u64) as usize]);
            }
            if let Some(pre) = &lp.pre {
                if !matches!(eval_loop_c(pre, &params), Ok(true)) {
                    continue;
                }
            }
            return Some(params);
        }
        None
    };

    for _ in 0..48 {
        let Some(params) = draw_valid_params_l(&mut rng) else {
            continue;
        };
        let Some(mut env) = init_loop_env(lp, &params) else {
            continue;
        };
        if matches!(eval_loop_c(&lp.cond, &env), Ok(true)) && reached_starts.len() < 40 {
            reached_starts.push(env.clone());
        }
        for _ in 0..30 {
            if edges.len() >= 240 {
                break;
            }
            let mut inps = Env::new();
            for inp in &lp.inputs {
                inps.insert(inp.clone(), pool[rng.next_below(pool.len() as u64) as usize]);
            }
            let Some(next) = step_loop_env(lp, &env, &inps) else {
                break;
            };
            let exits = !matches!(eval_loop_c(&lp.cond, &next), Ok(true));
            edges.push((env.clone(), next.clone(), inps, exits));
            if exits {
                break;
            }
            env = next;
        }
    }
    for _ in 0..240 {
        if edges.len() >= 360 {
            break;
        }
        let Some(mut env) = draw_valid_params_l(&mut rng) else {
            continue;
        };
        for s in lp.state.keys() {
            env.insert(s.clone(), pool[rng.next_below(pool.len() as u64) as usize]);
        }
        if !laws
            .iter()
            .all(|l| matches!(eval_loop_c(&l.holds, &env), Ok(true)))
        {
            continue;
        }
        let mut inps = Env::new();
        for inp in &lp.inputs {
            inps.insert(inp.clone(), pool[rng.next_below(pool.len() as u64) as usize]);
        }
        if let Some(next) = step_loop_env(lp, &env, &inps) {
            let exits = !matches!(eval_loop_c(&lp.cond, &next), Ok(true));
            edges.push((env, next, inps, exits));
        }
    }

    if edges.is_empty() {
        return None;
    }

    let state_vars: Vec<String> = lp.state.keys().cloned().collect();
    let mut observables: Vec<E> = Vec::new();
    let mut obs_seen = HashSet::new();
    let mut push_obs = |e: E| {
        let e = simp_e_const(&e);
        if matches!(e, E::Const { .. }) || !is_plain_e(&e) || mentions_any_e(&e, &lp.inputs) {
            return;
        }
        if let Ok(k) = serde_json::to_string(&e) {
            if obs_seen.insert(k) {
                observables.push(e);
            }
        }
    };
    for s in &state_vars {
        push_obs(E::var(s.clone()));
        for p in &lp.params {
            push_obs(E::sub(E::var(p.clone()), E::var(s.clone())));
            push_obs(E::sub(E::add(E::var(p.clone()), E::konst(1)), E::var(s.clone())));
        }
    }
    let mut comps = Vec::new();
    comparisons_in_c(&lp.cond, &mut comps);
    if let Some(ass) = &lp.assume {
        comparisons_in_c(ass, &mut comps);
    }
    for e in lp.body.values() {
        comparisons_in_e(e, &mut comps);
    }
    for (a, b) in comps {
        if !mentions_any_e(&a, &lp.inputs) && !mentions_any_e(&b, &lp.inputs) {
            push_obs(E::sub(b.clone(), a.clone()));
            push_obs(E::sub(a.clone(), b.clone()));
            push_obs(E::sub(E::add(b, E::konst(1)), a));
        }
    }
    for i in 0..state_vars.len().min(5) {
        for j in (i + 1)..state_vars.len().min(5) {
            push_obs(E::add(
                E::var(state_vars[i].clone()),
                E::var(state_vars[j].clone()),
            ));
        }
    }
    for i in 0..state_vars.len().min(4) {
        for j in (i + 1)..state_vars.len().min(4) {
            let xi = E::var(state_vars[i].clone());
            let xj = E::var(state_vars[j].clone());
            push_obs(E::add(E::mul(2, xi.clone()), xj.clone()));
            push_obs(E::add(xi.clone(), E::mul(2, xj.clone())));
            push_obs(E::add(E::mul(3, xi.clone()), xj.clone()));
            push_obs(E::add(xi, E::mul(3, xj)));
        }
    }

    let mut tried: HashSet<String> = HashSet::new();
    let mut best_rank: Option<Vec<E>> = None;

    for _round in 0..4 {
        if opts.budget.exhausted() {
            break;
        }
        let mut learned = false;
        for mv in &state_vars {
            let m_vals_set: BTreeSet<u64> = edges
                .iter()
                .flat_map(|(s, t, _, _)| [s.get(mv).copied().unwrap_or(0), t.get(mv).copied().unwrap_or(0)])
                .collect();
            if m_vals_set.len() < 2 || m_vals_set.len() > 24 {
                continue;
            }
            let m_vals: Vec<u64> = m_vals_set.into_iter().collect();
            let idx_of: HashMap<u64, usize> =
                m_vals.iter().enumerate().map(|(i, &v)| (v, i)).collect();
            let k_modes = m_vals.len();
            let mode_expr = E::var(mv.clone());

            let mut cands: Vec<Vec<E>> = Vec::new();

            // 1. Parity mode rank
            let mut p_edges = vec![ParityEdge { from: k_modes, to: k_modes }];
            let mut seen_pe = HashSet::new();
            for (s, t, _, exits) in &edges {
                let u = idx_of[&s[mv]];
                let v = if *exits { k_modes } else { idx_of[&t[mv]] };
                if seen_pe.insert((u, v)) {
                    p_edges.push(ParityEdge { from: u, to: v });
                }
            }
            let psol = solve_parity_game(&ParityGame {
                num_vertices: k_modes + 1,
                owner: (0..=k_modes)
                    .map(|i| if i == k_modes { Player::Even } else { Player::Odd })
                    .collect(),
                priority: (0..=k_modes).map(|i| if i == k_modes { 2 } else { 1 }).collect(),
                edges: p_edges,
            });
            if (0..k_modes).all(|u| psol.winners[u] == Player::Even) {
                let dim = psol.lex_ranks_even.get(&0).map(|v| v.len()).unwrap_or(1);
                let rank: Vec<E> = (0..dim)
                    .map(|d| {
                        let entries: Vec<(u64, u64)> = m_vals
                            .iter()
                            .enumerate()
                            .map(|(u, &mval)| (mval, psol.lex_ranks_even[&u][d]))
                            .collect();
                        build_mode_table_e(&mode_expr, &entries)
                    })
                    .collect();
                cands.push(rank);
            }

            // 2. Amortized mean-payoff / energy potential `q·obs + Φ(mode)`
            for obs in &observables {
                if obs == &mode_expr {
                    continue;
                }
                let mut edge_map: HashMap<(usize, usize), i64> = HashMap::new();
                let mut ok = true;
                for (s, t, _, exits) in &edges {
                    if *exits {
                        continue;
                    }
                    let (Ok(va), Ok(vb)) = (eval_loop_e(obs, s), eval_loop_e(obs, t)) else {
                        ok = false;
                        break;
                    };
                    let delta = (vb as i64) - (va as i64);
                    let key = (idx_of[&s[mv]], idx_of[&t[mv]]);
                    edge_map
                        .entry(key)
                        .and_modify(|d| {
                            if delta > *d {
                                *d = delta;
                            }
                        })
                        .or_insert(delta);
                }
                if !ok || edge_map.is_empty() {
                    continue;
                }
                let trans: Vec<(usize, usize, i64, bool)> = edge_map
                    .into_iter()
                    .map(|((u, v), d)| (u, v, d, true))
                    .collect();
                if let Some((q, phi)) = synthesize_amortized_potential(k_modes, &trans, 10) {
                    let entries: Vec<(u64, u64)> = m_vals
                        .iter()
                        .enumerate()
                        .map(|(u, &mval)| (mval, phi[u]))
                        .collect();
                    let mode_phi = build_mode_table_e(&mode_expr, &entries);
                    let scaled = if q == 1 {
                        obs.clone()
                    } else {
                        E::mul(q, obs.clone())
                    };
                    cands.push(vec![simp_e_const(&E::add(scaled, mode_phi))]);
                }
            }

            for rank in cands {
                let key = serde_json::to_string(&rank).unwrap_or_default();
                if !tried.insert(key) {
                    continue;
                }
                if best_rank.is_none() {
                    best_rank = Some(rank.clone());
                }
                let v = prove_loop(lp, laws, &rank, opts);
                if v.proven && v.checked {
                    return Some(rank);
                }
                if let Some(ref w) = v.witness {
                    let mut st = Env::new();
                    for p in &lp.params {
                        st.insert(p.clone(), w.get(p).copied().unwrap_or(0).max(0) as u64);
                    }
                    for s in &state_vars {
                        st.insert(s.clone(), w.get(s).copied().unwrap_or(0).max(0) as u64);
                    }
                    let mut inps = Env::new();
                    for inp in &lp.inputs {
                        inps.insert(inp.clone(), w.get(inp).copied().unwrap_or(0).max(0) as u64);
                    }
                    if let Some(next) = step_loop_env(lp, &st, &inps) {
                        let exits = !matches!(eval_loop_c(&lp.cond, &next), Ok(true));
                        edges.push((st, next, inps, exits));
                        learned = true;
                        break;
                    }
                }
            }
            if learned {
                break;
            }
        }
        if !learned {
            break;
        }
    }

    // --- Predicate-Abstracted Finite Mode Game + Spurious-Cycle CEGAR Refinement (Loop) ---
    let pred_pool = mine_predicates_loop(lp, laws);
    let state_set: HashSet<String> = state_vars.iter().cloned().collect();
    let param_set: HashSet<String> = lp.params.iter().cloned().collect();
    let mut g_vars: HashSet<String> = HashSet::new();
    let mut g_params_set: HashSet<String> = HashSet::new();
    for e in lp.body.values() {
        guard_vars_in_e(e, &state_set, &mut g_vars);
        guard_vars_in_e(e, &param_set, &mut g_params_set);
    }
    guard_vars_in_c(&lp.cond, &param_set, &mut g_params_set);
    let g_params: Vec<String> = lp
        .params
        .iter()
        .filter(|p| g_params_set.contains(*p))
        .cloned()
        .collect();
    let eval_pred_l = |p: &C, s: &Env| -> Option<bool> { eval_loop_c(p, s).ok() };
    let val_var_l = |name: &str, s: &Env| -> Option<u64> { s.get(name).copied() };
    let collect_loop_states = |cur_edges: &[(Env, Env, Env, bool)]| -> Vec<Env> {
        let mut out = Vec::new();
        for (s, t, _, exits) in cur_edges {
            out.push(s.clone());
            if !*exits && out.len() < 180 {
                out.push(t.clone());
            }
        }
        out
    };
    let max_preds = 7usize;
    let max_cegar_rounds = 6usize;
    let mut active_preds = select_initial_predicates(
        &pred_pool,
        &collect_loop_states(&edges),
        &eval_pred_l,
        4.min(max_preds),
        &[],
    );

    for cegar_round in 0..=max_cegar_rounds {
        if opts.budget.exhausted() {
            break;
        }
        if active_preds.is_empty() && !pred_pool.is_empty() {
            active_preds.push(pred_pool[0].clone());
        }
        let mut mask_set: BTreeSet<u64> = BTreeSet::new();
        let mut proj_edges: Vec<(u64, Option<u64>, usize)> = Vec::new();
        let mut proj_ok = true;
        for (idx, (s, t, _, exits)) in edges.iter().enumerate() {
            let Some(a) = eval_mask(&active_preds, |p| eval_loop_c(p, s).ok()) else {
                proj_ok = false;
                break;
            };
            mask_set.insert(a);
            if *exits {
                proj_edges.push((a, None, idx));
            } else {
                let Some(b) = eval_mask(&active_preds, |p| eval_loop_c(p, t).ok()) else {
                    proj_ok = false;
                    break;
                };
                mask_set.insert(b);
                proj_edges.push((a, Some(b), idx));
            }
        }
        if !proj_ok || mask_set.is_empty() || mask_set.len() > 48 {
            break;
        }

        let masks: Vec<u64> = mask_set.into_iter().collect();
        let idx_of: HashMap<u64, usize> = masks.iter().enumerate().map(|(i, &m)| (m, i)).collect();
        let k_modes = masks.len();
        let lift_phi = |vals: &[u64]| -> E {
            let entries: Vec<(u64, u64)> = masks
                .iter()
                .enumerate()
                .map(|(u, &mk)| (mk, vals.get(u).copied().unwrap_or(0)))
                .collect();
            build_predicate_tree_e(&active_preds, &entries)
        };

        let mut cands: Vec<Vec<E>> = Vec::new();
        let mut parity_adv_masks: Option<Vec<u64>> = None;

        // 1. Abstract Parity Game
        let mut p_edges = vec![ParityEdge { from: k_modes, to: k_modes }];
        let mut seen_pe = HashSet::new();
        for &(fm, tm_opt, _) in &proj_edges {
            let u = idx_of[&fm];
            let v = match tm_opt {
                None => k_modes,
                Some(tm) => idx_of[&tm],
            };
            if seen_pe.insert((u, v)) {
                p_edges.push(ParityEdge { from: u, to: v });
            }
        }
        let psol = solve_parity_game(&ParityGame {
            num_vertices: k_modes + 1,
            owner: (0..=k_modes)
                .map(|i| if i == k_modes { Player::Even } else { Player::Odd })
                .collect(),
            priority: (0..=k_modes).map(|i| if i == k_modes { 2 } else { 1 }).collect(),
            edges: p_edges,
        });
        if (0..k_modes).all(|u| psol.winners[u] == Player::Even) {
            let dim = psol.lex_ranks_even.get(&0).map(|v| v.len()).unwrap_or(1);
            let rank: Vec<E> = (0..dim)
                .map(|d| {
                    let vals: Vec<u64> = (0..k_modes).map(|u| psol.lex_ranks_even[&u][d]).collect();
                    lift_phi(&vals)
                })
                .collect();
            cands.push(rank);
        } else if let Some(ref cyc) = psol.adversary_cycle {
            let cm: Vec<u64> = cyc
                .cycle
                .iter()
                .filter(|&&v| v < k_modes)
                .map(|&v| masks[v])
                .collect();
            if !cm.is_empty() {
                parity_adv_masks = Some(cm);
            }
        }

        // 2. Abstract Mean-Payoff / Energy Amortized Potential + Lexicographic Secondary Observable
        let staying: Vec<(u64, u64, usize)> = proj_edges
            .iter()
            .filter_map(|&(fm, tm_opt, idx)| tm_opt.map(|tm| (fm, tm, idx)))
            .collect();
        let mut best_obs_cycle: Option<(E, Vec<u64>, i64)> = None;
        let sec_obs_len = observables.len().min(8);

        for obs in &observables {
            let mut edge_map: HashMap<(usize, usize), i64> = HashMap::new();
            let mut ok = true;
            let mut neg_cnt = 0i64;
            for &(fm, tm, eidx) in &staying {
                let (s, t, _, _) = &edges[eidx];
                let (Ok(va), Ok(vb)) = (eval_loop_e(obs, s), eval_loop_e(obs, t)) else {
                    ok = false;
                    break;
                };
                let delta = (vb as i64) - (va as i64);
                if delta < 0 {
                    neg_cnt += 1;
                }
                let key = (idx_of[&fm], idx_of[&tm]);
                edge_map
                    .entry(key)
                    .and_modify(|d| {
                        if delta > *d {
                            *d = delta;
                        }
                    })
                    .or_insert(delta);
            }
            if !ok || edge_map.is_empty() {
                continue;
            }
            let trans: Vec<(usize, usize, i64, bool)> = edge_map
                .into_iter()
                .map(|((u, v), d)| (u, v, d, true))
                .collect();
            if let Some((q, phi)) = synthesize_amortized_potential(k_modes, &trans, 10) {
                let scaled = if q == 1 { obs.clone() } else { E::mul(q, obs.clone()) };
                cands.push(vec![simp_e_const(&E::add(scaled, lift_phi(&phi)))]);
            } else if neg_cnt > 0 {
                for obs2 in &observables[..sec_obs_len] {
                    if obs2 == obs {
                        continue;
                    }
                    let mut lex_map: HashMap<(usize, usize, bool), i64> = HashMap::new();
                    let mut ok2 = true;
                    let mut helped2 = false;
                    for &(fm, tm, eidx) in &staying {
                        let (s, t, _, _) = &edges[eidx];
                        let (Ok(va), Ok(vb), Ok(v2a), Ok(v2b)) = (
                            eval_loop_e(obs, s),
                            eval_loop_e(obs, t),
                            eval_loop_e(obs2, s),
                            eval_loop_e(obs2, t),
                        ) else {
                            ok2 = false;
                            break;
                        };
                        let delta = (vb as i64) - (va as i64);
                        let inner_drops = v2b < v2a;
                        if inner_drops && delta >= 0 {
                            helped2 = true;
                        }
                        let outer_ml = !inner_drops;
                        let key = (idx_of[&fm], idx_of[&tm], outer_ml);
                        lex_map
                            .entry(key)
                            .and_modify(|d| {
                                if delta > *d {
                                    *d = delta;
                                }
                            })
                            .or_insert(delta);
                    }
                    if !ok2 || !helped2 {
                        continue;
                    }
                    let ltrans: Vec<(usize, usize, i64, bool)> = lex_map
                        .into_iter()
                        .map(|((u, v, ml), d)| (u, v, d, ml))
                        .collect();
                    if let Some((q, phi)) = synthesize_amortized_potential(k_modes, &ltrans, 8) {
                        let scaled = if q == 1 { obs.clone() } else { E::mul(q, obs.clone()) };
                        let outer = simp_e_const(&E::add(scaled, lift_phi(&phi)));
                        cands.push(vec![outer, obs2.clone()]);
                    }
                }

                let esol = solve_energy_game(&WeightedGame {
                    num_vertices: k_modes,
                    owner: vec![Player::Odd; k_modes],
                    edges: trans
                        .iter()
                        .map(|&(u, v, d, _)| WeightedEdge {
                            from: u,
                            to: v,
                            weight: 2 * (-d) - 1,
                        })
                        .collect(),
                });
                if let Some(ref neg) = esol.negative_cycle {
                    if !neg.vertices.is_empty() {
                        let sc = (neg_cnt * 1000) / (staying.len().max(1) as i64)
                            - (ast_size_e(obs) as i64) * 10;
                        if best_obs_cycle.as_ref().is_none_or(|(_, _, bsc)| sc > *bsc) {
                            let cm: Vec<u64> = neg.vertices.iter().map(|&v| masks[v]).collect();
                            best_obs_cycle = Some((obs.clone(), cm, sc));
                        }
                    }
                }
            }
        }

        let mut learned_wit = false;
        let mut last_wit: Option<(Env, Env, bool)> = None;
        for rank in cands {
            if opts.budget.exhausted() {
                break;
            }
            let key = serde_json::to_string(&rank).unwrap_or_default();
            if !tried.insert(key) {
                continue;
            }
            best_rank = Some(rank.clone());
            let v = prove_loop(lp, laws, &rank, opts);
            if v.proven && v.checked {
                return Some(rank);
            }
            if let Some(ref w) = v.witness {
                let mut st = Env::new();
                for p in &lp.params {
                    st.insert(p.clone(), w.get(p).copied().unwrap_or(0).max(0) as u64);
                }
                for s in &state_vars {
                    st.insert(s.clone(), w.get(s).copied().unwrap_or(0).max(0) as u64);
                }
                let mut inps = Env::new();
                for inp in &lp.inputs {
                    inps.insert(inp.clone(), w.get(inp).copied().unwrap_or(0).max(0) as u64);
                }
                if let Some(next) = step_loop_env(lp, &st, &inps) {
                    let exits = !matches!(eval_loop_c(&lp.cond, &next), Ok(true));
                    last_wit = Some((st.clone(), next.clone(), exits));
                    edges.push((st, next, inps, exits));
                    learned_wit = true;
                    break;
                }
            }
        }

        if cegar_round >= max_cegar_rounds || active_preds.len() >= max_preds {
            if !learned_wit {
                break;
            }
            continue;
        }

        let mut conflict_pairs: Vec<(Env, Env)> = Vec::new();
        let mut avoid_vars: Vec<String> = Vec::new();
        let env_key = |s: &Env| -> Vec<u64> {
            state_vars.iter().map(|n| s.get(n).copied().unwrap_or(0)).collect()
        };

        let replay_l_cycle = |cyc_masks: &[u64],
                              target_obs: Option<&E>,
                              conflicts: &mut Vec<(Env, Env)>| {
            if cyc_masks.is_empty() {
                return;
            }
            let clen = cyc_masks.len();
            let mut edge_wits: HashMap<(u64, u64), Vec<usize>> = HashMap::new();
            for &(fm, tm, eidx) in &staying {
                edge_wits.entry((fm, tm)).or_default().push(eidx);
            }
            if let Some(obs) = target_obs {
                for arr in edge_wits.values_mut() {
                    arr.sort_by(|&a, &b| {
                        let da = eval_loop_e(obs, &edges[a].1).unwrap_or(0) as i64
                            - eval_loop_e(obs, &edges[a].0).unwrap_or(0) as i64;
                        let db = eval_loop_e(obs, &edges[b].1).unwrap_or(0) as i64
                            - eval_loop_e(obs, &edges[b].0).unwrap_or(0) as i64;
                        db.cmp(&da)
                    });
                }
            }
            let first_wits = edge_wits
                .get(&(cyc_masks[0], cyc_masks[1 % clen]))
                .cloned()
                .unwrap_or_default();
            let mut seeds: Vec<Env> = first_wits
                .iter()
                .take(4)
                .map(|&i| edges[i].0.clone())
                .collect();
            for rs in &reached_starts {
                if eval_mask(&active_preds, |p| eval_loop_c(p, rs).ok()) == Some(cyc_masks[0]) {
                    seeds.push(rs.clone());
                    if seeds.len() >= 6 {
                        break;
                    }
                }
            }
            for seed in seeds {
                let mut cur = seed;
                let mut prev_slot: HashMap<usize, Env> = HashMap::new();
                let mut stuck = false;
                for _lap in 0..12 {
                    if stuck {
                        break;
                    }
                    let lap_start_obs = target_obs
                        .and_then(|o| eval_loop_e(o, &cur).ok())
                        .map(|v| v as i64);
                    for j in 0..clen {
                        let fm = cyc_masks[j];
                        let tm = cyc_masks[(j + 1) % clen];
                        if let Some(prev) = prev_slot.get(&j) {
                            if env_key(prev) != env_key(&cur) {
                                conflicts.push((prev.clone(), cur.clone()));
                            }
                        }
                        prev_slot.insert(j, cur.clone());

                        let wits = edge_wits.get(&(fm, tm)).cloned().unwrap_or_default();
                        let cand_inps: Vec<Env> = if wits.is_empty() {
                            let mut z = Env::new();
                            for x in &lp.inputs {
                                z.insert(x.clone(), 0);
                            }
                            vec![z]
                        } else {
                            wits.iter().take(6).map(|&i| edges[i].2.clone()).collect()
                        };
                        let mut chosen: Option<(Env, i64)> = None;
                        for inp in &cand_inps {
                            let Some(next) = step_loop_env(lp, &cur, inp) else {
                                continue;
                            };
                            if !matches!(eval_loop_c(&lp.cond, &next), Ok(true)) {
                                continue;
                            }
                            if eval_mask(&active_preds, |p| eval_loop_c(p, &next).ok()) != Some(tm) {
                                continue;
                            }
                            let delta = target_obs
                                .map(|o| {
                                    eval_loop_e(o, &next).unwrap_or(0) as i64
                                        - eval_loop_e(o, &cur).unwrap_or(0) as i64
                                })
                                .unwrap_or(0);
                            if chosen.as_ref().is_none_or(|(_, bd)| delta > *bd) {
                                chosen = Some((next, delta));
                            }
                        }
                        if let Some((next, _)) = chosen {
                            cur = next;
                        } else {
                            for &wi in wits.iter().take(3) {
                                conflicts.push((cur.clone(), edges[wi].0.clone()));
                            }
                            stuck = true;
                            break;
                        }
                    }
                    if !stuck {
                        if let (Some(o), Some(s_obs)) = (target_obs, lap_start_obs) {
                            if let Ok(e_obs) = eval_loop_e(o, &cur) {
                                if (e_obs as i64) < s_obs {
                                    for &wi in first_wits.iter().take(2) {
                                        conflicts.push((cur.clone(), edges[wi].0.clone()));
                                    }
                                    break;
                                }
                            }
                        }
                    }
                }
            }
        };

        if let Some((ref obs, ref cm, _)) = best_obs_cycle {
            if let E::Var { name } = obs {
                avoid_vars.push(name.clone());
            }
            replay_l_cycle(cm, Some(obs), &mut conflict_pairs);
        }
        if conflict_pairs.is_empty() {
            if let Some(ref cm) = parity_adv_masks {
                replay_l_cycle(cm, None, &mut conflict_pairs);
            }
        }
        if let Some((ref ws, ref wt, false)) = last_wit {
            if let (Some(wm), Some(wtm)) = (
                eval_mask(&active_preds, |p| eval_loop_c(p, ws).ok()),
                eval_mask(&active_preds, |p| eval_loop_c(p, wt).ok()),
            ) {
                for &(fm, tm, eidx) in &staying {
                    if fm == wm && tm != wtm {
                        conflict_pairs.push((ws.clone(), edges[eidx].0.clone()));
                        if conflict_pairs.len() >= 6 {
                            break;
                        }
                    }
                }
            }
        }

        let all_l_states = collect_loop_states(&edges);
        if let Some(p_new) = refine_predicate(
            &active_preds,
            &pred_pool,
            &conflict_pairs,
            &all_l_states,
            &eval_pred_l,
            &val_var_l,
            &state_vars,
            &g_params,
            &g_vars,
            &avoid_vars,
        ) {
            active_preds.push(p_new);
            continue;
        }
        if !learned_wit {
            break;
        }
    }

    // Fallback: infer inductive helper invariants on `loop_machine(lp)` and re-verify best rank.
    if let Some(ref rank) = best_rank {
        if !opts.budget.exhausted() {
            let lm = loop_machine(lp);
            let inf_opts = InferOptions {
                prove_opts: opts.clone(),
                ..InferOptions::default()
            };
            let inf = infer_laws(&lm, laws, &inf_opts);
            if !inf.laws.is_empty() {
                let mut combined = laws.to_vec();
                combined.extend(inf.laws);
                let v = prove_loop(lp, &combined, rank, opts);
                if v.proven && v.checked {
                    return Some(rank.clone());
                }
            }
        }
    }

    None
}

/// Extracts an adversary winning cycle via the parity game solver on bounded loop executions,
/// builds a closed recurrent set `Recur`, and verifies it strictly via `gdp_wired_kernel::check_recur`.
pub fn synthesize_loop_nonterm_with_games(lp: &Loop, opts: &mut ProveOptions) -> Option<Recur> {
    let mut rng = SeededRng::new(71);
    let state_vars: Vec<String> = lp.state.keys().cloned().collect();
    let kept: Vec<String> = lp.params.iter().chain(state_vars.iter()).cloned().collect();
    let key_of = |env: &Env| -> Vec<u64> {
        kept.iter()
            .map(|n| env.get(n).copied().unwrap_or(0))
            .collect()
    };
    let eq_cond = |env: &Env| -> C {
        let xs: Vec<C> = kept
            .iter()
            .map(|n| C::eq(E::var(n.clone()), E::konst(env.get(n).copied().unwrap_or(0))))
            .collect();
        if xs.is_empty() {
            kernel_true_c()
        } else {
            C::and(xs)
        }
    };

    let mut pool_set: BTreeSet<u64> = [0, 1, 2, 3, 5].into_iter().collect();
    for c in loop_constants(lp, &[]) {
        if c <= 200 {
            pool_set.insert(c);
            if c > 0 {
                pool_set.insert(c - 1);
            }
            pool_set.insert(c + 1);
        }
    }
    let const_pool: Vec<u64> = pool_set.into_iter().collect();

    for trial in 0..32 {
        if opts.budget.exhausted() {
            break;
        }
        let bound = if trial < 10 { 4u64 } else { 8u64 };
        let mut ps_opt: Option<Env> = None;
        for tries in 0..16 {
            let mut cand = Env::new();
            for p in &lp.params {
                let v = if trial < 3 && tries == 0 {
                    (trial + 1) as u64
                } else if tries % 3 == 0 {
                    const_pool[rng.next_below(const_pool.len() as u64) as usize]
                } else {
                    rng.next_below(bound + 1)
                };
                cand.insert(p.clone(), v);
            }
            if let Some(pre) = &lp.pre {
                if !matches!(eval_loop_c(pre, &cand), Ok(true)) {
                    continue;
                }
            }
            ps_opt = Some(cand);
            break;
        }
        let Some(ps) = ps_opt else {
            continue;
        };
        let Some(init_env) = init_loop_env(lp, &ps) else {
            continue;
        };
        if !matches!(eval_loop_c(&lp.cond, &init_env), Ok(true)) {
            continue;
        }

        let mut nodes: Vec<(Env, Vec<Env>, bool)> = vec![(init_env.clone(), Vec::new(), true)];
        let mut key_map: HashMap<Vec<u64>, usize> = HashMap::new();
        key_map.insert(key_of(&init_env), 0);
        let mut edge_list: Vec<(usize, usize, Env)> = Vec::new();
        let max_nodes = 96usize;

        let mut cursor = 0usize;
        while cursor < nodes.len() && nodes.len() < max_nodes {
            let (cur_env, cur_stem, inside) = nodes[cursor].clone();
            cursor += 1;
            if !inside {
                continue;
            }
            let mut tried_in = HashSet::new();
            for k in 0..8 {
                let mut inp = Env::new();
                for x in &lp.inputs {
                    let val = if k < 3 {
                        k as u64
                    } else {
                        rng.next_below(bound + 1)
                    };
                    inp.insert(x.clone(), val);
                }
                let ik: Vec<u64> = lp.inputs.iter().map(|x| inp[x]).collect();
                if !tried_in.insert(ik) {
                    continue;
                }
                let Some(next) = step_loop_env(lp, &cur_env, &inp) else {
                    continue;
                };
                let nk = key_of(&next);
                let to_id = if let Some(&id) = key_map.get(&nk) {
                    id
                } else {
                    if nodes.len() >= max_nodes {
                        continue;
                    }
                    let id = nodes.len();
                    key_map.insert(nk, id);
                    let mut st_stem = cur_stem.clone();
                    st_stem.push(inp.clone());
                    let next_in = matches!(eval_loop_c(&lp.cond, &next), Ok(true));
                    nodes.push((next, st_stem, next_in));
                    id
                };
                edge_list.push((cursor - 1, to_id, inp));
            }
        }

        let n_nodes = nodes.len();
        let mut p_edges: Vec<ParityEdge> = Vec::new();
        let mut edge_by_pair: HashMap<(usize, usize), Env> = HashMap::new();
        for (u, v, inp) in edge_list {
            p_edges.push(ParityEdge { from: u, to: v });
            edge_by_pair.entry((u, v)).or_insert(inp);
        }
        for (i, (_, _, inside)) in nodes.iter().enumerate() {
            if !*inside {
                p_edges.push(ParityEdge { from: i, to: i });
            }
        }

        let sol = solve_parity_game(&ParityGame {
            num_vertices: n_nodes,
            owner: nodes
                .iter()
                .map(|(_, _, inside)| if *inside { Player::Odd } else { Player::Even })
                .collect(),
            priority: nodes
                .iter()
                .map(|(_, _, inside)| if *inside { 1 } else { 2 })
                .collect(),
            edges: p_edges,
        });
        let Some(ref cyc) = sol.adversary_cycle else {
            continue;
        };
        if cyc.cycle.is_empty() {
            continue;
        }
        let mut cyc_inps = Vec::new();
        let mut ok = true;
        for j in 0..cyc.cycle.len() {
            let u = cyc.cycle[j];
            let v = cyc.cycle[(j + 1) % cyc.cycle.len()];
            if let Some(inp) = edge_by_pair.get(&(u, v)) {
                cyc_inps.push(inp.clone());
            } else {
                ok = false;
                break;
            }
        }
        if !ok {
            continue;
        }
        let cyc_states: Vec<Env> = cyc.cycle.iter().map(|&id| nodes[id].0.clone()).collect();
        let entry_stem = &nodes[cyc.cycle[0]].1;

        let set = simp_c_const(&if cyc_states.len() == 1 {
            eq_cond(&cyc_states[0])
        } else {
            C::or(cyc_states.iter().map(eq_cond).collect())
        });
        let mut wit: IndexMap<String, E> = IndexMap::new();
        for inp_name in &lp.inputs {
            let mut expr = E::konst(
                cyc_inps
                    .last()
                    .and_then(|m| m.get(inp_name))
                    .copied()
                    .unwrap_or(0),
            );
            for (st, inp) in cyc_states[..cyc_states.len() - 1]
                .iter()
                .zip(cyc_inps[..cyc_inps.len() - 1].iter())
                .rev()
            {
                expr = E::ite(eq_cond(st), E::konst(inp.get(inp_name).copied().unwrap_or(0)), expr);
            }
            wit.insert(inp_name.clone(), simp_e_const(&expr));
        }

        let goal = recur_goal(lp, &set, &wit);
        if let ProveOutcome::Proved { tree } = grow(&goal, opts) {
            let start: IndexMap<String, u64> = lp
                .params
                .iter()
                .map(|p| (p.clone(), ps.get(p).copied().unwrap_or(0)))
                .collect();
            let stem: Vec<IndexMap<String, u64>> = entry_stem
                .iter()
                .map(|inp| {
                    lp.inputs
                        .iter()
                        .map(|n| (n.clone(), inp.get(n).copied().unwrap_or(0)))
                        .collect()
                })
                .collect();
            let recur = Recur {
                start,
                stem,
                set,
                wit,
                tree,
            };
            if check_recur(lp, &recur) {
                return Some(recur);
            }
        }
    }
    None
}

#[derive(Clone, Debug)]
pub struct EnergyCounterexample {
    pub params: Env,
    pub trace: Vec<Request>,
    pub final_resource: u64,
    pub cycle_mean: BigRat,
}

#[derive(Clone, Debug)]
pub struct EnergyInvariantVerdict {
    pub proven: bool,
    pub checked: bool,
    pub law: Option<Law>,
    pub helper_laws: Vec<Law>,
    pub min_credits: BTreeMap<u64, BigInt>,
    pub predicates: Vec<C>,
    pub cegar_rounds: usize,
    pub energy_solution: Option<EnergySolution>,
    pub counterexample: Option<EnergyCounterexample>,
    pub why: Option<String>,
}

/// Predicate-abstracted Energy Game inductive invariant synthesizer with spurious-cycle CEGAR
/// refinement for machines WITHOUT an explicit discrete `mode` variable.
pub fn synthesize_energy_invariant_predicates(
    m: &Machine,
    laws: &[Law],
    resource: &E,
    opts: &mut ProveOptions,
) -> EnergyInvariantVerdict {
    let mut rng = SeededRng::new(89);
    let mut pool_set: BTreeSet<u64> = [0, 1, 2, 3, 5].into_iter().collect();
    for c in machine_constants(m, laws) {
        if c <= 200 {
            pool_set.insert(c);
            if c > 0 {
                pool_set.insert(c - 1);
            }
            pool_set.insert(c + 1);
        }
    }
    let const_pool: Vec<u64> = pool_set.into_iter().collect();
    let state_vars: Vec<String> = m.state.keys().cloned().collect();
    let mut res_var_set = BTreeSet::new();
    collect_vars_e(resource, &mut res_var_set);
    let res_vars: Vec<String> = res_var_set
        .into_iter()
        .filter(|v| m.state.contains_key(v))
        .collect();
    let non_res_key = |st: &State| -> Vec<u64> {
        state_vars
            .iter()
            .filter(|v| !res_vars.contains(*v))
            .map(|v| st.scalars.get(v).copied().unwrap_or(0))
            .collect()
    };
    let bump_resource = |st: &State, extra: u64| -> State {
        let mut out = st.clone();
        for rv in &res_vars {
            let cur = out.scalars.get(rv).copied().unwrap_or(0);
            out.scalars.insert(rv.clone(), cur.saturating_add(extra));
        }
        out
    };

    let draw_valid_params = |rng: &mut SeededRng, bound: u64| -> Option<Env> {
        for tries in 0..16 {
            let mut ps = Env::new();
            for p in &m.params {
                let v = if tries % 3 == 0 {
                    const_pool[rng.next_below(const_pool.len() as u64) as usize]
                } else {
                    rng.next_below(bound + 1)
                };
                ps.insert(p.clone(), v);
            }
            if let Some(pre) = &m.pre {
                if !matches!(eval_c(pre, &ps, &State::default(), m), Ok(true)) {
                    continue;
                }
            }
            return Some(ps);
        }
        None
    };

    #[derive(Clone)]
    struct EStep {
        ps: Env,
        s: State,
        t: State,
        req: Request,
        delta: i64,
    }

    let mut raw_steps: Vec<EStep> = Vec::new();
    let mut reached_starts: Vec<(Env, State)> = Vec::new();
    let mut reached_nodes: Vec<(Env, State, Vec<Request>)> = Vec::new();

    let probe_from = |ps: &Env,
                      st: &State,
                      bound: u64,
                      rng: &mut SeededRng,
                      raw_steps: &mut Vec<EStep>|
     -> Option<(State, Request)> {
        let Ok(r0) = eval_e(resource, ps, st, m) else {
            return None;
        };
        let mut first: Option<(State, Request)> = None;
        let mut seen_req: HashSet<Vec<u64>> = HashSet::new();
        for k in 0..10 {
            let mut req = Request::default();
            let mut rk = Vec::with_capacity(m.inputs.len());
            for inp in &m.inputs {
                let v = match k {
                    0 => 0,
                    1 => 1,
                    2..=4 => const_pool[rng.next_below(const_pool.len() as u64) as usize],
                    _ => rng.next_below(bound + 1),
                };
                req.scalars.insert(inp.clone(), v);
                rk.push(v);
            }
            if !seen_req.insert(rk) {
                continue;
            }
            if !matches!(allowed(m, ps, st, &req), Ok(true)) {
                continue;
            }
            let Ok((next, _)) = step_state(m, ps, st, &req) else {
                continue;
            };
            let Ok(r1) = eval_e(resource, ps, &next, m) else {
                continue;
            };
            raw_steps.push(EStep {
                ps: ps.clone(),
                s: st.clone(),
                t: next.clone(),
                req: req.clone(),
                delta: (r1 as i64) - (r0 as i64),
            });
            if first.is_none() {
                first = Some((next, req));
            }
        }
        first
    };

    for &bound in &[3u64, 6, 12] {
        for _ in 0..25 {
            if raw_steps.len() >= 1800 {
                break;
            }
            let Some(ps) = draw_valid_params(&mut rng, bound) else {
                continue;
            };
            let Ok(mut st) = init_state(m, &ps) else {
                continue;
            };
            if reached_starts.len() < 24 {
                reached_starts.push((ps.clone(), st.clone()));
            }
            let mut stem: Vec<Request> = Vec::new();
            for _ in 0..25 {
                if reached_nodes.len() < 160 {
                    reached_nodes.push((ps.clone(), st.clone(), stem.clone()));
                }
                let high = bump_resource(&st, 50);
                let high_ok = laws
                    .iter()
                    .all(|l| matches!(eval_law(l, &ps, &high, m), Ok(true)));
                if high_ok {
                    probe_from(&ps, &high, bound, &mut rng, &mut raw_steps);
                }
                if let Some((next, req)) = probe_from(&ps, &st, bound, &mut rng, &mut raw_steps) {
                    stem.push(req);
                    st = next;
                } else {
                    break;
                }
            }
        }
    }

    if raw_steps.is_empty() {
        return EnergyInvariantVerdict {
            proven: false,
            checked: false,
            law: None,
            helper_laws: Vec::new(),
            min_credits: BTreeMap::new(),
            predicates: Vec::new(),
            cegar_rounds: 0,
            energy_solution: None,
            counterexample: None,
            why: Some("energy-synth(pred): no transitions observed".into()),
        };
    }

    let state_set: HashSet<String> = state_vars.iter().cloned().collect();
    let param_set: HashSet<String> = m.params.iter().cloned().collect();
    let mut g_vars: HashSet<String> = HashSet::new();
    let mut g_params_set: HashSet<String> = HashSet::new();
    let flag_map = inline_flag_map(m);
    let flag_sub = Subst {
        vars: IndexMap::new(),
        maps: IndexMap::new(),
        flags: flag_map.clone(),
    };
    for cond in flag_map.values() {
        guard_vars_in_c(cond, &state_set, &mut g_vars);
        guard_vars_in_c(cond, &param_set, &mut g_params_set);
    }
    if let Some(st_map) = &m.step.state {
        for e in st_map.values() {
            let inlined = subst_e(e, &flag_sub);
            guard_vars_in_e(&inlined, &state_set, &mut g_vars);
            guard_vars_in_e(&inlined, &param_set, &mut g_params_set);
        }
    }
    let g_params: Vec<String> = m
        .params
        .iter()
        .filter(|p| g_params_set.contains(*p))
        .cloned()
        .collect();
    let non_guard_res: Vec<String> = res_vars
        .iter()
        .filter(|rv| !g_vars.contains(*rv))
        .cloned()
        .collect();
    let pred_pool: Vec<C> = mine_predicates_machine(m, laws, None, None, None)
        .into_iter()
        .filter(|p| non_guard_res.is_empty() || !mentions_any_c(p, &non_guard_res))
        .collect();

    let eval_pred_m = |p: &C, s: &(Env, State)| -> Option<bool> { eval_c(p, &s.0, &s.1, m).ok() };
    let val_var_m = |name: &str, s: &(Env, State)| -> Option<u64> {
        s.0.get(name).or_else(|| s.1.scalars.get(name)).copied()
    };
    let collect_sample_states = |steps: &[EStep]| -> Vec<(Env, State)> {
        let mut out = Vec::new();
        for s in steps {
            out.push((s.ps.clone(), s.s.clone()));
            if out.len() < 200 {
                out.push((s.ps.clone(), s.t.clone()));
            }
            if out.len() >= 200 {
                break;
            }
        }
        out
    };

    let max_preds = 7usize;
    let max_cegar_rounds = 6usize;
    let mut active_preds = select_initial_predicates(
        &pred_pool,
        &collect_sample_states(&raw_steps),
        &eval_pred_m,
        4.min(max_preds),
        &res_vars,
    );
    if active_preds.is_empty() && !pred_pool.is_empty() {
        active_preds.push(pred_pool[0].clone());
    }

    let mut cegar_rounds = 0usize;
    let mut last_esol: Option<EnergySolution> = None;
    let mut last_why: Option<String> = None;
    let mut best_law_cand: Option<(Law, EnergySolution, BTreeMap<u64, BigInt>, Vec<C>)> = None;
    let mut tried_laws: HashSet<String> = HashSet::new();

    for round in 0..=max_cegar_rounds {
        if opts.budget.exhausted() {
            break;
        }
        let mut mask_set: BTreeSet<u64> = BTreeSet::new();
        // (from_mask, to_mask) -> (min_delta, witness_idx, all_indices)
        let mut edge_delta: HashMap<(u64, u64), (i64, usize, Vec<usize>)> = HashMap::new();
        let mut proj_ok = true;
        for (idx, s) in raw_steps.iter().enumerate() {
            let (Some(m0), Some(m1)) = (
                eval_mask(&active_preds, |p| eval_c(p, &s.ps, &s.s, m).ok()),
                eval_mask(&active_preds, |p| eval_c(p, &s.ps, &s.t, m).ok()),
            ) else {
                proj_ok = false;
                break;
            };
            mask_set.insert(m0);
            mask_set.insert(m1);
            edge_delta
                .entry((m0, m1))
                .and_modify(|(md, wi, all)| {
                    all.push(idx);
                    if s.delta < *md {
                        *md = s.delta;
                        *wi = idx;
                    }
                })
                .or_insert_with(|| (s.delta, idx, vec![idx]));
        }
        if !proj_ok || mask_set.is_empty() || mask_set.len() > 48 || edge_delta.is_empty() {
            break;
        }

        let masks: Vec<u64> = mask_set.into_iter().collect();
        let idx_of: HashMap<u64, usize> = masks.iter().enumerate().map(|(i, &mk)| (mk, i)).collect();
        let k = masks.len();
        let w_edges: Vec<WeightedEdge> = edge_delta
            .iter()
            .map(|(&(m0, m1), &(delta, _, _))| WeightedEdge {
                from: idx_of[&m0],
                to: idx_of[&m1],
                weight: delta,
            })
            .collect();
        let esol = solve_energy_game(&WeightedGame {
            num_vertices: k,
            owner: vec![Player::Odd; k],
            edges: w_edges,
        });
        last_esol = Some(esol.clone());

        if esol.winners.iter().all(|&w| w == Player::Even) {
            let mut min_credits = BTreeMap::new();
            let mut entries = Vec::with_capacity(k);
            for (i, &mk) in masks.iter().enumerate() {
                let c = esol.min_credit[i].clone().unwrap_or_else(BigInt::zero);
                let cu = c.to_u64().unwrap_or(0);
                min_credits.insert(mk, c);
                entries.push((mk, cu));
            }
            let floor_e = build_predicate_tree_e(&active_preds, &entries);
            let law = Law::new(
                format!("energy potential bound on {}", pretty_e(resource)),
                C::le(floor_e, resource.clone()),
            );
            if best_law_cand.is_none() {
                best_law_cand = Some((
                    law.clone(),
                    esol.clone(),
                    min_credits.clone(),
                    active_preds.clone(),
                ));
            }
            let lkey = serde_json::to_string(&law.holds).unwrap_or_default();
            if tried_laws.insert(lkey) {
                let mut combined = laws.to_vec();
                combined.push(law.clone());
                let v = prove_laws(m, &combined, opts);
                if v.proven && v.checked {
                    return EnergyInvariantVerdict {
                        proven: true,
                        checked: true,
                        law: Some(law),
                        helper_laws: Vec::new(),
                        min_credits,
                        predicates: active_preds,
                        cegar_rounds,
                        energy_solution: Some(esol),
                        counterexample: None,
                        why: None,
                    };
                }
                last_why = Some(format!(
                    "energy law synthesized ({}), kernel failed: {:?}",
                    pretty_c(&law.holds),
                    v.goal.or(v.why)
                ));
                if let Some(ref w) = v.witness {
                    let mut ps = Env::new();
                    for p in &m.params {
                        ps.insert(p.clone(), w.get(p).copied().unwrap_or(0).max(0) as u64);
                    }
                    let mut st = State::default();
                    for s in &state_vars {
                        st.scalars
                            .insert(s.clone(), w.get(s).copied().unwrap_or(0).max(0) as u64);
                    }
                    let mut req = Request::default();
                    for inp in &m.inputs {
                        req.scalars
                            .insert(inp.clone(), w.get(inp).copied().unwrap_or(0).max(0) as u64);
                    }
                    let pre_ok = m
                        .pre
                        .as_ref()
                        .is_none_or(|pre| matches!(eval_c(pre, &ps, &State::default(), m), Ok(true)));
                    if pre_ok && matches!(allowed(m, &ps, &st, &req), Ok(true)) {
                        if let Ok((next, _)) = step_state(m, &ps, &st, &req) {
                            if let (Ok(r0), Ok(r1)) =
                                (eval_e(resource, &ps, &st, m), eval_e(resource, &ps, &next, m))
                            {
                                let added = EStep {
                                    ps: ps.clone(),
                                    s: st.clone(),
                                    t: next.clone(),
                                    req: req.clone(),
                                    delta: (r1 as i64) - (r0 as i64),
                                };
                                let mut conflicts = Vec::new();
                                if let (Some(wm), Some(wt)) = (
                                    eval_mask(&active_preds, |p| eval_c(p, &added.ps, &added.s, m).ok()),
                                    eval_mask(&active_preds, |p| eval_c(p, &added.ps, &added.t, m).ok()),
                                ) {
                                    for (&(fm, tm), &(md, wi, _)) in &edge_delta {
                                        if fm == wm && (tm != wt || added.delta < md) {
                                            conflicts.push((
                                                (added.ps.clone(), added.s.clone()),
                                                (raw_steps[wi].ps.clone(), raw_steps[wi].s.clone()),
                                            ));
                                            if conflicts.len() >= 6 {
                                                break;
                                            }
                                        }
                                    }
                                }
                                raw_steps.push(added);
                                let high = bump_resource(&st, 50);
                                if matches!(allowed(m, &ps, &high, &req), Ok(true)) {
                                    if let Ok((hn, _)) = step_state(m, &ps, &high, &req) {
                                        if let (Ok(hr0), Ok(hr1)) = (
                                            eval_e(resource, &ps, &high, m),
                                            eval_e(resource, &ps, &hn, m),
                                        ) {
                                            raw_steps.push(EStep {
                                                ps,
                                                s: high,
                                                t: hn,
                                                req,
                                                delta: (hr1 as i64) - (hr0 as i64),
                                            });
                                        }
                                    }
                                }
                                if !conflicts.is_empty() && active_preds.len() < max_preds {
                                    let all_s = collect_sample_states(&raw_steps);
                                    if let Some(p_new) = refine_predicate(
                                        &active_preds,
                                        &pred_pool,
                                        &conflicts,
                                        &all_s,
                                        &eval_pred_m,
                                        &val_var_m,
                                        &state_vars,
                                        &g_params,
                                        &g_vars,
                                        &res_vars,
                                    ) {
                                        active_preds.push(p_new);
                                        cegar_rounds += 1;
                                    }
                                }
                                continue;
                            }
                        }
                    }
                }
            }
            break;
        }

        // Player 1 won: test concrete replay of the abstract negative-mean cycle!
        let Some(ref neg) = esol.negative_cycle else {
            break;
        };
        if neg.vertices.is_empty() {
            break;
        }
        let cycle_masks: Vec<u64> = neg.vertices.iter().map(|&i| masks[i]).collect();
        let clen = cycle_masks.len();
        let mut conflicts: Vec<((Env, State), (Env, State))> = Vec::new();
        let mut confirmed_real = false;
        let mut confirmed_params: Option<Env> = None;

        let mut high_seeds: Vec<(Env, State)> = Vec::new();
        let first_info = edge_delta.get(&(cycle_masks[0], cycle_masks[1 % clen]));
        if let Some(&(_, wi, ref all)) = first_info {
            high_seeds.push((raw_steps[wi].ps.clone(), bump_resource(&raw_steps[wi].s, 80)));
            for &si in all.iter().take(3) {
                high_seeds.push((raw_steps[si].ps.clone(), bump_resource(&raw_steps[si].s, 80)));
            }
        }
        for (ps, st, _) in &reached_nodes {
            let hs = bump_resource(st, 80);
            if eval_mask(&active_preds, |p| eval_c(p, ps, &hs, m).ok()) == Some(cycle_masks[0]) {
                high_seeds.push((ps.clone(), hs));
                if high_seeds.len() >= 8 {
                    break;
                }
            }
        }

        for (ps, seed_st) in high_seeds {
            let mut cur = seed_st;
            let mut seen_non_res: HashMap<Vec<u64>, u64> = HashMap::new();
            let mut prev_slot: HashMap<usize, State> = HashMap::new();
            let mut stuck = false;
            let mut neg_laps = 0usize;

            for _lap in 0..20 {
                if stuck {
                    break;
                }
                let start_key = non_res_key(&cur);
                let start_res = eval_e(resource, &ps, &cur, m).unwrap_or(0);
                if let Some(&prev_res) = seen_non_res.get(&start_key) {
                    if start_res < prev_res {
                        confirmed_real = true;
                        confirmed_params = Some(ps.clone());
                        break;
                    }
                }
                seen_non_res.insert(start_key, start_res);

                for j in 0..clen {
                    let fm = cycle_masks[j];
                    let tm = cycle_masks[(j + 1) % clen];
                    if let Some(prev) = prev_slot.get(&j) {
                        if non_res_key(prev) != non_res_key(&cur) {
                            conflicts.push(((ps.clone(), prev.clone()), (ps.clone(), cur.clone())));
                        }
                    }
                    prev_slot.insert(j, cur.clone());

                    let e_info = edge_delta.get(&(fm, tm));
                    let mut cand_reqs: Vec<Request> = Vec::new();
                    if let Some(&(_, wi, ref all)) = e_info {
                        cand_reqs.push(raw_steps[wi].req.clone());
                        for &si in all.iter().take(5) {
                            cand_reqs.push(raw_steps[si].req.clone());
                        }
                    }
                    let r0 = eval_e(resource, &ps, &cur, m).unwrap_or(0) as i64;
                    let mut chosen: Option<(State, i64)> = None;
                    for req in &cand_reqs {
                        if !matches!(allowed(m, &ps, &cur, req), Ok(true)) {
                            continue;
                        }
                        let Ok((next, _)) = step_state(m, &ps, &cur, req) else {
                            continue;
                        };
                        if eval_mask(&active_preds, |p| eval_c(p, &ps, &next, m).ok()) != Some(tm) {
                            continue;
                        }
                        let Ok(r1) = eval_e(resource, &ps, &next, m) else {
                            continue;
                        };
                        let delta = (r1 as i64) - r0;
                        if chosen.as_ref().is_none_or(|(_, bd)| delta < *bd) {
                            chosen = Some((next, delta));
                        }
                    }
                    if let Some((next, _)) = chosen {
                        cur = next;
                    } else {
                        if let Some(&(_, wi, ref all)) = e_info {
                            conflicts.push((
                                (ps.clone(), cur.clone()),
                                (raw_steps[wi].ps.clone(), raw_steps[wi].s.clone()),
                            ));
                            for &si in all.iter().take(2) {
                                conflicts.push((
                                    (ps.clone(), cur.clone()),
                                    (raw_steps[si].ps.clone(), raw_steps[si].s.clone()),
                                ));
                            }
                        }
                        stuck = true;
                        break;
                    }
                }
                if !stuck {
                    let end_res = eval_e(resource, &ps, &cur, m).unwrap_or(0);
                    if end_res < start_res {
                        neg_laps += 1;
                    } else {
                        if let Some(&(_, wi, _)) = first_info {
                            conflicts.push((
                                (ps.clone(), cur.clone()),
                                (raw_steps[wi].ps.clone(), raw_steps[wi].s.clone()),
                            ));
                        }
                        stuck = true;
                        break;
                    }
                }
            }
            if confirmed_real || (!stuck && neg_laps >= 10) {
                confirmed_real = true;
                if confirmed_params.is_none() {
                    confirmed_params = Some(ps);
                }
                break;
            }
        }

        if confirmed_real {
            // Replay from reachable initial state down to resource == 0!
            let mut ordered: Vec<&(Env, State)> = reached_starts
                .iter()
                .filter(|(ps, _)| confirmed_params.as_ref() == Some(ps))
                .collect();
            ordered.extend(reached_starts.iter());

            for &(ref ps, ref init_st) in ordered {
                let mut st = init_st.clone();
                let mut trace: Vec<Request> = Vec::new();
                let mut rot_cycle = cycle_masks.clone();
                let init_mask = eval_mask(&active_preds, |p| eval_c(p, ps, &st, m).ok());
                if let Some(pos) = init_mask.and_then(|im| cycle_masks.iter().position(|&cm| cm == im)) {
                    rot_cycle = cycle_masks[pos..]
                        .iter()
                        .chain(cycle_masks[..pos].iter())
                        .copied()
                        .collect();
                } else if let Some((_, rn_st, rn_stem)) = reached_nodes.iter().find(|(rps, rst, _)| {
                    rps == ps
                        && eval_mask(&active_preds, |p| eval_c(p, rps, rst, m).ok())
                            == Some(cycle_masks[0])
                }) {
                    st = rn_st.clone();
                    trace = rn_stem.clone();
                } else {
                    for _ in 0..10 {
                        let cur_m = eval_mask(&active_preds, |p| eval_c(p, ps, &st, m).ok());
                        if cur_m == Some(cycle_masks[0]) {
                            break;
                        }
                        let Some(cm) = cur_m else { break };
                        if let Some((_, &(_, wi, _))) =
                            edge_delta.iter().find(|(&(fm, _), _)| fm == cm)
                        {
                            let req = &raw_steps[wi].req;
                            if matches!(allowed(m, ps, &st, req), Ok(true)) {
                                if let Ok((next, _)) = step_state(m, ps, &st, req) {
                                    st = next;
                                    trace.push(req.clone());
                                    continue;
                                }
                            }
                        }
                        break;
                    }
                }
                if eval_mask(&active_preds, |p| eval_c(p, ps, &st, m).ok()) == Some(rot_cycle[0]) {
                    let init_r = eval_e(resource, ps, &st, m).unwrap_or(0);
                    let laps = (init_r + 6).clamp(4, 40);
                    let mut ok_rep = true;
                    let mut hit_zero = false;
                    for _ in 0..laps {
                        if !ok_rep || hit_zero {
                            break;
                        }
                        for j in 0..clen {
                            let fm = rot_cycle[j];
                            let tm = rot_cycle[(j + 1) % clen];
                            let mut cands = Vec::new();
                            if let Some(&(_, wi, ref all)) = edge_delta.get(&(fm, tm)) {
                                cands.push(raw_steps[wi].req.clone());
                                for &si in all.iter().take(5) {
                                    cands.push(raw_steps[si].req.clone());
                                }
                            }
                            let r0 = eval_e(resource, ps, &st, m).unwrap_or(0) as i64;
                            let mut picked: Option<(State, Request, i64)> = None;
                            for req in &cands {
                                if !matches!(allowed(m, ps, &st, req), Ok(true)) {
                                    continue;
                                }
                                let Ok((next, _)) = step_state(m, ps, &st, req) else {
                                    continue;
                                };
                                let Ok(r1) = eval_e(resource, ps, &next, m) else {
                                    continue;
                                };
                                if r1 != 0
                                    && eval_mask(&active_preds, |p| eval_c(p, ps, &next, m).ok())
                                        != Some(tm)
                                {
                                    continue;
                                }
                                let delta = (r1 as i64) - r0;
                                if picked.as_ref().is_none_or(|(_, _, bd)| delta < *bd) {
                                    picked = Some((next, req.clone(), delta));
                                }
                            }
                            if let Some((next, req, _)) = picked {
                                st = next;
                                trace.push(req);
                                if eval_e(resource, ps, &st, m).ok() == Some(0) {
                                    hit_zero = true;
                                    break;
                                }
                            } else {
                                ok_rep = false;
                                break;
                            }
                        }
                    }
                    if !trace.is_empty() {
                        let final_resource = eval_e(resource, ps, &st, m).unwrap_or(0);
                        let cycle_mean = neg.mean.clone();
                        return EnergyInvariantVerdict {
                            proven: false,
                            checked: false,
                            law: None,
                            helper_laws: Vec::new(),
                            min_credits: BTreeMap::new(),
                            predicates: active_preds,
                            cegar_rounds,
                            energy_solution: Some(esol),
                            counterexample: Some(EnergyCounterexample {
                                params: ps.clone(),
                                trace,
                                final_resource,
                                cycle_mean,
                            }),
                            why: Some(format!(
                                "negative-mean draining cycle replayed to resource={final_resource}"
                            )),
                        };
                    }
                }
            }
            return EnergyInvariantVerdict {
                proven: false,
                checked: false,
                law: None,
                helper_laws: Vec::new(),
                min_credits: BTreeMap::new(),
                predicates: active_preds,
                cegar_rounds,
                energy_solution: Some(esol),
                counterexample: None,
                why: Some("energy game lost by Player 0 (negative-mean draining cycle)".into()),
            };
        }

        // Spurious negative cycle: refine predicates and re-solve!
        if round >= max_cegar_rounds || active_preds.len() >= max_preds {
            break;
        }
        let all_s = collect_sample_states(&raw_steps);
        let Some(p_new) = refine_predicate(
            &active_preds,
            &pred_pool,
            &conflicts,
            &all_s,
            &eval_pred_m,
            &val_var_m,
            &state_vars,
            &g_params,
            &g_vars,
            &res_vars,
        ) else {
            break;
        };
        active_preds.push(p_new);
        cegar_rounds += 1;
    }

    // Helper invariant fallback if a sound energy law was synthesized and needed inductive bounds.
    if let Some((law, esol, min_credits, preds)) = best_law_cand {
        if !opts.budget.exhausted() {
            let mut target = laws.to_vec();
            target.push(law.clone());
            let inf_opts = InferOptions {
                prove_opts: opts.clone(),
                ..InferOptions::default()
            };
            let inf = infer_laws(m, &target, &inf_opts);
            if !inf.laws.is_empty() {
                let mut combined = laws.to_vec();
                combined.extend(inf.laws.clone());
                combined.push(law.clone());
                let v = prove_laws(m, &combined, opts);
                if v.proven && v.checked {
                    return EnergyInvariantVerdict {
                        proven: true,
                        checked: true,
                        law: Some(law),
                        helper_laws: inf.laws,
                        min_credits,
                        predicates: preds,
                        cegar_rounds,
                        energy_solution: Some(esol),
                        counterexample: None,
                        why: None,
                    };
                }
            }
        }
        return EnergyInvariantVerdict {
            proven: false,
            checked: false,
            law: Some(law),
            helper_laws: Vec::new(),
            min_credits,
            predicates: preds,
            cegar_rounds,
            energy_solution: Some(esol),
            counterexample: None,
            why: last_why,
        };
    }

    EnergyInvariantVerdict {
        proven: false,
        checked: false,
        law: None,
        helper_laws: Vec::new(),
        min_credits: BTreeMap::new(),
        predicates: active_preds,
        cegar_rounds,
        energy_solution: last_esol,
        counterexample: None,
        why: last_why.or_else(|| {
            Some("energy-synth(pred): no kernel-verified predicate energy invariant found".into())
        }),
    }
}

/// Synthesizes an exact mode-indexed energy invariant `resource >= c(mode)` via `solve_energy_game`
/// and strictly verifies it through `gdp_wired_solver::prove_laws` (or replays a concrete negative-mean
/// starving cycle on `init_state`/`allowed`/`step_state`).
/// When `mode_var` is empty (or not a state variable of `m`), automatically performs predicate-abstracted
/// mode extraction with spurious-cycle CEGAR refinement.
pub fn synthesize_energy_invariant(
    m: &Machine,
    laws: &[Law],
    resource: &E,
    mode_var: &str,
    opts: &mut ProveOptions,
) -> EnergyInvariantVerdict {
    if mode_var.is_empty() || !m.state.contains_key(mode_var) {
        return synthesize_energy_invariant_predicates(m, laws, resource, opts);
    }
    let mode_expr = E::var(mode_var.to_string());
    let mut rng = SeededRng::new(83);
    let mut mode_set: BTreeSet<u64> = BTreeSet::new();
    let mut edge_delta: HashMap<(u64, u64), (i64, Request)> = HashMap::new();
    let mut reached_starts: Vec<(Env, State)> = Vec::new();

    for &bound in &[4u64, 12, 24] {
        for _ in 0..25 {
            let mut ps = Env::new();
            for p in &m.params {
                ps.insert(p.clone(), rng.next_below(bound + 1));
            }
            if let Some(pre) = &m.pre {
                if !matches!(eval_c(pre, &ps, &State::default(), m), Ok(true)) {
                    continue;
                }
            }
            let Ok(mut st) = init_state(m, &ps) else {
                continue;
            };
            if reached_starts.len() < 16 {
                reached_starts.push((ps.clone(), st.clone()));
            }
            for _ in 0..35 {
                let (Ok(m0), Ok(r0)) = (eval_e(&mode_expr, &ps, &st, m), eval_e(resource, &ps, &st, m))
                else {
                    break;
                };
                mode_set.insert(m0);
                let mut next_state: Option<State> = None;
                for _ in 0..8 {
                    let mut req = Request::default();
                    for inp in &m.inputs {
                        req.scalars.insert(inp.clone(), rng.next_below(bound + 1));
                    }
                    if !matches!(allowed(m, &ps, &st, &req), Ok(true)) {
                        continue;
                    }
                    let Ok((next, _)) = step_state(m, &ps, &st, &req) else {
                        continue;
                    };
                    let (Ok(m1), Ok(r1)) =
                        (eval_e(&mode_expr, &ps, &next, m), eval_e(resource, &ps, &next, m))
                    else {
                        continue;
                    };
                    mode_set.insert(m1);
                    let delta = (r1 as i64) - (r0 as i64);
                    edge_delta
                        .entry((m0, m1))
                        .and_modify(|(md, sr)| {
                            if delta < *md {
                                *md = delta;
                                *sr = req.clone();
                            }
                        })
                        .or_insert((delta, req));
                    if next_state.is_none() {
                        next_state = Some(next);
                    }
                }
                let Some(ns) = next_state else {
                    break;
                };
                st = ns;
            }
        }
    }

    // Probe from high-resource states so debit edges don't saturate at 0.
    if let E::Var { name: res_name } = resource {
        if m.state.contains_key(res_name) {
            let modes_snap: Vec<u64> = mode_set.iter().copied().collect();
            for _ in 0..120 {
                let mut ps = Env::new();
                for p in &m.params {
                    ps.insert(p.clone(), rng.next_below(16));
                }
                if let Some(pre) = &m.pre {
                    if !matches!(eval_c(pre, &ps, &State::default(), m), Ok(true)) {
                        continue;
                    }
                }
                for &mv in &modes_snap {
                    let mut st = State::default();
                    for s in m.state.keys() {
                        st.scalars.insert(s.clone(), rng.next_below(8));
                    }
                    st.scalars.insert(res_name.clone(), 50 + rng.next_below(20));
                    if m.state.contains_key(mode_var) {
                        st.scalars.insert(mode_var.to_string(), mv);
                    }
                    let (Ok(m0), Ok(r0)) =
                        (eval_e(&mode_expr, &ps, &st, m), eval_e(resource, &ps, &st, m))
                    else {
                        continue;
                    };
                    for _ in 0..6 {
                        let mut req = Request::default();
                        for inp in &m.inputs {
                            req.scalars.insert(inp.clone(), rng.next_below(8));
                        }
                        if !matches!(allowed(m, &ps, &st, &req), Ok(true)) {
                            continue;
                        }
                        let Ok((next, _)) = step_state(m, &ps, &st, &req) else {
                            continue;
                        };
                        let (Ok(m1), Ok(r1)) =
                            (eval_e(&mode_expr, &ps, &next, m), eval_e(resource, &ps, &next, m))
                        else {
                            continue;
                        };
                        mode_set.insert(m1);
                        let delta = (r1 as i64) - (r0 as i64);
                        edge_delta
                            .entry((m0, m1))
                            .and_modify(|(md, sr)| {
                                if delta < *md {
                                    *md = delta;
                                    *sr = req.clone();
                                }
                            })
                            .or_insert((delta, req));
                    }
                }
            }
        }
    }

    let mode_vals: Vec<u64> = mode_set.into_iter().collect();
    if mode_vals.is_empty() || edge_delta.is_empty() {
        return EnergyInvariantVerdict {
            proven: false,
            checked: false,
            law: None,
            helper_laws: Vec::new(),
            min_credits: BTreeMap::new(),
            predicates: Vec::new(),
            cegar_rounds: 0,
            energy_solution: None,
            counterexample: None,
            why: Some("energy-synth: no mode transitions observed".into()),
        };
    }

    let idx_of: HashMap<u64, usize> = mode_vals.iter().enumerate().map(|(i, &v)| (v, i)).collect();
    let k = mode_vals.len();
    let w_edges: Vec<WeightedEdge> = edge_delta
        .iter()
        .map(|(&(m0, m1), &(delta, _))| WeightedEdge {
            from: idx_of[&m0],
            to: idx_of[&m1],
            weight: delta,
        })
        .collect();
    let esol = solve_energy_game(&WeightedGame {
        num_vertices: k,
        owner: vec![Player::Odd; k],
        edges: w_edges,
    });

    if esol.winners.iter().all(|&w| w == Player::Even) {
        let mut min_credits = BTreeMap::new();
        let mut entries = Vec::with_capacity(k);
        for (i, &mv) in mode_vals.iter().enumerate() {
            let c = esol.min_credit[i].clone().unwrap_or_else(BigInt::zero);
            let cu = c.to_u64().unwrap_or(0);
            min_credits.insert(mv, c);
            entries.push((mv, cu));
        }
        let floor_e = build_mode_table_e(&mode_expr, &entries);
        let law = Law::new(
            format!("energy potential bound on {}", pretty_e(resource)),
            C::le(floor_e, resource.clone()),
        );
        let mut combined = laws.to_vec();
        combined.push(law.clone());
        let v = prove_laws(m, &combined, opts);
        return EnergyInvariantVerdict {
            proven: v.proven,
            checked: v.checked,
            law: Some(law),
            helper_laws: Vec::new(),
            min_credits,
            predicates: Vec::new(),
            cegar_rounds: 0,
            energy_solution: Some(esol),
            counterexample: None,
            why: if v.proven && v.checked {
                None
            } else {
                v.why.or(v.goal)
            },
        };
    }

    // Player 1 wins: replay the negative-mean draining cycle on the reference interpreter.
    let mut cex = None;
    if let Some(ref neg) = esol.negative_cycle {
        let cycle_modes: Vec<u64> = neg.vertices.iter().map(|&i| mode_vals[i]).collect();
        for (ps, init_st) in &reached_starts {
            let mut st = init_st.clone();
            let mut trace = Vec::new();
            for _ in 0..8 {
                if eval_e(&mode_expr, ps, &st, m).ok() == Some(cycle_modes[0]) {
                    break;
                }
                let Ok(cur_m) = eval_e(&mode_expr, ps, &st, m) else {
                    break;
                };
                if let Some((_, (_, req))) = edge_delta.iter().find(|(&(m0, _), _)| m0 == cur_m) {
                    if matches!(allowed(m, ps, &st, req), Ok(true)) {
                        if let Ok((next, _)) = step_state(m, ps, &st, req) {
                            st = next;
                            trace.push(req.clone());
                            continue;
                        }
                    }
                }
                break;
            }
            if eval_e(&mode_expr, ps, &st, m).ok() == Some(cycle_modes[0]) {
                let init_r = eval_e(resource, ps, &st, m).unwrap_or(0);
                let laps = (init_r + 3).clamp(3, 30);
                for _ in 0..laps {
                    for j in 0..cycle_modes.len() {
                        let m0 = cycle_modes[j];
                        let m1 = cycle_modes[(j + 1) % cycle_modes.len()];
                        if let Some((_, req)) = edge_delta.get(&(m0, m1)) {
                            if matches!(allowed(m, ps, &st, req), Ok(true)) {
                                if let Ok((next, _)) = step_state(m, ps, &st, req) {
                                    st = next;
                                    trace.push(req.clone());
                                    continue;
                                }
                            }
                        }
                        break;
                    }
                }
                let final_resource = eval_e(resource, ps, &st, m).unwrap_or(0);
                cex = Some(EnergyCounterexample {
                    params: ps.clone(),
                    trace,
                    final_resource,
                    cycle_mean: neg.mean.clone(),
                });
                break;
            }
        }
    }

    EnergyInvariantVerdict {
        proven: false,
        checked: false,
        law: None,
        helper_laws: Vec::new(),
        min_credits: BTreeMap::new(),
        predicates: Vec::new(),
        cegar_rounds: 0,
        energy_solution: Some(esol),
        counterexample: cex,
        why: Some("energy game lost by Player 0 (negative-mean draining cycle)".into()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use gdp_wired_ir::StepDef;

    #[test]
    fn parity_ordered_tree_and_multi_priority_fairness() {
        // 5-priority adversarial fairness parity game:
        // 0 (Even, p=1 pending) -> 1 (Odd, p=2 msg delivered) or 2 (Even, p=3 retry)
        // 1 (Odd, p=2) -> 3 (Even, p=4 order settled!) or 0 (loops with max even prio 2 -> Even wins!)
        // 2 (Even, p=3) -> 4 (Odd, p=3 starving loop) or 1 (escape to delivery)
        // 3 (Even, p=4) -> 3 (settled sink)
        // 4 (Odd, p=3) -> 4 (starving trap: Odd wins!)
        let game = ParityGame {
            num_vertices: 5,
            owner: vec![Player::Even, Player::Odd, Player::Even, Player::Even, Player::Odd],
            priority: vec![1, 2, 3, 4, 3],
            edges: vec![
                ParityEdge { from: 0, to: 1 },
                ParityEdge { from: 0, to: 2 },
                ParityEdge { from: 1, to: 3 },
                ParityEdge { from: 1, to: 0 },
                ParityEdge { from: 2, to: 4 },
                ParityEdge { from: 2, to: 1 },
                ParityEdge { from: 3, to: 3 },
                ParityEdge { from: 4, to: 4 },
            ],
        };
        let sol = solve_parity_game(&game);
        assert_eq!(sol.winners, vec![Player::Even, Player::Even, Player::Even, Player::Even, Player::Odd]);
        assert_eq!(sol.strategy_even.get(&0), Some(&1));
        assert_eq!(sol.strategy_even.get(&2), Some(&1));
        verify_parity_solution(&game, &sol).expect("parity certificate must verify");
        let cyc = sol.adversary_cycle.expect("must extract adversary cycle on W1");
        assert_eq!(cyc.cycle, vec![4]);
        assert_eq!(cyc.max_priority, 3);
    }

    #[test]
    fn mean_payoff_and_energy_fractional_values_and_negative_cycle() {
        // 3-cycle with weights (-1, +1, +1) -> exact mean payoff +1/3, verified via LP potentials.
        let game = WeightedGame {
            num_vertices: 3,
            owner: vec![Player::Odd, Player::Odd, Player::Odd],
            edges: vec![
                WeightedEdge { from: 0, to: 1, weight: -1 },
                WeightedEdge { from: 1, to: 2, weight: 1 },
                WeightedEdge { from: 2, to: 0, weight: 1 },
            ],
        };
        let mpg = solve_mean_payoff_game(&game);
        let third = BigRat::new(BigInt::one(), BigInt::from(3i64));
        assert_eq!(mpg.values, vec![third.clone(), third.clone(), third]);
        verify_mean_payoff_solution(&game, &mpg).expect("MPG potential certificate must verify");

        // Energy game on token bucket (+3, -2, -1) -> min credits [0, 3, 1].
        let tb = WeightedGame {
            num_vertices: 3,
            owner: vec![Player::Odd, Player::Odd, Player::Odd],
            edges: vec![
                WeightedEdge { from: 0, to: 1, weight: 3 },
                WeightedEdge { from: 1, to: 2, weight: -2 },
                WeightedEdge { from: 2, to: 0, weight: -1 },
            ],
        };
        let esol = solve_energy_game(&tb);
        assert_eq!(esol.winners, vec![Player::Even; 3]);
        assert_eq!(
            esol.min_credit,
            vec![
                Some(BigInt::from(0i64)),
                Some(BigInt::from(3i64)),
                Some(BigInt::from(1i64)),
            ]
        );
        verify_energy_solution(&tb, &esol).expect("energy certificate must verify");

        // Broken starving token bucket (+2, -2, -1) -> negative cycle mean -1/3.
        let broken_tb = WeightedGame {
            num_vertices: 3,
            owner: vec![Player::Odd, Player::Odd, Player::Odd],
            edges: vec![
                WeightedEdge { from: 0, to: 1, weight: 2 },
                WeightedEdge { from: 1, to: 2, weight: -2 },
                WeightedEdge { from: 2, to: 0, weight: -1 },
            ],
        };
        let bsol = solve_energy_game(&broken_tb);
        assert_eq!(bsol.winners, vec![Player::Odd; 3]);
        let neg = bsol.negative_cycle.expect("must extract negative cycle");
        assert_eq!(neg.mean, BigRat::new(BigInt::from(-1i64), BigInt::from(3i64)));
    }

    #[test]
    fn amortized_burst_drain_loop_kernel_verified() {
        // Mode 0: work += 1, mode = 1
        // Mode 1: work -= 1, mode = 2
        // Mode 2: work -= 1, mode = 0
        // No linear ranking function over (work, mode) exists, yet mean-payoff synthesis finds
        // `3*work + ite(mode=0, 4, ite(mode=1, 0, 2))` and the trusted kernel proves it!
        let mode = E::var("mode");
        let work = E::var("work");
        let mut state = IndexMap::new();
        state.insert("mode".into(), E::konst(0));
        state.insert("work".into(), E::var("n"));

        let mut body = IndexMap::new();
        body.insert(
            "mode".into(),
            E::ite(
                C::eq(mode.clone(), E::konst(0)),
                E::konst(1),
                E::ite(C::eq(mode.clone(), E::konst(1)), E::konst(2), E::konst(0)),
            ),
        );
        body.insert(
            "work".into(),
            E::ite(
                C::eq(mode.clone(), E::konst(0)),
                E::add(work.clone(), E::konst(1)),
                E::sub(work.clone(), E::konst(1)),
            ),
        );
        let lp = Loop {
            name: "amortized_burst_drain".into(),
            params: vec!["n".into()],
            inputs: vec![],
            state,
            cond: C::lt(E::konst(0), work),
            body,
            pre: None,
            assume: None,
        };
        let mode_law = Law::new("mode <= 2", C::le(mode, E::konst(2)));
        let mut opts = ProveOptions::default();
        let rank = crate::find_rank(&lp, &[mode_law.clone()], &mut opts)
            .expect("find_rank with game_synth hook must prove amortized burst-drain loop");
        let v = prove_loop(&lp, &[mode_law], &rank, &mut opts);
        assert!(v.proven && v.checked);
    }

    #[test]
    fn token_bucket_energy_invariant_proven_and_starving_replayed() {
        let make_tb = |refill: u64| -> Machine {
            let mode = E::var("mode");
            let tokens = E::var("tokens");
            let mut state = IndexMap::new();
            state.insert("mode".into(), E::konst(0));
            state.insert("tokens".into(), E::var("init"));
            let mut step_state = IndexMap::new();
            step_state.insert(
                "mode".into(),
                E::ite(
                    C::eq(mode.clone(), E::konst(0)),
                    E::konst(1),
                    E::ite(C::eq(mode.clone(), E::konst(1)), E::konst(2), E::konst(0)),
                ),
            );
            step_state.insert(
                "tokens".into(),
                E::ite(
                    C::eq(mode.clone(), E::konst(0)),
                    E::add(tokens.clone(), E::konst(refill)),
                    E::ite(
                        C::eq(mode.clone(), E::konst(1)),
                        E::sub(tokens.clone(), E::konst(2)),
                        E::sub(tokens, E::konst(1)),
                    ),
                ),
            );
            Machine {
                name: format!("token_bucket_r{refill}"),
                params: vec!["init".into()],
                inputs: vec!["tick".into()],
                state,
                maps: None,
                input_maps: None,
                step: StepDef {
                    flags: None,
                    state: Some(step_state),
                    maps: None,
                },
                pre: None,
                assume: Some(C::le(E::var("tick"), E::konst(1))),
                history: None,
                sums: None,
                counts: None,
                fns: None,
                facts: None,
                leasts: None,
                relations: None,
                bigint: None,
                primitive_failure: None,
            }
        };

        let mode_law = Law::new("mode <= 2", C::le(E::var("mode"), E::konst(2)));

        // Sound token bucket: refill=3 covers burst (-2, -1) with min credits [0, 3, 1].
        let mut opts = ProveOptions::default();
        let good = make_tb(3);
        let res = synthesize_energy_invariant(&good, &[mode_law.clone()], &E::var("tokens"), "mode", &mut opts);
        assert!(res.proven && res.checked, "expected kernel-proven energy invariant, got {:?}", res.why);
        assert_eq!(res.min_credits.get(&0), Some(&BigInt::from(0i64)));
        assert_eq!(res.min_credits.get(&1), Some(&BigInt::from(3i64)));
        assert_eq!(res.min_credits.get(&2), Some(&BigInt::from(1i64)));

        // Broken starving token bucket: refill=2 drains -1 every 3 steps -> replayed counterexample!
        let bad = make_tb(2);
        let bad_res = synthesize_energy_invariant(&bad, &[mode_law], &E::var("tokens"), "mode", &mut opts);
        assert!(!bad_res.proven);
        let cex = bad_res.counterexample.expect("must replay starving cycle counterexample");
        assert_eq!(cex.cycle_mean, BigRat::new(BigInt::from(-1i64), BigInt::from(3i64)));
        assert!(!cex.trace.is_empty());
        assert_eq!(cex.final_resource, 0);
    }

    #[test]
    fn amortized_liveness_and_nonterm_parity_kernel_verified() {
        // Multi-mode amortized liveness machine:
        // helpful op=1 in mode 0 increases work by +1 (moves to mode 1),
        // helpful op=1 in mode 1 decreases work by -1 (moves to mode 2),
        // helpful op=1 in mode 2 decreases work by -1 (moves to mode 0).
        // Non-helpful op=0 stutters.
        let mode = E::var("mode");
        let work = E::var("work");
        let op = E::var("op");
        let mut state = IndexMap::new();
        state.insert("mode".into(), E::konst(0));
        state.insert("work".into(), E::var("n"));
        let mut step_state = IndexMap::new();
        let act = C::and(vec![C::eq(op.clone(), E::konst(1)), C::lt(E::konst(0), work.clone())]);
        step_state.insert(
            "mode".into(),
            E::ite(
                act.clone(),
                E::ite(
                    C::eq(mode.clone(), E::konst(0)),
                    E::konst(1),
                    E::ite(C::eq(mode.clone(), E::konst(1)), E::konst(2), E::konst(0)),
                ),
                mode.clone(),
            ),
        );
        step_state.insert(
            "work".into(),
            E::ite(
                act,
                E::ite(
                    C::eq(mode.clone(), E::konst(0)),
                    E::add(work.clone(), E::konst(1)),
                    E::sub(work.clone(), E::konst(1)),
                ),
                work.clone(),
            ),
        );
        let m = Machine {
            name: "amortized_retry_live".into(),
            params: vec!["n".into()],
            inputs: vec!["op".into()],
            state,
            maps: None,
            input_maps: None,
            step: StepDef {
                flags: None,
                state: Some(step_state),
                maps: None,
            },
            pre: None,
            assume: Some(C::le(op, E::konst(1))),
            history: None,
            sums: None,
            counts: None,
            fns: None,
            facts: None,
            leasts: None,
            relations: None,
            bigint: None,
            primitive_failure: None,
        };
        let mode_law = Law::new("mode <= 2", C::le(mode, E::konst(2)));
        let mut hreq = IndexMap::new();
        hreq.insert("op".into(), E::konst(1));
        let mut opts = ProveOptions::default();
        let (verdict, rank) = crate::find_leads_to(
            &m,
            &[mode_law],
            &C::lt(E::konst(0), work.clone()),
            &C::eq(work, E::konst(0)),
            vec![Helpful { when: None, request: hreq }],
            Fairness::Weak,
            &mut opts,
        );
        assert!(verdict.proven && verdict.checked, "expected proven liveness, got {:?}", verdict);
        assert!(rank.is_some());

        // Starving loop: adversary keeps toggling mode 0 <-> 1 while work stays >= 1 -> Recur verified by check_recur!
        let mut l_state = IndexMap::new();
        l_state.insert("mode".into(), E::konst(0));
        l_state.insert("work".into(), E::konst(2));
        let mut l_body = IndexMap::new();
        l_body.insert(
            "mode".into(),
            E::ite(C::eq(E::var("mode"), E::konst(0)), E::konst(1), E::konst(0)),
        );
        l_body.insert(
            "work".into(),
            E::ite(
                C::eq(E::var("adv"), E::konst(1)),
                E::var("work"),
                E::sub(E::var("work"), E::konst(1)),
            ),
        );
        let starving_loop = Loop {
            name: "starving_adv_loop".into(),
            params: vec![],
            inputs: vec!["adv".into()],
            state: l_state,
            cond: C::lt(E::konst(0), E::var("work")),
            body: l_body,
            pre: None,
            assume: Some(C::le(E::var("adv"), E::konst(1))),
        };
        let recur = synthesize_loop_nonterm_with_games(&starving_loop, &mut opts)
            .expect("must find kernel-checked Recur witness for starving loop");
        assert!(check_recur(&starving_loop, &recur));
    }

    fn make_empty_machine(
        name: &str,
        params: Vec<&str>,
        inputs: Vec<&str>,
        state: IndexMap<String, E>,
        step_state: IndexMap<String, E>,
        pre: Option<C>,
        assume: Option<C>,
    ) -> Machine {
        Machine {
            name: name.into(),
            params: params.into_iter().map(String::from).collect(),
            inputs: inputs.into_iter().map(String::from).collect(),
            state,
            maps: None,
            input_maps: None,
            step: StepDef {
                flags: None,
                state: Some(step_state),
                maps: None,
            },
            pre,
            assume,
            history: None,
            sums: None,
            counts: None,
            fns: None,
            facts: None,
            leasts: None,
            relations: None,
            bigint: None,
            primitive_failure: None,
        }
    }

    #[test]
    fn predicate_canonicalization_mining_and_decision_tree() {
        let x = E::var("x");
        let hi = E::var("hi");
        let lo = E::var("lo");
        let z_eq = C::eq(x.clone(), E::konst(0));
        assert_eq!(canonicalize_predicate(&C::lt(E::konst(0), x.clone())), Some(z_eq.clone()));
        assert_eq!(canonicalize_predicate(&C::le(E::konst(1), x.clone())), Some(z_eq.clone()));
        assert_eq!(canonicalize_predicate(&C::le(x.clone(), E::konst(0))), Some(z_eq.clone()));
        assert_eq!(canonicalize_predicate(&C::lt(x.clone(), E::konst(1))), Some(z_eq));

        let le2 = C::le(x.clone(), E::konst(2));
        assert_eq!(canonicalize_predicate(&C::lt(x.clone(), E::konst(3))), Some(le2.clone()));
        assert_eq!(canonicalize_predicate(&C::le(E::konst(3), x.clone())), Some(le2));
        assert_eq!(
            canonicalize_predicate(&C::lt(x.clone(), hi.clone())),
            Some(C::le(hi.clone(), x.clone()))
        );

        let p0 = C::le(E::var("load"), lo);
        let p1 = C::le(hi, E::var("load"));
        let p_unused = C::eq(E::var("other"), E::konst(0));
        let tree = build_predicate_tree_e(
            &[p0.clone(), p1.clone(), p_unused],
            &[(0b001, 0), (0b010, 4), (0b000, 1)],
        );
        assert_eq!(
            tree,
            E::ite(p0, E::konst(0), E::ite(p1, E::konst(4), E::konst(1)))
        );
    }

    #[test]
    fn hysteresis_rate_limiter_zero_mode_liveness_and_energy() {
        // 1. Zero-mode-var hysteresis liveness (`lo + 1 < hi`):
        // load <= lo => work += 1, load := hi
        // load >= hi => work -= 1, load := lo + 1
        // lo < load < hi => work -= 1, load := lo
        let lo = E::var("lo");
        let hi = E::var("hi");
        let load = E::var("load");
        let work = E::var("work");
        let op = E::var("op");
        let mut st_l = IndexMap::new();
        st_l.insert("load".into(), E::konst(0));
        st_l.insert("work".into(), E::var("n"));
        let act = C::and(vec![C::eq(op.clone(), E::konst(1)), C::lt(E::konst(0), work.clone())]);
        let mut step_l = IndexMap::new();
        step_l.insert(
            "load".into(),
            E::ite(
                act.clone(),
                E::ite(
                    C::le(load.clone(), lo.clone()),
                    hi.clone(),
                    E::ite(
                        C::le(hi.clone(), load.clone()),
                        E::add(lo.clone(), E::konst(1)),
                        lo.clone(),
                    ),
                ),
                load.clone(),
            ),
        );
        step_l.insert(
            "work".into(),
            E::ite(
                act,
                E::ite(
                    C::le(load.clone(), lo.clone()),
                    E::add(work.clone(), E::konst(1)),
                    E::sub(work.clone(), E::konst(1)),
                ),
                work.clone(),
            ),
        );
        let m_live = make_empty_machine(
            "hysteresis_live_zero_mode",
            vec!["lo", "hi", "n"],
            vec!["op"],
            st_l,
            step_l,
            Some(C::lt(E::add(lo.clone(), E::konst(1)), hi.clone())),
            Some(C::le(op, E::konst(1))),
        );
        let mut hreq = IndexMap::new();
        hreq.insert("op".into(), E::konst(1));
        let mut opts = ProveOptions::default();
        let (v_live, rank_live) = crate::find_leads_to(
            &m_live,
            &[],
            &C::lt(E::konst(0), work.clone()),
            &C::eq(work, E::konst(0)),
            vec![Helpful { when: None, request: hreq }],
            Fairness::Weak,
            &mut opts,
        );
        assert!(v_live.proven && v_live.checked, "expected proven hysteresis liveness, got {:?}", v_live);
        assert!(rank_live.is_some());

        // 2. Zero-mode-var hysteresis energy invariant (refill = 4 safe, refill = 3 starving):
        let make_hyst_energy = |refill: u64| -> Machine {
            let tokens = E::var("tokens");
            let op_e = E::var("op");
            let mut st = IndexMap::new();
            st.insert("load".into(), E::konst(0));
            st.insert("tokens".into(), E::var("init"));
            let mut step = IndexMap::new();
            step.insert(
                "load".into(),
                E::ite(
                    C::le(load.clone(), lo.clone()),
                    hi.clone(),
                    E::ite(
                        C::le(hi.clone(), load.clone()),
                        E::add(lo.clone(), E::konst(1)),
                        lo.clone(),
                    ),
                ),
            );
            step.insert(
                "tokens".into(),
                E::ite(
                    C::le(load.clone(), lo.clone()),
                    E::add(tokens.clone(), E::konst(refill)),
                    E::ite(
                        C::le(hi.clone(), load.clone()),
                        E::ite(
                            C::eq(op_e.clone(), E::konst(1)),
                            E::sub(tokens.clone(), E::konst(3)),
                            E::sub(tokens.clone(), E::konst(2)),
                        ),
                        E::sub(tokens, E::konst(1)),
                    ),
                ),
            );
            make_empty_machine(
                &format!("hysteresis_energy_r{refill}"),
                vec!["lo", "hi", "init"],
                vec!["op"],
                st,
                step,
                Some(C::lt(E::add(lo.clone(), E::konst(1)), hi.clone())),
                Some(C::le(op_e, E::konst(1))),
            )
        };

        let safe_e = make_hyst_energy(4);
        let safe_res = synthesize_energy_invariant(&safe_e, &[], &E::var("tokens"), "", &mut opts);
        assert!(safe_res.proven && safe_res.checked, "expected proven hysteresis energy law, got {:?}", safe_res.why);
        let law = safe_res.law.expect("must synthesize energy law");
        let recheck = prove_laws(&safe_e, &[law], &mut opts);
        assert!(recheck.proven && recheck.checked);

        let bad_e = make_hyst_energy(3);
        let bad_res = synthesize_energy_invariant(&bad_e, &[], &E::var("tokens"), "", &mut opts);
        assert!(!bad_res.proven);
        let cex = bad_res.counterexample.expect("must replay broken hysteresis starving cycle");
        assert_eq!(cex.cycle_mean, BigRat::new(BigInt::from(-1i64), BigInt::from(3i64)));
        assert!(!cex.trace.is_empty());
        assert_eq!(cex.final_resource, 0);
        // Independently replay counterexample on reference interpreter!
        let mut st = init_state(&bad_e, &cex.params).expect("init_state must succeed");
        for req in &cex.trace {
            assert_eq!(allowed(&bad_e, &cex.params, &st, req).ok(), Some(true));
            let (next, _) = step_state(&bad_e, &cex.params, &st, req).expect("step must succeed");
            st = next;
        }
        assert_eq!(st.scalars.get("tokens").copied(), Some(0));
    }

    #[test]
    fn cegar_spurious_cycle_cooldown_loop_energy_and_broken_nonterm() {
        // 1. Cooldown loop with ONLY `cooldown == 0` in AST & ZERO extra laws:
        // CEGAR detects spurious abstract cycle `M0 -> M1 -> M0`, synthesizes `cooldown <= 1`,
        // and proves termination strictly in `gdp_wired_kernel`!
        let cd = E::var("cooldown");
        let work = E::var("work");
        let mut state = IndexMap::new();
        state.insert("cooldown".into(), E::konst(0));
        state.insert("work".into(), E::var("n"));
        let mut body = IndexMap::new();
        body.insert(
            "cooldown".into(),
            E::ite(C::eq(cd.clone(), E::konst(0)), E::konst(2), E::sub(cd.clone(), E::konst(1))),
        );
        body.insert(
            "work".into(),
            E::ite(
                C::eq(cd.clone(), E::konst(0)),
                E::add(work.clone(), E::konst(1)),
                E::sub(work.clone(), E::konst(1)),
            ),
        );
        let lp = Loop {
            name: "cegar_cooldown_drain".into(),
            params: vec!["n".into()],
            inputs: vec![],
            state: state.clone(),
            cond: C::lt(E::konst(0), work.clone()),
            body,
            pre: None,
            assume: None,
        };
        let mut opts = ProveOptions::default();
        let rank = crate::find_rank(&lp, &[], &mut opts)
            .expect("CEGAR predicate game-synth must prove cooldown loop with zero laws");
        let v = prove_loop(&lp, &[], &rank, &mut opts);
        assert!(v.proven && v.checked);

        // 1b. Symbolic-threshold cooldown loop (`cooldown <= lo`, unbounded `lo`, ZERO extra laws!):
        // Explicit discrete mode tables cannot handle symbolic `lo`; CEGAR refines `cooldown <= lo + 1`!
        let lo = E::var("lo");
        let mut sym_state = IndexMap::new();
        sym_state.insert("cooldown".into(), lo.clone());
        sym_state.insert("work".into(), E::var("n"));
        let mut sym_body = IndexMap::new();
        sym_body.insert(
            "cooldown".into(),
            E::ite(
                C::le(cd.clone(), lo.clone()),
                E::add(lo.clone(), E::konst(2)),
                E::sub(cd.clone(), E::konst(1)),
            ),
        );
        sym_body.insert(
            "work".into(),
            E::ite(
                C::le(cd.clone(), lo),
                E::add(work.clone(), E::konst(1)),
                E::sub(work.clone(), E::konst(1)),
            ),
        );
        let sym_lp = Loop {
            name: "cegar_sym_cooldown_drain".into(),
            params: vec!["n".into(), "lo".into()],
            inputs: vec![],
            state: sym_state,
            cond: C::lt(E::konst(0), work.clone()),
            body: sym_body,
            pre: None,
            assume: None,
        };
        let sym_rank = crate::find_rank(&sym_lp, &[], &mut opts)
            .expect("CEGAR predicate game-synth must prove symbolic cooldown loop with zero laws");
        let sym_v = prove_loop(&sym_lp, &[], &sym_rank, &mut opts);
        assert!(sym_v.proven && sym_v.checked);

        // Broken starving cooldown loop (`work += 2` at `cooldown == 0`, `-1, -1` -> net 0):
        let mut bad_body = IndexMap::new();
        bad_body.insert(
            "cooldown".into(),
            E::ite(C::eq(cd.clone(), E::konst(0)), E::konst(2), E::sub(cd.clone(), E::konst(1))),
        );
        bad_body.insert(
            "work".into(),
            E::ite(
                C::eq(cd.clone(), E::konst(0)),
                E::add(work.clone(), E::konst(2)),
                E::sub(work.clone(), E::konst(1)),
            ),
        );
        let bad_lp = Loop {
            name: "broken_cegar_cooldown".into(),
            params: vec!["n".into()],
            inputs: vec![],
            state,
            cond: C::lt(E::konst(0), work),
            body: bad_body,
            pre: None,
            assume: None,
        };
        let recur = synthesize_loop_nonterm_with_games(&bad_lp, &mut opts)
            .expect("must find kernel-verified Recur for broken cooldown loop");
        assert!(check_recur(&bad_lp, &recur));

        // 2. CEGAR-refined energy bucket (ONLY `cooldown == 0` in AST!):
        let make_cb = |refill: u64| -> Machine {
            let tokens = E::var("tokens");
            let mut st = IndexMap::new();
            st.insert("cooldown".into(), E::konst(0));
            st.insert("tokens".into(), E::var("init"));
            let mut step = IndexMap::new();
            step.insert(
                "cooldown".into(),
                E::ite(C::eq(cd.clone(), E::konst(0)), E::konst(3), E::sub(cd.clone(), E::konst(1))),
            );
            step.insert(
                "tokens".into(),
                E::ite(
                    C::eq(cd.clone(), E::konst(0)),
                    E::add(tokens.clone(), E::konst(refill)),
                    E::sub(tokens, E::konst(1)),
                ),
            );
            make_empty_machine(
                &format!("cegar_cooldown_bucket_r{refill}"),
                vec!["init"],
                vec!["tick"],
                st,
                step,
                None,
                Some(C::le(E::var("tick"), E::konst(0))),
            )
        };

        let mut cb_opts = ProveOptions::default();
        let safe_cb = make_cb(3);
        let safe_cb_res = synthesize_energy_invariant_predicates(&safe_cb, &[], &E::var("tokens"), &mut cb_opts);
        assert!(safe_cb_res.proven && safe_cb_res.checked, "expected CEGAR-proven cooldown bucket, got {:?}", safe_cb_res.why);
        assert!(safe_cb_res.cegar_rounds >= 2);
        let mut verify_laws = safe_cb_res.helper_laws.clone();
        verify_laws.push(safe_cb_res.law.expect("must return energy law"));
        let rv = prove_laws(&safe_cb, &verify_laws, &mut cb_opts);
        assert!(rv.proven && rv.checked);

        let mut bad_cb_opts = ProveOptions::default();
        let bad_cb = make_cb(2);
        let bad_cb_res = synthesize_energy_invariant_predicates(&bad_cb, &[], &E::var("tokens"), &mut bad_cb_opts);
        assert!(!bad_cb_res.proven);
        let cex = bad_cb_res.counterexample.expect("must replay starving cooldown bucket");
        assert_eq!(cex.cycle_mean, BigRat::new(BigInt::from(-1i64), BigInt::from(4i64)));
        assert_eq!(cex.final_resource, 0);
    }

    #[test]
    fn multi_tier_retry_backoff_and_queue_drain_zero_mode_liveness() {
        // 1. Multi-tier retry/backoff counter (`attempts < 3`, `cooldown == 0`, unbounded `backoff`, zero mode var!)
        let att = E::var("attempts");
        let cd = E::var("cooldown");
        let work = E::var("work");
        let bo = E::var("backoff");
        let op = E::var("op");
        let act = C::and(vec![C::eq(op.clone(), E::konst(1)), C::lt(E::konst(0), work.clone())]);
        let cooling = C::lt(E::konst(0), cd.clone());
        let act_ready = C::and(vec![act.clone(), C::not(cooling.clone())]);

        let mut st = IndexMap::new();
        st.insert("attempts".into(), E::konst(0));
        st.insert("cooldown".into(), E::konst(0));
        st.insert("work".into(), E::var("n"));
        let mut step = IndexMap::new();
        step.insert(
            "cooldown".into(),
            E::ite(
                act,
                E::ite(
                    cooling,
                    E::sub(cd.clone(), E::konst(1)),
                    E::ite(C::lt(att.clone(), E::konst(3)), bo, E::konst(0)),
                ),
                cd,
            ),
        );
        step.insert(
            "attempts".into(),
            E::ite(
                act_ready.clone(),
                E::ite(
                    C::eq(att.clone(), E::konst(0)),
                    E::konst(1),
                    E::ite(
                        C::eq(att.clone(), E::konst(1)),
                        E::konst(2),
                        E::ite(C::lt(att.clone(), E::konst(3)), E::konst(3), E::konst(0)),
                    ),
                ),
                att.clone(),
            ),
        );
        step.insert(
            "work".into(),
            E::ite(
                act_ready,
                E::ite(
                    C::eq(att, E::konst(0)),
                    E::add(work.clone(), E::konst(1)),
                    E::sub(work.clone(), E::konst(1)),
                ),
                work.clone(),
            ),
        );
        let m_retry = make_empty_machine(
            "multi_tier_retry_backoff",
            vec!["n", "backoff"],
            vec!["op"],
            st,
            step,
            None,
            Some(C::le(op.clone(), E::konst(1))),
        );
        let mut hreq = IndexMap::new();
        hreq.insert("op".into(), E::konst(1));
        let mut opts = ProveOptions::default();
        let (v_retry, r_retry) = crate::find_leads_to(
            &m_retry,
            &[],
            &C::lt(E::konst(0), work.clone()),
            &C::eq(work, E::konst(0)),
            vec![Helpful { when: None, request: hreq.clone() }],
            Fairness::Weak,
            &mut opts,
        );
        assert!(v_retry.proven && v_retry.checked, "expected proven multi-tier retry, got {:?}", v_retry);
        assert!(r_retry.is_some());

        // 2. Threshold-gated queue drain (`inflight == 0` / `inflight >= cap`, symbolic `cap > 1`, zero mode var!)
        let q = E::var("queued");
        let inf = E::var("inflight");
        let cap = E::var("cap");
        let act_q = C::and(vec![C::eq(op.clone(), E::konst(1)), C::lt(E::konst(0), q.clone())]);
        let mut st_q = IndexMap::new();
        st_q.insert("queued".into(), E::var("n"));
        st_q.insert("inflight".into(), E::konst(0));
        let mut step_q = IndexMap::new();
        step_q.insert(
            "inflight".into(),
            E::ite(
                act_q.clone(),
                E::ite(
                    C::eq(inf.clone(), E::konst(0)),
                    cap.clone(),
                    E::ite(C::le(cap.clone(), inf.clone()), E::konst(1), E::konst(0)),
                ),
                inf.clone(),
            ),
        );
        step_q.insert(
            "queued".into(),
            E::ite(
                act_q,
                E::ite(
                    C::eq(inf, E::konst(0)),
                    E::add(q.clone(), E::konst(1)),
                    E::sub(q.clone(), E::konst(1)),
                ),
                q.clone(),
            ),
        );
        let m_queue = make_empty_machine(
            "threshold_gated_queue_drain",
            vec!["n", "cap"],
            vec!["op"],
            st_q,
            step_q,
            Some(C::lt(E::konst(1), cap)),
            Some(C::le(op, E::konst(1))),
        );
        let (v_q, r_q) = crate::find_leads_to(
            &m_queue,
            &[],
            &C::lt(E::konst(0), q.clone()),
            &C::eq(q, E::konst(0)),
            vec![Helpful { when: None, request: hreq }],
            Fairness::Weak,
            &mut opts,
        );
        assert!(v_q.proven && v_q.checked, "expected proven queue drain, got {:?}", v_q);
        assert!(r_q.is_some());
    }

    #[test]
    fn dual_bucket_credit_drainer_zero_mode_energy_and_loop() {
        // 1. Dual-bucket credit energy invariant (`tankA == 0` AND `tankB == 0`, symbolic `capA > 0, capB > 0`)
        let make_db = |refill: u64| -> Machine {
            let credits = E::var("credits");
            let ta = E::var("tankA");
            let tb = E::var("tankB");
            let ca = E::var("capA");
            let cb = E::var("capB");
            let both_empty = C::and(vec![C::eq(ta.clone(), E::konst(0)), C::eq(tb.clone(), E::konst(0))]);
            let a_full = C::lt(E::konst(0), ta.clone());
            let mut st = IndexMap::new();
            st.insert("credits".into(), E::var("init"));
            st.insert("tankA".into(), E::konst(0));
            st.insert("tankB".into(), E::konst(0));
            let mut step = IndexMap::new();
            step.insert(
                "tankA".into(),
                E::ite(both_empty.clone(), ca.clone(), E::ite(a_full.clone(), E::konst(0), ta)),
            );
            step.insert(
                "tankB".into(),
                E::ite(both_empty.clone(), cb.clone(), E::ite(a_full, tb, E::konst(0))),
            );
            step.insert(
                "credits".into(),
                E::ite(
                    both_empty,
                    E::add(credits.clone(), E::konst(refill)),
                    E::sub(credits, E::konst(3)),
                ),
            );
            make_empty_machine(
                &format!("dual_bucket_r{refill}"),
                vec!["init", "capA", "capB"],
                vec!["tick"],
                st,
                step,
                Some(C::and(vec![C::lt(E::konst(0), ca), C::lt(E::konst(0), cb)])),
                Some(C::le(E::var("tick"), E::konst(0))),
            )
        };

        let mut opts = ProveOptions::default();
        let safe_db = make_db(6);
        let safe_res = synthesize_energy_invariant(&safe_db, &[], &E::var("credits"), "", &mut opts);
        assert!(safe_res.proven && safe_res.checked, "expected proven dual-bucket law, got {:?}", safe_res.why);
        let rv = prove_laws(&safe_db, &[safe_res.law.expect("must have law")], &mut opts);
        assert!(rv.proven && rv.checked);

        let bad_db = make_db(5);
        let bad_res = synthesize_energy_invariant(&bad_db, &[], &E::var("credits"), "", &mut opts);
        assert!(!bad_res.proven);
        let cex = bad_res.counterexample.expect("must replay starving dual-bucket");
        assert_eq!(cex.cycle_mean, BigRat::new(BigInt::from(-1i64), BigInt::from(3i64)));
        assert_eq!(cex.final_resource, 0);
        let mut st = init_state(&bad_db, &cex.params).expect("init_state must succeed");
        for req in &cex.trace {
            assert_eq!(allowed(&bad_db, &cex.params, &st, req).ok(), Some(true));
            let (next, _) = step_state(&bad_db, &cex.params, &st, req).expect("step must succeed");
            st = next;
        }
        assert_eq!(st.scalars.get("credits").copied(), Some(0));

        // 2. Dual-bucket amortized loop drainer (no linear rank over `(primary, secondary)` exists!)
        let p = E::var("primary");
        let s = E::var("secondary");
        let p1_spos = C::and(vec![C::eq(p.clone(), E::konst(1)), C::lt(E::konst(0), s.clone())]);
        let mut l_state = IndexMap::new();
        l_state.insert("primary".into(), E::var("a"));
        l_state.insert("secondary".into(), E::var("b"));
        let mut l_body = IndexMap::new();
        l_body.insert(
            "primary".into(),
            E::ite(
                C::eq(p.clone(), E::konst(0)),
                E::konst(1),
                E::ite(p1_spos.clone(), E::add(p.clone(), E::konst(2)), E::sub(p.clone(), E::konst(2))),
            ),
        );
        l_body.insert(
            "secondary".into(),
            E::ite(p1_spos, E::sub(s.clone(), E::konst(1)), s.clone()),
        );
        let db_loop = Loop {
            name: "dual_bucket_amortized_drain".into(),
            params: vec!["a".into(), "b".into()],
            inputs: vec![],
            state: l_state,
            cond: C::or(vec![C::lt(E::konst(0), p), C::lt(E::konst(0), s)]),
            body: l_body,
            pre: None,
            assume: None,
        };
        let rank = crate::find_rank(&db_loop, &[], &mut opts)
            .expect("must find predicate-abstracted amortized rank for dual-bucket loop");
        let v_lp = prove_loop(&db_loop, &[], &rank, &mut opts);
        assert!(v_lp.proven && v_lp.checked);
    }
}

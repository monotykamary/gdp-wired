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
    comparisons_in_c, comparisons_in_e, eval_loop_c, eval_loop_e, init_loop_env, is_plain_e,
    loop_constants, machine_constants, mentions_any_e, pretty_e, simp_c_const, simp_e_const,
    step_loop_env,
};
use gdp_wired_ir::{
    BigInt, BigRat, C, E, Env, Fairness, Helpful, Law, Liveness, Loop, Machine, Recur, Request,
    SeededRng, State, Verdict, allowed, eval_c, eval_e, eval_law, init_state, step_state,
};
use gdp_wired_kernel::{Subst, check_recur, kernel_true_c, liveness_helpful, plain_of, recur_goal, subst_e};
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

    for _ in 0..40 {
        if steps.len() >= 220 {
            break;
        }
        let mut params = Env::new();
        for p in &plain.params {
            params.insert(p.clone(), pool[rng.next_below(pool.len() as u64) as usize]);
        }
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
        let mut params = Env::new();
        for p in &plain.params {
            params.insert(p.clone(), pool[rng.next_below(pool.len() as u64) as usize]);
        }
        if let Some(pre) = &plain.pre {
            if !matches!(eval_c(pre, &params, &State::default(), &plain), Ok(true)) {
                continue;
            }
        }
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
    let mut edges: Vec<(Env, Env, bool)> = Vec::new();

    for _ in 0..40 {
        let mut params = Env::new();
        for p in &lp.params {
            params.insert(p.clone(), pool[rng.next_below(pool.len() as u64) as usize]);
        }
        let Some(mut env) = init_loop_env(lp, &params) else {
            continue;
        };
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
            edges.push((env.clone(), next.clone(), exits));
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
        let mut env = Env::new();
        for p in &lp.params {
            env.insert(p.clone(), pool[rng.next_below(pool.len() as u64) as usize]);
        }
        if let Some(pre) = &lp.pre {
            if !matches!(eval_loop_c(pre, &env), Ok(true)) {
                continue;
            }
        }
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
            edges.push((env, next, exits));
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
    for i in 0..state_vars.len().min(5) {
        for j in (i + 1)..state_vars.len().min(5) {
            push_obs(E::add(
                E::var(state_vars[i].clone()),
                E::var(state_vars[j].clone()),
            ));
        }
    }

    let mut tried: HashSet<String> = HashSet::new();
    for _round in 0..4 {
        if opts.budget.exhausted() {
            break;
        }
        let mut learned = false;
        for mv in &state_vars {
            let m_vals_set: BTreeSet<u64> = edges
                .iter()
                .flat_map(|(s, t, _)| [s.get(mv).copied().unwrap_or(0), t.get(mv).copied().unwrap_or(0)])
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
            for (s, t, exits) in &edges {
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
                for (s, t, exits) in &edges {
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
                        edges.push((st, next, exits));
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

    for trial in 0..24 {
        if opts.budget.exhausted() {
            break;
        }
        let bound = if trial < 8 { 3u64 } else { 6u64 };
        let mut ps = Env::new();
        for p in &lp.params {
            let v = if trial < 3 {
                trial as u64
            } else {
                rng.next_below(bound + 1)
            };
            ps.insert(p.clone(), v);
        }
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
    pub min_credits: BTreeMap<u64, BigInt>,
    pub energy_solution: Option<EnergySolution>,
    pub counterexample: Option<EnergyCounterexample>,
    pub why: Option<String>,
}

/// Synthesizes an exact mode-indexed energy invariant `resource >= c(mode)` via `solve_energy_game`
/// and strictly verifies it through `gdp_wired_solver::prove_laws` (or replays a concrete negative-mean
/// starving cycle on `init_state`/`allowed`/`step_state`).
pub fn synthesize_energy_invariant(
    m: &Machine,
    laws: &[Law],
    resource: &E,
    mode_var: &str,
    opts: &mut ProveOptions,
) -> EnergyInvariantVerdict {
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
            min_credits: BTreeMap::new(),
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
            min_credits,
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
        min_credits: BTreeMap::new(),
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
}

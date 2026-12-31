//! Typed Ordered-Collection / Price-Time Priority Order-Book Primitive (`ordered_book`)
//! backed by `lean-kernel/foundations/SortedArray.lean` (`askLe`, `bidLe`, FIFO `insertSorted`,
//! `popBest`, `crossing_iff_best_crosses`) — exact Rust twin of `core/ordered-book.ts`.
//!
//! Targets the Trading / Matching Engine row of `research/ROADMAP.md` Section 4:
//! - Executable `SortedArray` reference primitives (`Order`, `ask_le`, `bid_le`, `insert_sorted`,
//!   `insert_ask`, `insert_bid`, `best_order`, `pop_best`, `remove_first`, `is_sorted`, `books_cross`).
//! - Kernel-checked matching-engine rule builder (`ordered_book`) with shared step flags proving
//!   price-time priority, FIFO tie-breaking, no-crossed-book, best-ask/best-bid monotonicity,
//!   limit-price protection, and quantity + notional conservation automatically via `gdp-wired-kernel`.
//! - Concrete minimized counterexample traces for broken matching-engine variants (`LifoBug`,
//!   `CrossedBookBug`, `MissingPriceCheckBug`, `UnsortedInsertBug`, `QuantityLeakBug`).
//! - Optional Lean 4.37.1 export (`export_ordered_book_lean`) citing `GdpFoundations.SortedArray`.

use gdp_wired_discover::{BmcOptions, find_bounded_run, minimize_run};
use gdp_wired_ir::{
    Cond, Counterexample, Env, Law, Machine, Request, RuleBuilder, State, StepLaw, StepWhen,
    Term, Verdict, all, allowed, any, eval_c, eval_law, init_state, step_state, when,
};
use gdp_wired_solver::{ProveOptions, prove_laws, prove_step_laws};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, HashSet, VecDeque};

// --- 1. Reference `SortedArray.lean` Primitives (1:1 executable twin) ----------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Order {
    pub id: u64,
    pub price: u64,
    pub seq: u64,
    pub qty: u64,
}

/// Ask-side price-time priority: lower price first, then earlier sequence number (`SortedArray.askLeB`).
pub fn ask_le(a: &Order, b: &Order) -> bool {
    a.price < b.price || (a.price == b.price && a.seq <= b.seq)
}

/// Bid-side price-time priority: higher price first, then earlier sequence number (`SortedArray.bidLeB`).
pub fn bid_le(a: &Order, b: &Order) -> bool {
    b.price < a.price || (a.price == b.price && a.seq <= b.seq)
}

/// FIFO-stable order-preserving insertion (`SortedArray.insertSorted`).
pub fn insert_sorted<T: Clone, F: Fn(&T, &T) -> bool>(le_b: F, x: T, list: &[T]) -> Vec<T> {
    let mut out = Vec::with_capacity(list.len() + 1);
    let mut inserted = false;
    for y in list {
        if !inserted && !le_b(y, &x) {
            out.push(x.clone());
            inserted = true;
        }
        out.push(y.clone());
    }
    if !inserted {
        out.push(x);
    }
    out
}

pub fn insert_ask(o: Order, asks: &[Order]) -> Vec<Order> {
    insert_sorted(ask_le, o, asks)
}

pub fn insert_bid(o: Order, bids: &[Order]) -> Vec<Order> {
    insert_sorted(bid_le, o, bids)
}

pub fn best_order(list: &[Order]) -> Option<Order> {
    list.first().copied()
}

pub fn pop_best(list: &[Order]) -> Option<(Order, Vec<Order>)> {
    let first = *list.first()?;
    Some((first, list[1..].to_vec()))
}

pub fn remove_first<T: Clone, F: Fn(&T) -> bool>(pred: F, list: &[T]) -> Vec<T> {
    if let Some(idx) = list.iter().position(pred) {
        let mut out = Vec::with_capacity(list.len() - 1);
        out.extend_from_slice(&list[..idx]);
        out.extend_from_slice(&list[idx + 1..]);
        out
    } else {
        list.to_vec()
    }
}

/// Computable adjacency sortedness check (`SortedArray.isSortedB`).
pub fn is_sorted<T, F: Fn(&T, &T) -> bool>(le_b: F, list: &[T]) -> bool {
    list.windows(2).all(|w| le_b(&w[0], &w[1]))
}

/// Exact crossing check matching `SortedArray.crossing_iff_best_crosses`.
pub fn books_cross(bids: &[Order], asks: &[Order]) -> bool {
    match (best_order(bids), best_order(asks)) {
        (Some(b0), Some(a0)) => a0.price <= b0.price,
        _ => false,
    }
}

// --- 2. Matching Engine Spec, Rule Construction & Verification -----------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum OrderBookVariant {
    Valid,
    LifoBug,
    CrossedBookBug,
    MissingPriceCheckBug,
    UnsortedInsertBug,
    QuantityLeakBug,
}

impl OrderBookVariant {
    pub fn slug(&self) -> &'static str {
        match self {
            Self::Valid => "valid",
            Self::LifoBug => "lifo-bug",
            Self::CrossedBookBug => "crossed-book-bug",
            Self::MissingPriceCheckBug => "missing-price-check-bug",
            Self::UnsortedInsertBug => "unsorted-insert-bug",
            Self::QuantityLeakBug => "quantity-leak-bug",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum OrderBookOp {
    LimitBid = 0,
    LimitAsk = 1,
    CancelBestBid = 2,
    CancelBestAsk = 3,
}

impl OrderBookOp {
    pub fn from_u64(v: u64) -> Self {
        match v {
            0 => Self::LimitBid,
            1 => Self::LimitAsk,
            2 => Self::CancelBestBid,
            _ => Self::CancelBestAsk,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct OrderedBookSpec {
    pub name: String,
    pub capacity: usize,
    pub tick_size: u64,
    pub track_notional: bool,
    pub variant: OrderBookVariant,
}

impl Default for OrderedBookSpec {
    fn default() -> Self {
        Self::new(OrderBookVariant::Valid)
    }
}

impl OrderedBookSpec {
    pub fn new(variant: OrderBookVariant) -> Self {
        Self {
            name: format!("ordered-book-{}-cap2", variant.slug()),
            capacity: 2,
            tick_size: 1,
            track_notional: true,
            variant,
        }
    }

    pub fn with_capacity(mut self, capacity: usize) -> Self {
        assert!((2..=6).contains(&capacity), "capacity must be in 2..=6");
        self.capacity = capacity;
        self.name = format!("ordered-book-{}-cap{capacity}", self.variant.slug());
        self
    }

    pub fn with_tick_size(mut self, tick_size: u64) -> Self {
        assert!(tick_size >= 1, "tick_size must be >= 1");
        self.tick_size = tick_size;
        self
    }

    pub fn with_notional(mut self, track_notional: bool) -> Self {
        self.track_notional = track_notional;
        self
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct DecodedOrderBookStep {
    pub op: OrderBookOp,
    pub price: u64,
    pub qty: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum ViolationKind {
    Invariant,
    StepLaw,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct OrderBookCounterexample {
    pub violated_law: String,
    pub kind: ViolationKind,
    pub steps: Vec<DecodedOrderBookStep>,
    pub final_state: BTreeMap<String, u64>,
    pub minimized: bool,
}

#[derive(Clone, Debug)]
pub struct OrderedBookVerification {
    pub variant: OrderBookVariant,
    pub proven: bool,
    pub checked: bool,
    pub core_verdict: Verdict,
    pub notional_verdict: Option<Verdict>,
    pub step_verdict: Option<Verdict>,
    pub counterexample: Option<OrderBookCounterexample>,
}

#[derive(Clone, Debug)]
pub struct OrderedBookModel {
    pub spec: OrderedBookSpec,
    pub machine: Machine,
    pub core_laws: Vec<Law>,
    pub notional_laws: Vec<Law>,
    pub step_laws: Vec<StepLaw>,
}

fn slot_name(side: char, field: char, i: usize) -> String {
    format!("{side}{field}{i}")
}

fn post(name: &str) -> Term {
    Term::var(format!("{name}'"))
}

fn sum_terms(ts: Vec<Term>) -> Term {
    let mut iter = ts.into_iter();
    let first = iter.next().unwrap_or_else(|| Term::konst(0));
    iter.fold(first, |acc, t| acc + t)
}

/// Builds a typed, kernel-verifiable price-time priority order-book matching engine backed by
/// `lean-kernel/foundations/SortedArray.lean`.
pub fn ordered_book(spec: OrderedBookSpec) -> OrderedBookModel {
    assert!((2..=6).contains(&spec.capacity), "capacity must be in 2..=6");
    assert!(spec.tick_size >= 1, "tick_size must be >= 1");

    let cap = spec.capacity;
    let cap_u64 = cap as u64;
    let mut rb = RuleBuilder::new(&spec.name);

    let op = rb.input("op");
    let price = rb.input("price");
    let qty = rb.input("qty");

    let base_assume = all([op.at_most(3u64), price.at_least(1u64), qty.at_least(1u64)]);
    let assume_c = if spec.tick_size > 1 {
        base_assume.and(price.clone().mod_by(spec.tick_size).eq_to(0u64))
    } else {
        base_assume
    };
    rb.assume(assume_c);

    let b_count = rb.state("bCount", 0u64);
    let a_count = rb.state("aCount", 0u64);
    let next_seq = rb.state("nextSeq", 0u64);
    let bid_sub_q = rb.state("bidSubQ", 0u64);
    let bid_filled_q = rb.state("bidFilledQ", 0u64);
    let bid_canc_q = rb.state("bidCancQ", 0u64);
    let ask_sub_q = rb.state("askSubQ", 0u64);
    let ask_filled_q = rb.state("askFilledQ", 0u64);
    let ask_canc_q = rb.state("askCancQ", 0u64);
    let total_sub_q = rb.state("totalSubmittedQ", 0u64);
    let total_matched_q = rb.state("totalMatchedQ", 0u64);
    let total_canc_q = rb.state("totalCancelledQ", 0u64);

    let mut bp = Vec::with_capacity(cap);
    let mut bs = Vec::with_capacity(cap);
    let mut bq = Vec::with_capacity(cap);
    let mut ap = Vec::with_capacity(cap);
    let mut a_s = Vec::with_capacity(cap);
    let mut aq = Vec::with_capacity(cap);

    for i in 0..cap {
        bp.push(rb.state(slot_name('b', 'P', i), 0u64));
        bs.push(rb.state(slot_name('b', 'S', i), 0u64));
        bq.push(rb.state(slot_name('b', 'Q', i), 0u64));
        ap.push(rb.state(slot_name('a', 'P', i), 0u64));
        a_s.push(rb.state(slot_name('a', 'S', i), 0u64));
        aq.push(rb.state(slot_name('a', 'Q', i), 0u64));
    }

    let notional_vars = if spec.track_notional {
        Some((
            rb.state("bidSubN", 0u64),
            rb.state("bidFilledN", 0u64),
            rb.state("bidCancN", 0u64),
            rb.state("askSubN", 0u64),
            rb.state("askFilledN", 0u64),
            rb.state("askCancN", 0u64),
        ))
    } else {
        None
    };

    // Shared step flags (mirrors TS `.flags(...)` so CDCL splits each predicate once per step)
    let is_bid = rb.flag("isBid", op.eq_to(OrderBookOp::LimitBid as u64));
    let is_ask = rb.flag("isAsk", op.eq_to(OrderBookOp::LimitAsk as u64));
    let bid_match = rb.flag(
        "bidMatch",
        match spec.variant {
            OrderBookVariant::CrossedBookBug => Cond::no(),
            OrderBookVariant::MissingPriceCheckBug => is_bid.clone().and(a_count.gt(0u64)),
            _ => is_bid
                .clone()
                .and(a_count.gt(0u64))
                .and(price.at_least(ap[0].clone())),
        },
    );
    let ask_match = rb.flag(
        "askMatch",
        match spec.variant {
            OrderBookVariant::CrossedBookBug => Cond::no(),
            OrderBookVariant::MissingPriceCheckBug => is_ask.clone().and(b_count.gt(0u64)),
            _ => is_ask
                .clone()
                .and(b_count.gt(0u64))
                .and(price.at_most(bp[0].clone())),
        },
    );
    let canc_bid = rb.flag(
        "cancBid",
        op.eq_to(OrderBookOp::CancelBestBid as u64)
            .and(b_count.gt(0u64)),
    );
    let canc_ask = rb.flag(
        "cancAsk",
        op.eq_to(OrderBookOp::CancelBestAsk as u64)
            .and(a_count.gt(0u64)),
    );

    let mut b_pre = Vec::with_capacity(cap);
    let mut a_pre = Vec::with_capacity(cap);
    for i in 0..cap {
        let bp_c = match spec.variant {
            OrderBookVariant::LifoBug => price.at_least(bp[i].clone()),
            OrderBookVariant::UnsortedInsertBug => Cond::no(),
            _ => price.gt(bp[i].clone()),
        };
        let ap_c = match spec.variant {
            OrderBookVariant::LifoBug => price.at_most(ap[i].clone()),
            OrderBookVariant::UnsortedInsertBug => Cond::no(),
            _ => price.lt(ap[i].clone()),
        };
        b_pre.push(rb.flag(format!("bPre{i}"), bp_c));
        a_pre.push(rb.flag(format!("aPre{i}"), ap_c));
    }

    let bid_ins = rb.flag(
        "bidIns",
        is_bid
            .clone()
            .and(bid_match.clone().not())
            .and(b_count.lt(cap_u64)),
    );
    let bid_rej = rb.flag(
        "bidRej",
        is_bid
            .clone()
            .and(bid_match.clone().not())
            .and(b_count.at_least(cap_u64)),
    );
    let ask_ins = rb.flag(
        "askIns",
        is_ask
            .clone()
            .and(ask_match.clone().not())
            .and(a_count.lt(cap_u64)),
    );
    let ask_rej = rb.flag(
        "askRej",
        is_ask
            .clone()
            .and(ask_match.clone().not())
            .and(a_count.at_least(cap_u64)),
    );
    let full_ask = qty.at_least(aq[0].clone());
    let full_bid = qty.at_least(bq[0].clone());
    let pop_ask = rb.flag("popAsk", canc_ask.clone().or(bid_match.clone().and(full_ask.clone())));
    let part_ask = rb.flag("partAsk", bid_match.clone().and(full_ask.not()));
    let pop_bid = rb.flag("popBid", canc_bid.clone().or(ask_match.clone().and(full_bid.clone())));
    let part_bid = rb.flag("partBid", ask_match.clone().and(full_bid.not()));

    let bid_not_earlier = |i: usize| -> Cond {
        if i == 0 {
            return Cond::yes();
        }
        all((0..i).map(|j| b_count.gt(j as u64).and(b_pre[j].clone().not())))
    };
    let ask_not_earlier = |i: usize| -> Cond {
        if i == 0 {
            return Cond::yes();
        }
        all((0..i).map(|j| a_count.gt(j as u64).and(a_pre[j].clone().not())))
    };

    let mut b_land = Vec::with_capacity(cap);
    let mut a_land = Vec::with_capacity(cap);
    let mut b_shift: Vec<Option<Cond>> = Vec::with_capacity(cap);
    let mut a_shift: Vec<Option<Cond>> = Vec::with_capacity(cap);
    for i in 0..cap {
        let bl = bid_not_earlier(i).and(
            b_count
                .eq_to(i as u64)
                .or(b_count.gt(i as u64).and(b_pre[i].clone())),
        );
        let al = ask_not_earlier(i).and(
            a_count
                .eq_to(i as u64)
                .or(a_count.gt(i as u64).and(a_pre[i].clone())),
        );
        b_land.push(rb.flag(format!("bLand{i}"), bl));
        a_land.push(rb.flag(format!("aLand{i}"), al));
        if i > 0 {
            b_shift.push(Some(rb.flag(
                format!("bShift{i}"),
                bid_not_earlier(i).not().and(b_count.at_least(i as u64)),
            )));
            a_shift.push(Some(rb.flag(
                format!("aShift{i}"),
                ask_not_earlier(i).not().and(a_count.at_least(i as u64)),
            )));
        } else {
            b_shift.push(None);
            a_shift.push(None);
        }
    }

    let fill_against_ask = when(part_ask.clone(), qty.clone(), aq[0].clone());
    let fill_against_bid = when(part_bid.clone(), qty.clone(), bq[0].clone());

    rb.set_state(
        &b_count,
        when(
            bid_ins.clone(),
            b_count.clone() + 1,
            when(pop_bid.clone(), b_count.clone() - 1, b_count.clone()),
        ),
    );
    rb.set_state(
        &a_count,
        when(
            ask_ins.clone(),
            a_count.clone() + 1,
            when(pop_ask.clone(), a_count.clone() - 1, a_count.clone()),
        ),
    );
    rb.set_state(
        &next_seq,
        when(
            bid_ins.clone().or(ask_ins.clone()),
            next_seq.clone() + 1,
            next_seq.clone(),
        ),
    );

    rb.set_state(
        &bid_sub_q,
        when(bid_ins.clone(), bid_sub_q.clone() + qty.clone(), bid_sub_q.clone()),
    );
    rb.set_state(
        &bid_filled_q,
        when(
            ask_match.clone(),
            bid_filled_q.clone() + fill_against_bid.clone(),
            bid_filled_q.clone(),
        ),
    );
    rb.set_state(
        &bid_canc_q,
        when(canc_bid.clone(), bid_canc_q.clone() + bq[0].clone(), bid_canc_q.clone()),
    );
    rb.set_state(
        &ask_sub_q,
        when(ask_ins.clone(), ask_sub_q.clone() + qty.clone(), ask_sub_q.clone()),
    );
    rb.set_state(
        &ask_filled_q,
        when(
            bid_match.clone(),
            ask_filled_q.clone() + fill_against_ask.clone(),
            ask_filled_q.clone(),
        ),
    );
    rb.set_state(
        &ask_canc_q,
        when(canc_ask.clone(), ask_canc_q.clone() + aq[0].clone(), ask_canc_q.clone()),
    );
    rb.set_state(
        &total_sub_q,
        when(is_bid.or(is_ask), total_sub_q.clone() + qty.clone(), total_sub_q.clone()),
    );
    rb.set_state(
        &total_matched_q,
        if spec.variant == OrderBookVariant::QuantityLeakBug {
            total_matched_q.clone()
        } else {
            when(
                bid_match.clone(),
                total_matched_q.clone() + fill_against_ask,
                when(
                    ask_match.clone(),
                    total_matched_q.clone() + fill_against_bid,
                    total_matched_q.clone(),
                ),
            )
        },
    );
    rb.set_state(
        &total_canc_q,
        when(
            canc_bid.clone(),
            total_canc_q.clone() + bq[0].clone(),
            when(
                canc_ask.clone(),
                total_canc_q.clone() + aq[0].clone(),
                when(
                    bid_match.clone().and(part_ask.clone().not()),
                    total_canc_q.clone() + (qty.clone() - aq[0].clone()),
                    when(
                        ask_match.clone().and(part_bid.clone().not()),
                        total_canc_q.clone() + (qty.clone() - bq[0].clone()),
                        when(
                            bid_rej.or(ask_rej),
                            total_canc_q.clone() + qty.clone(),
                            total_canc_q.clone(),
                        ),
                    ),
                ),
            ),
        ),
    );

    // Bid slot updates
    for i in 0..cap {
        let lands = b_land[i].clone();
        let pop_p = if i + 1 < cap {
            when(b_count.gt((i + 1) as u64), bp[i + 1].clone(), 0u64)
        } else {
            Term::konst(0)
        };
        let pop_s = if i + 1 < cap {
            when(b_count.gt((i + 1) as u64), bs[i + 1].clone(), 0u64)
        } else {
            Term::konst(0)
        };
        let pop_q = if i + 1 < cap {
            when(b_count.gt((i + 1) as u64), bq[i + 1].clone(), 0u64)
        } else {
            Term::konst(0)
        };

        let ins_p = when(
            lands.clone(),
            price.clone(),
            if let Some(sh) = &b_shift[i] {
                when(sh.clone(), bp[i - 1].clone(), bp[i].clone())
            } else {
                bp[i].clone()
            },
        );
        let ins_s = when(
            lands.clone(),
            next_seq.clone(),
            if let Some(sh) = &b_shift[i] {
                when(sh.clone(), bs[i - 1].clone(), bs[i].clone())
            } else {
                bs[i].clone()
            },
        );
        let ins_q = when(
            lands,
            qty.clone(),
            if let Some(sh) = &b_shift[i] {
                when(sh.clone(), bq[i - 1].clone(), bq[i].clone())
            } else {
                bq[i].clone()
            },
        );

        rb.set_state(
            &bp[i],
            when(bid_ins.clone(), ins_p, when(pop_bid.clone(), pop_p, bp[i].clone())),
        );
        rb.set_state(
            &bs[i],
            when(bid_ins.clone(), ins_s, when(pop_bid.clone(), pop_s, bs[i].clone())),
        );
        let post_q_else = if i == 0 {
            when(part_bid.clone(), bq[0].clone() - qty.clone(), bq[0].clone())
        } else {
            bq[i].clone()
        };
        rb.set_state(
            &bq[i],
            when(bid_ins.clone(), ins_q, when(pop_bid.clone(), pop_q, post_q_else)),
        );
    }

    // Ask slot updates
    for i in 0..cap {
        let lands = a_land[i].clone();
        let pop_p = if i + 1 < cap {
            when(a_count.gt((i + 1) as u64), ap[i + 1].clone(), 0u64)
        } else {
            Term::konst(0)
        };
        let pop_s = if i + 1 < cap {
            when(a_count.gt((i + 1) as u64), a_s[i + 1].clone(), 0u64)
        } else {
            Term::konst(0)
        };
        let pop_q = if i + 1 < cap {
            when(a_count.gt((i + 1) as u64), aq[i + 1].clone(), 0u64)
        } else {
            Term::konst(0)
        };

        let ins_p = when(
            lands.clone(),
            price.clone(),
            if let Some(sh) = &a_shift[i] {
                when(sh.clone(), ap[i - 1].clone(), ap[i].clone())
            } else {
                ap[i].clone()
            },
        );
        let ins_s = when(
            lands.clone(),
            next_seq.clone(),
            if let Some(sh) = &a_shift[i] {
                when(sh.clone(), a_s[i - 1].clone(), a_s[i].clone())
            } else {
                a_s[i].clone()
            },
        );
        let ins_q = when(
            lands,
            qty.clone(),
            if let Some(sh) = &a_shift[i] {
                when(sh.clone(), aq[i - 1].clone(), aq[i].clone())
            } else {
                aq[i].clone()
            },
        );

        rb.set_state(
            &ap[i],
            when(ask_ins.clone(), ins_p, when(pop_ask.clone(), pop_p, ap[i].clone())),
        );
        rb.set_state(
            &a_s[i],
            when(ask_ins.clone(), ins_s, when(pop_ask.clone(), pop_s, a_s[i].clone())),
        );
        let post_q_else = if i == 0 {
            when(part_ask.clone(), aq[0].clone() - qty.clone(), aq[0].clone())
        } else {
            aq[i].clone()
        };
        rb.set_state(
            &aq[i],
            when(ask_ins.clone(), ins_q, when(pop_ask.clone(), pop_q, post_q_else)),
        );
    }

    if let Some((bid_sub_n, bid_filled_n, bid_canc_n, ask_sub_n, ask_filled_n, ask_canc_n)) =
        notional_vars.clone()
    {
        rb.set_state(
            &bid_sub_n,
            when(
                bid_ins,
                bid_sub_n.clone() + price.clone().prod(qty.clone()),
                bid_sub_n.clone(),
            ),
        );
        rb.set_state(
            &bid_filled_n,
            when(
                part_bid,
                bid_filled_n.clone() + bp[0].clone().prod(qty.clone()),
                when(
                    ask_match,
                    bid_filled_n.clone() + bp[0].clone().prod(bq[0].clone()),
                    bid_filled_n.clone(),
                ),
            ),
        );
        rb.set_state(
            &bid_canc_n,
            when(
                canc_bid,
                bid_canc_n.clone() + bp[0].clone().prod(bq[0].clone()),
                bid_canc_n.clone(),
            ),
        );
        rb.set_state(
            &ask_sub_n,
            when(
                ask_ins,
                ask_sub_n.clone() + price.clone().prod(qty.clone()),
                ask_sub_n.clone(),
            ),
        );
        rb.set_state(
            &ask_filled_n,
            when(
                part_ask,
                ask_filled_n.clone() + ap[0].clone().prod(qty.clone()),
                when(
                    bid_match,
                    ask_filled_n.clone() + ap[0].clone().prod(aq[0].clone()),
                    ask_filled_n.clone(),
                ),
            ),
        );
        rb.set_state(
            &ask_canc_n,
            when(
                canc_ask,
                ask_canc_n.clone() + ap[0].clone().prod(aq[0].clone()),
                ask_canc_n.clone(),
            ),
        );
    }

    // --- Core state invariants ---
    let mut core_laws = Vec::new();
    core_laws.push(rb.law(
        "book-capacity-bounds",
        b_count.at_most(cap_u64).and(a_count.at_most(cap_u64)),
    ));

    let mut bid_pack = Vec::new();
    let mut ask_pack = Vec::new();
    for i in 0..cap {
        let ba = b_count.gt(i as u64);
        let aa = a_count.gt(i as u64);
        bid_pack.push(ba.clone().implies(all([
            bp[i].at_least(1u64),
            bq[i].at_least(1u64),
            bs[i].lt(next_seq.clone()),
        ])));
        bid_pack.push(ba.not().implies(all([
            bp[i].eq_to(0u64),
            bs[i].eq_to(0u64),
            bq[i].eq_to(0u64),
        ])));
        ask_pack.push(aa.clone().implies(all([
            ap[i].at_least(1u64),
            aq[i].at_least(1u64),
            a_s[i].lt(next_seq.clone()),
        ])));
        ask_pack.push(aa.not().implies(all([
            ap[i].eq_to(0u64),
            a_s[i].eq_to(0u64),
            aq[i].eq_to(0u64),
        ])));
    }
    core_laws.push(rb.law("bid-left-packed", all(bid_pack)));
    core_laws.push(rb.law("ask-left-packed", all(ask_pack)));

    core_laws.push(rb.law(
        "ask-price-time-priority",
        all((0..(cap - 1)).map(|i| {
            a_count.gt((i + 1) as u64).implies(any([
                ap[i].lt(ap[i + 1].clone()),
                ap[i].eq_to(ap[i + 1].clone()).and(a_s[i].lt(a_s[i + 1].clone())),
            ]))
        })),
    ));

    core_laws.push(rb.law(
        "bid-price-time-priority",
        all((0..(cap - 1)).map(|i| {
            b_count.gt((i + 1) as u64).implies(any([
                bp[i + 1].lt(bp[i].clone()),
                bp[i].eq_to(bp[i + 1].clone()).and(bs[i].lt(bs[i + 1].clone())),
            ]))
        })),
    ));

    core_laws.push(rb.law(
        "no-crossed-book",
        b_count
            .gt(0u64)
            .and(a_count.gt(0u64))
            .implies(bp[0].lt(ap[0].clone())),
    ));

    let bid_resting_q = sum_terms(
        (0..cap)
            .map(|i| when(b_count.gt(i as u64), bq[i].clone(), 0u64))
            .collect(),
    );
    let ask_resting_q = sum_terms(
        (0..cap)
            .map(|i| when(a_count.gt(i as u64), aq[i].clone(), 0u64))
            .collect(),
    );

    core_laws.push(rb.law(
        "bid-quantity-conservation",
        bid_sub_q.eq_to(bid_resting_q.clone() + bid_filled_q + bid_canc_q),
    ));
    core_laws.push(rb.law(
        "ask-quantity-conservation",
        ask_sub_q.eq_to(ask_resting_q.clone() + ask_filled_q + ask_canc_q),
    ));
    core_laws.push(rb.law(
        "total-quantity-conservation",
        total_sub_q.eq_to(bid_resting_q + ask_resting_q + (total_matched_q.clone() * 2) + total_canc_q),
    ));

    // --- Notional conservation laws ---
    let mut notional_laws = Vec::new();
    if let Some((bid_sub_n, bid_filled_n, bid_canc_n, ask_sub_n, ask_filled_n, ask_canc_n)) =
        notional_vars
    {
        let bid_resting_n = sum_terms(
            (0..cap)
                .map(|i| when(b_count.gt(i as u64), bp[i].clone().prod(bq[i].clone()), 0u64))
                .collect(),
        );
        let ask_resting_n = sum_terms(
            (0..cap)
                .map(|i| when(a_count.gt(i as u64), ap[i].clone().prod(aq[i].clone()), 0u64))
                .collect(),
        );
        notional_laws.push(rb.law(
            "bid-notional-conservation",
            bid_sub_n.eq_to(bid_resting_n + bid_filled_n + bid_canc_n),
        ));
        notional_laws.push(rb.law(
            "ask-notional-conservation",
            ask_sub_n.eq_to(ask_resting_n + ask_filled_n + ask_canc_n),
        ));
    }

    // --- StepLaws ---
    let ap0_p = post("aP0");
    let as0_p = post("aS0");
    let bp0_p = post("bP0");
    let bs0_p = post("bS0");
    let matched_p = post("totalMatchedQ");

    let step_laws = vec![
        rb.step_law(
            "best-ask-insert-monotonic-fifo",
            Some(all([
                op.eq_to(OrderBookOp::LimitAsk as u64),
                a_count.gt(0u64),
                a_count.lt(cap_u64),
                b_count.eq_to(0u64).or(price.gt(bp[0].clone())),
            ])),
            ap0_p
                .at_most(ap[0].clone())
                .and(ap0_p.eq_to(ap[0].clone()).implies(as0_p.eq_to(a_s[0].clone()))),
        ),
        rb.step_law(
            "best-bid-insert-monotonic-fifo",
            Some(all([
                op.eq_to(OrderBookOp::LimitBid as u64),
                b_count.gt(0u64),
                b_count.lt(cap_u64),
                a_count.eq_to(0u64).or(price.lt(ap[0].clone())),
            ])),
            bp0_p
                .at_least(bp[0].clone())
                .and(bp0_p.eq_to(bp[0].clone()).implies(bs0_p.eq_to(bs[0].clone()))),
        ),
        rb.step_law(
            "best-ask-pop-monotonic",
            Some(a_count.at_least(2u64).and(
                op.eq_to(OrderBookOp::CancelBestAsk as u64).or(all([
                    op.eq_to(OrderBookOp::LimitBid as u64),
                    price.at_least(ap[0].clone()),
                    qty.at_least(aq[0].clone()),
                ])),
            )),
            any([
                ap[0].lt(ap0_p.clone()),
                ap[0].eq_to(ap0_p).and(a_s[0].lt(as0_p)),
            ]),
        ),
        rb.step_law(
            "best-bid-pop-monotonic",
            Some(b_count.at_least(2u64).and(
                op.eq_to(OrderBookOp::CancelBestBid as u64).or(all([
                    op.eq_to(OrderBookOp::LimitAsk as u64),
                    price.at_most(bp[0].clone()),
                    qty.at_least(bq[0].clone()),
                ])),
            )),
            any([
                bp0_p.lt(bp[0].clone()),
                bp[0].eq_to(bp0_p).and(bs[0].lt(bs0_p)),
            ]),
        ),
        rb.step_law(
            "execution-limit-price-protection",
            None,
            matched_p.gt(total_matched_q).implies(
                op.eq_to(OrderBookOp::LimitBid as u64)
                    .implies(ap[0].at_most(price.clone()))
                    .and(
                        op.eq_to(OrderBookOp::LimitAsk as u64)
                            .implies(price.at_most(bp[0].clone())),
                    ),
            ),
        ),
    ];

    OrderedBookModel {
        spec,
        machine: rb.build(),
        core_laws,
        notional_laws,
        step_laws,
    }
}

fn req_from_step(step: &DecodedOrderBookStep) -> Request {
    let mut req = Request::default();
    req.scalars.insert("op".into(), step.op as u64);
    req.scalars.insert("price".into(), step.price);
    req.scalars.insert("qty".into(), step.qty);
    req
}

fn decode_req(req: &Request) -> DecodedOrderBookStep {
    DecodedOrderBookStep {
        op: OrderBookOp::from_u64(*req.scalars.get("op").unwrap_or(&0)),
        price: *req.scalars.get("price").unwrap_or(&0),
        qty: *req.scalars.get("qty").unwrap_or(&0),
    }
}

fn canonical_actions(tick_size: u64) -> [DecodedOrderBookStep; 6] {
    let p1 = tick_size;
    let p2 = tick_size * 2;
    [
        DecodedOrderBookStep { op: OrderBookOp::LimitBid, price: p1, qty: 1 },
        DecodedOrderBookStep { op: OrderBookOp::LimitBid, price: p2, qty: 1 },
        DecodedOrderBookStep { op: OrderBookOp::LimitAsk, price: p1, qty: 1 },
        DecodedOrderBookStep { op: OrderBookOp::LimitAsk, price: p2, qty: 1 },
        DecodedOrderBookStep { op: OrderBookOp::CancelBestBid, price: p1, qty: 1 },
        DecodedOrderBookStep { op: OrderBookOp::CancelBestAsk, price: p1, qty: 1 },
    ]
}

fn find_invariant_bfs_counterexample(
    m: &Machine,
    law: &Law,
    tick_size: u64,
    max_depth: usize,
) -> Option<OrderBookCounterexample> {
    let actions = canonical_actions(tick_size);
    let params = Env::new();
    let init = init_state(m, &params).ok()?;
    let mut queue: VecDeque<(State, Vec<Request>)> = VecDeque::new();
    let mut visited: HashSet<(u64, u64, u64, u64, u64, u64, u64)> = HashSet::new();
    queue.push_back((init, Vec::new()));

    while let Some((st, trace)) = queue.pop_front() {
        if matches!(eval_law(law, &params, &st, m), Ok(false)) {
            let ce = Counterexample {
                params: params.clone(),
                trace,
                final_state: st,
            };
            let minimized = minimize_run(m, law, &ce);
            return Some(OrderBookCounterexample {
                violated_law: law.name.clone(),
                kind: ViolationKind::Invariant,
                steps: minimized.trace.iter().map(decode_req).collect(),
                final_state: minimized.final_state.scalars.into_iter().collect(),
                minimized: true,
            });
        }
        if trace.len() >= max_depth {
            continue;
        }
        for act in &actions {
            let req = req_from_step(act);
            if !matches!(allowed(m, &params, &st, &req), Ok(true)) {
                continue;
            }
            let Ok((next_st, _)) = step_state(m, &params, &st, &req) else {
                continue;
            };
            let mut next_trace = trace.clone();
            next_trace.push(req);
            if matches!(eval_law(law, &params, &next_st, m), Ok(false)) {
                let ce = Counterexample {
                    params: params.clone(),
                    trace: next_trace,
                    final_state: next_st,
                };
                let minimized = minimize_run(m, law, &ce);
                return Some(OrderBookCounterexample {
                    violated_law: law.name.clone(),
                    kind: ViolationKind::Invariant,
                    steps: minimized.trace.iter().map(decode_req).collect(),
                    final_state: minimized.final_state.scalars.into_iter().collect(),
                    minimized: true,
                });
            }
            let key = (
                *next_st.scalars.get("bCount").unwrap_or(&0),
                *next_st.scalars.get("aCount").unwrap_or(&0),
                *next_st.scalars.get("bP0").unwrap_or(&0),
                *next_st.scalars.get("bS0").unwrap_or(&0),
                *next_st.scalars.get("aP0").unwrap_or(&0),
                *next_st.scalars.get("aS0").unwrap_or(&0),
                *next_st.scalars.get("totalMatchedQ").unwrap_or(&0),
            );
            if visited.len() < 2000 && visited.insert(key) {
                queue.push_back((next_st, next_trace));
            }
        }
    }
    None
}

fn breaks_step_law(m: &Machine, sl: &StepLaw, trace: &[DecodedOrderBookStep]) -> Option<State> {
    let params = Env::new();
    let mut st = init_state(m, &params).ok()?;
    for step in trace {
        let req = req_from_step(step);
        if !matches!(allowed(m, &params, &st, &req), Ok(true)) {
            return None;
        }
        let (next, _) = step_state(m, &params, &st, &req).ok()?;
        let mut combined_scalars = st.scalars.clone();
        for (k, &v) in &req.scalars {
            combined_scalars.insert(k.clone(), v);
        }
        for (k, &v) in &next.scalars {
            combined_scalars.insert(format!("{k}'"), v);
        }
        let combined = State {
            scalars: combined_scalars,
            ..st.clone()
        };
        let when_holds = match &sl.when {
            None => true,
            Some(StepWhen::One(c)) => matches!(eval_c(c, &params, &combined, m), Ok(true)),
            Some(StepWhen::Many(_)) => false,
        };
        if when_holds && matches!(eval_c(&sl.then, &params, &combined, m), Ok(false)) {
            return Some(next);
        }
        st = next;
    }
    None
}

fn shrink_step_law_trace(
    m: &Machine,
    sl: &StepLaw,
    tick_size: u64,
    initial: &[DecodedOrderBookStep],
) -> (Vec<DecodedOrderBookStep>, State) {
    let mut cur = initial.to_vec();
    let mut changed = true;
    while changed {
        changed = false;
        for i in (0..cur.len()).rev() {
            if cur.len() <= 1 {
                break;
            }
            let mut cand = cur.clone();
            cand.remove(i);
            if breaks_step_law(m, sl, &cand).is_some() {
                cur = cand;
                changed = true;
                break;
            }
        }
    }
    for i in 0..cur.len() {
        let orig_p = cur[i].price;
        for p in [tick_size, tick_size * 2, tick_size * 3] {
            if p >= orig_p {
                continue;
            }
            let mut trial = cur.clone();
            trial[i].price = p;
            if breaks_step_law(m, sl, &trial).is_some() {
                cur = trial;
                break;
            }
        }
        let orig_q = cur[i].qty;
        for q in [1u64, 2] {
            if q >= orig_q {
                continue;
            }
            let mut trial = cur.clone();
            trial[i].qty = q;
            if breaks_step_law(m, sl, &trial).is_some() {
                cur = trial;
                break;
            }
        }
    }
    let final_state = breaks_step_law(m, sl, &cur).expect("shrunk trace must still break step law");
    (cur, final_state)
}

fn find_step_law_counterexample(
    m: &Machine,
    sl: &StepLaw,
    tick_size: u64,
    max_depth: usize,
) -> Option<OrderBookCounterexample> {
    let actions = canonical_actions(tick_size);
    let params = Env::new();
    let init = init_state(m, &params).ok()?;
    let mut queue: VecDeque<(State, Vec<DecodedOrderBookStep>)> = VecDeque::new();
    let mut visited: HashSet<(u64, u64, u64, u64, u64, u64, u64)> = HashSet::new();
    queue.push_back((init, Vec::new()));

    while let Some((st, trace)) = queue.pop_front() {
        if trace.len() >= max_depth {
            continue;
        }
        for act in &actions {
            let mut next_trace = trace.clone();
            next_trace.push(act.clone());
            if breaks_step_law(m, sl, &next_trace).is_some() {
                let (shrunk, final_st) = shrink_step_law_trace(m, sl, tick_size, &next_trace);
                return Some(OrderBookCounterexample {
                    violated_law: sl.name.clone(),
                    kind: ViolationKind::StepLaw,
                    steps: shrunk,
                    final_state: final_st.scalars.into_iter().collect(),
                    minimized: true,
                });
            }
            let req = req_from_step(act);
            if !matches!(allowed(m, &params, &st, &req), Ok(true)) {
                continue;
            }
            let Ok((next_st, _)) = step_state(m, &params, &st, &req) else {
                continue;
            };
            let key = (
                *next_st.scalars.get("bCount").unwrap_or(&0),
                *next_st.scalars.get("aCount").unwrap_or(&0),
                *next_st.scalars.get("bP0").unwrap_or(&0),
                *next_st.scalars.get("bS0").unwrap_or(&0),
                *next_st.scalars.get("aP0").unwrap_or(&0),
                *next_st.scalars.get("aS0").unwrap_or(&0),
                *next_st.scalars.get("totalMatchedQ").unwrap_or(&0),
            );
            if visited.len() < 2000 && visited.insert(key) {
                queue.push_back((next_st, next_trace));
            }
        }
    }
    None
}

impl OrderedBookModel {
    /// Searches for a concrete, replay-verified, 1-minimal counterexample trace breaking any
    /// state invariant or step law of this matching-engine model.
    pub fn refute(&self, max_depth: usize) -> Option<OrderBookCounterexample> {
        self.refute_inner(max_depth, true)
    }

    fn refute_inner(&self, max_depth: usize, check_state_laws: bool) -> Option<OrderBookCounterexample> {
        if check_state_laws {
            // 1. Fast concrete shortest-trace BFS + 1-minimal shrinking (`minimize_run`) on state laws.
            for law in self.core_laws.iter().chain(self.notional_laws.iter()) {
                if let Some(bfs_ce) =
                    find_invariant_bfs_counterexample(&self.machine, law, self.spec.tick_size, max_depth.min(4))
                {
                    return Some(bfs_ce);
                }
            }
            // 2. Fallback to symbolic BMC (`find_bounded_run`) + `minimize_run` for deeper / large-value bugs.
            let mut bmc_opts = BmcOptions::default();
            bmc_opts.max_depth = max_depth.min(4);
            bmc_opts.budget = gdp_wired_ir::WorkBudget::new(2_000_000);
            for law in self.core_laws.iter().chain(self.notional_laws.iter()) {
                if let Some(run) = find_bounded_run(&self.machine, law, &bmc_opts) {
                    let ce = Counterexample {
                        params: run.params,
                        trace: run.trace,
                        final_state: run.final_state,
                    };
                    let minimized = minimize_run(&self.machine, law, &ce);
                    return Some(OrderBookCounterexample {
                        violated_law: law.name.clone(),
                        kind: ViolationKind::Invariant,
                        steps: minimized.trace.iter().map(decode_req).collect(),
                        final_state: minimized.final_state.scalars.into_iter().collect(),
                        minimized: true,
                    });
                }
            }
        }

        // 3. Concrete shortest-trace BFS + 1-minimal shrinking for StepLaw violations.
        for sl in &self.step_laws {
            if let Some(ce) =
                find_step_law_counterexample(&self.machine, sl, self.spec.tick_size, max_depth)
            {
                return Some(ce);
            }
        }
        None
    }

    /// Runs kernel-checked verification of all state invariants, notional conservation laws,
    /// and price-time priority step laws. On failure, synthesizes a minimized counterexample trace.
    pub fn verify(&self) -> OrderedBookVerification {
        // `prove_step_laws` proves and kernel-checks both `core_laws` and `step_laws` in one pass.
        let mut s_opts = ProveOptions::default();
        let step_verdict = prove_step_laws(
            &self.machine,
            &self.core_laws,
            &self.step_laws,
            &mut s_opts,
        );
        if !(step_verdict.proven && step_verdict.checked) {
            return OrderedBookVerification {
                variant: self.spec.variant,
                proven: false,
                checked: false,
                core_verdict: step_verdict.clone(),
                notional_verdict: None,
                step_verdict: Some(step_verdict),
                counterexample: self.refute_inner(6, true),
            };
        }

        let notional_verdict = if !self.notional_laws.is_empty() {
            let mut pack_and_notional = vec![
                self.core_laws[0].clone(),
                self.core_laws[1].clone(),
                self.core_laws[2].clone(),
            ];
            pack_and_notional.extend_from_slice(&self.notional_laws);
            let mut n_opts = ProveOptions::default();
            let nv = prove_laws(&self.machine, &pack_and_notional, &mut n_opts);
            if !(nv.proven && nv.checked) {
                return OrderedBookVerification {
                    variant: self.spec.variant,
                    proven: false,
                    checked: false,
                    core_verdict: step_verdict.clone(),
                    notional_verdict: Some(nv),
                    step_verdict: Some(step_verdict),
                    counterexample: self.refute_inner(6, true),
                };
            }
            Some(nv)
        } else {
            None
        };

        OrderedBookVerification {
            variant: self.spec.variant,
            proven: true,
            checked: true,
            core_verdict: step_verdict.clone(),
            notional_verdict,
            step_verdict: Some(step_verdict),
            counterexample: None,
        }
    }

    /// Exports a standalone Lean 4.37.1 proof module citing `GdpFoundations.SortedArray`.
    pub fn export_lean(&self, module_name: &str, bids: &[Order], asks: &[Order]) -> Result<String, String> {
        export_ordered_book_lean(module_name, bids, asks)
    }
}

// --- 3. Lean 4.37.1 Export Citing `lean-kernel/foundations/SortedArray.lean` ---------------------

fn format_lean_order(o: &Order) -> String {
    format!("⟨{}, {}, {}, {}⟩", o.id, o.price, o.seq, o.qty)
}

/// Generates a self-contained Lean 4.37.1 file importing `foundations.SortedArray` that proves
/// sortedness, FIFO insert/pop preservation, and global no-crossed-book lifting
/// (via `GdpFoundations.SortedArray.crossing_iff_best_crosses` and `decide +kernel`).
pub fn export_ordered_book_lean(
    module_name: &str,
    bids: &[Order],
    asks: &[Order],
) -> Result<String, String> {
    if !is_sorted(bid_le, bids) {
        return Err("export_ordered_book_lean: bids snapshot is not sorted under bidLe".into());
    }
    if !is_sorted(ask_le, asks) {
        return Err("export_ordered_book_lean: asks snapshot is not sorted under askLe".into());
    }
    if books_cross(bids, asks) {
        return Err("export_ordered_book_lean: bids and asks snapshots cross".into());
    }

    let bids_lit = format!(
        "[{}]",
        bids.iter().map(format_lean_order).collect::<Vec<_>>().join(", ")
    );
    let asks_lit = format!(
        "[{}]",
        asks.iter().map(format_lean_order).collect::<Vec<_>>().join(", ")
    );
    let has_both = !bids.is_empty() && !asks.is_empty();

    let mut lines = vec![
        "import foundations.SortedArray".to_string(),
        String::new(),
        "/-!".to_string(),
        format!("# {module_name}: Exported Price-Time Priority Order-Book Proof"),
        "Backed by `GdpFoundations.SortedArray` (Lean 4.37.1 Core only, complete kernel proof, standard axioms).".to_string(),
        "-/".to_string(),
        String::new(),
        format!("namespace {module_name}"),
        "open GdpFoundations.SortedArray".to_string(),
        String::new(),
        format!("def exportedBids : List Order := {bids_lit}"),
        format!("def exportedAsks : List Order := {asks_lit}"),
        String::new(),
        "theorem exportedBids_sorted : Sorted bidLe exportedBids :=".to_string(),
        "  isSortedB_sound bidLeB_iff bidLe_trans (by decide +kernel)".to_string(),
        String::new(),
        "theorem exportedAsks_sorted : Sorted askLe exportedAsks :=".to_string(),
        "  isSortedB_sound askLeB_iff askLe_trans (by decide +kernel)".to_string(),
        String::new(),
        "theorem insertBid_keeps_priority (o : Order) : Sorted bidLe (insertBid o exportedBids) :=".to_string(),
        "  insertBid_preserves_priority o exportedBids_sorted".to_string(),
        String::new(),
        "theorem insertAsk_keeps_priority (o : Order) : Sorted askLe (insertAsk o exportedAsks) :=".to_string(),
        "  insertAsk_preserves_priority o exportedAsks_sorted".to_string(),
        String::new(),
        "theorem popBest_ask_keeps_priority :".to_string(),
        "    ∀ a t, popBest exportedAsks = some (a, t) → Sorted askLe t ∧ ∀ y ∈ t, askLe a y :=".to_string(),
        "  fun _ _ h => popBest_preserves_sorted exportedAsks_sorted h".to_string(),
        String::new(),
        "theorem global_no_crossing_of_top_uncrossed".to_string(),
        "    {bids asks : List Order} {b0 a0 : Order}".to_string(),
        "    (hbids : Sorted bidLe bids) (hasks : Sorted askLe asks)".to_string(),
        "    (hb0 : best? bids = some b0) (ha0 : best? asks = some a0)".to_string(),
        "    (htop : b0.price < a0.price) :".to_string(),
        "    ∀ b ∈ bids, ∀ a ∈ asks, b.price < a.price := by".to_string(),
        "  intro b hb a ha".to_string(),
        "  have hnc : ¬ (∃ b' ∈ bids, ∃ a' ∈ asks, a'.price ≤ b'.price) := by".to_string(),
        "    intro hex".to_string(),
        "    have hle := (crossing_iff_best_crosses hbids hasks hb0 ha0).mp hex".to_string(),
        "    omega".to_string(),
        "  by_cases hlt : b.price < a.price".to_string(),
        "  · exact hlt".to_string(),
        "  · exact absurd ⟨b, hb, a, ha, by omega⟩ hnc".to_string(),
    ];

    if has_both {
        lines.push(String::new());
        lines.push("theorem exportedBook_no_crossing :".to_string());
        lines.push("    ∀ b ∈ exportedBids, ∀ a ∈ exportedAsks, b.price < a.price :=".to_string());
        lines.push("  global_no_crossing_of_top_uncrossed exportedBids_sorted exportedAsks_sorted".to_string());
        lines.push(format!(
            "    (show best? exportedBids = some {} from rfl)",
            format_lean_order(&bids[0])
        ));
        lines.push(format!(
            "    (show best? exportedAsks = some {} from rfl)",
            format_lean_order(&asks[0])
        ));
        lines.push("    (by decide +kernel)".to_string());
    }

    lines.push(String::new());
    lines.push(format!("end {module_name}"));
    lines.push(String::new());
    lines.push(format!("#print axioms {module_name}.exportedBids_sorted"));
    lines.push(format!("#print axioms {module_name}.exportedAsks_sorted"));
    lines.push(format!("#print axioms {module_name}.insertBid_keeps_priority"));
    lines.push(format!("#print axioms {module_name}.insertAsk_keeps_priority"));
    lines.push(format!("#print axioms {module_name}.popBest_ask_keeps_priority"));
    lines.push(format!("#print axioms {module_name}.global_no_crossing_of_top_uncrossed"));
    if has_both {
        lines.push(format!("#print axioms {module_name}.exportedBook_no_crossing"));
    }
    lines.push(String::new());
    Ok(lines.join("\n"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reference_sorted_array_fifo_and_crossing_match_lean() {
        let mut asks = Vec::new();
        asks = insert_ask(Order { id: 1, price: 101, seq: 1, qty: 10 }, &asks);
        asks = insert_ask(Order { id: 2, price: 100, seq: 2, qty: 20 }, &asks);
        asks = insert_ask(Order { id: 3, price: 100, seq: 5, qty: 15 }, &asks);
        assert!(is_sorted(ask_le, &asks));
        assert_eq!(asks[0].id, 2);
        assert_eq!(asks[1].id, 3);
        assert_eq!(asks[2].id, 1);

        let (best, rest) = pop_best(&asks).unwrap();
        assert_eq!(best.id, 2);
        assert!(is_sorted(ask_le, &rest));

        let bids = insert_bid(
            Order { id: 10, price: 99, seq: 3, qty: 5 },
            &insert_bid(Order { id: 11, price: 99, seq: 1, qty: 7 }, &[]),
        );
        assert!(is_sorted(bid_le, &bids));
        assert_eq!(bids[0].id, 11);
        assert!(!books_cross(&bids, &asks));

        let crossing_bids = insert_bid(Order { id: 12, price: 100, seq: 6, qty: 1 }, &bids);
        assert!(books_cross(&crossing_bids, &asks));
    }

    #[test]
    fn valid_matching_engine_proves_all_invariants_and_step_laws_via_kernel() {
        let book = ordered_book(OrderedBookSpec::new(OrderBookVariant::Valid));
        let res = book.verify();
        assert!(
            res.proven,
            "core_verdict={:?}, notional={:?}, step={:?}",
            res.core_verdict, res.notional_verdict, res.step_verdict
        );
        assert!(res.checked);
        assert!(res.core_verdict.proven && res.core_verdict.checked);
        assert!(res.notional_verdict.as_ref().is_some_and(|v| v.proven && v.checked));
        assert!(res.step_verdict.as_ref().is_some_and(|v| v.proven && v.checked));
        assert!(res.counterexample.is_none());
    }

    #[test]
    fn refutes_lifo_crossed_missing_price_unsorted_and_quantity_leak_bugs() {
        let lifo = ordered_book(OrderedBookSpec::new(OrderBookVariant::LifoBug).with_notional(false));
        let res_lifo = lifo.verify();
        assert!(!res_lifo.proven);
        let ce_lifo = res_lifo.counterexample.expect("LIFO bug must produce counterexample");
        assert!(ce_lifo.minimized);
        assert!(ce_lifo.violated_law.contains("price-time-priority"));
        assert_eq!(ce_lifo.steps.len(), 2);

        let crossed = ordered_book(OrderedBookSpec::new(OrderBookVariant::CrossedBookBug).with_notional(false));
        let res_crossed = crossed.verify();
        assert!(!res_crossed.proven);
        let ce_crossed = res_crossed.counterexample.expect("crossed bug must produce counterexample");
        assert_eq!(ce_crossed.violated_law, "no-crossed-book");
        assert_eq!(ce_crossed.steps.len(), 2);

        let no_price = ordered_book(OrderedBookSpec::new(OrderBookVariant::MissingPriceCheckBug).with_notional(false));
        let res_np = no_price.verify();
        assert!(!res_np.proven);
        let ce_np = res_np.counterexample.expect("missing price check must produce counterexample");
        assert_eq!(ce_np.violated_law, "execution-limit-price-protection");
        assert_eq!(ce_np.kind, ViolationKind::StepLaw);
        assert_eq!(ce_np.steps.len(), 2);

        let unsorted = ordered_book(OrderedBookSpec::new(OrderBookVariant::UnsortedInsertBug).with_notional(false));
        let res_un = unsorted.verify();
        assert!(!res_un.proven);
        let ce_un = res_un.counterexample.expect("unsorted bug must produce counterexample");
        assert!(ce_un.violated_law.contains("price-time-priority"));
        assert_eq!(ce_un.steps.len(), 2);

        let leak = ordered_book(OrderedBookSpec::new(OrderBookVariant::QuantityLeakBug).with_notional(false));
        let res_leak = leak.verify();
        assert!(!res_leak.proven);
        let ce_leak = res_leak.counterexample.expect("quantity leak must produce counterexample");
        assert_eq!(ce_leak.violated_law, "total-quantity-conservation");
        assert_eq!(ce_leak.steps.len(), 2);
    }

    #[test]
    fn exports_valid_lean_citing_sorted_array() {
        let bids = vec![
            Order { id: 1, price: 99, seq: 1, qty: 20 },
            Order { id: 2, price: 99, seq: 3, qty: 10 },
        ];
        let asks = vec![
            Order { id: 3, price: 100, seq: 2, qty: 15 },
            Order { id: 4, price: 101, seq: 4, qty: 5 },
        ];
        let lean = export_ordered_book_lean("SampleBook", &bids, &asks).unwrap();
        assert!(lean.contains("import foundations.SortedArray"));
        assert!(lean.contains("crossing_iff_best_crosses"));
        assert!(lean.contains("decide +kernel"));
        assert!(!lean.contains("sorry"));
    }
}

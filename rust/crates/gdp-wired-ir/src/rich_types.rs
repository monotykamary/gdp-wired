//! Rich symbolic DSL value types over the natural-number IR (`IntTerm`, `DecimalTerm`,
//! `RoundingMode`, `FixedWordTerm`, `OverflowMode`, `VariantTerm`) — 1:1 Rust port of
//! `core/dsl.ts` (`Int`, `Decimal`, `variant`) and `core/fixed-integers.ts` (`FixedWord`).
//!
//! All operations lower purely to `gdp_wired_ir::{E, C}` (`Term`, `Cond`) and `DirectFn::{Div, Mod}`,
//! so every proof is verified with zero solver trust by `gdp-wired-kernel`.

use crate::ast::{C, E};
use crate::builder::{Cond, Term, all, any, when};

fn is_zero(t: &Term) -> bool {
    matches!(t.0, E::Const { value: 0 })
}

fn add_t(a: Term, b: Term) -> Term {
    if is_zero(&b) {
        a
    } else if is_zero(&a) {
        b
    } else {
        a.plus(b)
    }
}

/// Rounding modes for signed integers and fixed-point decimals (matches `core/dsl.ts`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RoundingMode {
    HalfEven,
    HalfUp,
    HalfDown,
    HalfAway,
}

/// Signed integer represented as a difference of two naturals `pos - neg`
/// (1:1 Rust twin of `core/dsl.ts`'s `Int`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntTerm {
    pub pos: Term,
    pub neg: Term,
}

impl IntTerm {
    pub fn new(pos: impl Into<Term>, neg: impl Into<Term>) -> Self {
        Self {
            pos: pos.into(),
            neg: neg.into(),
        }
    }

    pub fn of(v: i64) -> Self {
        if v >= 0 {
            Self::new(Term::konst(v as u64), Term::konst(0))
        } else {
            Self::new(Term::konst(0), Term::konst(v.unsigned_abs()))
        }
    }

    pub fn from_nat(t: impl Into<Term>) -> Self {
        Self::new(t.into(), Term::konst(0))
    }

    /// Symbolic signed variable pair `(name, name$neg)`.
    pub fn var(name: &str) -> Self {
        Self::new(Term::var(name), Term::var(format!("{name}$neg")))
    }

    pub fn plus(&self, other: &IntTerm) -> Self {
        Self::new(
            add_t(self.pos.clone(), other.pos.clone()),
            add_t(self.neg.clone(), other.neg.clone()),
        )
    }

    pub fn minus(&self, other: &IntTerm) -> Self {
        Self::new(
            add_t(self.pos.clone(), other.neg.clone()),
            add_t(self.neg.clone(), other.pos.clone()),
        )
    }

    pub fn negate(&self) -> Self {
        Self::new(self.neg.clone(), self.pos.clone())
    }

    pub fn times(&self, k: i64) -> Self {
        if k >= 0 {
            let ku = k as u64;
            Self::new(self.pos.clone().times(ku), self.neg.clone().times(ku))
        } else {
            let ku = k.unsigned_abs();
            Self::new(self.neg.clone().times(ku), self.pos.clone().times(ku))
        }
    }

    pub fn lt(&self, other: &IntTerm) -> Cond {
        add_t(self.pos.clone(), other.neg.clone()).lt(add_t(other.pos.clone(), self.neg.clone()))
    }

    pub fn at_most(&self, other: &IntTerm) -> Cond {
        add_t(self.pos.clone(), other.neg.clone()).at_most(add_t(other.pos.clone(), self.neg.clone()))
    }

    pub fn gt(&self, other: &IntTerm) -> Cond {
        other.lt(self)
    }

    pub fn at_least(&self, other: &IntTerm) -> Cond {
        other.at_most(self)
    }

    pub fn eq_to(&self, other: &IntTerm) -> Cond {
        add_t(self.pos.clone(), other.neg.clone()).eq_to(add_t(other.pos.clone(), self.neg.clone()))
    }

    pub fn ne_to(&self, other: &IntTerm) -> Cond {
        self.eq_to(other).not()
    }

    pub fn min(&self, other: &IntTerm) -> Self {
        when_int(self.at_most(other), self, other)
    }

    pub fn max(&self, other: &IntTerm) -> Self {
        when_int(self.at_least(other), self, other)
    }

    pub fn is_negative(&self) -> Cond {
        self.neg.gt(self.pos.clone())
    }

    /// Normalize so at most one of `(pos, neg)` is nonzero (`pos - neg`, `neg - pos`).
    pub fn normal(&self) -> Self {
        if is_zero(&self.neg) || is_zero(&self.pos) {
            self.clone()
        } else {
            Self::new(
                self.pos.clone().minus(self.neg.clone()),
                self.neg.clone().minus(self.pos.clone()),
            )
        }
    }

    /// Euclidean remainder `x mod k` (`0 <= r < k`) matching SMT-LIB & Lean's `Int.emod`.
    pub fn mod_by(&self, k: u64) -> Term {
        assert!(k >= 1, "mod_by divisor must be >= 1");
        add_t(self.pos.clone(), self.neg.clone().times(k - 1)).mod_by(k)
    }

    /// Euclidean quotient `x div k` satisfying `x == k * (x div k) + (x mod k)`.
    pub fn div_by(&self, k: u64) -> Self {
        assert!(k >= 1, "div_by divisor must be >= 1");
        Self::new(
            add_t(self.pos.clone(), self.neg.clone().times(k - 1)).div_by(k),
            self.neg.clone(),
        )
    }

    pub fn floor_to(&self, k: u64) -> Self {
        self.div_by(k).times(k as i64)
    }

    pub fn ceil_to(&self, k: u64) -> Self {
        self.negate().floor_to(k).negate()
    }

    pub fn round_to(&self, k: u64, mode: RoundingMode) -> Self {
        assert!(k >= 1, "round_to tick must be >= 1");
        let ki = k as i64;
        let k2 = k.checked_mul(2).expect("round_to 2*k overflow");
        let up = || self.times(2).plus(&IntTerm::of(ki)).div_by(k2).times(ki);
        let down = || {
            IntTerm::of(ki)
                .minus(&self.times(2))
                .div_by(k2)
                .times(ki)
                .negate()
        };
        match mode {
            RoundingMode::HalfUp => up(),
            RoundingMode::HalfDown => down(),
            RoundingMode::HalfAway => when_int(self.is_negative(), &down(), &up()),
            RoundingMode::HalfEven => {
                let q = self.div_by(k);
                let r2 = self.mod_by(k).times(2);
                let q_plus_1 = q.plus(&IntTerm::of(1));
                let q_even = q.plus(&IntTerm::from_nat(q.mod_by(2)));
                let chosen = when_int(
                    r2.lt(Term::konst(k)),
                    &q,
                    &when_int(Term::konst(k).lt(r2), &q_plus_1, &q_even),
                );
                chosen.times(ki)
            }
        }
    }

    pub fn on_tick(&self, k: u64) -> Cond {
        self.mod_by(k).eq_to(0u64)
    }

    /// Exact absolute value `|x|` as a natural `Term`.
    pub fn abs(&self) -> Term {
        self.pos
            .clone()
            .minus(self.neg.clone())
            .plus(self.neg.clone().minus(self.pos.clone()))
    }

    /// Non-negative clamp `max(0, x)` as a natural `Term`.
    pub fn clamped(&self) -> Term {
        self.pos.clone().minus(self.neg.clone())
    }
}

pub fn when_int(cond: Cond, then_v: &IntTerm, else_v: &IntTerm) -> IntTerm {
    IntTerm::new(
        when(cond.clone(), then_v.pos.clone(), else_v.pos.clone()),
        when(cond, then_v.neg.clone(), else_v.neg.clone()),
    )
}

/// Fixed-point signed decimal counting units of `10^-places` (1:1 Rust twin of `core/dsl.ts`'s `Decimal`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DecimalTerm {
    pub int: IntTerm,
    pub places: u8,
}

impl DecimalTerm {
    pub fn new(int: IntTerm, places: u8) -> Self {
        Self { int, places }
    }

    pub fn of_scaled(scaled_units: i64, places: u8) -> Self {
        Self::new(IntTerm::of(scaled_units), places)
    }

    pub fn of_whole(whole: i64, places: u8) -> Self {
        let scale = 10i64.pow(places as u32);
        let scaled = whole.checked_mul(scale).expect("DecimalTerm::of_whole overflow");
        Self::new(IntTerm::of(scaled), places)
    }

    pub fn var(name: &str, places: u8) -> Self {
        Self::new(IntTerm::var(name), places)
    }

    fn check_same_places(&self, other: &DecimalTerm) {
        assert_eq!(
            self.places, other.places,
            "DecimalTerm places mismatch ({} vs {}); rescale explicitly",
            self.places, other.places
        );
    }

    pub fn plus(&self, other: &DecimalTerm) -> Self {
        self.check_same_places(other);
        Self::new(self.int.plus(&other.int), self.places)
    }

    pub fn minus(&self, other: &DecimalTerm) -> Self {
        self.check_same_places(other);
        Self::new(self.int.minus(&other.int), self.places)
    }

    pub fn negate(&self) -> Self {
        Self::new(self.int.negate(), self.places)
    }

    pub fn times(&self, k: i64) -> Self {
        Self::new(self.int.times(k), self.places)
    }

    pub fn lt(&self, other: &DecimalTerm) -> Cond {
        self.check_same_places(other);
        self.int.lt(&other.int)
    }

    pub fn at_most(&self, other: &DecimalTerm) -> Cond {
        self.check_same_places(other);
        self.int.at_most(&other.int)
    }

    pub fn gt(&self, other: &DecimalTerm) -> Cond {
        self.check_same_places(other);
        self.int.gt(&other.int)
    }

    pub fn at_least(&self, other: &DecimalTerm) -> Cond {
        self.check_same_places(other);
        self.int.at_least(&other.int)
    }

    pub fn eq_to(&self, other: &DecimalTerm) -> Cond {
        self.check_same_places(other);
        self.int.eq_to(&other.int)
    }

    pub fn ne_to(&self, other: &DecimalTerm) -> Cond {
        self.check_same_places(other);
        self.int.ne_to(&other.int)
    }

    pub fn min(&self, other: &DecimalTerm) -> Self {
        self.check_same_places(other);
        Self::new(self.int.min(&other.int), self.places)
    }

    pub fn max(&self, other: &DecimalTerm) -> Self {
        self.check_same_places(other);
        Self::new(self.int.max(&other.int), self.places)
    }

    pub fn is_negative(&self) -> Cond {
        self.int.is_negative()
    }

    pub fn normal(&self) -> Self {
        Self::new(self.int.normal(), self.places)
    }

    pub fn floor_to_ticks(&self, tick_units: u64) -> Self {
        Self::new(self.int.floor_to(tick_units), self.places)
    }

    pub fn ceil_to_ticks(&self, tick_units: u64) -> Self {
        Self::new(self.int.ceil_to(tick_units), self.places)
    }

    pub fn round_to_ticks(&self, tick_units: u64, mode: RoundingMode) -> Self {
        Self::new(self.int.round_to(tick_units, mode), self.places)
    }

    pub fn on_tick(&self, tick_units: u64) -> Cond {
        self.int.on_tick(tick_units)
    }

    /// Rescale to `new_places`, scaling up exactly or rounding down with `mode`.
    pub fn rescale(&self, new_places: u8, mode: RoundingMode) -> Self {
        if new_places == self.places {
            return self.clone();
        }
        if new_places > self.places {
            let factor = 10i64.pow((new_places - self.places) as u32);
            Self::new(self.int.times(factor), new_places)
        } else {
            let factor = 10u64.pow((self.places - new_places) as u32);
            let rounded = self.int.round_to(factor, mode);
            Self::new(rounded.div_by(factor), new_places)
        }
    }
}

pub fn when_dec(cond: Cond, then_v: &DecimalTerm, else_v: &DecimalTerm) -> DecimalTerm {
    then_v.check_same_places(else_v);
    DecimalTerm::new(when_int(cond, &then_v.int, &else_v.int), then_v.places)
}

/// Overflow semantics for fixed-width words (1:1 with `core/fixed-integers.ts`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OverflowMode {
    Wrap,
    Saturate,
    Trap,
}

/// Fixed-width 8/16/32/64-bit unsigned or two's-complement signed integer encoded as
/// base-256 (8-bit) or base-65536 (16/32/64-bit) natural limbs (1:1 with `core/fixed-integers.ts`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FixedWordTerm {
    pub width: u8,
    pub signed: bool,
    pub limbs: Vec<Term>,
    pub failure: Option<Cond>,
}

impl FixedWordTerm {
    pub fn radix_for(width: u8) -> u64 {
        match width {
            8 => 256,
            16 | 32 | 64 => 65536,
            _ => panic!("FixedWordTerm width must be 8, 16, 32, or 64 (got {width})"),
        }
    }

    pub fn limb_count_for(width: u8) -> usize {
        match width {
            8 => 1,
            16 => 1,
            32 => 2,
            64 => 4,
            _ => panic!("FixedWordTerm width must be 8, 16, 32, or 64 (got {width})"),
        }
    }

    pub fn konst(width: u8, signed: bool, value: i128) -> Self {
        let radix = Self::radix_for(width) as u128;
        let n = Self::limb_count_for(width);
        let modulus = 1u128 << (width as u32);
        let mut x = value.rem_euclid(modulus as i128) as u128;
        let mut limbs = Vec::with_capacity(n);
        for _ in 0..n {
            limbs.push(Term::konst((x % radix) as u64));
            x /= radix;
        }
        Self {
            width,
            signed,
            limbs,
            failure: None,
        }
    }

    pub fn var(name: &str, width: u8, signed: bool) -> Self {
        let n = Self::limb_count_for(width);
        let limbs = if n == 1 {
            vec![Term::var(name)]
        } else {
            (0..n).map(|i| Term::var(format!("{name}$l{i}"))).collect()
        };
        Self {
            width,
            signed,
            limbs,
            failure: None,
        }
    }

    pub fn var_names(name: &str, width: u8) -> Vec<String> {
        let n = Self::limb_count_for(width);
        if n == 1 {
            vec![name.to_string()]
        } else {
            (0..n).map(|i| format!("{name}$l{i}")).collect()
        }
    }

    /// Range assumption `0 <= limb < radix` for every limb.
    pub fn limb_bounds(&self) -> Cond {
        let radix = Self::radix_for(self.width);
        all(self.limbs.iter().map(|l| l.lt(radix)))
    }

    fn check_compat(&self, other: &FixedWordTerm) {
        assert_eq!(self.width, other.width, "FixedWordTerm width mismatch");
        assert_eq!(self.signed, other.signed, "FixedWordTerm signedness mismatch");
    }

    fn add_raw(a: &[Term], b: &[Term], radix: u64) -> (Vec<Term>, Term) {
        let mut carry = Term::konst(0);
        let mut low = Vec::with_capacity(a.len());
        for (x, y) in a.iter().zip(b.iter()) {
            let sum = x.clone().plus(y.clone()).plus(carry);
            low.push(sum.clone().mod_by(radix));
            carry = sum.div_by(radix);
        }
        (low, carry)
    }

    fn invert(xs: &[Term], radix: u64) -> Vec<Term> {
        xs.iter().map(|x| Term::konst(radix - 1).minus(x.clone())).collect()
    }

    fn negate_raw(xs: &[Term], radix: u64) -> Vec<Term> {
        let inv = Self::invert(xs, radix);
        let mut one = vec![Term::konst(0); xs.len()];
        one[0] = Term::konst(1);
        Self::add_raw(&inv, &one, radix).0
    }

    fn sign_of(xs: &[Term], radix: u64) -> Cond {
        xs.last().unwrap().at_least(radix / 2)
    }

    fn select_limbs(c: Cond, a: &[Term], b: &[Term]) -> Vec<Term> {
        a.iter()
            .zip(b.iter())
            .map(|(x, y)| when(c.clone(), x.clone(), y.clone()))
            .collect()
    }

    fn max_limbs(width: u8, signed: bool) -> Vec<Term> {
        let v = (1i128 << (width - if signed { 1 } else { 0 })) - 1;
        Self::konst(width, signed, v).limbs
    }

    fn min_limbs(width: u8, signed: bool) -> Vec<Term> {
        let v = if signed { -(1i128 << (width - 1)) } else { 0 };
        Self::konst(width, signed, v).limbs
    }

    fn combine_failures(a: &Option<Cond>, b: &Option<Cond>, extra: Option<Cond>) -> Option<Cond> {
        let mut cs = Vec::new();
        if let Some(c) = a {
            cs.push(c.clone());
        }
        if let Some(c) = b {
            cs.push(c.clone());
        }
        if let Some(c) = extra {
            cs.push(c);
        }
        if cs.is_empty() {
            None
        } else if cs.len() == 1 {
            Some(cs.pop().unwrap())
        } else {
            Some(any(cs))
        }
    }

    fn finish(
        &self,
        other_fail: &Option<Cond>,
        low: Vec<Term>,
        overflow: Cond,
        neg_clamp: Cond,
        mode: OverflowMode,
    ) -> Self {
        let limbs = match mode {
            OverflowMode::Saturate => {
                let sat = Self::select_limbs(
                    neg_clamp,
                    &Self::min_limbs(self.width, self.signed),
                    &Self::max_limbs(self.width, self.signed),
                );
                Self::select_limbs(overflow.clone(), &sat, &low)
            }
            OverflowMode::Wrap | OverflowMode::Trap => low,
        };
        let extra = if mode == OverflowMode::Trap {
            Some(overflow)
        } else {
            None
        };
        Self {
            width: self.width,
            signed: self.signed,
            limbs,
            failure: Self::combine_failures(&self.failure, other_fail, extra),
        }
    }

    pub fn add(&self, other: &FixedWordTerm, mode: OverflowMode) -> Self {
        self.check_compat(other);
        let radix = Self::radix_for(self.width);
        let (low, carry) = Self::add_raw(&self.limbs, &other.limbs, radix);
        if self.signed {
            let sa = Self::sign_of(&self.limbs, radix);
            let sb = Self::sign_of(&other.limbs, radix);
            let sr = Self::sign_of(&low, radix);
            let same_sign = any([
                all([sa.clone(), sb.clone()]),
                all([sa.clone().not(), sb.not()]),
            ]);
            let diff_res = any([
                all([sa.clone(), sr.clone().not()]),
                all([sa.clone().not(), sr]),
            ]);
            let ovf = all([same_sign, diff_res]);
            self.finish(&other.failure, low, ovf, sa, mode)
        } else {
            let ovf = carry.gt(0u64);
            self.finish(&other.failure, low, ovf, Cond::no(), mode)
        }
    }

    pub fn sub(&self, other: &FixedWordTerm, mode: OverflowMode) -> Self {
        self.check_compat(other);
        let radix = Self::radix_for(self.width);
        let neg_b = Self::negate_raw(&other.limbs, radix);
        let (low, _carry) = Self::add_raw(&self.limbs, &neg_b, radix);
        if self.signed {
            let sa = Self::sign_of(&self.limbs, radix);
            let sb = Self::sign_of(&other.limbs, radix);
            let sr = Self::sign_of(&low, radix);
            let diff_sign = any([
                all([sa.clone(), sb.clone().not()]),
                all([sa.clone().not(), sb]),
            ]);
            let diff_res = any([
                all([sa.clone(), sr.clone().not()]),
                all([sa.clone().not(), sr]),
            ]);
            let ovf = all([diff_sign, diff_res]);
            self.finish(&other.failure, low, ovf, sa, mode)
        } else {
            let underflow = Self::less_raw(&self.limbs, &other.limbs);
            self.finish(&other.failure, low, underflow, Cond::yes(), mode)
        }
    }

    pub fn eq_to(&self, other: &FixedWordTerm) -> Cond {
        self.check_compat(other);
        all(self
            .limbs
            .iter()
            .zip(other.limbs.iter())
            .map(|(a, b)| a.eq_to(b.clone())))
    }

    fn less_raw(a: &[Term], b: &[Term]) -> Cond {
        let mut res = Cond(C::lt(E::konst(0), E::konst(0)));
        for (x, y) in a.iter().zip(b.iter()) {
            res = any([x.lt(y.clone()), all([x.eq_to(y.clone()), res])]);
        }
        res
    }

    pub fn lt(&self, other: &FixedWordTerm) -> Cond {
        self.check_compat(other);
        if self.signed {
            let radix = Self::radix_for(self.width);
            let sa = Self::sign_of(&self.limbs, radix);
            let sb = Self::sign_of(&other.limbs, radix);
            any([
                all([sa.clone(), sb.clone().not()]),
                all([
                    any([all([sa.clone(), sb.clone()]), all([sa.not(), sb.not()])]),
                    Self::less_raw(&self.limbs, &other.limbs),
                ]),
            ])
        } else {
            Self::less_raw(&self.limbs, &other.limbs)
        }
    }

    pub fn le(&self, other: &FixedWordTerm) -> Cond {
        other.lt(self).not()
    }

    pub fn gt(&self, other: &FixedWordTerm) -> Cond {
        other.lt(self)
    }

    pub fn ge(&self, other: &FixedWordTerm) -> Cond {
        self.lt(other).not()
    }
}

/// Symbolic tagged variant pair `(name$tag, name$val)` where `tag < count`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VariantTerm {
    pub tag: Term,
    pub payload: Term,
    pub count: u64,
}

impl VariantTerm {
    pub fn new(tag: impl Into<Term>, payload: impl Into<Term>, count: u64) -> Self {
        Self {
            tag: tag.into(),
            payload: payload.into(),
            count,
        }
    }

    pub fn var(name: &str, count: u64) -> Self {
        Self::new(
            Term::var(format!("{name}$tag")),
            Term::var(format!("{name}$val")),
            count,
        )
    }

    pub fn is_tag(&self, idx: u64) -> Cond {
        self.tag.eq_to(idx)
    }

    pub fn tag_bound(&self) -> Cond {
        self.tag.lt(self.count)
    }
}

pub fn when_variant(cond: Cond, then_v: &VariantTerm, else_v: &VariantTerm) -> VariantTerm {
    assert_eq!(then_v.count, else_v.count, "VariantTerm count mismatch");
    VariantTerm::new(
        when(cond.clone(), then_v.tag.clone(), else_v.tag.clone()),
        when(cond, then_v.payload.clone(), else_v.payload.clone()),
        then_v.count,
    )
}

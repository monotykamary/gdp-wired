//! Ergonomic Rust builder API (`RuleBuilder`, `Term`, `Cond`, `MapRef`) for constructing
//! `Machine`, `Law`, `StepLaw`, `Loop`, and `Fold` values with operator overloading.

use crate::ast::{C, DirectFn, E, FnDef, Law, Machine, MapUpdate, StepLaw, StepWhen};
use crate::rich_types::{DecimalTerm, FixedWordTerm, IntTerm, VariantTerm};
use indexmap::IndexMap;
use std::ops::{Add, Mul, Sub};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Term(pub E);

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cond(pub C);

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MapRef(pub String);

impl Term {
    pub fn var(name: impl Into<String>) -> Self {
        Self(E::var(name))
    }
    pub fn konst(v: u64) -> Self {
        Self(E::konst(v))
    }
    pub fn plus(self, other: impl Into<Term>) -> Self {
        Self(E::add(self.0, other.into().0))
    }
    pub fn minus(self, other: impl Into<Term>) -> Self {
        Self(E::sub(self.0, other.into().0))
    }
    pub fn times(self, k: u64) -> Self {
        Self(E::mul(k, self.0))
    }
    pub fn prod(self, other: impl Into<Term>) -> Self {
        Self(E::prod(self.0, other.into().0))
    }
    pub fn min(self, other: impl Into<Term>) -> Self {
        Self(E::min(self.0, other.into().0))
    }
    pub fn max(self, other: impl Into<Term>) -> Self {
        Self(E::max(self.0, other.into().0))
    }
    pub fn div_by(self, k: u64) -> Self {
        assert!(k >= 1);
        Self(E::get(format!("div${k}"), self.0))
    }
    pub fn mod_by(self, k: u64) -> Self {
        assert!(k >= 1);
        Self(E::get(format!("mod${k}"), self.0))
    }
    pub fn lt(&self, other: impl Into<Term>) -> Cond {
        Cond(C::lt(self.0.clone(), other.into().0))
    }
    pub fn le(&self, other: impl Into<Term>) -> Cond {
        Cond(C::le(self.0.clone(), other.into().0))
    }
    pub fn at_most(&self, other: impl Into<Term>) -> Cond {
        self.le(other)
    }
    pub fn at_least(&self, other: impl Into<Term>) -> Cond {
        other.into().le(self.clone())
    }
    pub fn gt(&self, other: impl Into<Term>) -> Cond {
        other.into().lt(self.clone())
    }
    pub fn eq_to(&self, other: impl Into<Term>) -> Cond {
        Cond(C::eq(self.0.clone(), other.into().0))
    }
    pub fn ne_to(&self, other: impl Into<Term>) -> Cond {
        Cond(C::not(C::eq(self.0.clone(), other.into().0)))
    }
}

impl From<u64> for Term {
    fn from(v: u64) -> Self {
        Self(E::konst(v))
    }
}

impl From<&Term> for Term {
    fn from(t: &Term) -> Self {
        t.clone()
    }
}

impl Add for Term {
    type Output = Term;
    fn add(self, rhs: Term) -> Term {
        self.plus(rhs)
    }
}

impl Add<u64> for Term {
    type Output = Term;
    fn add(self, rhs: u64) -> Term {
        self.plus(rhs)
    }
}

impl Sub for Term {
    type Output = Term;
    fn sub(self, rhs: Term) -> Term {
        self.minus(rhs)
    }
}

impl Sub<u64> for Term {
    type Output = Term;
    fn sub(self, rhs: u64) -> Term {
        self.minus(rhs)
    }
}

impl Mul<u64> for Term {
    type Output = Term;
    fn mul(self, rhs: u64) -> Term {
        self.times(rhs)
    }
}

impl Mul<Term> for u64 {
    type Output = Term;
    fn mul(self, rhs: Term) -> Term {
        rhs.times(self)
    }
}

impl Cond {
    pub fn yes() -> Self {
        Self(C::true_c())
    }
    pub fn no() -> Self {
        Self(C::false_c())
    }
    pub fn flag(name: impl Into<String>) -> Self {
        Self(C::flag(name))
    }
    pub fn and(self, other: Cond) -> Self {
        Self(C::and(vec![self.0, other.0]))
    }
    pub fn or(self, other: Cond) -> Self {
        Self(C::or(vec![self.0, other.0]))
    }
    #[allow(clippy::should_implement_trait)]
    pub fn not(self) -> Self {
        Self(C::not(self.0))
    }
    pub fn implies(self, other: Cond) -> Self {
        Self(C::implies(self.0, other.0))
    }
}

impl MapRef {
    pub fn at(&self, key: impl Into<Term>) -> Term {
        Term(E::get(self.0.clone(), key.into().0))
    }
    pub fn set(&self, key: impl Into<Term>, value: impl Into<Term>) -> (String, MapUpdate) {
        (self.0.clone(), MapUpdate::Point { key: key.into().0, value: value.into().0 })
    }
    pub fn set_each(
        &self,
        key_var: impl Into<String>,
        value: impl Into<Term>,
    ) -> (String, MapUpdate) {
        (self.0.clone(), MapUpdate::Each { each: key_var.into(), value: value.into().0 })
    }
    pub fn bump(&self, key: impl Into<Term>, cond: Cond) -> (String, MapUpdate) {
        let k = key.into();
        let cur = self.at(k.clone());
        let next = when(cond, cur.clone() + 1, cur);
        self.set(k, next)
    }
}

pub fn min(a: impl Into<Term>, b: impl Into<Term>) -> Term {
    a.into().min(b.into())
}

pub fn max(a: impl Into<Term>, b: impl Into<Term>) -> Term {
    a.into().max(b.into())
}

pub fn when(cond: Cond, then: impl Into<Term>, els: impl Into<Term>) -> Term {
    Term(E::ite(cond.0, then.into().0, els.into().0))
}

pub fn all(xs: impl IntoIterator<Item = Cond>) -> Cond {
    Cond(C::and(xs.into_iter().map(|c| c.0).collect()))
}

pub fn any(xs: impl IntoIterator<Item = Cond>) -> Cond {
    Cond(C::or(xs.into_iter().map(|c| c.0).collect()))
}

pub fn not(c: Cond) -> Cond {
    c.not()
}

/// Fluent builder for constructing a `Machine` and its laws in Rust without macros.
#[derive(Clone, Debug)]
pub struct RuleBuilder {
    machine: Machine,
}

impl RuleBuilder {
    pub fn new(name: impl Into<String>) -> Self {
        Self {
            machine: Machine { name: name.into(), ..Machine::default() },
        }
    }

    pub fn param(&mut self, name: impl Into<String>) -> Term {
        let n = name.into();
        self.machine.params.push(n.clone());
        Term::var(n)
    }

    pub fn input(&mut self, name: impl Into<String>) -> Term {
        let n = name.into();
        self.machine.inputs.push(n.clone());
        Term::var(n)
    }

    pub fn state(&mut self, name: impl Into<String>, init: impl Into<Term>) -> Term {
        let n = name.into();
        self.machine.state.insert(n.clone(), init.into().0);
        Term::var(n)
    }

    pub fn map(&mut self, name: impl Into<String>, init: u64) -> MapRef {
        let n = name.into();
        self.machine.maps.get_or_insert_with(IndexMap::new).insert(n.clone(), init);
        MapRef(n)
    }

    pub fn input_map(&mut self, name: impl Into<String>) -> MapRef {
        let n = name.into();
        self.machine.input_maps.get_or_insert_with(Vec::new).push(n.clone());
        MapRef(n)
    }

    pub fn pre(&mut self, c: Cond) {
        self.machine.pre = Some(match self.machine.pre.take() {
            Some(prev) => C::and(vec![prev, c.0]),
            None => c.0,
        });
    }

    pub fn assume(&mut self, c: Cond) {
        self.machine.assume = Some(match self.machine.assume.take() {
            Some(prev) => C::and(vec![prev, c.0]),
            None => c.0,
        });
    }

    pub fn flag(&mut self, name: impl Into<String>, cond: Cond) -> Cond {
        let n = name.into();
        self.machine
            .step
            .flags
            .get_or_insert_with(IndexMap::new)
            .insert(n.clone(), cond.0);
        Cond::flag(n)
    }

    pub fn set_state(&mut self, var: &Term, next: impl Into<Term>) {
        if let E::Var { name } = &var.0 {
            self.machine
                .step
                .state
                .get_or_insert_with(IndexMap::new)
                .insert(name.clone(), next.into().0);
        } else {
            panic!("set_state requires a state variable Term");
        }
    }

    pub fn set_map(&mut self, update: (String, MapUpdate)) {
        self.machine
            .step
            .maps
            .get_or_insert_with(IndexMap::new)
            .insert(update.0, update.1);
    }

    /// Register `div$<k>` and `mod$<k>` direct functions in `machine.fns` and their
    /// Euclidean division axioms in `machine.facts` (deduplicated).
    pub fn register_div_mod(&mut self, divisor: u64) {
        assert!(divisor >= 1, "divisor must be >= 1");
        let fns = self.machine.fns.get_or_insert_with(IndexMap::new);
        let div_name = format!("div${divisor}");
        fns.entry(div_name.clone()).or_insert_with(|| FnDef {
            js: format!("(x) => Math.floor(x / {divisor})"),
            lean: Some(format!("fun x => x / {divisor}")),
            recur: None,
            arity: Some(1),
            call: None,
            direct: Some(Box::new(DirectFn::Div { divisor })),
        });
        let mod_name = format!("mod${divisor}");
        fns.entry(mod_name.clone()).or_insert_with(|| FnDef {
            js: format!("(x) => x % {divisor}"),
            lean: Some(format!("fun x => x % {divisor}")),
            recur: None,
            arity: Some(1),
            call: None,
            direct: Some(Box::new(DirectFn::Mod { divisor })),
        });
        let facts = self.machine.facts.get_or_insert_with(Vec::new);
        let eq_name = format!("{mod_name}: euclid");
        if !facts.iter().any(|f| f.name == eq_name) {
            facts.push(Law::forall(
                eq_name,
                "x$m",
                C::eq(
                    E::var("x$m"),
                    E::add(
                        E::mul(divisor, E::get(&div_name, E::var("x$m"))),
                        E::get(&mod_name, E::var("x$m")),
                    ),
                ),
            ));
        }
        let lt_name = format!("{mod_name}: bound");
        if !facts.iter().any(|f| f.name == lt_name) {
            facts.push(Law::forall(
                lt_name,
                "x$m",
                C::lt(E::get(&mod_name, E::var("x$m")), E::konst(divisor)),
            ));
        }
    }

    /// Declare a signed integer parameter (`name`, `name$neg`).
    pub fn int_param(&mut self, name: &str) -> IntTerm {
        self.param(name);
        self.param(format!("{name}$neg"));
        IntTerm::var(name)
    }

    /// Declare a signed integer input (`name`, `name$neg`).
    pub fn int_input(&mut self, name: &str) -> IntTerm {
        self.input(name);
        self.input(format!("{name}$neg"));
        IntTerm::var(name)
    }

    /// Declare a signed integer state variable (`name`, `name$neg`) initialized to `init`.
    pub fn int_state(&mut self, name: &str, init: &IntTerm) -> IntTerm {
        let norm = init.normal();
        self.state(name, norm.pos);
        self.state(format!("{name}$neg"), norm.neg);
        IntTerm::var(name)
    }

    /// Set the step transition of a signed integer state variable (automatically normalized).
    pub fn set_int_state(&mut self, var: &IntTerm, next: &IntTerm) {
        let norm = next.normal();
        self.set_state(&var.pos, norm.pos);
        self.set_state(&var.neg, norm.neg);
    }

    /// Declare a fixed-point decimal parameter (`name`, `name$neg`) with `places` decimal places.
    pub fn decimal_param(&mut self, name: &str, places: u8) -> DecimalTerm {
        DecimalTerm::new(self.int_param(name), places)
    }

    /// Declare a fixed-point decimal input (`name`, `name$neg`) with `places` decimal places.
    pub fn decimal_input(&mut self, name: &str, places: u8) -> DecimalTerm {
        DecimalTerm::new(self.int_input(name), places)
    }

    /// Declare a fixed-point decimal state variable initialized to `init`.
    pub fn decimal_state(&mut self, name: &str, init: &DecimalTerm) -> DecimalTerm {
        DecimalTerm::new(self.int_state(name, &init.int), init.places)
    }

    /// Set the step transition of a fixed-point decimal state variable.
    pub fn set_decimal_state(&mut self, var: &DecimalTerm, next: &DecimalTerm) {
        assert_eq!(var.places, next.places, "DecimalTerm places mismatch in set_decimal_state");
        self.set_int_state(&var.int, &next.int);
    }

    /// Declare a fixed-width word parameter with automatic limb range bounds and div/mod registration.
    pub fn fixed_word_param(&mut self, name: &str, width: u8, signed: bool) -> FixedWordTerm {
        self.register_div_mod(FixedWordTerm::radix_for(width));
        for vn in FixedWordTerm::var_names(name, width) {
            self.param(vn);
        }
        let w = FixedWordTerm::var(name, width, signed);
        self.pre(w.limb_bounds());
        w
    }

    /// Declare a fixed-width word input with automatic limb range bounds and div/mod registration.
    pub fn fixed_word_input(&mut self, name: &str, width: u8, signed: bool) -> FixedWordTerm {
        self.register_div_mod(FixedWordTerm::radix_for(width));
        for vn in FixedWordTerm::var_names(name, width) {
            self.input(vn);
        }
        let w = FixedWordTerm::var(name, width, signed);
        self.assume(w.limb_bounds());
        w
    }

    /// Declare a fixed-width word state variable initialized to `init`.
    pub fn fixed_word_state(&mut self, name: &str, init: &FixedWordTerm) -> FixedWordTerm {
        self.register_div_mod(FixedWordTerm::radix_for(init.width));
        let names = FixedWordTerm::var_names(name, init.width);
        for (vn, limb) in names.into_iter().zip(init.limbs.iter()) {
            self.state(vn, limb.clone());
        }
        FixedWordTerm::var(name, init.width, init.signed)
    }

    /// Set the step transition of a fixed-width word state variable.
    pub fn set_fixed_word_state(&mut self, var: &FixedWordTerm, next: &FixedWordTerm) {
        assert_eq!(var.width, next.width, "FixedWordTerm width mismatch");
        assert_eq!(var.signed, next.signed, "FixedWordTerm signedness mismatch");
        for (vl, nl) in var.limbs.iter().zip(next.limbs.iter()) {
            self.set_state(vl, nl.clone());
        }
    }

    /// Declare a tagged variant parameter (`name$tag < count`, `name$val`).
    pub fn variant_param(&mut self, name: &str, count: u64) -> VariantTerm {
        self.param(format!("{name}$tag"));
        self.param(format!("{name}$val"));
        let vt = VariantTerm::var(name, count);
        self.pre(vt.tag_bound());
        vt
    }

    /// Declare a tagged variant input (`name$tag < count`, `name$val`).
    pub fn variant_input(&mut self, name: &str, count: u64) -> VariantTerm {
        self.input(format!("{name}$tag"));
        self.input(format!("{name}$val"));
        let vt = VariantTerm::var(name, count);
        self.assume(vt.tag_bound());
        vt
    }

    /// Declare a tagged variant state variable initialized to `init`.
    pub fn variant_state(&mut self, name: &str, init: &VariantTerm) -> VariantTerm {
        self.state(format!("{name}$tag"), init.tag.clone());
        self.state(format!("{name}$val"), init.payload.clone());
        VariantTerm::var(name, init.count)
    }

    /// Set the step transition of a tagged variant state variable.
    pub fn set_variant_state(&mut self, var: &VariantTerm, next: &VariantTerm) {
        assert_eq!(var.count, next.count, "VariantTerm count mismatch");
        self.set_state(&var.tag, next.tag.clone());
        self.set_state(&var.payload, next.payload.clone());
    }

    pub fn law(&self, name: impl Into<String>, cond: Cond) -> Law {
        Law::new(name, cond.0)
    }

    pub fn forall_law(&self, name: impl Into<String>, key: impl Into<String>, cond: Cond) -> Law {
        Law::forall(name, key, cond.0)
    }

    pub fn step_law(&self, name: impl Into<String>, when_c: Option<Cond>, then_c: Cond) -> StepLaw {
        StepLaw {
            name: name.into(),
            when: when_c.map(|c| StepWhen::One(c.0)),
            then: then_c.0,
            forall: None,
            keys: None,
            steps: None,
        }
    }

    pub fn build(self) -> Machine {
        self.machine
    }
}

//! Core AST and machine types matching `core/machine.ts`, `kernel/kernel.ts`, `kernel/cyclic.ts`,
//! and `interchange/schema.json` 1:1.

use crate::bigint::{BigInt, BigRat};
use crate::lin::{BigLin, BigStep, Lin, Step};
use indexmap::IndexMap;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

/// A natural-valued term (`core/machine.ts`'s `E` / `Kern.E`).
#[derive(Clone, Debug, Eq, PartialEq, Hash, Serialize, Deserialize)]
#[serde(tag = "op")]
pub enum E {
    #[serde(rename = "var")]
    Var { name: String },
    #[serde(rename = "const")]
    Const { value: u64 },
    #[serde(rename = "add")]
    Add { a: Box<E>, b: Box<E> },
    #[serde(rename = "sub")]
    Sub { a: Box<E>, b: Box<E> },
    #[serde(rename = "min")]
    Min { a: Box<E>, b: Box<E> },
    #[serde(rename = "max")]
    Max { a: Box<E>, b: Box<E> },
    #[serde(rename = "prod")]
    Prod { a: Box<E>, b: Box<E> },
    #[serde(rename = "mul")]
    Mul { k: u64, a: Box<E> },
    #[serde(rename = "if")]
    If {
        c: Box<C>,
        then: Box<E>,
        #[serde(rename = "else")]
        els: Box<E>,
    },
    #[serde(rename = "get")]
    Get { map: String, key: Box<E> },
    #[serde(rename = "tup")]
    Tup { a: Box<E>, b: Box<E> },
    #[serde(rename = "proj")]
    Proj { k: u8, a: Box<E> },
}

impl E {
    pub fn var(name: impl Into<String>) -> Self {
        Self::Var { name: name.into() }
    }
    pub fn konst(value: u64) -> Self {
        Self::Const { value }
    }
    #[allow(clippy::should_implement_trait)]
    pub fn add(a: E, b: E) -> Self {
        Self::Add { a: Box::new(a), b: Box::new(b) }
    }
    #[allow(clippy::should_implement_trait)]
    pub fn sub(a: E, b: E) -> Self {
        Self::Sub { a: Box::new(a), b: Box::new(b) }
    }
    pub fn min(a: E, b: E) -> Self {
        Self::Min { a: Box::new(a), b: Box::new(b) }
    }
    pub fn max(a: E, b: E) -> Self {
        Self::Max { a: Box::new(a), b: Box::new(b) }
    }
    pub fn prod(a: E, b: E) -> Self {
        Self::Prod { a: Box::new(a), b: Box::new(b) }
    }
    pub fn mul(k: u64, a: E) -> Self {
        Self::Mul { k, a: Box::new(a) }
    }
    pub fn ite(c: C, then: E, els: E) -> Self {
        Self::If { c: Box::new(c), then: Box::new(then), els: Box::new(els) }
    }
    pub fn get(map: impl Into<String>, key: E) -> Self {
        Self::Get { map: map.into(), key: Box::new(key) }
    }
    pub fn tup(a: E, b: E) -> Self {
        Self::Tup { a: Box::new(a), b: Box::new(b) }
    }
    pub fn proj(k: u8, a: E) -> Self {
        assert!(k == 0 || k == 1);
        Self::Proj { k, a: Box::new(a) }
    }

    pub fn tuple(parts: &[E]) -> E {
        assert!(!parts.is_empty());
        let mut acc = parts.last().unwrap().clone();
        for p in parts[..parts.len() - 1].iter().rev() {
            acc = E::tup(p.clone(), acc);
        }
        acc
    }

    pub fn tuple_parts(&self) -> Vec<E> {
        match self {
            E::Tup { a, b } => {
                let mut out = vec![(**a).clone()];
                out.extend(b.tuple_parts());
                out
            }
            other => vec![other.clone()],
        }
    }

    pub fn part(key: E, i: usize, n: usize) -> E {
        let mut e = key;
        for _ in 0..i {
            e = E::proj(1, e);
        }
        if i + 1 < n { E::proj(0, e) } else { e }
    }
}

/// A condition (`core/machine.ts`'s `C` / `Kern.C`).
#[derive(Clone, Debug, Eq, PartialEq, Hash, Serialize, Deserialize)]
#[serde(tag = "op")]
pub enum C {
    #[serde(rename = "<")]
    Lt { a: Box<E>, b: Box<E> },
    #[serde(rename = "<=")]
    Le { a: Box<E>, b: Box<E> },
    #[serde(rename = "=")]
    Eq { a: Box<E>, b: Box<E> },
    #[serde(rename = "and")]
    And { xs: Vec<C> },
    #[serde(rename = "or")]
    Or { xs: Vec<C> },
    #[serde(rename = "not")]
    Not { x: Box<C> },
    #[serde(rename = "flag")]
    Flag { name: String },
    #[serde(rename = "all")]
    All {
        key: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        keys: Option<Vec<String>>,
        c: Box<C>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        witness: Option<Box<E>>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        finite: Option<String>,
    },
}

impl C {
    pub fn lt(a: E, b: E) -> Self {
        Self::Lt { a: Box::new(a), b: Box::new(b) }
    }
    pub fn le(a: E, b: E) -> Self {
        Self::Le { a: Box::new(a), b: Box::new(b) }
    }
    pub fn eq(a: E, b: E) -> Self {
        Self::Eq { a: Box::new(a), b: Box::new(b) }
    }
    pub fn and(xs: Vec<C>) -> Self {
        Self::And { xs }
    }
    pub fn or(xs: Vec<C>) -> Self {
        Self::Or { xs }
    }
    #[allow(clippy::should_implement_trait)]
    pub fn not(x: C) -> Self {
        Self::Not { x: Box::new(x) }
    }
    pub fn flag(name: impl Into<String>) -> Self {
        Self::Flag { name: name.into() }
    }
    pub fn all(key: impl Into<String>, c: C) -> Self {
        Self::All { key: key.into(), keys: None, c: Box::new(c), witness: None, finite: None }
    }
    pub fn true_c() -> Self {
        Self::And { xs: Vec::new() }
    }
    pub fn false_c() -> Self {
        Self::Or { xs: Vec::new() }
    }
    pub fn implies(a: C, b: C) -> Self {
        Self::Or { xs: vec![Self::not(a), b] }
    }
    pub fn bound_keys(&self) -> Vec<String> {
        match self {
            C::All { key, keys, .. } => {
                let mut out = vec![key.clone()];
                if let Some(ks) = keys {
                    out.extend(ks.iter().cloned());
                }
                out
            }
            _ => Vec::new(),
        }
    }
}

/// Rational term (`QE`).
#[derive(Clone, Debug, Eq, PartialEq, Hash, Serialize, Deserialize)]
#[serde(tag = "op")]
pub enum QE {
    #[serde(rename = "var")]
    Var { name: String },
    #[serde(rename = "const")]
    Const { q: BigRat },
    #[serde(rename = "add")]
    Add { a: Box<QE>, b: Box<QE> },
    #[serde(rename = "sub")]
    Sub { a: Box<QE>, b: Box<QE> },
    #[serde(rename = "min")]
    Min { a: Box<QE>, b: Box<QE> },
    #[serde(rename = "max")]
    Max { a: Box<QE>, b: Box<QE> },
    #[serde(rename = "mul")]
    Mul { k: BigRat, a: Box<QE> },
    #[serde(rename = "if")]
    If {
        c: Box<QC>,
        then: Box<QE>,
        #[serde(rename = "else")]
        els: Box<QE>,
    },
}

/// Rational condition (`QC`).
#[derive(Clone, Debug, Eq, PartialEq, Hash, Serialize, Deserialize)]
#[serde(tag = "op")]
pub enum QC {
    #[serde(rename = "<")]
    Lt { a: Box<QE>, b: Box<QE> },
    #[serde(rename = "<=")]
    Le { a: Box<QE>, b: Box<QE> },
    #[serde(rename = "=")]
    Eq { a: Box<QE>, b: Box<QE> },
    #[serde(rename = "and")]
    And { a: Box<QC>, b: Box<QC> },
    #[serde(rename = "or")]
    Or { a: Box<QC>, b: Box<QC> },
    #[serde(rename = "not")]
    Not { x: Box<QC> },
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum MapUpdate {
    Point { key: E, value: E },
    Each { each: String, value: E },
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct HistoryRelation {
    pub when: C,
    pub holds: C,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct HistoryPrune {
    pub order: String,
    pub after: E,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct History {
    pub keep: C,
    pub record: Vec<String>,
    pub sums: IndexMap<String, E>,
    pub queries: IndexMap<String, E>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub relations: Option<Vec<HistoryRelation>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub prune: Option<HistoryPrune>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Sum {
    pub key: String,
    pub term: E,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reset: Option<C>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Counted {
    pub j: String,
    pub key: String,
    pub below: E,
    pub body: E,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub lo: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub base: Option<u64>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct NamedC {
    pub name: String,
    pub holds: C,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct RecurrenceUse {
    pub arity: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub lean: Option<String>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct MachineLaws {
    pub machine: Machine,
    pub laws: Vec<Law>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct RecurrenceProofs {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub lemmas: Option<Box<MachineLaws>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub between: Option<Box<MachineLaws>>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Recurrence {
    pub args: Vec<String>,
    pub zero: E,
    pub next: E,
    pub lemmas: Vec<NamedC>,
    pub between: Vec<NamedC>,
    pub uses: IndexMap<String, RecurrenceUse>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub proofs: Option<RecurrenceProofs>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind")]
pub enum DirectFn {
    #[serde(rename = "div")]
    Div { divisor: u64 },
    #[serde(rename = "mod")]
    Mod { divisor: u64 },
    #[serde(rename = "const")]
    Const { value: u64 },
    #[serde(rename = "recur")]
    Recur {
        name: String,
        args: Vec<String>,
        zero: E,
        next: E,
        uses: IndexMap<String, FnDef>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct FnDef {
    pub js: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub lean: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub recur: Option<Recurrence>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub arity: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub call: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub direct: Option<Box<DirectFn>>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct LeastBy {
    pub e: E,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub neg: Option<E>,
    #[serde(default)]
    pub desc: bool,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Least {
    pub some: String,
    pub key: String,
    #[serde(rename = "where")]
    pub filter: C,
    pub by: Vec<LeastBy>,
}

#[derive(Clone, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
pub struct StepDef {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub flags: Option<IndexMap<String, C>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub state: Option<IndexMap<String, E>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub maps: Option<IndexMap<String, MapUpdate>>,
}

#[derive(Clone, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
pub struct Machine {
    pub name: String,
    pub params: Vec<String>,
    pub inputs: Vec<String>,
    pub state: IndexMap<String, E>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub maps: Option<IndexMap<String, u64>>,
    #[serde(default, skip_serializing_if = "Option::is_none", rename = "inputMaps")]
    pub input_maps: Option<Vec<String>>,
    pub step: StepDef,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub pre: Option<C>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub assume: Option<C>,
    #[serde(default, skip_serializing_if = "Option::is_none", rename = "primitiveFailure")]
    pub primitive_failure: Option<C>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub history: Option<History>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub sums: Option<IndexMap<String, Sum>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub counts: Option<IndexMap<String, Counted>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub fns: Option<IndexMap<String, FnDef>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub facts: Option<Vec<Law>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub leasts: Option<IndexMap<String, Least>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub relations: Option<IndexMap<String, Vec<String>>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub bigint: Option<bool>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct GhostDef {
    pub start: E,
    pub step: E,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct SomeWitness {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub terms: Option<IndexMap<String, E>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ghost: Option<IndexMap<String, GhostDef>>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct SomeProofMap {
    pub name: String,
    pub at: E,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct SomeProof {
    pub vars: Vec<String>,
    pub body: C,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub sub: Option<IndexMap<String, E>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ghost: Option<bool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub map: Option<SomeProofMap>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Law {
    pub name: String,
    pub holds: C,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub forall: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub keys: Option<Vec<String>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub finite: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub stated: Option<C>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub some: Option<Vec<String>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub witness: Option<SomeWitness>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ex: Option<SomeProof>,
}

impl Law {
    pub fn new(name: impl Into<String>, holds: C) -> Self {
        Self {
            name: name.into(),
            holds,
            forall: None,
            keys: None,
            finite: None,
            stated: None,
            some: None,
            witness: None,
            ex: None,
        }
    }

    pub fn forall(name: impl Into<String>, key: impl Into<String>, holds: C) -> Self {
        Self {
            name: name.into(),
            holds,
            forall: Some(key.into()),
            keys: None,
            finite: None,
            stated: None,
            some: None,
            witness: None,
            ex: None,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum StepWhen {
    One(C),
    Many(Vec<C>),
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct StepLaw {
    pub name: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub when: Option<StepWhen>,
    pub then: C,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub forall: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub keys: Option<Vec<String>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub steps: Option<usize>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct KInduction {
    pub law: Law,
    pub k: usize,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Progress {
    pub name: String,
    pub when: C,
    pub then: C,
    pub request: IndexMap<String, E>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Helpful {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub when: Option<C>,
    pub request: IndexMap<String, E>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Fairness {
    Weak,
    Strong,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Liveness {
    pub name: String,
    pub from: C,
    pub to: C,
    pub rank: Vec<E>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub request: Option<IndexMap<String, E>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub helpful: Option<Vec<Helpful>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub fairness: Option<Fairness>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub levels: Option<Vec<usize>>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Loop {
    pub name: String,
    pub params: Vec<String>,
    pub inputs: Vec<String>,
    pub state: IndexMap<String, E>,
    #[serde(rename = "while")]
    pub cond: C,
    pub body: IndexMap<String, E>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub pre: Option<C>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub assume: Option<C>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Recur {
    pub start: IndexMap<String, u64>,
    pub stem: Vec<IndexMap<String, u64>>,
    pub set: C,
    pub wit: IndexMap<String, E>,
    pub tree: Tree,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Fold {
    pub name: String,
    pub params: Vec<String>,
    pub inputs: Vec<String>,
    pub leaf: IndexMap<String, E>,
    pub node: IndexMap<String, E>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub pre: Option<C>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub assume: Option<C>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct QMachine {
    pub name: String,
    pub params: Vec<String>,
    pub inputs: Vec<String>,
    pub state: IndexMap<String, QE>,
    pub step: IndexMap<String, QE>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub pre: Option<QC>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub assume: Option<QC>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct QLaw {
    pub name: String,
    pub holds: QC,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct QGoal {
    pub name: String,
    pub hyps: Vec<QC>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Goal {
    pub name: String,
    pub hyps: Vec<C>,
    #[serde(default, skip_serializing_if = "Option::is_none", rename = "wordDivision")]
    pub word_division: Option<bool>,
}

impl Goal {
    pub fn new(name: impl Into<String>, hyps: Vec<C>) -> Self {
        Self { name: name.into(), hyps, word_division: None }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum Tree {
    Split {
        split: Lin,
        yes: Box<Tree>,
        no: Box<Tree>,
    },
    Leaf {
        leaf: Vec<Step>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        squares: Option<Vec<Lin>>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        products: Option<Vec<(usize, usize)>>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum BigTree {
    Split {
        split: BigLin,
        yes: Box<BigTree>,
        no: Box<BigTree>,
    },
    Leaf {
        leaf: Vec<BigStep>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        squares: Option<Vec<BigLin>>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        products: Option<Vec<(usize, usize)>>,
    },
}

pub type Instances = IndexMap<String, Vec<E>>;

#[derive(Clone, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
pub struct LawsProof {
    pub instances: IndexMap<String, Instances>,
    pub trees: IndexMap<String, Tree>,
}

#[derive(Clone, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
pub struct BigLawsProof {
    pub instances: IndexMap<String, Instances>,
    pub trees: IndexMap<String, BigTree>,
}

#[derive(Clone, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
pub struct StepProof {
    pub laws: LawsProof,
    pub instances: Instances,
    #[serde(default, skip_serializing_if = "Option::is_none", rename = "perStep")]
    pub per_step: Option<IndexMap<String, Instances>>,
    pub trees: IndexMap<String, Tree>,
}

#[derive(Clone, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
pub struct BigStepProof {
    pub laws: BigLawsProof,
    pub instances: Instances,
    #[serde(default, skip_serializing_if = "Option::is_none", rename = "perStep")]
    pub per_step: Option<IndexMap<String, Instances>>,
    pub trees: IndexMap<String, BigTree>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct QTreePair {
    pub start: Tree,
    pub step: Tree,
}

/// Cyclic proof types (`kernel/cyclic.ts`).
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Fact {
    pub name: String,
    pub keys: Vec<String>,
    pub holds: C,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct CInst {
    pub fact: usize,
    pub at: Vec<E>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Use {
    pub node: usize,
    pub subst: IndexMap<String, E>,
    pub guard: C,
    pub premises: Vec<Tree>,
    pub descent: Tree,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct CNode {
    pub name: String,
    pub hyps: Vec<C>,
    pub concl: C,
    pub rank: Vec<E>,
    pub insts: Vec<CInst>,
    pub uses: Vec<Use>,
    pub main: Tree,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Cyclic {
    pub facts: Vec<Fact>,
    pub nodes: Vec<CNode>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct MeasureFold {
    #[serde(rename = "fn")]
    pub fn_name: String,
    pub of: usize,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct MeasureComp {
    pub coef: Vec<i64>,
    pub c: i64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub fold: Option<MeasureFold>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Measure {
    pub comps: Vec<MeasureComp>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct TermObligation {
    pub function: String,
    pub law: String,
    pub cyclic: Cyclic,
}

/// High-level proof verdict returned by prover APIs.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Verdict {
    pub proven: bool,
    pub checked: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub goal: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub stuck: Option<String>, // "sat" | "unknown" | "refused"
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub witness: Option<BTreeMap<String, i64>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub why: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub assumes: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub proof: Option<LawsProof>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub step_proof: Option<StepProof>,
}

impl Verdict {
    pub fn proven_checked(proof: Option<LawsProof>) -> Self {
        Self {
            proven: true,
            checked: true,
            goal: None,
            stuck: None,
            witness: None,
            why: None,
            assumes: Vec::new(),
            proof,
            step_proof: None,
        }
    }

    pub fn failed(goal: Option<String>, stuck: &str, why: Option<String>, witness: Option<BTreeMap<String, i64>>) -> Self {
        Self {
            proven: false,
            checked: false,
            goal,
            stuck: Some(stuck.to_string()),
            witness,
            why,
            assumes: Vec::new(),
            proof: None,
            step_proof: None,
        }
    }
}

/// Deterministic logical work budget (thread-safe, replaces module-global counters in TS).
#[derive(Clone, Debug)]
pub struct WorkBudget {
    pub limit: u64,
    pub used: u64,
}

impl WorkBudget {
    pub fn new(limit: u64) -> Self {
        Self { limit, used: 0 }
    }
    pub fn unlimited() -> Self {
        Self { limit: u64::MAX, used: 0 }
    }
    #[inline]
    pub fn charge(&mut self, units: u64) -> bool {
        self.used = self.used.saturating_add(units);
        self.used <= self.limit
    }
    #[inline]
    pub fn exhausted(&self) -> bool {
        self.used > self.limit
    }
    #[inline]
    pub fn remaining(&self) -> u64 {
        self.limit.saturating_sub(self.used)
    }
}

/// Exact Horner encoding of arbitrary-precision naturals inside standard `E` (`core/machine.ts`).
pub fn big_const_e(value: &BigInt) -> E {
    assert!(!value.is_negative(), "big_const_e requires natural");
    if let Some(v) = value.to_u64() {
        if v <= crate::lin::SAFE_MAX as u64 {
            return E::konst(v);
        }
    }
    let radix = BigInt::from(1_000_000_000u64);
    let mut limbs = Vec::new();
    let mut rem = value.clone();
    while !rem.is_zero() {
        let (q, r) = rem.div_rem(&radix);
        limbs.push(r.to_u64().unwrap());
        rem = q;
    }
    let mut e = E::konst(limbs.pop().unwrap());
    while let Some(lo) = limbs.pop() {
        e = E::mul(1_000_000_000, e);
        if lo != 0 {
            e = E::add(e, E::konst(lo));
        }
    }
    e
}

pub fn exact_big_const(e: &E) -> Option<BigInt> {
    match e {
        E::Const { value } if *value <= crate::lin::SAFE_MAX as u64 => Some(BigInt::from(*value)),
        E::Add { a, b } => Some(&exact_big_const(a)? + &exact_big_const(b)?),
        E::Mul { k, a } if *k <= crate::lin::SAFE_MAX as u64 => {
            Some(&BigInt::from(*k) * &exact_big_const(a)?)
        }
        _ => None,
    }
}

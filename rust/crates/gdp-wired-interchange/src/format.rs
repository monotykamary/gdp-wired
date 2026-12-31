//! Interchange format v1.0 / v1.1 / v1.2 codec (1:1 Rust port of `interchange/format.ts` and
//! `interchange/schema.json`).
//!
//! Three structural invariants make a document mean one thing in every language:
//! - Every record is encoded as an ordered JSON array of `[name, value]` pairs (never a JSON
//!   object), each name once.
//! - Every `Lin` linear form is encoded as `[const_or_null, [coef, atom], ...]` preserving exact
//!   insertion order and distinguishing `null` (absent constant) from `0` (explicit zero constant).
//! - Every atom is a variable name, a map cell `{"cell": map, "key": lin}`, a monomial
//!   `{"mono": [...]}` (sorted by UTF-16 code units), or a term column `{"col": i}` referencing
//!   the document's `columns` table.

use gdp_wired_ir::{
    BigInt, BigRat, C, CInst, CNode, Cyclic, E, Fact, Fairness, FnDef, Fold, GhostDef, Goal,
    Helpful, History, HistoryPrune, HistoryRelation, Instances, KInduction, Law, LawsProof, Lin,
    Liveness, Loop, Machine, MachineLaws, MapUpdate, Measure, MeasureComp, MeasureFold, NamedC,
    Progress, QC, QE, QGoal, QLaw, QMachine, QTreePair, Recur, Recurrence, RecurrenceProofs,
    RecurrenceUse, SAFE_MAX, SAFE_MIN, SomeProof, SomeWitness, Step, StepDef, StepLaw, StepProof,
    StepWhen, TermObligation, Tree, Use, cmp_utf16, is_safe_int,
};
use gdp_wired_kernel::{
    DagCert, DagCertNode, DagLit, canon, column_term, factors_of, is_cell, is_monomial,
    term_column,
};
use indexmap::IndexMap;
use serde_json::{Map, Value, json};
use std::collections::HashMap;
use std::str::FromStr;

pub const FORMAT: &str = "gdp-wired-interchange";
pub const VERSION: &str = "1.2";
pub const VERSIONS: &[&str] = &["1.0", "1.1", "1.2"];
pub const KINDS: &[&str] = &[
    "goals",
    "dagGoals",
    "laws",
    "stepLaws",
    "kInduction",
    "progress",
    "liveness",
    "loop",
    "recur",
    "fold",
    "cyclic",
    "qgoals",
    "qmachine",
    "termination",
];

/// Why a document or certificate is outside the interchange format: where, and what.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
#[error("{0}")]
pub struct FormatError(pub String);

impl FormatError {
    pub fn new(at: impl AsRef<str>, what: impl AsRef<str>) -> Self {
        Self(format!("{}: {}", at.as_ref(), what.as_ref()))
    }
}

#[inline]
fn fail<T>(at: &str, what: impl AsRef<str>) -> Result<T, FormatError> {
    Err(FormatError::new(at, what))
}

/// A single natural-arithmetic goal paired with its proof tree (`goals` certificate entry).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GoalCert {
    pub goal: Goal,
    pub tree: Tree,
}

/// A single natural-arithmetic goal paired with its lemma-indexed resolution `DagCert`
/// (`dagGoals` v1.2 certificate entry).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DagGoalCert {
    pub goal: Goal,
    pub dag: DagCert,
}

/// A single rational-arithmetic goal paired with its proof tree (`qgoals` certificate entry).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct QGoalCert {
    pub goal: QGoal,
    pub tree: Tree,
}

/// A scalar rank (`E`) or lexicographic tuple of ranks (`Vec<E>`), preserving exact JSON shape
/// across round trips.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Rank {
    One(E),
    Many(Vec<E>),
}

impl Rank {
    pub fn as_slice(&self) -> &[E] {
        match self {
            Rank::One(e) => std::slice::from_ref(e),
            Rank::Many(es) => es.as_slice(),
        }
    }

    pub fn to_vec(&self) -> Vec<E> {
        self.as_slice().to_vec()
    }
}

impl From<E> for Rank {
    fn from(e: E) -> Self {
        Rank::One(e)
    }
}

impl From<Vec<E>> for Rank {
    fn from(es: Vec<E>) -> Self {
        Rank::Many(es)
    }
}

/// All 14 certificate kinds specified by `interchange/schema.json` (v1.0 / v1.1 / v1.2).
#[allow(clippy::large_enum_variant)]
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Certificate {
    Goals {
        goals: Vec<GoalCert>,
    },
    DagGoals {
        goals: Vec<DagGoalCert>,
    },
    QGoals {
        goals: Vec<QGoalCert>,
    },
    Laws {
        machine: Machine,
        laws: Vec<Law>,
        proof: LawsProof,
    },
    StepLaws {
        machine: Machine,
        laws: Vec<Law>,
        step_laws: Vec<StepLaw>,
        proof: StepProof,
    },
    KInduction {
        machine: Machine,
        laws: Vec<Law>,
        k_induction: KInduction,
        proof: StepProof,
    },
    Progress {
        machine: Machine,
        laws: Vec<Law>,
        progress: Progress,
        instances: Instances,
        trees: IndexMap<String, Tree>,
        laws_proof: Option<LawsProof>,
    },
    Liveness {
        machine: Machine,
        laws: Vec<Law>,
        liveness: Liveness,
        proof: StepProof,
        /// Preserves whether `liveness.rank` was encoded as a single `E` (`true`) vs an array
        /// `[E, ...]` (`false`), ensuring exact `same_json` round-trip fidelity.
        rank_scalar: bool,
    },
    Loop {
        loop_def: Loop,
        laws: Vec<Law>,
        rank: Rank,
        trees: IndexMap<String, Tree>,
    },
    Recur {
        loop_def: Loop,
        recur: Recur,
    },
    Fold {
        fold: Fold,
        laws: Vec<Law>,
        trees: IndexMap<String, Tree>,
    },
    Cyclic {
        cyclic: Cyclic,
    },
    QMachine {
        machine: QMachine,
        laws: Vec<QLaw>,
        trees: IndexMap<String, QTreePair>,
    },
    Termination {
        functions: Vec<String>,
        text: String,
        measures: Vec<Measure>,
        obligations: Vec<TermObligation>,
    },
}

impl Certificate {
    /// Returns the interchange `"kind"` string for this certificate.
    pub fn kind(&self) -> &'static str {
        match self {
            Certificate::Goals { .. } => "goals",
            Certificate::DagGoals { .. } => "dagGoals",
            Certificate::QGoals { .. } => "qgoals",
            Certificate::Laws { .. } => "laws",
            Certificate::StepLaws { .. } => "stepLaws",
            Certificate::KInduction { .. } => "kInduction",
            Certificate::Progress { .. } => "progress",
            Certificate::Liveness { .. } => "liveness",
            Certificate::Loop { .. } => "loop",
            Certificate::Recur { .. } => "recur",
            Certificate::Fold { .. } => "fold",
            Certificate::Cyclic { .. } => "cyclic",
            Certificate::QMachine { .. } => "qmachine",
            Certificate::Termination { .. } => "termination",
        }
    }
}

/// Column table used during encoding (interning `⟦n⟧` -> `{"col": i}`) or decoding
/// (`{"col": i}` -> `term_column(&columns[i])`).
#[derive(Clone, Debug)]
pub enum Columns {
    Write {
        terms: Vec<Value>,
        index: HashMap<String, usize>,
    },
    Read {
        terms: Vec<E>,
    },
}

impl Columns {
    pub fn writer() -> Self {
        Columns::Write {
            terms: Vec::new(),
            index: HashMap::new(),
        }
    }

    pub fn reader(terms: Vec<E>) -> Self {
        Columns::Read { terms }
    }

    pub fn written_terms(&self) -> Option<&[Value]> {
        match self {
            Columns::Write { terms, .. } => Some(terms.as_slice()),
            Columns::Read { .. } => None,
        }
    }
}

// --- Primitive validators ------------------------------------------------------------------------

fn dec_obj<'a>(
    x: &'a Value,
    at: &str,
    required: &[&str],
    optional: &[&str],
) -> Result<&'a Map<String, Value>, FormatError> {
    let Some(o) = x.as_object() else {
        return fail(at, "an object");
    };
    for key in o.keys() {
        if !required.contains(&key.as_str()) && !optional.contains(&key.as_str()) {
            return fail(at, format!("no field {key}"));
        }
    }
    for &key in required {
        if !o.contains_key(key) {
            return fail(at, format!("the field {key}"));
        }
    }
    Ok(o)
}

fn dec_arr<'a>(x: &'a Value, at: &str) -> Result<&'a Vec<Value>, FormatError> {
    match x.as_array() {
        Some(a) => Ok(a),
        None => fail(at, "a list"),
    }
}

fn dec_str<'a>(x: &'a Value, at: &str) -> Result<&'a str, FormatError> {
    match x.as_str() {
        Some(s) => Ok(s),
        None => fail(at, "a string"),
    }
}

fn dec_bool(x: &Value, at: &str) -> Result<bool, FormatError> {
    match x.as_bool() {
        Some(b) => Ok(b),
        None => fail(at, "true or false"),
    }
}

fn dec_int(x: &Value, at: &str) -> Result<i64, FormatError> {
    let Some(n) = x.as_number() else {
        return fail(at, "a safe integer");
    };
    if let Some(i) = n.as_i64() {
        if is_safe_int(i) {
            return Ok(i);
        }
        return fail(at, "a safe integer");
    }
    if let Some(u) = n.as_u64() {
        if u <= SAFE_MAX as u64 {
            return Ok(u as i64);
        }
        return fail(at, "a safe integer");
    }
    if let Some(f) = n.as_f64() {
        if f.is_finite() && f.fract() == 0.0 && f >= (SAFE_MIN as f64) && f <= (SAFE_MAX as f64) {
            let i = if f == 0.0 { 0 } else { f as i64 };
            if is_safe_int(i) {
                return Ok(i);
            }
        }
    }
    fail(at, "a safe integer")
}

fn check_int(n: i64, at: &str) -> Result<i64, FormatError> {
    if is_safe_int(n) {
        Ok(n)
    } else {
        fail(at, "a safe integer")
    }
}

fn dec_nat_u64(x: &Value, at: &str) -> Result<u64, FormatError> {
    let n = dec_int(x, at)?;
    if n >= 0 {
        Ok(n as u64)
    } else {
        fail(at, "a natural")
    }
}

fn dec_nat_usize(x: &Value, at: &str) -> Result<usize, FormatError> {
    let n = dec_nat_u64(x, at)?;
    usize::try_from(n).map_err(|_| FormatError::new(at, "a natural"))
}

fn check_nat_u64(n: u64, at: &str) -> Result<u64, FormatError> {
    if n <= SAFE_MAX as u64 {
        Ok(n)
    } else {
        fail(at, "a safe integer")
    }
}

fn check_nat_usize(n: usize, at: &str) -> Result<u64, FormatError> {
    let u = n as u64;
    if u <= SAFE_MAX as u64 {
        Ok(u)
    } else {
        fail(at, "a safe integer")
    }
}

/// Canonical non-negative integer string (`0` or `[1-9][0-9]*`).
fn is_canonical_array_index(s: &str) -> bool {
    if s == "0" {
        return true;
    }
    let bytes = s.as_bytes();
    !bytes.is_empty()
        && (b'1'..=b'9').contains(&bytes[0])
        && bytes[1..].iter().all(|b| b.is_ascii_digit())
}

fn check_name<'a>(s: &'a str, at: &str) -> Result<&'a str, FormatError> {
    if s.is_empty() || s == "__proto__" || is_canonical_array_index(s) {
        return fail(
            at,
            format!(
                "a name (nonempty, not __proto__, not a number like {})",
                serde_json::to_string(s).unwrap_or_else(|_| format!("\"{s}\""))
            ),
        );
    }
    Ok(s)
}

fn dec_name(x: &Value, at: &str) -> Result<String, FormatError> {
    let s = dec_str(x, at)?;
    check_name(s, at)?;
    Ok(s.to_string())
}

fn dec_names(x: &Value, at: &str) -> Result<Vec<String>, FormatError> {
    let xs = dec_arr(x, at)?;
    let mut out = Vec::with_capacity(xs.len());
    for (i, y) in xs.iter().enumerate() {
        out.push(dec_name(y, &format!("{at}[{i}]"))?);
    }
    Ok(out)
}

fn enc_names(xs: &[String], at: &str) -> Result<Value, FormatError> {
    let mut out = Vec::with_capacity(xs.len());
    for (i, s) in xs.iter().enumerate() {
        check_name(s, &format!("{at}[{i}]"))?;
        out.push(Value::String(s.clone()));
    }
    Ok(Value::Array(out))
}

fn enc_pairs<V, F>(r: &IndexMap<String, V>, mut f: F, at: &str) -> Result<Value, FormatError>
where
    F: FnMut(&V, &str) -> Result<Value, FormatError>,
{
    let mut out = Vec::with_capacity(r.len());
    for (k, v) in r {
        check_name(k, at)?;
        let val = f(v, &format!("{at}.{k}"))?;
        out.push(Value::Array(vec![Value::String(k.clone()), val]));
    }
    Ok(Value::Array(out))
}

fn dec_record<V, F>(x: &Value, mut f: F, at: &str) -> Result<IndexMap<String, V>, FormatError>
where
    F: FnMut(&Value, &str) -> Result<V, FormatError>,
{
    let xs = dec_arr(x, at)?;
    let mut out = IndexMap::with_capacity(xs.len());
    for (i, p) in xs.iter().enumerate() {
        let pr = dec_arr(p, &format!("{at}[{i}]"))?;
        if pr.len() != 2 {
            return fail(&format!("{at}[{i}]"), "a pair [name, value]");
        }
        let k = dec_name(&pr[0], &format!("{at}[{i}][0]"))?;
        if out.contains_key(&k) {
            return fail(&format!("{at}[{i}]"), format!("{k} twice"));
        }
        let v = f(&pr[1], &format!("{at}.{k}"))?;
        out.insert(k, v);
    }
    Ok(out)
}

fn dec_opt<T, F>(
    o: &Map<String, Value>,
    key: &str,
    mut f: F,
    at: &str,
) -> Result<Option<T>, FormatError>
where
    F: FnMut(&Value, &str) -> Result<T, FormatError>,
{
    match o.get(key) {
        Some(v) => Ok(Some(f(v, &format!("{at}.{key}"))?)),
        None => Ok(None),
    }
}

fn insert_opt(map: &mut Map<String, Value>, key: &str, val: Option<Value>) {
    if let Some(v) = val {
        map.insert(key.to_string(), v);
    }
}

// --- Terms and conditions (`E` and `C`) ----------------------------------------------------------

pub fn enc_e(e: &E, at: &str) -> Result<Value, FormatError> {
    match e {
        E::Var { name } => Ok(json!({
            "op": "var",
            "name": check_name(name, &format!("{at}.name"))?,
        })),
        E::Const { value } => Ok(json!({
            "op": "const",
            "value": check_nat_u64(*value, &format!("{at}.value"))?,
        })),
        E::Add { a, b } => Ok(json!({
            "op": "add",
            "a": enc_e(a, &format!("{at}.a"))?,
            "b": enc_e(b, &format!("{at}.b"))?,
        })),
        E::Sub { a, b } => Ok(json!({
            "op": "sub",
            "a": enc_e(a, &format!("{at}.a"))?,
            "b": enc_e(b, &format!("{at}.b"))?,
        })),
        E::Min { a, b } => Ok(json!({
            "op": "min",
            "a": enc_e(a, &format!("{at}.a"))?,
            "b": enc_e(b, &format!("{at}.b"))?,
        })),
        E::Max { a, b } => Ok(json!({
            "op": "max",
            "a": enc_e(a, &format!("{at}.a"))?,
            "b": enc_e(b, &format!("{at}.b"))?,
        })),
        E::Prod { a, b } => Ok(json!({
            "op": "prod",
            "a": enc_e(a, &format!("{at}.a"))?,
            "b": enc_e(b, &format!("{at}.b"))?,
        })),
        E::Mul { k, a } => Ok(json!({
            "op": "mul",
            "k": check_nat_u64(*k, &format!("{at}.k"))?,
            "a": enc_e(a, &format!("{at}.a"))?,
        })),
        E::If { c, then, els } => Ok(json!({
            "op": "if",
            "c": enc_c(c, &format!("{at}.c"))?,
            "then": enc_e(then, &format!("{at}.then"))?,
            "else": enc_e(els, &format!("{at}.else"))?,
        })),
        E::Get { map, key } => Ok(json!({
            "op": "get",
            "map": check_name(map, &format!("{at}.map"))?,
            "key": enc_e(key, &format!("{at}.key"))?,
        })),
        E::Tup { .. } | E::Proj { .. } => {
            fail(at, "tuple terms are not supported by interchange 1.2")
        }
    }
}

pub fn dec_e(x: &Value, at: &str) -> Result<E, FormatError> {
    let Some(o) = x.as_object() else {
        return fail(at, "a term");
    };
    let op = o.get("op").and_then(Value::as_str).unwrap_or("");
    match op {
        "var" => {
            dec_obj(x, at, &["op", "name"], &[])?;
            Ok(E::Var {
                name: dec_name(&o["name"], &format!("{at}.name"))?,
            })
        }
        "const" => {
            dec_obj(x, at, &["op", "value"], &[])?;
            Ok(E::Const {
                value: dec_nat_u64(&o["value"], &format!("{at}.value"))?,
            })
        }
        "add" | "sub" | "min" | "max" | "prod" => {
            dec_obj(x, at, &["op", "a", "b"], &[])?;
            let a = Box::new(dec_e(&o["a"], &format!("{at}.a"))?);
            let b = Box::new(dec_e(&o["b"], &format!("{at}.b"))?);
            Ok(match op {
                "add" => E::Add { a, b },
                "sub" => E::Sub { a, b },
                "min" => E::Min { a, b },
                "max" => E::Max { a, b },
                "prod" => E::Prod { a, b },
                _ => unreachable!(),
            })
        }
        "mul" => {
            dec_obj(x, at, &["op", "k", "a"], &[])?;
            Ok(E::Mul {
                k: dec_nat_u64(&o["k"], &format!("{at}.k"))?,
                a: Box::new(dec_e(&o["a"], &format!("{at}.a"))?),
            })
        }
        "if" => {
            dec_obj(x, at, &["op", "c", "then", "else"], &[])?;
            Ok(E::If {
                c: Box::new(dec_c(&o["c"], &format!("{at}.c"))?),
                then: Box::new(dec_e(&o["then"], &format!("{at}.then"))?),
                els: Box::new(dec_e(&o["else"], &format!("{at}.else"))?),
            })
        }
        "get" => {
            dec_obj(x, at, &["op", "map", "key"], &[])?;
            Ok(E::Get {
                map: dec_name(&o["map"], &format!("{at}.map"))?,
                key: Box::new(dec_e(&o["key"], &format!("{at}.key"))?),
            })
        }
        "tup" | "proj" => fail(at, "tuple terms are not supported by interchange 1.2"),
        _ => {
            let shown = o.get("op").unwrap_or(&Value::Null);
            fail(at, format!("no term op {shown}"))
        }
    }
}

pub fn enc_c(c: &C, at: &str) -> Result<Value, FormatError> {
    match c {
        C::Lt { a, b } => Ok(json!({
            "op": "<",
            "a": enc_e(a, &format!("{at}.a"))?,
            "b": enc_e(b, &format!("{at}.b"))?,
        })),
        C::Le { a, b } => Ok(json!({
            "op": "<=",
            "a": enc_e(a, &format!("{at}.a"))?,
            "b": enc_e(b, &format!("{at}.b"))?,
        })),
        C::Eq { a, b } => Ok(json!({
            "op": "=",
            "a": enc_e(a, &format!("{at}.a"))?,
            "b": enc_e(b, &format!("{at}.b"))?,
        })),
        C::And { xs } => {
            let mut ys = Vec::with_capacity(xs.len());
            for (i, y) in xs.iter().enumerate() {
                ys.push(enc_c(y, &format!("{at}.xs[{i}]"))?);
            }
            Ok(json!({ "op": "and", "xs": ys }))
        }
        C::Or { xs } => {
            let mut ys = Vec::with_capacity(xs.len());
            for (i, y) in xs.iter().enumerate() {
                ys.push(enc_c(y, &format!("{at}.xs[{i}]"))?);
            }
            Ok(json!({ "op": "or", "xs": ys }))
        }
        C::Not { x } => Ok(json!({
            "op": "not",
            "x": enc_c(x, &format!("{at}.x"))?,
        })),
        C::Flag { name } => Ok(json!({
            "op": "flag",
            "name": check_name(name, &format!("{at}.name"))?,
        })),
        C::All {
            key,
            keys,
            c,
            witness,
            finite,
        } => {
            if finite.is_some() {
                return fail(
                    at,
                    "finite sort quantifiers are not supported by interchange 1.2",
                );
            }
            let mut m = Map::new();
            m.insert("op".into(), Value::String("all".into()));
            m.insert(
                "key".into(),
                Value::String(check_name(key, &format!("{at}.key"))?.into()),
            );
            if let Some(ks) = keys {
                m.insert("keys".into(), enc_names(ks, &format!("{at}.keys"))?);
            }
            m.insert("c".into(), enc_c(c, &format!("{at}.c"))?);
            if let Some(w) = witness {
                m.insert("witness".into(), enc_e(w, &format!("{at}.witness"))?);
            }
            Ok(Value::Object(m))
        }
    }
}

pub fn dec_c(x: &Value, at: &str) -> Result<C, FormatError> {
    let Some(o) = x.as_object() else {
        return fail(at, "a condition");
    };
    let op = o.get("op").and_then(Value::as_str).unwrap_or("");
    match op {
        "<" | "<=" | "=" => {
            dec_obj(x, at, &["op", "a", "b"], &[])?;
            let a = Box::new(dec_e(&o["a"], &format!("{at}.a"))?);
            let b = Box::new(dec_e(&o["b"], &format!("{at}.b"))?);
            Ok(match op {
                "<" => C::Lt { a, b },
                "<=" => C::Le { a, b },
                "=" => C::Eq { a, b },
                _ => unreachable!(),
            })
        }
        "and" | "or" => {
            dec_obj(x, at, &["op", "xs"], &[])?;
            let xs = dec_arr(&o["xs"], &format!("{at}.xs"))?;
            let mut out = Vec::with_capacity(xs.len());
            for (i, y) in xs.iter().enumerate() {
                out.push(dec_c(y, &format!("{at}.xs[{i}]"))?);
            }
            Ok(if op == "and" {
                C::And { xs: out }
            } else {
                C::Or { xs: out }
            })
        }
        "not" => {
            dec_obj(x, at, &["op", "x"], &[])?;
            Ok(C::Not {
                x: Box::new(dec_c(&o["x"], &format!("{at}.x"))?),
            })
        }
        "flag" => {
            dec_obj(x, at, &["op", "name"], &[])?;
            Ok(C::Flag {
                name: dec_name(&o["name"], &format!("{at}.name"))?,
            })
        }
        "all" => {
            dec_obj(x, at, &["op", "key", "c"], &["keys", "witness"])?;
            Ok(C::All {
                key: dec_name(&o["key"], &format!("{at}.key"))?,
                keys: dec_opt(o, "keys", dec_names, at)?,
                c: Box::new(dec_c(&o["c"], &format!("{at}.c"))?),
                witness: dec_opt(o, "witness", dec_e, at)?.map(Box::new),
                finite: None,
            })
        }
        _ => {
            let shown = o.get("op").unwrap_or(&Value::Null);
            fail(at, format!("no condition op {shown}"))
        }
    }
}

// --- Rationals (`BigRat`, `QE`, `QC`) ------------------------------------------------------------

fn is_valid_rat_num(s: &str) -> bool {
    let rest = s.strip_prefix('-').unwrap_or(s);
    is_canonical_array_index(rest)
}

fn is_valid_rat_den(s: &str) -> bool {
    let bytes = s.as_bytes();
    !bytes.is_empty()
        && (b'1'..=b'9').contains(&bytes[0])
        && bytes[1..].iter().all(|b| b.is_ascii_digit())
}

fn enc_rat(q: &BigRat, at: &str) -> Result<Value, FormatError> {
    if !q.den.is_positive() {
        return fail(at, "a rational with a positive denominator");
    }
    Ok(json!({
        "num": q.num.to_string(),
        "den": q.den.to_string(),
    }))
}

fn dec_rat(x: &Value, at: &str) -> Result<BigRat, FormatError> {
    let o = dec_obj(x, at, &["num", "den"], &[])?;
    let num_s = dec_str(&o["num"], &format!("{at}.num"))?;
    let den_s = dec_str(&o["den"], &format!("{at}.den"))?;
    if !is_valid_rat_num(num_s) || !is_valid_rat_den(den_s) {
        return fail(
            at,
            "a numerator (an integer) and a denominator (a positive integer) in decimal",
        );
    }
    let num = BigInt::from_str(num_s).map_err(|e| FormatError::new(format!("{at}.num"), e))?;
    let den = BigInt::from_str(den_s).map_err(|e| FormatError::new(format!("{at}.den"), e))?;
    // Preserve exact unreduced num/den on read (matching TS `decRat` so `same_json` matches).
    Ok(BigRat { num, den })
}

pub fn enc_qe(e: &QE, at: &str) -> Result<Value, FormatError> {
    match e {
        QE::Var { name } => Ok(json!({
            "op": "var",
            "name": check_name(name, &format!("{at}.name"))?,
        })),
        QE::Const { q } => Ok(json!({
            "op": "const",
            "q": enc_rat(q, &format!("{at}.q"))?,
        })),
        QE::Add { a, b } => Ok(json!({
            "op": "add",
            "a": enc_qe(a, &format!("{at}.a"))?,
            "b": enc_qe(b, &format!("{at}.b"))?,
        })),
        QE::Sub { a, b } => Ok(json!({
            "op": "sub",
            "a": enc_qe(a, &format!("{at}.a"))?,
            "b": enc_qe(b, &format!("{at}.b"))?,
        })),
        QE::Min { a, b } => Ok(json!({
            "op": "min",
            "a": enc_qe(a, &format!("{at}.a"))?,
            "b": enc_qe(b, &format!("{at}.b"))?,
        })),
        QE::Max { a, b } => Ok(json!({
            "op": "max",
            "a": enc_qe(a, &format!("{at}.a"))?,
            "b": enc_qe(b, &format!("{at}.b"))?,
        })),
        QE::Mul { k, a } => Ok(json!({
            "op": "mul",
            "k": enc_rat(k, &format!("{at}.k"))?,
            "a": enc_qe(a, &format!("{at}.a"))?,
        })),
        QE::If { c, then, els } => Ok(json!({
            "op": "if",
            "c": enc_qc(c, &format!("{at}.c"))?,
            "then": enc_qe(then, &format!("{at}.then"))?,
            "else": enc_qe(els, &format!("{at}.else"))?,
        })),
    }
}

pub fn dec_qe(x: &Value, at: &str) -> Result<QE, FormatError> {
    let Some(o) = x.as_object() else {
        return fail(at, "a rational term");
    };
    let op = o.get("op").and_then(Value::as_str).unwrap_or("");
    match op {
        "var" => {
            dec_obj(x, at, &["op", "name"], &[])?;
            Ok(QE::Var {
                name: dec_name(&o["name"], &format!("{at}.name"))?,
            })
        }
        "const" => {
            dec_obj(x, at, &["op", "q"], &[])?;
            Ok(QE::Const {
                q: dec_rat(&o["q"], &format!("{at}.q"))?,
            })
        }
        "add" | "sub" | "min" | "max" => {
            dec_obj(x, at, &["op", "a", "b"], &[])?;
            let a = Box::new(dec_qe(&o["a"], &format!("{at}.a"))?);
            let b = Box::new(dec_qe(&o["b"], &format!("{at}.b"))?);
            Ok(match op {
                "add" => QE::Add { a, b },
                "sub" => QE::Sub { a, b },
                "min" => QE::Min { a, b },
                "max" => QE::Max { a, b },
                _ => unreachable!(),
            })
        }
        "mul" => {
            dec_obj(x, at, &["op", "k", "a"], &[])?;
            Ok(QE::Mul {
                k: dec_rat(&o["k"], &format!("{at}.k"))?,
                a: Box::new(dec_qe(&o["a"], &format!("{at}.a"))?),
            })
        }
        "if" => {
            dec_obj(x, at, &["op", "c", "then", "else"], &[])?;
            Ok(QE::If {
                c: Box::new(dec_qc(&o["c"], &format!("{at}.c"))?),
                then: Box::new(dec_qe(&o["then"], &format!("{at}.then"))?),
                els: Box::new(dec_qe(&o["else"], &format!("{at}.else"))?),
            })
        }
        _ => {
            let shown = o.get("op").unwrap_or(&Value::Null);
            fail(at, format!("no rational term op {shown}"))
        }
    }
}

pub fn enc_qc(c: &QC, at: &str) -> Result<Value, FormatError> {
    match c {
        QC::Lt { a, b } => Ok(json!({
            "op": "<",
            "a": enc_qe(a, &format!("{at}.a"))?,
            "b": enc_qe(b, &format!("{at}.b"))?,
        })),
        QC::Le { a, b } => Ok(json!({
            "op": "<=",
            "a": enc_qe(a, &format!("{at}.a"))?,
            "b": enc_qe(b, &format!("{at}.b"))?,
        })),
        QC::Eq { a, b } => Ok(json!({
            "op": "=",
            "a": enc_qe(a, &format!("{at}.a"))?,
            "b": enc_qe(b, &format!("{at}.b"))?,
        })),
        QC::And { a, b } => Ok(json!({
            "op": "and",
            "a": enc_qc(a, &format!("{at}.a"))?,
            "b": enc_qc(b, &format!("{at}.b"))?,
        })),
        QC::Or { a, b } => Ok(json!({
            "op": "or",
            "a": enc_qc(a, &format!("{at}.a"))?,
            "b": enc_qc(b, &format!("{at}.b"))?,
        })),
        QC::Not { x } => Ok(json!({
            "op": "not",
            "x": enc_qc(x, &format!("{at}.x"))?,
        })),
    }
}

pub fn dec_qc(x: &Value, at: &str) -> Result<QC, FormatError> {
    let Some(o) = x.as_object() else {
        return fail(at, "a rational condition");
    };
    let op = o.get("op").and_then(Value::as_str).unwrap_or("");
    match op {
        "<" | "<=" | "=" => {
            dec_obj(x, at, &["op", "a", "b"], &[])?;
            let a = Box::new(dec_qe(&o["a"], &format!("{at}.a"))?);
            let b = Box::new(dec_qe(&o["b"], &format!("{at}.b"))?);
            Ok(match op {
                "<" => QC::Lt { a, b },
                "<=" => QC::Le { a, b },
                "=" => QC::Eq { a, b },
                _ => unreachable!(),
            })
        }
        "and" | "or" => {
            dec_obj(x, at, &["op", "a", "b"], &[])?;
            let a = Box::new(dec_qc(&o["a"], &format!("{at}.a"))?);
            let b = Box::new(dec_qc(&o["b"], &format!("{at}.b"))?);
            Ok(if op == "and" {
                QC::And { a, b }
            } else {
                QC::Or { a, b }
            })
        }
        "not" => {
            dec_obj(x, at, &["op", "x"], &[])?;
            Ok(QC::Not {
                x: Box::new(dec_qc(&o["x"], &format!("{at}.x"))?),
            })
        }
        _ => {
            let shown = o.get("op").unwrap_or(&Value::Null);
            fail(at, format!("no rational condition op {shown}"))
        }
    }
}

// --- Linear forms, atoms, and term columns -------------------------------------------------------

#[inline]
fn is_plain_atom(s: &str) -> bool {
    !s.is_empty()
        && !s
            .chars()
            .any(|ch| matches!(ch, '*' | '[' | ']' | ',' | ':' | '⟦' | '⟧'))
}

fn parse_key_part(
    part: &str,
    terms: &mut IndexMap<String, i64>,
    at: &str,
) -> Result<(), FormatError> {
    if part.is_empty() {
        return Ok(());
    }
    let Some(j) = part.rfind(':') else {
        return fail(at, format!("a cell key entry {part} has no ':'"));
    };
    let k = &part[..j];
    let v: i64 = part[j + 1..]
        .parse()
        .map_err(|_| FormatError::new(at, format!("invalid coefficient in cell key {part}")))?;
    if !is_safe_int(v) {
        return fail(at, "a safe integer");
    }
    terms.insert(k.to_string(), v);
    Ok(())
}

fn parse_key(text: &str, at: &str) -> Result<Lin, FormatError> {
    let mut terms = IndexMap::new();
    let mut depth: usize = 0;
    let mut start: usize = 0;
    for (i, ch) in text.char_indices() {
        match ch {
            '[' => depth += 1,
            ']' => {
                if depth == 0 {
                    return fail(at, format!("unbalanced ] in cell key {text}"));
                }
                depth -= 1;
            }
            ',' if depth == 0 => {
                if i > start {
                    parse_key_part(&text[start..i], &mut terms, at)?;
                }
                start = i + 1;
            }
            _ => {}
        }
    }
    if depth != 0 {
        return fail(at, format!("unbalanced [ in cell key {text}"));
    }
    if start < text.len() {
        parse_key_part(&text[start..], &mut terms, at)?;
    }
    Ok(Lin { terms })
}

fn enc_atom(key: &str, cols: &mut Columns, at: &str) -> Result<Value, FormatError> {
    if !matches!(cols, Columns::Write { .. }) {
        return fail(at, "writing reads no table");
    }
    if let Some(col) = column_term(key) {
        let term = enc_e(&col, &format!("{at} (a column's term)"))?;
        let id = serde_json::to_string(&term)
            .map_err(|e| FormatError::new(at, format!("cannot serialize column term: {e}")))?;
        let Columns::Write { terms, index } = cols else {
            unreachable!()
        };
        let i = if let Some(&idx) = index.get(&id) {
            idx
        } else {
            let idx = terms.len();
            index.insert(id, idx);
            terms.push(term);
            idx
        };
        return Ok(json!({ "col": i }));
    }
    if is_monomial(key) {
        let fs = factors_of(key);
        let mut out = Vec::with_capacity(fs.len());
        for (i, f) in fs.iter().enumerate() {
            out.push(enc_atom(f, cols, &format!("{at}.mono[{i}]"))?);
        }
        return Ok(json!({ "mono": out }));
    }
    if is_cell(key) {
        let Some(open) = key.find('[') else {
            return fail(at, format!("no atom {key:?}"));
        };
        if !key.ends_with(']') {
            return fail(at, format!("no atom {key:?}"));
        }
        let map = &key[..open];
        let inner = &key[open + 1..key.len() - 1];
        if inner.starts_with('⟨') {
            return fail(at, "tuple-keyed cells are not supported by interchange 1.2");
        }
        let lin = parse_key(inner, at)?;
        if canon(&lin) != inner {
            return fail(
                at,
                format!("a cell whose key {inner} isn't one the kernel writes"),
            );
        }
        return Ok(json!({
            "cell": check_name(map, at)?,
            "key": enc_lin(&lin, cols, &format!("{at}.key"))?,
        }));
    }
    if key == "1" || !is_plain_atom(key) {
        return fail(
            at,
            format!(
                "no atom {}",
                serde_json::to_string(key).unwrap_or_else(|_| format!("\"{key}\""))
            ),
        );
    }
    Ok(Value::String(check_name(key, at)?.to_string()))
}

fn dec_atom(x: &Value, cols: &Columns, at: &str) -> Result<String, FormatError> {
    let Columns::Read { terms } = cols else {
        return fail(at, "reading writes no table");
    };
    if let Some(s) = x.as_str() {
        if s != "1" && is_plain_atom(s) {
            check_name(s, at)?;
            return Ok(s.to_string());
        }
        return fail(
            at,
            format!(
                "a variable's name (not 1, none of * [ ] , : ⟦ ⟧): {}",
                serde_json::to_string(s).unwrap_or_else(|_| format!("\"{s}\""))
            ),
        );
    }
    let Some(o) = x.as_object() else {
        return fail(at, "an atom: a name, {cell, key}, {mono} or {col}");
    };
    if o.contains_key("col") {
        dec_obj(x, at, &["col"], &[])?;
        let i = dec_nat_usize(&o["col"], &format!("{at}.col"))?;
        return match terms.get(i) {
            Some(t) => Ok(term_column(t)),
            None => fail(at, format!("column {i} of {}", terms.len())),
        };
    }
    if o.contains_key("mono") {
        dec_obj(x, at, &["mono"], &[])?;
        let raw = dec_arr(&o["mono"], &format!("{at}.mono"))?;
        let mut fs = Vec::with_capacity(raw.len());
        for (i, f) in raw.iter().enumerate() {
            fs.push(dec_atom(f, cols, &format!("{at}.mono[{i}]"))?);
        }
        if fs.len() < 2 || fs.iter().any(|f| !is_cell(f) && !is_plain_atom(f)) {
            return fail(
                at,
                "a monomial: two factors or more, each a variable or a cell",
            );
        }
        fs.sort_by(|a, b| cmp_utf16(a, b));
        return Ok(fs.join("*"));
    }
    dec_obj(x, at, &["cell", "key"], &[])?;
    let key = canon(&dec_lin(&o["key"], cols, &format!("{at}.key"))?);
    if key.starts_with('⟨') {
        return fail(at, "tuple-keyed cells are not supported by interchange 1.2");
    }
    let map = dec_name(&o["cell"], &format!("{at}.cell"))?;
    Ok(format!("{map}[{key}]"))
}

pub fn enc_lin(lin: &Lin, cols: &mut Columns, at: &str) -> Result<Value, FormatError> {
    let mut out = Vec::with_capacity(lin.terms.len() + 1);
    match lin.terms.get("1") {
        Some(&c) => out.push(Value::from(check_int(c, &format!("{at}[1]"))?)),
        None => out.push(Value::Null),
    }
    for (key, &c) in &lin.terms {
        if key != "1" {
            let ci = check_int(c, &format!("{at}[{key}]"))?;
            let atom = enc_atom(key, cols, &format!("{at}[{key}]"))?;
            out.push(Value::Array(vec![Value::from(ci), atom]));
        }
    }
    Ok(Value::Array(out))
}

pub fn dec_lin(x: &Value, cols: &Columns, at: &str) -> Result<Lin, FormatError> {
    let xs = dec_arr(x, at)?;
    if xs.is_empty() {
        return fail(
            at,
            "a linear form: its constant (or null), then [coefficient, atom] pairs",
        );
    }
    let mut out = IndexMap::with_capacity(xs.len());
    if !xs[0].is_null() {
        out.insert("1".to_string(), dec_int(&xs[0], &format!("{at}[0]"))?);
    }
    for (i, t) in xs[1..].iter().enumerate() {
        let p = dec_arr(t, &format!("{at}[{}]", i + 1))?;
        if p.len() != 2 {
            return fail(&format!("{at}[{}]", i + 1), "a pair [coefficient, atom]");
        }
        let key = dec_atom(&p[1], cols, &format!("{at}[{}][1]", i + 1))?;
        if out.contains_key(&key) {
            return fail(&format!("{at}[{}]", i + 1), format!("the atom {key} twice"));
        }
        let coef = dec_int(&p[0], &format!("{at}[{}][0]", i + 1))?;
        out.insert(key, coef);
    }
    Ok(Lin { terms: out })
}

// --- Trees and derivation steps ------------------------------------------------------------------

fn enc_step(s: &Step, at: &str) -> Result<Value, FormatError> {
    match s {
        Step::Input { index } => Ok(json!([
            "input",
            check_nat_usize(*index, &format!("{at}.index"))?
        ])),
        Step::Combine { a, b, ma, mb } => Ok(json!([
            "combine",
            check_nat_usize(*a, &format!("{at}.a"))?,
            check_nat_usize(*b, &format!("{at}.b"))?,
            check_int(*ma, &format!("{at}.ma"))?,
            check_int(*mb, &format!("{at}.mb"))?,
        ])),
        Step::Cut { of, g } => Ok(json!([
            "cut",
            check_nat_usize(*of, &format!("{at}.of"))?,
            check_int(*g, &format!("{at}.g"))?,
        ])),
    }
}

fn dec_step(x: &Value, at: &str) -> Result<Step, FormatError> {
    let s = dec_arr(x, at)?;
    let tag = s.first().and_then(Value::as_str);
    match (tag, s.len()) {
        (Some("input"), 2) => Ok(Step::Input {
            index: dec_nat_usize(&s[1], &format!("{at}[1]"))?,
        }),
        (Some("combine"), 5) => {
            let a = dec_int(&s[1], &format!("{at}[1]"))?;
            let b = dec_int(&s[2], &format!("{at}[2]"))?;
            let ma = dec_int(&s[3], &format!("{at}[3]"))?;
            let mb = dec_int(&s[4], &format!("{at}[4]"))?;
            let a = usize::try_from(a)
                .map_err(|_| FormatError::new(format!("{at}[1]"), "a non-negative step index"))?;
            let b = usize::try_from(b)
                .map_err(|_| FormatError::new(format!("{at}[2]"), "a non-negative step index"))?;
            Ok(Step::Combine { a, b, ma, mb })
        }
        (Some("cut"), 3) => {
            let of = dec_int(&s[1], &format!("{at}[1]"))?;
            let g = dec_int(&s[2], &format!("{at}[2]"))?;
            let of = usize::try_from(of)
                .map_err(|_| FormatError::new(format!("{at}[1]"), "a non-negative step index"))?;
            Ok(Step::Cut { of, g })
        }
        _ => fail(
            at,
            r#"a step: ["input", i], ["combine", a, b, ma, mb] or ["cut", of, g]"#,
        ),
    }
}

pub fn enc_tree(t: &Tree, cols: &mut Columns, at: &str) -> Result<Value, FormatError> {
    match t {
        Tree::Split { split, yes, no } => Ok(json!({
            "split": enc_lin(split, cols, &format!("{at}.split"))?,
            "yes": enc_tree(yes, cols, &format!("{at}.yes"))?,
            "no": enc_tree(no, cols, &format!("{at}.no"))?,
        })),
        Tree::Leaf {
            leaf,
            squares,
            products,
        } => {
            let mut m = Map::new();
            let mut steps = Vec::with_capacity(leaf.len());
            for (i, s) in leaf.iter().enumerate() {
                steps.push(enc_step(s, &format!("{at}.leaf[{i}]"))?);
            }
            m.insert("leaf".into(), Value::Array(steps));
            if let Some(prods) = products {
                let mut ps = Vec::with_capacity(prods.len());
                for (i, &(a, b)) in prods.iter().enumerate() {
                    ps.push(json!([
                        check_nat_usize(a, &format!("{at}.products[{i}]"))?,
                        check_nat_usize(b, &format!("{at}.products[{i}]"))?,
                    ]));
                }
                m.insert("products".into(), Value::Array(ps));
            }
            if let Some(sqs) = squares {
                let mut ss = Vec::with_capacity(sqs.len());
                for (i, l) in sqs.iter().enumerate() {
                    ss.push(enc_lin(l, cols, &format!("{at}.squares[{i}]"))?);
                }
                m.insert("squares".into(), Value::Array(ss));
            }
            Ok(Value::Object(m))
        }
    }
}

pub fn dec_tree(x: &Value, cols: &Columns, at: &str) -> Result<Tree, FormatError> {
    let Some(o) = x.as_object() else {
        return fail(at, "a tree");
    };
    if o.contains_key("split") {
        dec_obj(x, at, &["split", "yes", "no"], &[])?;
        return Ok(Tree::Split {
            split: dec_lin(&o["split"], cols, &format!("{at}.split"))?,
            yes: Box::new(dec_tree(&o["yes"], cols, &format!("{at}.yes"))?),
            no: Box::new(dec_tree(&o["no"], cols, &format!("{at}.no"))?),
        });
    }
    dec_obj(x, at, &["leaf"], &["products", "squares"])?;
    let raw_leaf = dec_arr(&o["leaf"], &format!("{at}.leaf"))?;
    let mut leaf = Vec::with_capacity(raw_leaf.len());
    for (i, s) in raw_leaf.iter().enumerate() {
        leaf.push(dec_step(s, &format!("{at}.leaf[{i}]"))?);
    }
    let products = dec_opt(
        o,
        "products",
        |p, a| {
            let ps = dec_arr(p, a)?;
            let mut out = Vec::with_capacity(ps.len());
            for (i, q) in ps.iter().enumerate() {
                let r = dec_arr(q, &format!("{a}[{i}]"))?;
                if r.len() != 2 {
                    return fail(&format!("{a}[{i}]"), "a pair of rows");
                }
                out.push((
                    dec_nat_usize(&r[0], &format!("{a}[{i}][0]"))?,
                    dec_nat_usize(&r[1], &format!("{a}[{i}][1]"))?,
                ));
            }
            Ok(out)
        },
        at,
    )?;
    let squares = dec_opt(
        o,
        "squares",
        |s, a| {
            let ss = dec_arr(s, a)?;
            let mut out = Vec::with_capacity(ss.len());
            for (i, l) in ss.iter().enumerate() {
                out.push(dec_lin(l, cols, &format!("{a}[{i}]"))?);
            }
            Ok(out)
        },
        at,
    )?;
    Ok(Tree::Leaf {
        leaf,
        squares,
        products,
    })
}

fn enc_trees(
    ts: &IndexMap<String, Tree>,
    cols: &mut Columns,
    at: &str,
) -> Result<Value, FormatError> {
    let mut out = Vec::with_capacity(ts.len());
    for (n, t) in ts {
        if n == "__proto__" {
            return fail(at, "the goal __proto__ is forbidden");
        }
        let tree = enc_tree(t, cols, &format!("{at}.{n}"))?;
        out.push(Value::Array(vec![Value::String(n.clone()), tree]));
    }
    Ok(Value::Array(out))
}

fn dec_trees(
    x: &Value,
    cols: &Columns,
    at: &str,
) -> Result<IndexMap<String, Tree>, FormatError> {
    let xs = dec_arr(x, at)?;
    let mut out = IndexMap::with_capacity(xs.len());
    for (i, p) in xs.iter().enumerate() {
        let pr = dec_arr(p, &format!("{at}[{i}]"))?;
        if pr.len() != 2 {
            return fail(&format!("{at}[{i}]"), "a pair [goal, tree]");
        }
        let g = dec_str(&pr[0], &format!("{at}[{i}][0]"))?.to_string();
        if out.contains_key(&g) || g == "__proto__" {
            return fail(&format!("{at}[{i}]"), format!("the goal {g} twice"));
        }
        let t = dec_tree(&pr[1], cols, &format!("{at}.{g}"))?;
        out.insert(g, t);
    }
    Ok(out)
}

// --- DAG / lemma-indexed resolution certificates (v1.2, DagCert.lean) ----------------------------

fn enc_dag_lit(lit: &DagLit, cols: &mut Columns, at: &str) -> Result<Value, FormatError> {
    Ok(json!({
        "lin": enc_lin(&lit.lin, cols, &format!("{at}.lin"))?,
        "holds": lit.holds,
    }))
}

fn dec_dag_lit(x: &Value, cols: &Columns, at: &str) -> Result<DagLit, FormatError> {
    let o = dec_obj(x, at, &["lin", "holds"], &[])?;
    Ok(DagLit {
        lin: dec_lin(&o["lin"], cols, &format!("{at}.lin"))?,
        holds: dec_bool(&o["holds"], &format!("{at}.holds"))?,
    })
}

fn enc_dag_node(node: &DagCertNode, cols: &mut Columns, at: &str) -> Result<Value, FormatError> {
    match node {
        DagCertNode::Res { yes, no, pivot } => Ok(json!({
            "kind": "res",
            "yes": check_nat_usize(*yes, &format!("{at}.yes"))?,
            "no": check_nat_usize(*no, &format!("{at}.no"))?,
            "pivot": enc_lin(pivot, cols, &format!("{at}.pivot"))?,
        })),
        DagCertNode::Leaf {
            lits,
            leaf,
            products,
            squares,
        } => {
            let mut m = Map::new();
            m.insert("kind".into(), Value::String("leaf".into()));
            let mut jlits = Vec::with_capacity(lits.len());
            for (i, l) in lits.iter().enumerate() {
                jlits.push(enc_dag_lit(l, cols, &format!("{at}.lits[{i}]"))?);
            }
            m.insert("lits".into(), Value::Array(jlits));
            let mut steps = Vec::with_capacity(leaf.len());
            for (i, s) in leaf.iter().enumerate() {
                steps.push(enc_step(s, &format!("{at}.leaf[{i}]"))?);
            }
            m.insert("leaf".into(), Value::Array(steps));
            if let Some(prods) = products {
                let mut ps = Vec::with_capacity(prods.len());
                for (i, &(a, b)) in prods.iter().enumerate() {
                    ps.push(json!([
                        check_nat_usize(a, &format!("{at}.products[{i}]"))?,
                        check_nat_usize(b, &format!("{at}.products[{i}]"))?,
                    ]));
                }
                m.insert("products".into(), Value::Array(ps));
            }
            if let Some(sqs) = squares {
                let mut ss = Vec::with_capacity(sqs.len());
                for (i, l) in sqs.iter().enumerate() {
                    ss.push(enc_lin(l, cols, &format!("{at}.squares[{i}]"))?);
                }
                m.insert("squares".into(), Value::Array(ss));
            }
            Ok(Value::Object(m))
        }
    }
}

fn dec_dag_node(x: &Value, cols: &Columns, at: &str) -> Result<DagCertNode, FormatError> {
    let Some(o) = x.as_object() else {
        return fail(at, "a dag node");
    };
    match o.get("kind").and_then(Value::as_str) {
        Some("res") => {
            dec_obj(x, at, &["kind", "yes", "no", "pivot"], &[])?;
            Ok(DagCertNode::Res {
                yes: dec_nat_usize(&o["yes"], &format!("{at}.yes"))?,
                no: dec_nat_usize(&o["no"], &format!("{at}.no"))?,
                pivot: dec_lin(&o["pivot"], cols, &format!("{at}.pivot"))?,
            })
        }
        Some("leaf") => {
            dec_obj(x, at, &["kind", "lits", "leaf"], &["products", "squares"])?;
            let raw_lits = dec_arr(&o["lits"], &format!("{at}.lits"))?;
            let mut lits = Vec::with_capacity(raw_lits.len());
            for (i, l) in raw_lits.iter().enumerate() {
                lits.push(dec_dag_lit(l, cols, &format!("{at}.lits[{i}]"))?);
            }
            let raw_leaf = dec_arr(&o["leaf"], &format!("{at}.leaf"))?;
            let mut leaf = Vec::with_capacity(raw_leaf.len());
            for (i, s) in raw_leaf.iter().enumerate() {
                leaf.push(dec_step(s, &format!("{at}.leaf[{i}]"))?);
            }
            let products = dec_opt(
                o,
                "products",
                |p, a| {
                    let ps = dec_arr(p, a)?;
                    let mut out = Vec::with_capacity(ps.len());
                    for (i, q) in ps.iter().enumerate() {
                        let r = dec_arr(q, &format!("{a}[{i}]"))?;
                        if r.len() != 2 {
                            return fail(&format!("{a}[{i}]"), "a pair of rows");
                        }
                        out.push((
                            dec_nat_usize(&r[0], &format!("{a}[{i}][0]"))?,
                            dec_nat_usize(&r[1], &format!("{a}[{i}][1]"))?,
                        ));
                    }
                    Ok(out)
                },
                at,
            )?;
            let squares = dec_opt(
                o,
                "squares",
                |s, a| {
                    let ss = dec_arr(s, a)?;
                    let mut out = Vec::with_capacity(ss.len());
                    for (i, l) in ss.iter().enumerate() {
                        out.push(dec_lin(l, cols, &format!("{a}[{i}]"))?);
                    }
                    Ok(out)
                },
                at,
            )?;
            Ok(DagCertNode::Leaf {
                lits,
                leaf,
                products,
                squares,
            })
        }
        other => fail(
            at,
            format!(
                "a dag node kind: \"leaf\" or \"res\" (not {})",
                serde_json::to_string(&other).unwrap_or_else(|_| "null".into())
            ),
        ),
    }
}

pub fn enc_dag_cert(d: &DagCert, cols: &mut Columns, at: &str) -> Result<Value, FormatError> {
    let mut nodes = Vec::with_capacity(d.nodes.len());
    for (i, n) in d.nodes.iter().enumerate() {
        nodes.push(enc_dag_node(n, cols, &format!("{at}.nodes[{i}]"))?);
    }
    Ok(json!({ "nodes": nodes }))
}

pub fn dec_dag_cert(x: &Value, cols: &Columns, at: &str) -> Result<DagCert, FormatError> {
    let o = dec_obj(x, at, &["nodes"], &[])?;
    let raw = dec_arr(&o["nodes"], &format!("{at}.nodes"))?;
    let mut nodes = Vec::with_capacity(raw.len());
    for (i, n) in raw.iter().enumerate() {
        nodes.push(dec_dag_node(n, cols, &format!("{at}.nodes[{i}]"))?);
    }
    Ok(DagCert { nodes })
}

// --- Machines, laws, and subject definitions -----------------------------------------------------

fn enc_map_update(w: &MapUpdate, at: &str) -> Result<Value, FormatError> {
    match w {
        MapUpdate::Each { each, value } => Ok(json!({
            "each": check_name(each, &format!("{at}.each"))?,
            "value": enc_e(value, &format!("{at}.value"))?,
        })),
        MapUpdate::Point { key, value } => Ok(json!({
            "key": enc_e(key, &format!("{at}.key"))?,
            "value": enc_e(value, &format!("{at}.value"))?,
        })),
    }
}

fn dec_map_update(x: &Value, at: &str) -> Result<MapUpdate, FormatError> {
    let Some(o) = x.as_object() else {
        return fail(at, "a write");
    };
    if o.contains_key("each") {
        dec_obj(x, at, &["each", "value"], &[])?;
        return Ok(MapUpdate::Each {
            each: dec_name(&o["each"], &format!("{at}.each"))?,
            value: dec_e(&o["value"], &format!("{at}.value"))?,
        });
    }
    dec_obj(x, at, &["key", "value"], &[])?;
    Ok(MapUpdate::Point {
        key: dec_e(&o["key"], &format!("{at}.key"))?,
        value: dec_e(&o["value"], &format!("{at}.value"))?,
    })
}

fn enc_history(h: &History, at: &str) -> Result<Value, FormatError> {
    let mut m = Map::new();
    m.insert("keep".into(), enc_c(&h.keep, &format!("{at}.keep"))?);
    m.insert(
        "record".into(),
        enc_names(&h.record, &format!("{at}.record"))?,
    );
    m.insert(
        "sums".into(),
        enc_pairs(&h.sums, enc_e, &format!("{at}.sums"))?,
    );
    m.insert(
        "queries".into(),
        enc_pairs(&h.queries, enc_e, &format!("{at}.queries"))?,
    );
    if let Some(rels) = &h.relations {
        let mut rs = Vec::with_capacity(rels.len());
        for (i, r) in rels.iter().enumerate() {
            rs.push(json!({
                "when": enc_c(&r.when, &format!("{at}.relations[{i}].when"))?,
                "holds": enc_c(&r.holds, &format!("{at}.relations[{i}].holds"))?,
            }));
        }
        m.insert("relations".into(), Value::Array(rs));
    }
    if let Some(p) = &h.prune {
        m.insert(
            "prune".into(),
            json!({
                "order": check_name(&p.order, &format!("{at}.prune.order"))?,
                "after": enc_e(&p.after, &format!("{at}.prune.after"))?,
            }),
        );
    }
    Ok(Value::Object(m))
}

fn dec_history(x: &Value, at: &str) -> Result<History, FormatError> {
    let o = dec_obj(
        x,
        at,
        &["keep", "record", "sums", "queries"],
        &["relations", "prune"],
    )?;
    let relations = dec_opt(
        o,
        "relations",
        |r, a| {
            let rs = dec_arr(r, a)?;
            let mut out = Vec::with_capacity(rs.len());
            for (i, y) in rs.iter().enumerate() {
                let q = dec_obj(y, &format!("{a}[{i}]"), &["when", "holds"], &[])?;
                out.push(HistoryRelation {
                    when: dec_c(&q["when"], &format!("{a}[{i}].when"))?,
                    holds: dec_c(&q["holds"], &format!("{a}[{i}].holds"))?,
                });
            }
            Ok(out)
        },
        at,
    )?;
    let prune = dec_opt(
        o,
        "prune",
        |p, a| {
            let q = dec_obj(p, a, &["order", "after"], &[])?;
            Ok(HistoryPrune {
                order: dec_name(&q["order"], &format!("{a}.order"))?,
                after: dec_e(&q["after"], &format!("{a}.after"))?,
            })
        },
        at,
    )?;
    Ok(History {
        keep: dec_c(&o["keep"], &format!("{at}.keep"))?,
        record: dec_names(&o["record"], &format!("{at}.record"))?,
        sums: dec_record(&o["sums"], dec_e, &format!("{at}.sums"))?,
        queries: dec_record(&o["queries"], dec_e, &format!("{at}.queries"))?,
        relations,
        prune,
    })
}

fn enc_named_c(l: &NamedC, at: &str) -> Result<Value, FormatError> {
    Ok(json!({
        "name": l.name,
        "holds": enc_c(&l.holds, &format!("{at}.holds"))?,
    }))
}

fn dec_named_c(x: &Value, at: &str) -> Result<NamedC, FormatError> {
    let o = dec_obj(x, at, &["name", "holds"], &[])?;
    Ok(NamedC {
        name: dec_str(&o["name"], &format!("{at}.name"))?.to_string(),
        holds: dec_c(&o["holds"], &format!("{at}.holds"))?,
    })
}

fn enc_ml(x: &MachineLaws, at: &str) -> Result<Value, FormatError> {
    Ok(json!({
        "machine": enc_machine(&x.machine, &format!("{at}.machine"))?,
        "laws": enc_laws(&x.laws, &format!("{at}.laws"))?,
    }))
}

fn dec_ml(x: &Value, at: &str) -> Result<MachineLaws, FormatError> {
    let o = dec_obj(x, at, &["machine", "laws"], &[])?;
    Ok(MachineLaws {
        machine: dec_machine(&o["machine"], &format!("{at}.machine"))?,
        laws: dec_laws(&o["laws"], &format!("{at}.laws"))?,
    })
}

fn enc_recurrence(r: &Recurrence, at: &str) -> Result<Value, FormatError> {
    let mut m = Map::new();
    m.insert("args".into(), enc_names(&r.args, &format!("{at}.args"))?);
    m.insert("zero".into(), enc_e(&r.zero, &format!("{at}.zero"))?);
    m.insert("next".into(), enc_e(&r.next, &format!("{at}.next"))?);
    let mut lemmas = Vec::with_capacity(r.lemmas.len());
    for (i, l) in r.lemmas.iter().enumerate() {
        lemmas.push(enc_named_c(l, &format!("{at}.lemmas[{i}]"))?);
    }
    m.insert("lemmas".into(), Value::Array(lemmas));
    let mut between = Vec::with_capacity(r.between.len());
    for (i, l) in r.between.iter().enumerate() {
        between.push(enc_named_c(l, &format!("{at}.between[{i}]"))?);
    }
    m.insert("between".into(), Value::Array(between));
    m.insert(
        "uses".into(),
        enc_pairs(
            &r.uses,
            |u, a| {
                let mut um = Map::new();
                um.insert(
                    "arity".into(),
                    Value::from(check_nat_usize(u.arity, &format!("{a}.arity"))?),
                );
                if let Some(lean) = &u.lean {
                    um.insert("lean".into(), Value::String(lean.clone()));
                }
                Ok(Value::Object(um))
            },
            &format!("{at}.uses"),
        )?,
    );
    if let Some(proofs) = &r.proofs {
        let mut pm = Map::new();
        if let Some(l) = &proofs.lemmas {
            pm.insert("lemmas".into(), enc_ml(l, &format!("{at}.proofs.lemmas"))?);
        }
        if let Some(b) = &proofs.between {
            pm.insert(
                "between".into(),
                enc_ml(b, &format!("{at}.proofs.between"))?,
            );
        }
        m.insert("proofs".into(), Value::Object(pm));
    }
    Ok(Value::Object(m))
}

fn dec_recurrence(x: &Value, at: &str) -> Result<Recurrence, FormatError> {
    let o = dec_obj(
        x,
        at,
        &["args", "zero", "next", "lemmas", "between", "uses"],
        &["proofs"],
    )?;
    let raw_lemmas = dec_arr(&o["lemmas"], &format!("{at}.lemmas"))?;
    let mut lemmas = Vec::with_capacity(raw_lemmas.len());
    for (i, l) in raw_lemmas.iter().enumerate() {
        lemmas.push(dec_named_c(l, &format!("{at}.lemmas[{i}]"))?);
    }
    let raw_between = dec_arr(&o["between"], &format!("{at}.between"))?;
    let mut between = Vec::with_capacity(raw_between.len());
    for (i, l) in raw_between.iter().enumerate() {
        between.push(dec_named_c(l, &format!("{at}.between[{i}]"))?);
    }
    let uses = dec_record(
        &o["uses"],
        |u, a| {
            let q = dec_obj(u, a, &["arity"], &["lean"])?;
            Ok(RecurrenceUse {
                arity: dec_nat_usize(&q["arity"], &format!("{a}.arity"))?,
                lean: dec_opt(q, "lean", |v, p| Ok(dec_str(v, p)?.to_string()), a)?,
            })
        },
        &format!("{at}.uses"),
    )?;
    let proofs = dec_opt(
        o,
        "proofs",
        |p, a| {
            let q = dec_obj(p, a, &[], &["lemmas", "between"])?;
            Ok(RecurrenceProofs {
                lemmas: dec_opt(q, "lemmas", dec_ml, a)?.map(Box::new),
                between: dec_opt(q, "between", dec_ml, a)?.map(Box::new),
            })
        },
        at,
    )?;
    Ok(Recurrence {
        args: dec_names(&o["args"], &format!("{at}.args"))?,
        zero: dec_e(&o["zero"], &format!("{at}.zero"))?,
        next: dec_e(&o["next"], &format!("{at}.next"))?,
        lemmas,
        between,
        uses,
        proofs,
    })
}

fn enc_fn(f: &FnDef, at: &str) -> Result<Value, FormatError> {
    let mut m = Map::new();
    m.insert("js".into(), Value::String(f.js.clone()));
    if let Some(lean) = &f.lean {
        m.insert("lean".into(), Value::String(lean.clone()));
    }
    if let Some(recur) = &f.recur {
        m.insert("recur".into(), enc_recurrence(recur, &format!("{at}.recur"))?);
    }
    if let Some(arity) = f.arity {
        m.insert(
            "arity".into(),
            Value::from(check_nat_usize(arity, &format!("{at}.arity"))?),
        );
    }
    if let Some(call) = &f.call {
        m.insert("call".into(), Value::String(call.clone()));
    }
    Ok(Value::Object(m))
}

fn dec_fn(x: &Value, at: &str) -> Result<FnDef, FormatError> {
    let o = dec_obj(x, at, &["js"], &["lean", "recur", "arity", "call"])?;
    Ok(FnDef {
        js: dec_str(&o["js"], &format!("{at}.js"))?.to_string(),
        lean: dec_opt(o, "lean", |v, p| Ok(dec_str(v, p)?.to_string()), at)?,
        recur: dec_opt(o, "recur", dec_recurrence, at)?,
        arity: dec_opt(o, "arity", dec_nat_usize, at)?,
        call: dec_opt(o, "call", |v, p| Ok(dec_str(v, p)?.to_string()), at)?,
        direct: None,
    })
}

pub fn enc_machine(m: &Machine, at: &str) -> Result<Value, FormatError> {
    if m.bigint == Some(true) {
        return fail(at, "bigint machines are not supported by interchange 1.2");
    }
    if m.bigint.is_some() {
        return fail(at, "no field bigint");
    }
    if m.primitive_failure.is_some() {
        return fail(at, "no field primitiveFailure");
    }
    if m.sums.is_some() {
        return fail(at, "no field sums");
    }
    if m.counts.is_some() {
        return fail(at, "no field counts");
    }
    if m.leasts.is_some() {
        return fail(at, "no field leasts");
    }
    if m.relations.is_some() {
        return fail(at, "no field relations");
    }
    let mut step = Map::new();
    if let Some(flags) = &m.step.flags {
        step.insert(
            "flags".into(),
            enc_pairs(flags, enc_c, &format!("{at}.step.flags"))?,
        );
    }
    if let Some(state) = &m.step.state {
        step.insert(
            "state".into(),
            enc_pairs(state, enc_e, &format!("{at}.step.state"))?,
        );
    }
    if let Some(maps) = &m.step.maps {
        step.insert(
            "maps".into(),
            enc_pairs(maps, enc_map_update, &format!("{at}.step.maps"))?,
        );
    }
    let mut out = Map::new();
    out.insert("name".into(), Value::String(m.name.clone()));
    out.insert(
        "params".into(),
        enc_names(&m.params, &format!("{at}.params"))?,
    );
    out.insert(
        "inputs".into(),
        enc_names(&m.inputs, &format!("{at}.inputs"))?,
    );
    out.insert(
        "state".into(),
        enc_pairs(&m.state, enc_e, &format!("{at}.state"))?,
    );
    if let Some(maps) = &m.maps {
        out.insert(
            "maps".into(),
            enc_pairs(
                maps,
                |v, a| Ok(Value::from(check_nat_u64(*v, a)?)),
                &format!("{at}.maps"),
            )?,
        );
    }
    if let Some(im) = &m.input_maps {
        out.insert(
            "inputMaps".into(),
            enc_names(im, &format!("{at}.inputMaps"))?,
        );
    }
    out.insert("step".into(), Value::Object(step));
    if let Some(pre) = &m.pre {
        out.insert("pre".into(), enc_c(pre, &format!("{at}.pre"))?);
    }
    if let Some(assume) = &m.assume {
        out.insert("assume".into(), enc_c(assume, &format!("{at}.assume"))?);
    }
    if let Some(history) = &m.history {
        out.insert(
            "history".into(),
            enc_history(history, &format!("{at}.history"))?,
        );
    }
    if let Some(fns) = &m.fns {
        out.insert("fns".into(), enc_pairs(fns, enc_fn, &format!("{at}.fns"))?);
    }
    if let Some(facts) = &m.facts {
        out.insert("facts".into(), enc_laws(facts, &format!("{at}.facts"))?);
    }
    Ok(Value::Object(out))
}

pub fn dec_machine(x: &Value, at: &str) -> Result<Machine, FormatError> {
    let o = dec_obj(
        x,
        at,
        &["name", "params", "inputs", "state", "step"],
        &[
            "maps",
            "inputMaps",
            "pre",
            "assume",
            "history",
            "fns",
            "facts",
        ],
    )?;
    let s = dec_obj(&o["step"], &format!("{at}.step"), &[], &["flags", "state", "maps"])?;
    let step_at = format!("{at}.step");
    let step = StepDef {
        flags: dec_opt(s, "flags", |y, a| dec_record(y, dec_c, a), &step_at)?,
        state: dec_opt(s, "state", |y, a| dec_record(y, dec_e, a), &step_at)?,
        maps: dec_opt(s, "maps", |y, a| dec_record(y, dec_map_update, a), &step_at)?,
    };
    Ok(Machine {
        name: dec_str(&o["name"], &format!("{at}.name"))?.to_string(),
        params: dec_names(&o["params"], &format!("{at}.params"))?,
        inputs: dec_names(&o["inputs"], &format!("{at}.inputs"))?,
        state: dec_record(&o["state"], dec_e, &format!("{at}.state"))?,
        maps: dec_opt(o, "maps", |y, a| dec_record(y, dec_nat_u64, a), at)?,
        input_maps: dec_opt(o, "inputMaps", dec_names, at)?,
        step,
        pre: dec_opt(o, "pre", dec_c, at)?,
        assume: dec_opt(o, "assume", dec_c, at)?,
        primitive_failure: None,
        history: dec_opt(o, "history", dec_history, at)?,
        sums: None,
        counts: None,
        fns: dec_opt(o, "fns", |y, a| dec_record(y, dec_fn, a), at)?,
        facts: dec_opt(o, "facts", dec_laws, at)?,
        leasts: None,
        relations: None,
        bigint: None,
    })
}

fn enc_witness(w: &SomeWitness, at: &str) -> Result<Value, FormatError> {
    let mut m = Map::new();
    if let Some(terms) = &w.terms {
        m.insert(
            "terms".into(),
            enc_pairs(terms, enc_e, &format!("{at}.terms"))?,
        );
    }
    if let Some(ghost) = &w.ghost {
        m.insert(
            "ghost".into(),
            enc_pairs(
                ghost,
                |g, a| {
                    Ok(json!({
                        "start": enc_e(&g.start, &format!("{a}.start"))?,
                        "step": enc_e(&g.step, &format!("{a}.step"))?,
                    }))
                },
                &format!("{at}.ghost"),
            )?,
        );
    }
    Ok(Value::Object(m))
}

fn dec_witness(x: &Value, at: &str) -> Result<SomeWitness, FormatError> {
    let o = dec_obj(x, at, &[], &["terms", "ghost"])?;
    Ok(SomeWitness {
        terms: dec_opt(o, "terms", |y, a| dec_record(y, dec_e, a), at)?,
        ghost: dec_opt(
            o,
            "ghost",
            |y, a| {
                dec_record(
                    y,
                    |g, b| {
                        let q = dec_obj(g, b, &["start", "step"], &[])?;
                        Ok(GhostDef {
                            start: dec_e(&q["start"], &format!("{b}.start"))?,
                            step: dec_e(&q["step"], &format!("{b}.step"))?,
                        })
                    },
                    a,
                )
            },
            at,
        )?,
    })
}

fn enc_ex(e: &SomeProof, at: &str) -> Result<Value, FormatError> {
    if e.map.is_some() {
        return fail(at, "no field map");
    }
    let mut m = Map::new();
    m.insert("vars".into(), enc_names(&e.vars, &format!("{at}.vars"))?);
    m.insert("body".into(), enc_c(&e.body, &format!("{at}.body"))?);
    if let Some(sub) = &e.sub {
        m.insert("sub".into(), enc_pairs(sub, enc_e, &format!("{at}.sub"))?);
    }
    if let Some(g) = e.ghost {
        if g {
            m.insert("ghost".into(), Value::Bool(true));
        } else {
            return fail(&format!("{at}.ghost"), "true");
        }
    }
    Ok(Value::Object(m))
}

fn dec_ex(x: &Value, at: &str) -> Result<SomeProof, FormatError> {
    let o = dec_obj(x, at, &["vars", "body"], &["sub", "ghost"])?;
    let ghost = dec_opt(
        o,
        "ghost",
        |y, a| {
            if dec_bool(y, a)? {
                Ok(true)
            } else {
                fail(a, "true")
            }
        },
        at,
    )?;
    Ok(SomeProof {
        vars: dec_names(&o["vars"], &format!("{at}.vars"))?,
        body: dec_c(&o["body"], &format!("{at}.body"))?,
        sub: dec_opt(o, "sub", |y, a| dec_record(y, dec_e, a), at)?,
        ghost,
        map: None,
    })
}

pub fn enc_law(l: &Law, at: &str) -> Result<Value, FormatError> {
    if l.finite.is_some() {
        return fail(at, "no field finite");
    }
    let mut m = Map::new();
    m.insert("name".into(), Value::String(l.name.clone()));
    m.insert("holds".into(), enc_c(&l.holds, &format!("{at}.holds"))?);
    if let Some(f) = &l.forall {
        m.insert(
            "forall".into(),
            Value::String(check_name(f, &format!("{at}.forall"))?.into()),
        );
    }
    if let Some(ks) = &l.keys {
        m.insert("keys".into(), enc_names(ks, &format!("{at}.keys"))?);
    }
    if let Some(s) = &l.stated {
        m.insert("stated".into(), enc_c(s, &format!("{at}.stated"))?);
    }
    if let Some(some) = &l.some {
        m.insert("some".into(), enc_names(some, &format!("{at}.some"))?);
    }
    if let Some(w) = &l.witness {
        m.insert("witness".into(), enc_witness(w, &format!("{at}.witness"))?);
    }
    if let Some(ex) = &l.ex {
        m.insert("ex".into(), enc_ex(ex, &format!("{at}.ex"))?);
    }
    Ok(Value::Object(m))
}

pub fn dec_law(x: &Value, at: &str) -> Result<Law, FormatError> {
    let o = dec_obj(
        x,
        at,
        &["name", "holds"],
        &["forall", "keys", "stated", "some", "witness", "ex"],
    )?;
    Ok(Law {
        name: dec_str(&o["name"], &format!("{at}.name"))?.to_string(),
        holds: dec_c(&o["holds"], &format!("{at}.holds"))?,
        forall: dec_opt(o, "forall", dec_name, at)?,
        keys: dec_opt(o, "keys", dec_names, at)?,
        finite: None,
        stated: dec_opt(o, "stated", dec_c, at)?,
        some: dec_opt(o, "some", dec_names, at)?,
        witness: dec_opt(o, "witness", dec_witness, at)?,
        ex: dec_opt(o, "ex", dec_ex, at)?,
    })
}

fn enc_laws(ls: &[Law], at: &str) -> Result<Value, FormatError> {
    let mut out = Vec::with_capacity(ls.len());
    for (i, l) in ls.iter().enumerate() {
        out.push(enc_law(l, &format!("{at}[{i}]"))?);
    }
    Ok(Value::Array(out))
}

fn dec_laws(x: &Value, at: &str) -> Result<Vec<Law>, FormatError> {
    let xs = dec_arr(x, at)?;
    let mut out = Vec::with_capacity(xs.len());
    for (i, l) in xs.iter().enumerate() {
        out.push(dec_law(l, &format!("{at}[{i}]"))?);
    }
    Ok(out)
}

fn enc_when(w: &StepWhen, at: &str) -> Result<Value, FormatError> {
    match w {
        StepWhen::One(c) => enc_c(c, at),
        StepWhen::Many(cs) => {
            let mut out = Vec::with_capacity(cs.len());
            for (i, c) in cs.iter().enumerate() {
                out.push(enc_c(c, &format!("{at}[{i}]"))?);
            }
            Ok(Value::Array(out))
        }
    }
}

fn dec_when(x: &Value, at: &str) -> Result<StepWhen, FormatError> {
    if let Some(xs) = x.as_array() {
        let mut out = Vec::with_capacity(xs.len());
        for (i, c) in xs.iter().enumerate() {
            out.push(dec_c(c, &format!("{at}[{i}]"))?);
        }
        Ok(StepWhen::Many(out))
    } else {
        Ok(StepWhen::One(dec_c(x, at)?))
    }
}

fn enc_step_law(s: &StepLaw, at: &str) -> Result<Value, FormatError> {
    let mut m = Map::new();
    m.insert("name".into(), Value::String(s.name.clone()));
    if let Some(w) = &s.when {
        m.insert("when".into(), enc_when(w, &format!("{at}.when"))?);
    }
    m.insert("then".into(), enc_c(&s.then, &format!("{at}.then"))?);
    if let Some(f) = &s.forall {
        m.insert(
            "forall".into(),
            Value::String(check_name(f, &format!("{at}.forall"))?.into()),
        );
    }
    if let Some(ks) = &s.keys {
        m.insert("keys".into(), enc_names(ks, &format!("{at}.keys"))?);
    }
    if let Some(steps) = s.steps {
        m.insert(
            "steps".into(),
            Value::from(check_nat_usize(steps, &format!("{at}.steps"))?),
        );
    }
    Ok(Value::Object(m))
}

fn dec_step_law(x: &Value, at: &str) -> Result<StepLaw, FormatError> {
    let o = dec_obj(
        x,
        at,
        &["name", "then"],
        &["when", "forall", "keys", "steps"],
    )?;
    Ok(StepLaw {
        name: dec_str(&o["name"], &format!("{at}.name"))?.to_string(),
        when: dec_opt(o, "when", dec_when, at)?,
        then: dec_c(&o["then"], &format!("{at}.then"))?,
        forall: dec_opt(o, "forall", dec_name, at)?,
        keys: dec_opt(o, "keys", dec_names, at)?,
        steps: dec_opt(o, "steps", dec_nat_usize, at)?,
    })
}

fn enc_rank(r: &Rank, at: &str) -> Result<Value, FormatError> {
    match r {
        Rank::One(e) => enc_e(e, at),
        Rank::Many(es) => {
            let mut out = Vec::with_capacity(es.len());
            for (i, e) in es.iter().enumerate() {
                out.push(enc_e(e, &format!("{at}[{i}]"))?);
            }
            Ok(Value::Array(out))
        }
    }
}

fn dec_rank(x: &Value, at: &str) -> Result<Rank, FormatError> {
    if let Some(xs) = x.as_array() {
        let mut out = Vec::with_capacity(xs.len());
        for (i, e) in xs.iter().enumerate() {
            out.push(dec_e(e, &format!("{at}[{i}]"))?);
        }
        Ok(Rank::Many(out))
    } else {
        Ok(Rank::One(dec_e(x, at)?))
    }
}

fn enc_helpful(h: &Helpful, at: &str) -> Result<Value, FormatError> {
    let mut m = Map::new();
    if let Some(w) = &h.when {
        m.insert("when".into(), enc_c(w, &format!("{at}.when"))?);
    }
    m.insert(
        "request".into(),
        enc_pairs(&h.request, enc_e, &format!("{at}.request"))?,
    );
    Ok(Value::Object(m))
}

fn dec_helpful(x: &Value, at: &str) -> Result<Helpful, FormatError> {
    let o = dec_obj(x, at, &["request"], &["when"])?;
    Ok(Helpful {
        when: dec_opt(o, "when", dec_c, at)?,
        request: dec_record(&o["request"], dec_e, &format!("{at}.request"))?,
    })
}

fn dec_fairness(x: &Value, at: &str) -> Result<Fairness, FormatError> {
    match x.as_str() {
        Some("weak") => Ok(Fairness::Weak),
        Some("strong") => Ok(Fairness::Strong),
        _ => fail(at, r#""weak" or "strong""#),
    }
}

fn enc_liveness(l: &Liveness, rank_scalar: bool, at: &str) -> Result<Value, FormatError> {
    let mut m = Map::new();
    m.insert("name".into(), Value::String(l.name.clone()));
    m.insert("from".into(), enc_c(&l.from, &format!("{at}.from"))?);
    m.insert("to".into(), enc_c(&l.to, &format!("{at}.to"))?);
    let rank_val = if rank_scalar && l.rank.len() == 1 {
        enc_e(&l.rank[0], &format!("{at}.rank"))?
    } else {
        let mut rs = Vec::with_capacity(l.rank.len());
        for (i, e) in l.rank.iter().enumerate() {
            rs.push(enc_e(e, &format!("{at}.rank[{i}]"))?);
        }
        Value::Array(rs)
    };
    m.insert("rank".into(), rank_val);
    if let Some(req) = &l.request {
        m.insert(
            "request".into(),
            enc_pairs(req, enc_e, &format!("{at}.request"))?,
        );
    }
    if let Some(helpful) = &l.helpful {
        let mut hs = Vec::with_capacity(helpful.len());
        for (i, h) in helpful.iter().enumerate() {
            hs.push(enc_helpful(h, &format!("{at}.helpful[{i}]"))?);
        }
        m.insert("helpful".into(), Value::Array(hs));
    }
    if let Some(fairness) = l.fairness {
        let s = match fairness {
            Fairness::Weak => "weak",
            Fairness::Strong => "strong",
        };
        m.insert("fairness".into(), Value::String(s.into()));
    }
    if let Some(levels) = &l.levels {
        let mut ls = Vec::with_capacity(levels.len());
        for (i, &n) in levels.iter().enumerate() {
            ls.push(Value::from(check_nat_usize(
                n,
                &format!("{at}.levels[{i}]"),
            )?));
        }
        m.insert("levels".into(), Value::Array(ls));
    }
    Ok(Value::Object(m))
}

fn dec_liveness(x: &Value, at: &str) -> Result<(Liveness, bool), FormatError> {
    let o = dec_obj(
        x,
        at,
        &["name", "from", "to", "rank"],
        &["request", "helpful", "fairness", "levels"],
    )?;
    let rank_parsed = dec_rank(&o["rank"], &format!("{at}.rank"))?;
    let (rank, rank_scalar) = match rank_parsed {
        Rank::One(e) => (vec![e], true),
        Rank::Many(es) => (es, false),
    };
    let liveness = Liveness {
        name: dec_str(&o["name"], &format!("{at}.name"))?.to_string(),
        from: dec_c(&o["from"], &format!("{at}.from"))?,
        to: dec_c(&o["to"], &format!("{at}.to"))?,
        rank,
        request: dec_opt(o, "request", |y, a| dec_record(y, dec_e, a), at)?,
        helpful: dec_opt(
            o,
            "helpful",
            |y, a| {
                let hs = dec_arr(y, a)?;
                let mut out = Vec::with_capacity(hs.len());
                for (i, h) in hs.iter().enumerate() {
                    out.push(dec_helpful(h, &format!("{a}[{i}]"))?);
                }
                Ok(out)
            },
            at,
        )?,
        fairness: dec_opt(o, "fairness", dec_fairness, at)?,
        levels: dec_opt(
            o,
            "levels",
            |y, a| {
                let ns = dec_arr(y, a)?;
                let mut out = Vec::with_capacity(ns.len());
                for (i, n) in ns.iter().enumerate() {
                    out.push(dec_nat_usize(n, &format!("{a}[{i}]"))?);
                }
                Ok(out)
            },
            at,
        )?,
    };
    Ok((liveness, rank_scalar))
}

fn enc_loop(l: &Loop, at: &str) -> Result<Value, FormatError> {
    let mut m = Map::new();
    m.insert("name".into(), Value::String(l.name.clone()));
    m.insert(
        "params".into(),
        enc_names(&l.params, &format!("{at}.params"))?,
    );
    m.insert(
        "inputs".into(),
        enc_names(&l.inputs, &format!("{at}.inputs"))?,
    );
    m.insert(
        "state".into(),
        enc_pairs(&l.state, enc_e, &format!("{at}.state"))?,
    );
    m.insert("while".into(), enc_c(&l.cond, &format!("{at}.while"))?);
    m.insert(
        "body".into(),
        enc_pairs(&l.body, enc_e, &format!("{at}.body"))?,
    );
    if let Some(pre) = &l.pre {
        m.insert("pre".into(), enc_c(pre, &format!("{at}.pre"))?);
    }
    if let Some(assume) = &l.assume {
        m.insert("assume".into(), enc_c(assume, &format!("{at}.assume"))?);
    }
    Ok(Value::Object(m))
}

fn dec_loop(x: &Value, at: &str) -> Result<Loop, FormatError> {
    let o = dec_obj(
        x,
        at,
        &["name", "params", "inputs", "state", "while", "body"],
        &["pre", "assume"],
    )?;
    Ok(Loop {
        name: dec_str(&o["name"], &format!("{at}.name"))?.to_string(),
        params: dec_names(&o["params"], &format!("{at}.params"))?,
        inputs: dec_names(&o["inputs"], &format!("{at}.inputs"))?,
        state: dec_record(&o["state"], dec_e, &format!("{at}.state"))?,
        cond: dec_c(&o["while"], &format!("{at}.while"))?,
        body: dec_record(&o["body"], dec_e, &format!("{at}.body"))?,
        pre: dec_opt(o, "pre", dec_c, at)?,
        assume: dec_opt(o, "assume", dec_c, at)?,
    })
}

fn enc_fold(f: &Fold, at: &str) -> Result<Value, FormatError> {
    let mut m = Map::new();
    m.insert("name".into(), Value::String(f.name.clone()));
    m.insert(
        "params".into(),
        enc_names(&f.params, &format!("{at}.params"))?,
    );
    m.insert(
        "inputs".into(),
        enc_names(&f.inputs, &format!("{at}.inputs"))?,
    );
    m.insert(
        "leaf".into(),
        enc_pairs(&f.leaf, enc_e, &format!("{at}.leaf"))?,
    );
    m.insert(
        "node".into(),
        enc_pairs(&f.node, enc_e, &format!("{at}.node"))?,
    );
    if let Some(pre) = &f.pre {
        m.insert("pre".into(), enc_c(pre, &format!("{at}.pre"))?);
    }
    if let Some(assume) = &f.assume {
        m.insert("assume".into(), enc_c(assume, &format!("{at}.assume"))?);
    }
    Ok(Value::Object(m))
}

fn dec_fold(x: &Value, at: &str) -> Result<Fold, FormatError> {
    let o = dec_obj(
        x,
        at,
        &["name", "params", "inputs", "leaf", "node"],
        &["pre", "assume"],
    )?;
    Ok(Fold {
        name: dec_str(&o["name"], &format!("{at}.name"))?.to_string(),
        params: dec_names(&o["params"], &format!("{at}.params"))?,
        inputs: dec_names(&o["inputs"], &format!("{at}.inputs"))?,
        leaf: dec_record(&o["leaf"], dec_e, &format!("{at}.leaf"))?,
        node: dec_record(&o["node"], dec_e, &format!("{at}.node"))?,
        pre: dec_opt(o, "pre", dec_c, at)?,
        assume: dec_opt(o, "assume", dec_c, at)?,
    })
}

fn enc_qmachine(m: &QMachine, at: &str) -> Result<Value, FormatError> {
    let mut out = Map::new();
    out.insert("name".into(), Value::String(m.name.clone()));
    out.insert(
        "params".into(),
        enc_names(&m.params, &format!("{at}.params"))?,
    );
    out.insert(
        "inputs".into(),
        enc_names(&m.inputs, &format!("{at}.inputs"))?,
    );
    out.insert(
        "state".into(),
        enc_pairs(&m.state, enc_qe, &format!("{at}.state"))?,
    );
    out.insert(
        "step".into(),
        enc_pairs(&m.step, enc_qe, &format!("{at}.step"))?,
    );
    if let Some(pre) = &m.pre {
        out.insert("pre".into(), enc_qc(pre, &format!("{at}.pre"))?);
    }
    if let Some(assume) = &m.assume {
        out.insert("assume".into(), enc_qc(assume, &format!("{at}.assume"))?);
    }
    Ok(Value::Object(out))
}

fn dec_qmachine(x: &Value, at: &str) -> Result<QMachine, FormatError> {
    let o = dec_obj(
        x,
        at,
        &["name", "params", "inputs", "state", "step"],
        &["pre", "assume"],
    )?;
    Ok(QMachine {
        name: dec_str(&o["name"], &format!("{at}.name"))?.to_string(),
        params: dec_names(&o["params"], &format!("{at}.params"))?,
        inputs: dec_names(&o["inputs"], &format!("{at}.inputs"))?,
        state: dec_record(&o["state"], dec_qe, &format!("{at}.state"))?,
        step: dec_record(&o["step"], dec_qe, &format!("{at}.step"))?,
        pre: dec_opt(o, "pre", dec_qc, at)?,
        assume: dec_opt(o, "assume", dec_qc, at)?,
    })
}

// --- Proofs --------------------------------------------------------------------------------------

fn enc_inst(i: &Instances, at: &str) -> Result<Value, FormatError> {
    enc_pairs(
        i,
        |es, a| {
            let mut out = Vec::with_capacity(es.len());
            for (j, e) in es.iter().enumerate() {
                out.push(enc_e(e, &format!("{a}[{j}]"))?);
            }
            Ok(Value::Array(out))
        },
        at,
    )
}

fn dec_inst(x: &Value, at: &str) -> Result<Instances, FormatError> {
    dec_record(
        x,
        |es, a| {
            let arr = dec_arr(es, a)?;
            let mut out = Vec::with_capacity(arr.len());
            for (j, e) in arr.iter().enumerate() {
                out.push(dec_e(e, &format!("{a}[{j}]"))?);
            }
            Ok(out)
        },
        at,
    )
}

fn enc_laws_proof(p: &LawsProof, cols: &mut Columns, at: &str) -> Result<Value, FormatError> {
    Ok(json!({
        "instances": enc_pairs(&p.instances, enc_inst, &format!("{at}.instances"))?,
        "trees": enc_trees(&p.trees, cols, &format!("{at}.trees"))?,
    }))
}

fn dec_laws_proof(x: &Value, cols: &Columns, at: &str) -> Result<LawsProof, FormatError> {
    let o = dec_obj(x, at, &["instances", "trees"], &[])?;
    Ok(LawsProof {
        instances: dec_record(&o["instances"], dec_inst, &format!("{at}.instances"))?,
        trees: dec_trees(&o["trees"], cols, &format!("{at}.trees"))?,
    })
}

fn enc_step_proof(p: &StepProof, cols: &mut Columns, at: &str) -> Result<Value, FormatError> {
    let mut m = Map::new();
    m.insert(
        "laws".into(),
        enc_laws_proof(&p.laws, cols, &format!("{at}.laws"))?,
    );
    m.insert(
        "instances".into(),
        enc_inst(&p.instances, &format!("{at}.instances"))?,
    );
    if let Some(ps) = &p.per_step {
        m.insert(
            "perStep".into(),
            enc_pairs(ps, enc_inst, &format!("{at}.perStep"))?,
        );
    }
    m.insert(
        "trees".into(),
        enc_trees(&p.trees, cols, &format!("{at}.trees"))?,
    );
    Ok(Value::Object(m))
}

fn dec_step_proof(x: &Value, cols: &Columns, at: &str) -> Result<StepProof, FormatError> {
    let o = dec_obj(x, at, &["laws", "instances", "trees"], &["perStep"])?;
    Ok(StepProof {
        laws: dec_laws_proof(&o["laws"], cols, &format!("{at}.laws"))?,
        instances: dec_inst(&o["instances"], &format!("{at}.instances"))?,
        per_step: dec_opt(o, "perStep", |y, a| dec_record(y, dec_inst, a), at)?,
        trees: dec_trees(&o["trees"], cols, &format!("{at}.trees"))?,
    })
}

fn enc_cyclic(p: &Cyclic, cols: &mut Columns, at: &str) -> Result<Value, FormatError> {
    let mut facts = Vec::with_capacity(p.facts.len());
    for (i, f) in p.facts.iter().enumerate() {
        facts.push(json!({
            "name": f.name,
            "keys": enc_names(&f.keys, &format!("{at}.facts[{i}].keys"))?,
            "holds": enc_c(&f.holds, &format!("{at}.facts[{i}].holds"))?,
        }));
    }
    let mut nodes = Vec::with_capacity(p.nodes.len());
    for (i, n) in p.nodes.iter().enumerate() {
        let a = format!("{at}.nodes[{i}]");
        let mut hyps = Vec::with_capacity(n.hyps.len());
        for (j, h) in n.hyps.iter().enumerate() {
            hyps.push(enc_c(h, &format!("{a}.hyps[{j}]"))?);
        }
        let mut rank = Vec::with_capacity(n.rank.len());
        for (j, e) in n.rank.iter().enumerate() {
            rank.push(enc_e(e, &format!("{a}.rank[{j}]"))?);
        }
        let mut insts = Vec::with_capacity(n.insts.len());
        for (j, t) in n.insts.iter().enumerate() {
            let mut at_es = Vec::with_capacity(t.at.len());
            for (l, e) in t.at.iter().enumerate() {
                at_es.push(enc_e(e, &format!("{a}.insts[{j}].at[{l}]"))?);
            }
            insts.push(json!({
                "fact": check_nat_usize(t.fact, &format!("{a}.insts[{j}].fact"))?,
                "at": at_es,
            }));
        }
        let mut uses = Vec::with_capacity(n.uses.len());
        for (j, u) in n.uses.iter().enumerate() {
            let mut premises = Vec::with_capacity(u.premises.len());
            for (l, t) in u.premises.iter().enumerate() {
                premises.push(enc_tree(t, cols, &format!("{a}.uses[{j}].premises[{l}]"))?);
            }
            uses.push(json!({
                "node": check_nat_usize(u.node, &format!("{a}.uses[{j}].node"))?,
                "subst": enc_pairs(&u.subst, enc_e, &format!("{a}.uses[{j}].subst"))?,
                "guard": enc_c(&u.guard, &format!("{a}.uses[{j}].guard"))?,
                "premises": premises,
                "descent": enc_tree(&u.descent, cols, &format!("{a}.uses[{j}].descent"))?,
            }));
        }
        nodes.push(json!({
            "name": n.name,
            "hyps": hyps,
            "concl": enc_c(&n.concl, &format!("{a}.concl"))?,
            "rank": rank,
            "insts": insts,
            "uses": uses,
            "main": enc_tree(&n.main, cols, &format!("{a}.main"))?,
        }));
    }
    Ok(json!({ "facts": facts, "nodes": nodes }))
}

fn dec_cyclic(x: &Value, cols: &Columns, at: &str) -> Result<Cyclic, FormatError> {
    let o = dec_obj(x, at, &["facts", "nodes"], &[])?;
    let raw_facts = dec_arr(&o["facts"], &format!("{at}.facts"))?;
    let mut facts = Vec::with_capacity(raw_facts.len());
    for (i, f) in raw_facts.iter().enumerate() {
        let a = format!("{at}.facts[{i}]");
        let q = dec_obj(f, &a, &["name", "keys", "holds"], &[])?;
        facts.push(Fact {
            name: dec_str(&q["name"], &format!("{a}.name"))?.to_string(),
            keys: dec_names(&q["keys"], &format!("{a}.keys"))?,
            holds: dec_c(&q["holds"], &format!("{a}.holds"))?,
        });
    }
    let raw_nodes = dec_arr(&o["nodes"], &format!("{at}.nodes"))?;
    let mut nodes = Vec::with_capacity(raw_nodes.len());
    for (i, n) in raw_nodes.iter().enumerate() {
        let a = format!("{at}.nodes[{i}]");
        let q = dec_obj(
            n,
            &a,
            &["name", "hyps", "concl", "rank", "insts", "uses", "main"],
            &[],
        )?;
        let raw_hyps = dec_arr(&q["hyps"], &format!("{a}.hyps"))?;
        let mut hyps = Vec::with_capacity(raw_hyps.len());
        for (j, h) in raw_hyps.iter().enumerate() {
            hyps.push(dec_c(h, &format!("{a}.hyps[{j}]"))?);
        }
        let raw_rank = dec_arr(&q["rank"], &format!("{a}.rank"))?;
        let mut rank = Vec::with_capacity(raw_rank.len());
        for (j, e) in raw_rank.iter().enumerate() {
            rank.push(dec_e(e, &format!("{a}.rank[{j}]"))?);
        }
        let raw_insts = dec_arr(&q["insts"], &format!("{a}.insts"))?;
        let mut insts = Vec::with_capacity(raw_insts.len());
        for (j, t) in raw_insts.iter().enumerate() {
            let b = format!("{a}.insts[{j}]");
            let r = dec_obj(t, &b, &["fact", "at"], &[])?;
            let raw_at = dec_arr(&r["at"], &format!("{b}.at"))?;
            let mut at_es = Vec::with_capacity(raw_at.len());
            for (l, e) in raw_at.iter().enumerate() {
                at_es.push(dec_e(e, &format!("{b}.at[{l}]"))?);
            }
            insts.push(CInst {
                fact: dec_nat_usize(&r["fact"], &format!("{b}.fact"))?,
                at: at_es,
            });
        }
        let raw_uses = dec_arr(&q["uses"], &format!("{a}.uses"))?;
        let mut uses = Vec::with_capacity(raw_uses.len());
        for (j, u) in raw_uses.iter().enumerate() {
            let b = format!("{a}.uses[{j}]");
            let r = dec_obj(u, &b, &["node", "subst", "guard", "premises", "descent"], &[])?;
            let raw_prems = dec_arr(&r["premises"], &format!("{b}.premises"))?;
            let mut premises = Vec::with_capacity(raw_prems.len());
            for (l, t) in raw_prems.iter().enumerate() {
                premises.push(dec_tree(t, cols, &format!("{b}.premises[{l}]"))?);
            }
            uses.push(Use {
                node: dec_nat_usize(&r["node"], &format!("{b}.node"))?,
                subst: dec_record(&r["subst"], dec_e, &format!("{b}.subst"))?,
                guard: dec_c(&r["guard"], &format!("{b}.guard"))?,
                premises,
                descent: dec_tree(&r["descent"], cols, &format!("{b}.descent"))?,
            });
        }
        nodes.push(CNode {
            name: dec_str(&q["name"], &format!("{a}.name"))?.to_string(),
            hyps,
            concl: dec_c(&q["concl"], &format!("{a}.concl"))?,
            rank,
            insts,
            uses,
            main: dec_tree(&q["main"], cols, &format!("{a}.main"))?,
        });
    }
    Ok(Cyclic { facts, nodes })
}

fn enc_recur(r: &Recur, cols: &mut Columns, at: &str) -> Result<Value, FormatError> {
    let mut stem = Vec::with_capacity(r.stem.len());
    for (i, t) in r.stem.iter().enumerate() {
        stem.push(enc_pairs(
            t,
            |v, a| Ok(Value::from(check_nat_u64(*v, a)?)),
            &format!("{at}.stem[{i}]"),
        )?);
    }
    Ok(json!({
        "start": enc_pairs(&r.start, |v, a| Ok(Value::from(check_nat_u64(*v, a)?)), &format!("{at}.start"))?,
        "stem": stem,
        "set": enc_c(&r.set, &format!("{at}.set"))?,
        "wit": enc_pairs(&r.wit, enc_e, &format!("{at}.wit"))?,
        "tree": enc_tree(&r.tree, cols, &format!("{at}.tree"))?,
    }))
}

fn dec_recur(x: &Value, cols: &Columns, at: &str) -> Result<Recur, FormatError> {
    let o = dec_obj(x, at, &["start", "stem", "set", "wit", "tree"], &[])?;
    let raw_stem = dec_arr(&o["stem"], &format!("{at}.stem"))?;
    let mut stem = Vec::with_capacity(raw_stem.len());
    for (i, t) in raw_stem.iter().enumerate() {
        stem.push(dec_record(t, dec_nat_u64, &format!("{at}.stem[{i}]"))?);
    }
    Ok(Recur {
        start: dec_record(&o["start"], dec_nat_u64, &format!("{at}.start"))?,
        stem,
        set: dec_c(&o["set"], &format!("{at}.set"))?,
        wit: dec_record(&o["wit"], dec_e, &format!("{at}.wit"))?,
        tree: dec_tree(&o["tree"], cols, &format!("{at}.tree"))?,
    })
}

fn enc_measure(m: &Measure, at: &str) -> Result<Value, FormatError> {
    let mut comps = Vec::with_capacity(m.comps.len());
    for (i, q) in m.comps.iter().enumerate() {
        let mut cm = Map::new();
        let mut coef = Vec::with_capacity(q.coef.len());
        for (j, &k) in q.coef.iter().enumerate() {
            coef.push(Value::from(check_int(
                k,
                &format!("{at}.comps[{i}].coef[{j}]"),
            )?));
        }
        cm.insert("coef".into(), Value::Array(coef));
        cm.insert(
            "c".into(),
            Value::from(check_int(q.c, &format!("{at}.comps[{i}].c"))?),
        );
        if let Some(f) = &q.fold {
            cm.insert(
                "fold".into(),
                json!({
                    "fn": check_name(&f.fn_name, &format!("{at}.comps[{i}].fold.fn"))?,
                    "of": check_nat_usize(f.of, &format!("{at}.comps[{i}].fold.of"))?,
                }),
            );
        }
        comps.push(Value::Object(cm));
    }
    Ok(json!({ "comps": comps }))
}

fn dec_measure(x: &Value, at: &str) -> Result<Measure, FormatError> {
    let o = dec_obj(x, at, &["comps"], &[])?;
    let raw_comps = dec_arr(&o["comps"], &format!("{at}.comps"))?;
    let mut comps = Vec::with_capacity(raw_comps.len());
    for (i, c) in raw_comps.iter().enumerate() {
        let ca = format!("{at}.comps[{i}]");
        let q = dec_obj(c, &ca, &["coef", "c"], &["fold"])?;
        let raw_coef = dec_arr(&q["coef"], &format!("{ca}.coef"))?;
        let mut coef = Vec::with_capacity(raw_coef.len());
        for (j, k) in raw_coef.iter().enumerate() {
            coef.push(dec_int(k, &format!("{ca}.coef[{j}]"))?);
        }
        let fold = dec_opt(
            q,
            "fold",
            |y, a| {
                let f = dec_obj(y, a, &["fn", "of"], &[])?;
                Ok(MeasureFold {
                    fn_name: dec_name(&f["fn"], &format!("{a}.fn"))?,
                    of: dec_nat_usize(&f["of"], &format!("{a}.of"))?,
                })
            },
            &ca,
        )?;
        comps.push(MeasureComp {
            coef,
            c: dec_int(&q["c"], &format!("{ca}.c"))?,
            fold,
        });
    }
    Ok(Measure { comps })
}

// --- Documents (`to_interchange`, `from_interchange`, `resolved`, `same_json`) -------------------

fn kind_fields(kind: &str) -> Option<(&'static [&'static str], &'static [&'static str])> {
    match kind {
        "goals" | "dagGoals" | "qgoals" => Some((&["goals"], &[])),
        "laws" => Some((&["machine", "laws", "proof"], &[])),
        "stepLaws" => Some((&["machine", "laws", "stepLaws", "proof"], &[])),
        "kInduction" => Some((&["machine", "laws", "kInduction", "proof"], &[])),
        "progress" => Some((
            &["machine", "laws", "progress", "instances", "trees"],
            &["lawsProof"],
        )),
        "liveness" => Some((&["machine", "laws", "liveness", "proof"], &[])),
        "loop" => Some((&["loop", "laws", "rank", "trees"], &[])),
        "recur" => Some((&["loop", "recur"], &[])),
        "fold" => Some((&["fold", "laws", "trees"], &[])),
        "cyclic" => Some((&["cyclic"], &[])),
        "qmachine" => Some((&["machine", "laws", "trees"], &[])),
        "termination" => Some((&["functions", "text", "measures", "obligations"], &[])),
        _ => None,
    }
}

fn json_contains_key(v: &Value, target: &str) -> bool {
    match v {
        Value::Array(xs) => xs.iter().any(|x| json_contains_key(x, target)),
        Value::Object(m) => {
            m.contains_key(target) || m.values().any(|x| json_contains_key(x, target))
        }
        _ => false,
    }
}

/// Encodes a certificate into an interchange JSON document at the lowest version that holds it
/// (`"1.0"`, `"1.1"`, or `"1.2"` when v1.2-only kinds such as `dagGoals` are present).
pub fn to_interchange(cert: &Certificate, meta: Option<Value>) -> Result<Value, FormatError> {
    let mut cols = Columns::writer();
    let mut body = Map::new();
    match cert {
        Certificate::Goals { goals } => {
            let mut gs = Vec::with_capacity(goals.len());
            for (i, g) in goals.iter().enumerate() {
                let mut hyps = Vec::with_capacity(g.goal.hyps.len());
                for (j, h) in g.goal.hyps.iter().enumerate() {
                    hyps.push(enc_c(h, &format!("goals[{i}].hyps[{j}]"))?);
                }
                gs.push(json!({
                    "name": g.goal.name,
                    "hyps": hyps,
                    "tree": enc_tree(&g.tree, &mut cols, &format!("goals[{i}].tree"))?,
                }));
            }
            body.insert("goals".into(), Value::Array(gs));
        }
        Certificate::DagGoals { goals } => {
            let mut gs = Vec::with_capacity(goals.len());
            for (i, g) in goals.iter().enumerate() {
                let mut hyps = Vec::with_capacity(g.goal.hyps.len());
                for (j, h) in g.goal.hyps.iter().enumerate() {
                    hyps.push(enc_c(h, &format!("goals[{i}].hyps[{j}]"))?);
                }
                gs.push(json!({
                    "name": g.goal.name,
                    "hyps": hyps,
                    "dag": enc_dag_cert(&g.dag, &mut cols, &format!("goals[{i}].dag"))?,
                }));
            }
            body.insert("goals".into(), Value::Array(gs));
        }
        Certificate::QGoals { goals } => {
            let mut gs = Vec::with_capacity(goals.len());
            for (i, g) in goals.iter().enumerate() {
                let mut hyps = Vec::with_capacity(g.goal.hyps.len());
                for (j, h) in g.goal.hyps.iter().enumerate() {
                    hyps.push(enc_qc(h, &format!("goals[{i}].hyps[{j}]"))?);
                }
                gs.push(json!({
                    "name": g.goal.name,
                    "hyps": hyps,
                    "tree": enc_tree(&g.tree, &mut cols, &format!("goals[{i}].tree"))?,
                }));
            }
            body.insert("goals".into(), Value::Array(gs));
        }
        Certificate::Laws {
            machine,
            laws,
            proof,
        } => {
            body.insert("machine".into(), enc_machine(machine, "machine")?);
            body.insert("laws".into(), enc_laws(laws, "laws")?);
            body.insert("proof".into(), enc_laws_proof(proof, &mut cols, "proof")?);
        }
        Certificate::StepLaws {
            machine,
            laws,
            step_laws,
            proof,
        } => {
            body.insert("machine".into(), enc_machine(machine, "machine")?);
            body.insert("laws".into(), enc_laws(laws, "laws")?);
            let mut sls = Vec::with_capacity(step_laws.len());
            for (i, s) in step_laws.iter().enumerate() {
                sls.push(enc_step_law(s, &format!("stepLaws[{i}]"))?);
            }
            body.insert("stepLaws".into(), Value::Array(sls));
            body.insert("proof".into(), enc_step_proof(proof, &mut cols, "proof")?);
        }
        Certificate::KInduction {
            machine,
            laws,
            k_induction,
            proof,
        } => {
            body.insert("machine".into(), enc_machine(machine, "machine")?);
            body.insert("laws".into(), enc_laws(laws, "laws")?);
            body.insert(
                "kInduction".into(),
                json!({
                    "law": enc_law(&k_induction.law, "kInduction.law")?,
                    "k": check_nat_usize(k_induction.k, "kInduction.k")?,
                }),
            );
            body.insert("proof".into(), enc_step_proof(proof, &mut cols, "proof")?);
        }
        Certificate::Progress {
            machine,
            laws,
            progress,
            instances,
            trees,
            laws_proof,
        } => {
            body.insert("machine".into(), enc_machine(machine, "machine")?);
            body.insert("laws".into(), enc_laws(laws, "laws")?);
            body.insert(
                "progress".into(),
                json!({
                    "name": progress.name,
                    "when": enc_c(&progress.when, "progress.when")?,
                    "then": enc_c(&progress.then, "progress.then")?,
                    "request": enc_pairs(&progress.request, enc_e, "progress.request")?,
                }),
            );
            body.insert("instances".into(), enc_inst(instances, "instances")?);
            body.insert("trees".into(), enc_trees(trees, &mut cols, "trees")?);
            if let Some(lp) = laws_proof {
                body.insert(
                    "lawsProof".into(),
                    enc_laws_proof(lp, &mut cols, "lawsProof")?,
                );
            }
        }
        Certificate::Liveness {
            machine,
            laws,
            liveness,
            proof,
            rank_scalar,
        } => {
            body.insert("machine".into(), enc_machine(machine, "machine")?);
            body.insert("laws".into(), enc_laws(laws, "laws")?);
            body.insert(
                "liveness".into(),
                enc_liveness(liveness, *rank_scalar, "liveness")?,
            );
            body.insert("proof".into(), enc_step_proof(proof, &mut cols, "proof")?);
        }
        Certificate::Loop {
            loop_def,
            laws,
            rank,
            trees,
        } => {
            body.insert("loop".into(), enc_loop(loop_def, "loop")?);
            body.insert("laws".into(), enc_laws(laws, "laws")?);
            body.insert("rank".into(), enc_rank(rank, "rank")?);
            body.insert("trees".into(), enc_trees(trees, &mut cols, "trees")?);
        }
        Certificate::Recur { loop_def, recur } => {
            body.insert("loop".into(), enc_loop(loop_def, "loop")?);
            body.insert("recur".into(), enc_recur(recur, &mut cols, "recur")?);
        }
        Certificate::Fold { fold, laws, trees } => {
            body.insert("fold".into(), enc_fold(fold, "fold")?);
            body.insert("laws".into(), enc_laws(laws, "laws")?);
            body.insert("trees".into(), enc_trees(trees, &mut cols, "trees")?);
        }
        Certificate::Cyclic { cyclic } => {
            body.insert("cyclic".into(), enc_cyclic(cyclic, &mut cols, "cyclic")?);
        }
        Certificate::QMachine {
            machine,
            laws,
            trees,
        } => {
            body.insert("machine".into(), enc_qmachine(machine, "machine")?);
            let mut ls = Vec::with_capacity(laws.len());
            for (i, l) in laws.iter().enumerate() {
                ls.push(json!({
                    "name": l.name,
                    "holds": enc_qc(&l.holds, &format!("laws[{i}].holds"))?,
                }));
            }
            body.insert("laws".into(), Value::Array(ls));
            let mut ts = Vec::with_capacity(trees.len());
            for (n, t) in trees {
                if n == "__proto__" {
                    return fail("trees", "the law __proto__ is forbidden");
                }
                ts.push(json!([
                    n,
                    {
                        "start": enc_tree(&t.start, &mut cols, &format!("trees.{n}.start"))?,
                        "step": enc_tree(&t.step, &mut cols, &format!("trees.{n}.step"))?,
                    }
                ]));
            }
            body.insert("trees".into(), Value::Array(ts));
        }
        Certificate::Termination {
            functions,
            text,
            measures,
            obligations,
        } => {
            body.insert("functions".into(), enc_names(functions, "functions")?);
            body.insert("text".into(), Value::String(text.clone()));
            let mut ms = Vec::with_capacity(measures.len());
            for (i, m) in measures.iter().enumerate() {
                ms.push(enc_measure(m, &format!("measures[{i}]"))?);
            }
            body.insert("measures".into(), Value::Array(ms));
            let mut obs = Vec::with_capacity(obligations.len());
            for (i, o) in obligations.iter().enumerate() {
                obs.push(json!({
                    "function": check_name(&o.function, &format!("obligations[{i}].function"))?,
                    "law": o.law,
                    "cyclic": enc_cyclic(&o.cyclic, &mut cols, &format!("obligations[{i}].cyclic"))?,
                }));
            }
            body.insert("obligations".into(), Value::Array(obs));
        }
    }

    let v12 = matches!(cert, Certificate::DagGoals { .. });
    let v11 = match cert {
        Certificate::Liveness { liveness, .. } => {
            liveness.fairness.is_some() || liveness.levels.is_some()
        }
        Certificate::Termination { measures, .. } => {
            measures.iter().any(|m| m.comps.iter().any(|c| c.fold.is_some()))
        }
        _ => false,
    };

    let mut out = Map::new();
    out.insert("format".into(), Value::String(FORMAT.into()));
    out.insert(
        "version".into(),
        Value::String(
            if v12 {
                "1.2"
            } else if v11 {
                "1.1"
            } else {
                "1.0"
            }
            .into(),
        ),
    );
    out.insert("kind".into(), Value::String(cert.kind().into()));
    insert_opt(&mut out, "meta", meta);
    if let Columns::Write { terms, .. } = cols {
        if !terms.is_empty() {
            out.insert("columns".into(), Value::Array(terms));
        }
    }
    for (k, v) in body {
        out.insert(k, v);
    }
    Ok(Value::Object(out))
}

/// Decodes an interchange JSON document into `(Certificate, version, meta)`, enforcing all v1.0,
/// v1.1, and v1.2 schema and semantic constraints.
pub fn from_interchange(
    doc: &Value,
) -> Result<(Certificate, String, Option<Value>), FormatError> {
    let Some(head) = doc.as_object() else {
        return fail("document", "an object");
    };
    if head.get("format").and_then(Value::as_str) != Some(FORMAT) {
        return fail("format", format!("\"{FORMAT}\""));
    }
    let version = match head.get("version").and_then(Value::as_str) {
        Some(v) if VERSIONS.contains(&v) => v,
        _ => {
            return fail(
                "version",
                format!("one of {} (this reader's)", VERSIONS.join(", ")),
            );
        }
    };
    let kind = head.get("kind").and_then(Value::as_str).unwrap_or("");
    if version == "1.0" && kind == "liveness" {
        if let Some(liv) = head.get("liveness").and_then(Value::as_object) {
            if liv.contains_key("fairness") || liv.contains_key("levels") {
                return fail(
                    "liveness",
                    "no fairness or levels in a 1.0 document (1.1's)",
                );
            }
        }
    }
    if version == "1.0" && kind == "termination" {
        if let Some(ms) = head.get("measures") {
            if json_contains_key(ms, "fold") {
                return fail("measures", "no fold in a 1.0 document (1.1's)");
            }
        }
    }
    if version != "1.2" && kind == "dagGoals" {
        return fail("kind", format!("no dagGoals in a {version} document (1.2's)"));
    }
    let Some((req_kind, opt_kind)) = kind_fields(kind) else {
        return fail("kind", format!("one of {}", KINDS.join(", ")));
    };
    let mut required = Vec::with_capacity(3 + req_kind.len());
    required.extend_from_slice(&["format", "version", "kind"]);
    required.extend_from_slice(req_kind);
    let mut optional = Vec::with_capacity(2 + opt_kind.len());
    optional.extend_from_slice(&["meta", "columns"]);
    optional.extend_from_slice(opt_kind);
    let o = dec_obj(doc, "document", &required, &optional)?;

    let meta = o.get("meta").cloned();
    let cols_vec = dec_opt(
        o,
        "columns",
        |x, a| {
            let xs = dec_arr(x, a)?;
            let mut out = Vec::with_capacity(xs.len());
            for (i, t) in xs.iter().enumerate() {
                out.push(dec_e(t, &format!("{a}[{i}]"))?);
            }
            Ok(out)
        },
        "document",
    )?
    .unwrap_or_default();
    let cols = Columns::reader(cols_vec);

    let cert = match kind {
        "goals" => {
            let raw = dec_arr(&o["goals"], "goals")?;
            let mut goals = Vec::with_capacity(raw.len());
            for (i, g) in raw.iter().enumerate() {
                let q = dec_obj(g, &format!("goals[{i}]"), &["name", "hyps", "tree"], &[])?;
                let raw_hyps = dec_arr(&q["hyps"], &format!("goals[{i}].hyps"))?;
                let mut hyps = Vec::with_capacity(raw_hyps.len());
                for (j, h) in raw_hyps.iter().enumerate() {
                    hyps.push(dec_c(h, &format!("goals[{i}].hyps[{j}]"))?);
                }
                goals.push(GoalCert {
                    goal: Goal {
                        name: dec_str(&q["name"], &format!("goals[{i}].name"))?.to_string(),
                        hyps,
                        word_division: None,
                    },
                    tree: dec_tree(&q["tree"], &cols, &format!("goals[{i}].tree"))?,
                });
            }
            Certificate::Goals { goals }
        }
        "dagGoals" => {
            let raw = dec_arr(&o["goals"], "goals")?;
            let mut goals = Vec::with_capacity(raw.len());
            for (i, g) in raw.iter().enumerate() {
                let q = dec_obj(g, &format!("goals[{i}]"), &["name", "hyps", "dag"], &[])?;
                let raw_hyps = dec_arr(&q["hyps"], &format!("goals[{i}].hyps"))?;
                let mut hyps = Vec::with_capacity(raw_hyps.len());
                for (j, h) in raw_hyps.iter().enumerate() {
                    hyps.push(dec_c(h, &format!("goals[{i}].hyps[{j}]"))?);
                }
                goals.push(DagGoalCert {
                    goal: Goal {
                        name: dec_str(&q["name"], &format!("goals[{i}].name"))?.to_string(),
                        hyps,
                        word_division: None,
                    },
                    dag: dec_dag_cert(&q["dag"], &cols, &format!("goals[{i}].dag"))?,
                });
            }
            Certificate::DagGoals { goals }
        }
        "qgoals" => {
            let raw = dec_arr(&o["goals"], "goals")?;
            let mut goals = Vec::with_capacity(raw.len());
            for (i, g) in raw.iter().enumerate() {
                let q = dec_obj(g, &format!("goals[{i}]"), &["name", "hyps", "tree"], &[])?;
                let raw_hyps = dec_arr(&q["hyps"], &format!("goals[{i}].hyps"))?;
                let mut hyps = Vec::with_capacity(raw_hyps.len());
                for (j, h) in raw_hyps.iter().enumerate() {
                    hyps.push(dec_qc(h, &format!("goals[{i}].hyps[{j}]"))?);
                }
                goals.push(QGoalCert {
                    goal: QGoal {
                        name: dec_str(&q["name"], &format!("goals[{i}].name"))?.to_string(),
                        hyps,
                    },
                    tree: dec_tree(&q["tree"], &cols, &format!("goals[{i}].tree"))?,
                });
            }
            Certificate::QGoals { goals }
        }
        "laws" => Certificate::Laws {
            machine: dec_machine(&o["machine"], "machine")?,
            laws: dec_laws(&o["laws"], "laws")?,
            proof: dec_laws_proof(&o["proof"], &cols, "proof")?,
        },
        "stepLaws" => {
            let raw = dec_arr(&o["stepLaws"], "stepLaws")?;
            let mut step_laws = Vec::with_capacity(raw.len());
            for (i, s) in raw.iter().enumerate() {
                step_laws.push(dec_step_law(s, &format!("stepLaws[{i}]"))?);
            }
            Certificate::StepLaws {
                machine: dec_machine(&o["machine"], "machine")?,
                laws: dec_laws(&o["laws"], "laws")?,
                step_laws,
                proof: dec_step_proof(&o["proof"], &cols, "proof")?,
            }
        }
        "kInduction" => {
            let q = dec_obj(&o["kInduction"], "kInduction", &["law", "k"], &[])?;
            Certificate::KInduction {
                machine: dec_machine(&o["machine"], "machine")?,
                laws: dec_laws(&o["laws"], "laws")?,
                k_induction: KInduction {
                    law: dec_law(&q["law"], "kInduction.law")?,
                    k: dec_nat_usize(&q["k"], "kInduction.k")?,
                },
                proof: dec_step_proof(&o["proof"], &cols, "proof")?,
            }
        }
        "progress" => {
            let q = dec_obj(
                &o["progress"],
                "progress",
                &["name", "when", "then", "request"],
                &[],
            )?;
            Certificate::Progress {
                machine: dec_machine(&o["machine"], "machine")?,
                laws: dec_laws(&o["laws"], "laws")?,
                progress: Progress {
                    name: dec_str(&q["name"], "progress.name")?.to_string(),
                    when: dec_c(&q["when"], "progress.when")?,
                    then: dec_c(&q["then"], "progress.then")?,
                    request: dec_record(&q["request"], dec_e, "progress.request")?,
                },
                instances: dec_inst(&o["instances"], "instances")?,
                trees: dec_trees(&o["trees"], &cols, "trees")?,
                laws_proof: dec_opt(o, "lawsProof", |x, a| dec_laws_proof(x, &cols, a), "document")?,
            }
        }
        "liveness" => {
            let (liveness, rank_scalar) = dec_liveness(&o["liveness"], "liveness")?;
            Certificate::Liveness {
                machine: dec_machine(&o["machine"], "machine")?,
                laws: dec_laws(&o["laws"], "laws")?,
                liveness,
                proof: dec_step_proof(&o["proof"], &cols, "proof")?,
                rank_scalar,
            }
        }
        "loop" => Certificate::Loop {
            loop_def: dec_loop(&o["loop"], "loop")?,
            laws: dec_laws(&o["laws"], "laws")?,
            rank: dec_rank(&o["rank"], "rank")?,
            trees: dec_trees(&o["trees"], &cols, "trees")?,
        },
        "recur" => Certificate::Recur {
            loop_def: dec_loop(&o["loop"], "loop")?,
            recur: dec_recur(&o["recur"], &cols, "recur")?,
        },
        "fold" => Certificate::Fold {
            fold: dec_fold(&o["fold"], "fold")?,
            laws: dec_laws(&o["laws"], "laws")?,
            trees: dec_trees(&o["trees"], &cols, "trees")?,
        },
        "cyclic" => Certificate::Cyclic {
            cyclic: dec_cyclic(&o["cyclic"], &cols, "cyclic")?,
        },
        "qmachine" => {
            let raw_trees = dec_arr(&o["trees"], "trees")?;
            let mut trees = IndexMap::with_capacity(raw_trees.len());
            for (i, p) in raw_trees.iter().enumerate() {
                let pr = dec_arr(p, &format!("trees[{i}]"))?;
                if pr.len() != 2 {
                    return fail(&format!("trees[{i}]"), "a pair [law, {start, step}]");
                }
                let n = dec_str(&pr[0], &format!("trees[{i}][0]"))?.to_string();
                let q = dec_obj(&pr[1], &format!("trees.{n}"), &["start", "step"], &[])?;
                if trees.contains_key(&n) || n == "__proto__" {
                    return fail(&format!("trees[{i}]"), format!("the law {n} twice"));
                }
                trees.insert(
                    n.clone(),
                    QTreePair {
                        start: dec_tree(&q["start"], &cols, &format!("trees.{n}.start"))?,
                        step: dec_tree(&q["step"], &cols, &format!("trees.{n}.step"))?,
                    },
                );
            }
            let raw_laws = dec_arr(&o["laws"], "laws")?;
            let mut laws = Vec::with_capacity(raw_laws.len());
            for (i, l) in raw_laws.iter().enumerate() {
                let q = dec_obj(l, &format!("laws[{i}]"), &["name", "holds"], &[])?;
                laws.push(QLaw {
                    name: dec_str(&q["name"], &format!("laws[{i}].name"))?.to_string(),
                    holds: dec_qc(&q["holds"], &format!("laws[{i}].holds"))?,
                });
            }
            Certificate::QMachine {
                machine: dec_qmachine(&o["machine"], "machine")?,
                laws,
                trees,
            }
        }
        "termination" => {
            let raw_measures = dec_arr(&o["measures"], "measures")?;
            let mut measures = Vec::with_capacity(raw_measures.len());
            for (i, m) in raw_measures.iter().enumerate() {
                measures.push(dec_measure(m, &format!("measures[{i}]"))?);
            }
            let raw_obs = dec_arr(&o["obligations"], "obligations")?;
            let mut obligations = Vec::with_capacity(raw_obs.len());
            for (i, x) in raw_obs.iter().enumerate() {
                let q = dec_obj(
                    x,
                    &format!("obligations[{i}]"),
                    &["function", "law", "cyclic"],
                    &[],
                )?;
                obligations.push(TermObligation {
                    function: dec_name(&q["function"], &format!("obligations[{i}].function"))?,
                    law: dec_str(&q["law"], &format!("obligations[{i}].law"))?.to_string(),
                    cyclic: dec_cyclic(&q["cyclic"], &cols, &format!("obligations[{i}].cyclic"))?,
                });
            }
            Certificate::Termination {
                functions: dec_names(&o["functions"], "functions")?,
                text: dec_str(&o["text"], "text")?.to_string(),
                measures,
                obligations,
            }
        }
        _ => unreachable!(),
    };

    Ok((cert, version.to_string(), meta))
}

/// Returns `doc` with top-level `"columns"` removed and every `{"col": i}` reference replaced by
/// `{"col": columns[i]}` (or `{"col": null}` if out of bounds), matching `interchange/format.ts`.
pub fn resolved(doc: &Value) -> Value {
    let cols: &[Value] = doc
        .as_object()
        .and_then(|o| o.get("columns"))
        .and_then(Value::as_array)
        .map(Vec::as_slice)
        .unwrap_or(&[]);

    fn walk(x: &Value, cols: &[Value]) -> Value {
        match x {
            Value::Array(xs) => Value::Array(xs.iter().map(|v| walk(v, cols)).collect()),
            Value::Object(m) => {
                if m.len() == 1 {
                    if let Some(col_val) = m.get("col") {
                        if let Some(n) = col_val.as_number() {
                            let idx = n.as_u64().or_else(|| {
                                n.as_f64().and_then(|f| {
                                    if f.is_finite() && f.fract() == 0.0 && f >= 0.0 {
                                        Some(f as u64)
                                    } else {
                                        None
                                    }
                                })
                            });
                            let replacement = idx
                                .and_then(|i| usize::try_from(i).ok())
                                .and_then(|i| cols.get(i))
                                .cloned()
                                .unwrap_or(Value::Null);
                            let mut out = Map::new();
                            out.insert("col".into(), replacement);
                            return Value::Object(out);
                        }
                    }
                }
                let mut out = Map::with_capacity(m.len());
                for (k, v) in m {
                    out.insert(k.clone(), walk(v, cols));
                }
                Value::Object(out)
            }
            other => other.clone(),
        }
    }

    match doc {
        Value::Object(m) => {
            let mut rest = Map::with_capacity(m.len());
            for (k, v) in m {
                if k != "columns" {
                    rest.insert(k.clone(), walk(v, cols));
                }
            }
            Value::Object(rest)
        }
        other => walk(other, cols),
    }
}

fn same_json_number(a: &serde_json::Number, b: &serde_json::Number) -> bool {
    if let (Some(ia), Some(ib)) = (a.as_i64(), b.as_i64()) {
        return ia == ib;
    }
    if let (Some(ua), Some(ub)) = (a.as_u64(), b.as_u64()) {
        return ua == ub;
    }
    if let (Some(ia), Some(ub)) = (a.as_i64(), b.as_u64()) {
        return ia >= 0 && (ia as u64) == ub;
    }
    if let (Some(ua), Some(ib)) = (a.as_u64(), b.as_i64()) {
        return ib >= 0 && ua == (ib as u64);
    }
    match (a.as_f64(), b.as_f64()) {
        (Some(fa), Some(fb)) => fa == fb,
        _ => false,
    }
}

/// Structural JSON equality (object fields in any order, numeric equality matching JS `===`,
/// e.g. `-0.0 == 0`).
pub fn same_json(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Null, Value::Null) => true,
        (Value::Bool(x), Value::Bool(y)) => x == y,
        (Value::Number(x), Value::Number(y)) => same_json_number(x, y),
        (Value::String(x), Value::String(y)) => x == y,
        (Value::Array(xs), Value::Array(ys)) => {
            xs.len() == ys.len() && xs.iter().zip(ys.iter()).all(|(x, y)| same_json(x, y))
        }
        (Value::Object(ma), Value::Object(mb)) => {
            ma.len() == mb.len()
                && ma
                    .iter()
                    .all(|(k, va)| mb.get(k).is_some_and(|vb| same_json(va, vb)))
        }
        _ => false,
    }
}

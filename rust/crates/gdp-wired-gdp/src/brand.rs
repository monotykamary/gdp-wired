//! Zero-cost invariant lifetime branding (`Brand`, `Named`, `name`, `name2`, `name3`).
//!
//! Inspired by `ghost-cell`, `generativity`, and `@gdp-ts/core`: each call to [`name`],
//! [`name2`], or [`name3`] introduces fresh, universally quantified, **invariant** lifetimes
//! so values from distinct scopes can never unify or be swapped at compile time.

use std::fmt;
use std::marker::PhantomData;

/// Zero-sized invariant lifetime brand.
///
/// The `PhantomData<fn(&'id ()) -> &'id ()>` makes `'id` strictly invariant, so the Rust
/// type checker will never coerce `Brand<'a>` into `Brand<'b>` even when `'a: 'b`.
///
/// `Brand` has no public constructor and does not implement `Default`; the only way to
/// obtain a `Brand<'id>` is via [`Named::brand`] inside a [`name`] / [`name2`] / [`name3`] scope.
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct Brand<'id>(PhantomData<fn(&'id ()) -> &'id ()>);

impl<'id> Brand<'id> {
    #[inline]
    pub(crate) const fn new() -> Self {
        Self(PhantomData)
    }
}

impl fmt::Debug for Brand<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("Brand")
    }
}

/// A value of type `T` tagged with a fresh, unforgeable, invariant lifetime `'id`.
///
/// Because [`Brand<'id>`] is a 1-aligned zero-sized type and `Named` is `#[repr(transparent)]`,
/// `Named<'id, T>` has the exact same size, alignment, and ABI as `T`.
///
/// The underlying value is exposed immutably via [`Named::value`] (never `&mut T`) so proofs
/// established about `'id` cannot be invalidated by mutating the named value in place.
#[repr(transparent)]
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct Named<'id, T> {
    value: T,
    _brand: Brand<'id>,
}

impl<'id, T> Named<'id, T> {
    #[inline]
    pub(crate) const fn new(value: T) -> Self {
        Self { value, _brand: Brand::new() }
    }

    /// Borrow the underlying value.
    #[inline]
    pub const fn value(&self) -> &T {
        &self.value
    }

    /// Consume the branded wrapper and return the underlying value.
    #[inline]
    pub fn into_inner(self) -> T {
        self.value
    }

    /// Extract a copyable zero-sized [`Brand<'id>`] carrying the same invariant lifetime.
    ///
    /// Useful for minting a [`Proof`](crate::Proof) tied to `'id` without keeping a borrow
    /// alive on `self`.
    #[inline]
    pub const fn brand(&self) -> Brand<'id> {
        self._brand
    }
}

impl<T> AsRef<T> for Named<'_, T> {
    #[inline]
    fn as_ref(&self) -> &T {
        &self.value
    }
}

impl<T: fmt::Debug> fmt::Debug for Named<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Named").field(&self.value).finish()
    }
}

impl<T: fmt::Display> fmt::Display for Named<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.value, f)
    }
}

/// Mint a fresh generative lifetime `'id` for `value` and run `f` within that scope.
///
/// This (together with [`name2`] and [`name3`]) is the **only** way to construct a
/// [`Named<'id, T>`]. Neither the `Named` value nor any [`Proof`](crate::Proof) mentioning
/// `'id` may escape the closure.
///
/// # Soundness (invariance & non-escape)
///
/// Nested `name` calls cannot coerce an outer `Named<'a, T>` into an inner `Named<'b, T>`
/// even though `'a: 'b`:
///
/// ```compile_fail,E0521
/// use gdp_wired_gdp::{name, Named};
///
/// fn same_brand<'id>(_a: &Named<'id, u64>, _b: &Named<'id, u64>) {}
///
/// name(1u64, |outer| {
///     name(2u64, |inner| {
///         same_brand(&outer, &inner);
///     });
/// });
/// ```
///
/// A branded value cannot escape its `name` scope:
///
/// ```compile_fail
/// use gdp_wired_gdp::name;
///
/// let escaped = name(42u64, |x| x);
/// let _ = escaped;
/// ```
#[inline]
pub fn name<T, R>(value: T, f: impl for<'id> FnOnce(Named<'id, T>) -> R) -> R {
    f(Named::new(value))
}

/// Mint two distinct generative lifetimes `'a` and `'b` for `(a, b)` and run `f`.
///
/// Passing `(&user, &doc)` in the exact proven order compiles and runs with zero overhead:
///
/// ```
/// use gdp_wired_gdp::{
///     define_proof, name2, Cond, Env, Guard, Named, Proof, Request, RuleBuilder, Verdict,
/// };
///
/// define_proof!(pub struct CanRead;);
///
/// fn read_doc<'a, 'b, 'u, 'd>(
///     user: &'a Named<'u, u64>,
///     doc: &'b Named<'d, u64>,
///     _proof: Proof<CanRead, (&'a Named<'u, u64>, &'b Named<'d, u64>)>,
/// ) -> (u64, u64) {
///     (*user.value(), *doc.value())
/// }
///
/// let mut r = RuleBuilder::new("allow");
/// r.flag("ok", Cond::yes());
/// let law = r.law("trivial", Cond::yes());
/// let guard = Guard::new(
///     CanRead::prover(),
///     r.build(),
///     "ok",
///     Env::new(),
///     vec![law],
///     |_, _| Verdict::proven_checked(None),
/// )
/// .unwrap();
///
/// let out = name2(7u64, 42u64, |user, doc| {
///     let proof = guard.mint(&Request::default(), (&user, &doc)).unwrap();
///     read_doc(&user, &doc, proof)
/// });
/// assert_eq!(out, (7, 42));
/// ```
///
/// Because `'a` and `'b` are distinct invariant lifetimes, swapping `user` and `doc` when
/// passing a [`Proof`](crate::Proof) about `(&user, &doc)` is rejected by `rustc`:
///
/// ```compile_fail
/// use gdp_wired_gdp::{
///     define_proof, name2, Cond, Env, Guard, Named, Proof, Request, RuleBuilder, Verdict,
/// };
///
/// define_proof!(pub struct CanRead;);
///
/// fn read_doc<'a, 'b, 'u, 'd>(
///     user: &'a Named<'u, u64>,
///     doc: &'b Named<'d, u64>,
///     _proof: Proof<CanRead, (&'a Named<'u, u64>, &'b Named<'d, u64>)>,
/// ) -> (u64, u64) {
///     (*user.value(), *doc.value())
/// }
///
/// let mut r = RuleBuilder::new("allow");
/// r.flag("ok", Cond::yes());
/// let law = r.law("trivial", Cond::yes());
/// let guard = Guard::new(
///     CanRead::prover(),
///     r.build(),
///     "ok",
///     Env::new(),
///     vec![law],
///     |_, _| Verdict::proven_checked(None),
/// )
/// .unwrap();
///
/// name2(7u64, 42u64, |user, doc| {
///     let proof = guard.mint(&Request::default(), (&user, &doc)).unwrap();
///     // Swapping `user` and `doc` fails to compile because `'u` and `'d` are invariant!
///     let _ = read_doc(&doc, &user, proof);
/// });
/// ```
#[inline]
pub fn name2<A, B, R>(
    a: A,
    b: B,
    f: impl for<'a, 'b> FnOnce(Named<'a, A>, Named<'b, B>) -> R,
) -> R {
    f(Named::new(a), Named::new(b))
}

/// Mint three distinct generative lifetimes `'a`, `'b`, and `'c` for `(a, b, c)` and run `f`.
#[inline]
pub fn name3<A, B, C, R>(
    a: A,
    b: B,
    c: C,
    f: impl for<'a, 'b, 'c> FnOnce(Named<'a, A>, Named<'b, B>, Named<'c, C>) -> R,
) -> R {
    f(Named::new(a), Named::new(b), Named::new(c))
}

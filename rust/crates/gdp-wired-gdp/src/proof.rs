//! Zero-sized [`Proof`], sealed [`Prover`] authority, [`ProofTag`] trait, and [`define_proof!`].
//!
//! Mirrors `@gdp-ts/core`'s private `defineProof('Tag')`: a trusted module declares a public
//! proof tag with [`define_proof!`], keeps its [`Prover<Tag>`] capability module-private, and
//! hands it to a [`Guard`](crate::Guard) or [`Gate`](crate::Gate) which proves the check's
//! laws and mints zero-sized [`Proof<Tag, Names>`] witnesses only when the proven flag holds.

use std::any::type_name;
use std::cmp::Ordering;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::marker::PhantomData;

/// Marker trait implemented by proof tags declared via [`define_proof!`].
///
/// A proof tag declared with [`define_proof!`] has a private `_seal: ()` field and no
/// `Default` / `Copy` / `Clone` implementation, so code outside the declaring module can
/// name the tag type (for [`Proof<Tag, Names>`] signatures) without ever being able to
/// instantiate a `Tag` value or forge a [`Prover<Tag>`].
pub trait ProofTag: Sized + 'static {
    /// Human-readable proof tag name (matches `gdp-ts`'s `kind`).
    const NAME: &'static str;
}

/// Zero-sized capability token authorizing creation of a [`Guard`](crate::Guard) or
/// [`Gate`](crate::Gate) that mints [`Proof<Tag, Names>`].
///
/// Construct a `Prover<Tag>` inside your trusted module via [`define_proof!`], which
/// generates a module-private `Tag::prover()` associated function.
///
/// External modules cannot call `Tag::prover()` or forge `Prover<Tag>`:
///
/// ```compile_fail,E0624
/// mod auth {
///     gdp_wired_gdp::define_proof!(pub struct CanRead;);
/// }
///
/// // `CanRead::prover` is private to `mod auth`.
/// let _forged = auth::CanRead::prover();
/// ```
///
/// Nor can they instantiate `Tag` directly to pass to [`Prover::new`]:
///
/// ```compile_fail,E0451
/// mod auth {
///     gdp_wired_gdp::define_proof!(pub struct CanRead;);
/// }
/// use gdp_wired_gdp::Prover;
///
/// // `_seal` is private to `mod auth`.
/// let _forged = Prover::new(auth::CanRead { _seal: () });
/// ```
pub struct Prover<Tag> {
    _marker: PhantomData<fn() -> Tag>,
}

impl<Tag> Clone for Prover<Tag> {
    #[inline]
    fn clone(&self) -> Self {
        *self
    }
}

impl<Tag> Copy for Prover<Tag> {}

impl<Tag> fmt::Debug for Prover<Tag> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Prover<{}>", type_name::<Tag>())
    }
}

impl<Tag: ProofTag> Prover<Tag> {
    /// Construct a `Prover<Tag>` from an unforgeable witness value of `Tag`.
    ///
    /// Because [`define_proof!`] gives `Tag` a private `_seal: ()` field and no public
    /// constructors, only the declaring module can build a `Tag` value and call this.
    #[inline]
    pub const fn new(witness: Tag) -> Self {
        let _ = std::mem::ManuallyDrop::new(witness);
        Self { _marker: PhantomData }
    }

    /// Return the human-readable tag name (`Tag::NAME`).
    #[inline]
    pub const fn kind(&self) -> &'static str {
        Tag::NAME
    }
}

impl<Tag> Prover<Tag> {
    /// Internal minting hook used solely by verified [`Guard`](crate::Guard) and
    /// [`Gate`](crate::Gate) instances inside `gdp-wired-gdp`.
    #[inline]
    pub(crate) const fn mint_proof<Names>(&self) -> Proof<Tag, Names> {
        Proof::new()
    }
}

/// A strictly zero-sized (`size_of == 0`) logical witness that `Tag` holds for `Names`.
///
/// `Proof` has a private constructor and no `Default` / `Deserialize` implementation:
/// code outside `gdp-wired-gdp` can never forge a `Proof`, and inside `gdp-wired-gdp` a
/// `Proof` is minted exclusively by a verified [`Guard`](crate::Guard) or [`Gate`](crate::Gate)
/// when the proven flag evaluates to true.
///
/// `Proof<Tag, Names>` is unconditionally `Copy`, `Clone`, `Debug`, `Eq`, `Ord`, `Hash`,
/// `Send`, and `Sync`, regardless of bounds on `Tag` or `Names`, and preserves the lifetime
/// invariance of any [`Named`](crate::Named) or [`Brand`](crate::Brand) appearing in `Names`.
///
/// ```compile_fail,E0451
/// use gdp_wired_gdp::{define_proof, Proof};
/// use std::marker::PhantomData;
///
/// define_proof!(pub struct CanRead;);
///
/// // `_marker` is private; proofs cannot be constructed directly.
/// let _forged: Proof<CanRead, ()> = Proof { _marker: PhantomData };
/// ```
pub struct Proof<Tag, Names> {
    _marker: PhantomData<fn() -> (Tag, Names)>,
}

impl<Tag, Names> Proof<Tag, Names> {
    #[inline]
    pub(crate) const fn new() -> Self {
        Self { _marker: PhantomData }
    }
}

impl<Tag: ProofTag, Names> Proof<Tag, Names> {
    /// Return the proof tag's declared name (matches `gdp-ts`'s `proof.kind`).
    #[inline]
    pub const fn kind(&self) -> &'static str {
        Tag::NAME
    }
}

impl<Tag, Names> Clone for Proof<Tag, Names> {
    #[inline]
    fn clone(&self) -> Self {
        *self
    }
}

impl<Tag, Names> Copy for Proof<Tag, Names> {}

impl<Tag, Names> PartialEq for Proof<Tag, Names> {
    #[inline]
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

impl<Tag, Names> Eq for Proof<Tag, Names> {}

impl<Tag, Names> PartialOrd for Proof<Tag, Names> {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl<Tag, Names> Ord for Proof<Tag, Names> {
    #[inline]
    fn cmp(&self, _other: &Self) -> Ordering {
        Ordering::Equal
    }
}

impl<Tag, Names> Hash for Proof<Tag, Names> {
    #[inline]
    fn hash<H: Hasher>(&self, _state: &mut H) {}
}

impl<Tag, Names> fmt::Debug for Proof<Tag, Names> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Proof<{}>", type_name::<Tag>())
    }
}

/// Declare one or more sealed proof tags with a module-private [`Prover`] constructor.
///
/// # Forms
///
/// - `define_proof!(pub struct CanRead;);` — declares `pub struct CanRead` with a private
///   `_seal: ()` field, implements [`ProofTag`], and adds a **module-private**
///   `const fn CanRead::prover() -> Prover<CanRead>`.
/// - `define_proof!(pub struct CanRead => CAN_READ;);` — additionally binds a
///   module-private `const CAN_READ: Prover<CanRead> = CanRead::prover();`.
/// - Multiple declarations can be placed in a single invocation.
///
/// # Example
///
/// ```
/// mod auth {
///     use gdp_wired_gdp::{define_proof, Prover};
///
///     define_proof!(
///         /// Proof that a user may read a document.
///         pub struct CanRead;
///         /// Proof that a user may edit a document.
///         pub struct CanWrite => CAN_WRITE;
///     );
///
///     pub fn _check_internal() -> (Prover<CanRead>, Prover<CanWrite>) {
///         (CanRead::prover(), CAN_WRITE)
///     }
/// }
/// ```
#[macro_export]
macro_rules! define_proof {
    () => {};
    (
        $(#[$meta:meta])*
        $vis:vis struct $name:ident ;
        $($rest:tt)*
    ) => {
        $(#[$meta])*
        #[derive(::core::fmt::Debug)]
        $vis struct $name {
            _seal: (),
        }

        impl $crate::ProofTag for $name {
            const NAME: &'static str = ::core::stringify!($name);
        }

        impl $name {
            /// Obtain the module-private [`Prover`]($crate::Prover) capability token
            /// for this proof tag.
            #[allow(dead_code)]
            #[inline]
            const fn prover() -> $crate::Prover<Self> {
                $crate::Prover::new(Self { _seal: () })
            }
        }

        $crate::define_proof!($($rest)*);
    };
    (
        $(#[$meta:meta])*
        $vis:vis struct $name:ident => $prover:ident ;
        $($rest:tt)*
    ) => {
        $crate::define_proof!($(#[$meta])* $vis struct $name;);

        #[allow(dead_code)]
        const $prover: $crate::Prover<$name> = $name::prover();

        $crate::define_proof!($($rest)*);
    };
}

//! Zero-cost branded interior mutability ([`GhostToken`] and [`GhostCell`]), built on
//! [`Brand<'id>`](crate::Brand).
//!
//! Inspired by Yanovski et al., *"GhostCell: Separating Permissions from Data in Rust"*
//! (ICFP 2021):
//!
//! - [`GhostToken<'id>`] is a zero-sized (`size_of == 0`, `align_of == 1`), non-`Copy`,
//!   non-`Clone` capability minted exclusively inside [`GhostToken::new`] with a fresh,
//!   universally quantified, **invariant** lifetime `'id`.
//! - [`GhostCell<'id, T>`] is `#[repr(transparent)]` over `UnsafeCell<T>` tagged with
//!   `PhantomData<Brand<'id>>` (`size_of::<GhostCell<'_, T>>() == size_of::<T>()`).
//! - Reading any [`GhostCell<'id, T>`] requires `&GhostToken<'id>`, and mutating any
//!   [`GhostCell<'id, T>`] requires `&mut GhostToken<'id>`. Because each `'id` has at most one
//!   token in existence, Rust's borrow checker enforces aliasing XOR mutability across all cells
//!   sharing `'id` at compile time with **zero** runtime borrow flags or checks.

use crate::Brand;
use std::cell::UnsafeCell;
use std::fmt;
use std::marker::PhantomData;

/// Unique zero-sized capability token controlling shared and exclusive access to every
/// [`GhostCell<'id, T>`] branded with the same invariant lifetime `'id`.
///
/// `GhostToken` intentionally does **not** implement `Copy`, `Clone`, or `Default`: uniqueness
/// of the token per generative lifetime `'id` is what makes `&mut GhostToken<'id>` a sound
/// proof of exclusive access to all cells of brand `'id`.
///
/// # Soundness (non-escape & non-unification)
///
/// A `GhostToken` cannot escape its [`GhostToken::new`] scope:
///
/// ```compile_fail
/// use gdp_wired_gdp::ghost_cell::GhostToken;
///
/// let escaped = GhostToken::new(|token| token);
/// let _ = escaped;
/// ```
///
/// Two distinct [`GhostToken::new`] scopes produce distinct invariant brands and cannot
/// cross-borrow each other's [`GhostCell`]s:
///
/// ```compile_fail
/// use gdp_wired_gdp::ghost_cell::{GhostCell, GhostToken};
///
/// GhostToken::new(|tok1| {
///     let cell1 = GhostCell::new(10u32);
///     GhostToken::new(|tok2| {
///         // Fails to compile: `tok2` has a different invariant brand than `cell1`.
///         let _ = cell1.borrow(&tok2);
///     });
///     let _ = cell1.borrow(&tok1);
/// });
/// ```
///
/// Simultaneous shared [`GhostCell::borrow`] and mutable [`GhostCell::borrow_mut`] on the same
/// token is rejected by the borrow checker:
///
/// ```compile_fail
/// use gdp_wired_gdp::ghost_cell::{GhostCell, GhostToken};
///
/// GhostToken::new(|mut tok| {
///     let cell = GhostCell::new(1u32);
///     let r = cell.borrow(&tok);
///     let m = cell.borrow_mut(&mut tok);
///     *m += *r;
/// });
/// ```
pub struct GhostToken<'id> {
    brand: Brand<'id>,
}

impl<'id> GhostToken<'id> {
    /// Mint a fresh, unique [`GhostToken<'id>`] for an invariant generative lifetime `'id` and
    /// execute `f` within that scope.
    ///
    /// Neither the `GhostToken<'id>` nor any [`GhostCell<'id, T>`] mentioning `'id` may escape
    /// the closure.
    #[inline]
    #[allow(clippy::new_ret_no_self)]
    pub fn new<R>(f: impl for<'brand> FnOnce(GhostToken<'brand>) -> R) -> R {
        f(GhostToken {
            brand: Brand::new(),
        })
    }

    /// Return the copyable zero-sized [`Brand<'id>`] associated with this token.
    #[inline]
    pub const fn brand(&self) -> Brand<'id> {
        self.brand
    }
}

impl fmt::Debug for GhostToken<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("GhostToken")
    }
}

/// Zero-overhead interior-mutable cell whose borrows are governed statically by a
/// [`GhostToken<'id>`].
///
/// Because [`Brand<'id>`] is a 1-aligned zero-sized type and `GhostCell` is
/// `#[repr(transparent)]` over `UnsafeCell<T>`, `GhostCell<'id, T>` has the exact same size,
/// alignment, and ABI as `T`.
#[repr(transparent)]
pub struct GhostCell<'id, T: ?Sized> {
    _brand: PhantomData<Brand<'id>>,
    value: UnsafeCell<T>,
}

// SAFETY: `GhostCell<'id, T>` owns a `T` and carries only a zero-sized lifetime brand.
// Moving a `GhostCell<'id, T>` to another thread is sound whenever `T: Send`.
unsafe impl<'id, T: ?Sized + Send> Send for GhostCell<'id, T> {}

// SAFETY: Sharing `&GhostCell<'id, T>` across threads permits:
// 1. Concurrent shared reads `&T` via `GhostCell::borrow` (requires `T: Sync`).
// 2. Exclusive mutation `&mut T` and moving `T` out/in via `GhostCell::replace` / `take` on any
//    thread that holds `&mut GhostToken<'id>` (requires `T: Send`).
// Requiring `T: Send + Sync` (Yanovski et al., ICFP 2021) ensures both are sound.
unsafe impl<'id, T: ?Sized + Send + Sync> Sync for GhostCell<'id, T> {}

impl<'id, T> GhostCell<'id, T> {
    /// Wrap `value` in a new [`GhostCell<'id, T>`].
    #[inline]
    pub const fn new(value: T) -> Self {
        Self {
            _brand: PhantomData,
            value: UnsafeCell::new(value),
        }
    }

    /// Consume the cell and return the inner value without needing the [`GhostToken<'id>`].
    #[inline]
    pub fn into_inner(self) -> T {
        self.value.into_inner()
    }

    /// Replace the contained value with `value`, returning the previous value.
    #[inline]
    pub fn replace(&self, token: &mut GhostToken<'id>, value: T) -> T {
        std::mem::replace(self.borrow_mut(token), value)
    }

    /// Replace the contained value with `T::default()`, returning the previous value.
    #[inline]
    pub fn take(&self, token: &mut GhostToken<'id>) -> T
    where
        T: Default,
    {
        self.replace(token, T::default())
    }
}

impl<'id, T: ?Sized> GhostCell<'id, T> {
    /// Immutably borrow the contained value using a shared borrow of the matching
    /// [`GhostToken<'id>`].
    ///
    /// Multiple cells of the same brand `'id` (or even the same cell) may be immutably borrowed
    /// concurrently while `&GhostToken<'id>` is held.
    #[inline]
    pub fn borrow<'a>(&'a self, _token: &'a GhostToken<'id>) -> &'a T {
        // SAFETY: Holding `&'a GhostToken<'id>` guarantees that no `&mut GhostToken<'id>` for
        // the same invariant brand `'id` can exist during `'a`, because `GhostToken<'id>` is
        // unique (non-`Copy`, non-`Clone`) and unforgeable. Therefore no mutable reference to
        // `self.value` can coexist with the returned `&'a T`.
        unsafe { &*self.value.get() }
    }

    /// Mutably borrow the contained value using an exclusive borrow of the matching
    /// [`GhostToken<'id>`].
    #[inline]
    pub fn borrow_mut<'a>(&'a self, _token: &'a mut GhostToken<'id>) -> &'a mut T {
        // SAFETY: Because `GhostToken<'id>` is unique per invariant brand `'id` (non-`Copy`,
        // non-`Clone`) and unforgeable, holding `&'a mut GhostToken<'id>` guarantees exclusive
        // access to every `GhostCell<'id, _>` for the duration of `'a`. Therefore no other
        // shared or mutable reference to `self.value` can coexist with the returned `&'a mut T`.
        unsafe { &mut *self.value.get() }
    }

    /// Reinterpret a unique mutable reference `&mut T` as `&GhostCell<'id, T>` with zero copy.
    #[inline]
    pub fn from_mut(value: &mut T) -> &Self {
        // SAFETY: `GhostCell<'id, T>` is `#[repr(transparent)]` over `UnsafeCell<T>`, which is
        // `#[repr(transparent)]` over `T`. `value` is uniquely borrowed for the returned
        // lifetime, and casting `*mut T -> *const Self` preserves provenance and DST metadata.
        unsafe { &*(value as *mut T as *const Self) }
    }

    /// Borrow the inner value mutably when already holding unique `&mut GhostCell<'id, T>` access
    /// (does not require the [`GhostToken<'id>`]).
    #[inline]
    pub fn get_mut(&mut self) -> &mut T {
        self.value.get_mut()
    }
}

impl<'id, T> GhostCell<'id, [T]> {
    /// Reinterpret a `&GhostCell<'id, [T]>` as a slice of element cells `&[GhostCell<'id, T>]`.
    ///
    /// Callable as either `slice_cell.as_slice_of_cells()` or
    /// `GhostCell::as_slice_of_cells(slice_cell)`.
    #[inline]
    pub fn as_slice_of_cells(&self) -> &[GhostCell<'id, T>] {
        let ptr: *mut [T] = self.value.get();
        let len = ptr.len();
        // SAFETY:
        // - `GhostCell<'id, T>` is `#[repr(transparent)]` over `UnsafeCell<T>` (which is
        //   `#[repr(transparent)]` over `T`), so `[GhostCell<'id, T>]` has identical size,
        //   alignment, and stride to `[T]` and `GhostCell<'id, [T]>`.
        // - `ptr` originates from `UnsafeCell::get()`, preserving interior-mutability provenance
        //   and valid alignment for `len` contiguous `T` elements (including when `len == 0`).
        // - `len` is extracted directly from fat-pointer metadata without constructing an
        //   intermediate `&[T]` reference, keeping provenance clean under Stacked/Tree Borrows
        //   and Miri.
        // - The returned slice lifetime is tied to `&self`, and all reads/writes to individual
        //   element cells still require `&GhostToken<'id>` / `&mut GhostToken<'id>`.
        unsafe { std::slice::from_raw_parts(ptr as *const GhostCell<'id, T>, len) }
    }
}

impl<'id, T: Default> Default for GhostCell<'id, T> {
    #[inline]
    fn default() -> Self {
        Self::new(T::default())
    }
}

impl<'id, T> From<T> for GhostCell<'id, T> {
    #[inline]
    fn from(value: T) -> Self {
        Self::new(value)
    }
}

impl<T: ?Sized> fmt::Debug for GhostCell<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("GhostCell { .. }")
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::Cell;
    use std::mem::{align_of, size_of};
    use std::rc::Rc;

    #[test]
    fn zero_cost_layout_and_alignment() {
        assert_eq!(size_of::<GhostToken<'_>>(), 0);
        assert_eq!(align_of::<GhostToken<'_>>(), 1);
        assert_eq!(size_of::<GhostCell<'_, u8>>(), size_of::<u8>());
        assert_eq!(size_of::<GhostCell<'_, u64>>(), size_of::<u64>());
        assert_eq!(size_of::<GhostCell<'_, String>>(), size_of::<String>());
        assert_eq!(size_of::<GhostCell<'_, [u64; 4]>>(), size_of::<[u64; 4]>());
        assert_eq!(align_of::<GhostCell<'_, u128>>(), align_of::<u128>());
    }

    #[test]
    fn send_sync_static_assertions() {
        fn assert_send<T: Send + ?Sized>() {}
        fn assert_sync<T: Sync + ?Sized>() {}
        fn assert_send_sync<T: Send + Sync + ?Sized>() {}

        assert_send_sync::<GhostToken<'static>>();
        assert_send_sync::<GhostCell<'static, u64>>();
        assert_send_sync::<GhostCell<'static, String>>();
        assert_send_sync::<GhostCell<'static, [u64]>>();

        // `Cell<u64>` is `Send` but `!Sync`: `GhostCell<'_, Cell<u64>>` is `Send`.
        assert_send::<GhostCell<'static, Cell<u64>>>();
        // `GhostToken` is usable across shared references.
        assert_sync::<GhostToken<'static>>();
    }

    #[test]
    fn basic_borrow_replace_take_from_mut_and_brand() {
        let final_val = GhostToken::new(|mut token| {
            let brand_copy = token.brand();
            assert_eq!(size_of::<Brand<'_>>(), 0);
            assert_eq!(brand_copy, token.brand());

            let a = GhostCell::new(10u32);
            let b = GhostCell::from(20u32);

            // Simultaneous shared borrows of multiple cells via `&token`.
            let ra = a.borrow(&token);
            let rb = b.borrow(&token);
            assert_eq!(*ra + *rb, 30);

            // Exclusive mutation via `&mut token`.
            *a.borrow_mut(&mut token) += 5;
            assert_eq!(*a.borrow(&token), 15);

            // `replace` and `take`.
            let prev = a.replace(&mut token, 99);
            assert_eq!(prev, 15);
            assert_eq!(a.take(&mut token), 99);
            assert_eq!(*a.borrow(&token), 0);

            // `from_mut` zero-copy reinterpretation.
            let mut raw = String::from("hello");
            let cell_ref: &GhostCell<'_, String> = GhostCell::from_mut(&mut raw);
            cell_ref.borrow_mut(&mut token).push_str(" world");
            assert_eq!(cell_ref.borrow(&token), "hello world");
            assert_eq!(raw, "hello world");

            // `get_mut` and `into_inner`.
            let mut owned = GhostCell::new(41u32);
            *owned.get_mut() += 1;
            owned.into_inner()
        });
        assert_eq!(final_val, 42);
    }

    #[test]
    fn doubly_linked_cyclic_graph_mutation_without_refcell() {
        // 1. Index-based doubly-linked cyclic ring stored in a shared `Vec<GhostCell<Node>>`.
        struct IdxNode {
            value: i32,
            prev: usize,
            next: usize,
        }

        GhostToken::new(|mut token| {
            let graph: Vec<GhostCell<'_, IdxNode>> = vec![
                GhostCell::new(IdxNode { value: 1, prev: 2, next: 1 }),
                GhostCell::new(IdxNode { value: 2, prev: 0, next: 2 }),
                GhostCell::new(IdxNode { value: 3, prev: 1, next: 0 }),
            ];

            // Splice node 1 out of the 3-node cycle without `RefCell` or runtime borrow counts.
            let (prev_idx, next_idx) = {
                let n1 = graph[1].borrow(&token);
                (n1.prev, n1.next)
            };
            graph[prev_idx].borrow_mut(&mut token).next = next_idx;
            graph[next_idx].borrow_mut(&mut token).prev = prev_idx;

            // Walk the remaining 2-node cycle and mutate every node in place.
            let mut cur = 0;
            let mut visited = Vec::new();
            for _ in 0..4 {
                let node = graph[cur].borrow_mut(&mut token);
                node.value *= 10;
                visited.push(node.value);
                cur = node.next;
            }
            assert_eq!(visited, vec![10, 30, 100, 300]);
            assert_eq!(graph[0].borrow(&token).prev, 2);
            assert_eq!(graph[2].borrow(&token).next, 0);
        });

        // 2. Pointer-aliased `Rc<GhostCell<'id, RcNode<'id>>>` doubly-linked cycle (broken
        //    cleanly before scope exit so Miri reports zero leaks).
        struct RcNode<'id> {
            val: u32,
            prev: Option<Rc<GhostCell<'id, RcNode<'id>>>>,
            next: Option<Rc<GhostCell<'id, RcNode<'id>>>>,
        }

        GhostToken::new(|mut token| {
            let n0 = Rc::new(GhostCell::new(RcNode { val: 1, prev: None, next: None }));
            let n1 = Rc::new(GhostCell::new(RcNode { val: 2, prev: None, next: None }));
            let n2 = Rc::new(GhostCell::new(RcNode { val: 3, prev: None, next: None }));

            n0.borrow_mut(&mut token).next = Some(Rc::clone(&n1));
            n0.borrow_mut(&mut token).prev = Some(Rc::clone(&n2));
            n1.borrow_mut(&mut token).next = Some(Rc::clone(&n2));
            n1.borrow_mut(&mut token).prev = Some(Rc::clone(&n0));
            n2.borrow_mut(&mut token).next = Some(Rc::clone(&n0));
            n2.borrow_mut(&mut token).prev = Some(Rc::clone(&n1));

            // Traverse forward 3 hops via shared `&token` and sum values.
            let mut sum = 0u32;
            let mut cur = Rc::clone(&n0);
            for _ in 0..3 {
                let next = {
                    let borrowed = cur.borrow(&token);
                    sum += borrowed.val;
                    Rc::clone(borrowed.next.as_ref().unwrap())
                };
                cur = next;
            }
            assert_eq!(sum, 6);

            // Mutate through aliased `Rc` handles.
            let n1_via_n0 = Rc::clone(n0.borrow(&token).next.as_ref().unwrap());
            n1_via_n0.borrow_mut(&mut token).val = 20;
            assert_eq!(n1.borrow(&token).val, 20);

            // Break cycles before dropping to remain 100% leak-free under Miri.
            for node in [&n0, &n1, &n2] {
                let n = node.borrow_mut(&mut token);
                n.prev = None;
                n.next = None;
            }
        });
    }

    #[test]
    fn as_slice_of_cells_from_mut_and_unsized_coercion() {
        GhostToken::new(|mut token| {
            // Via `GhostCell::from_mut` on a mutable slice.
            let mut data = [10i32, 20, 30, 40];
            let slice_cell: &GhostCell<'_, [i32]> = GhostCell::from_mut(&mut data[..]);
            let cells = GhostCell::as_slice_of_cells(slice_cell);
            assert_eq!(cells.len(), 4);

            // Read multiple elements simultaneously via `&token`.
            let (first, last) = (cells[0].borrow(&token), cells[3].borrow(&token));
            assert_eq!(*first + *last, 50);

            // Mutate individual element cells sequentially via `&mut token`.
            for (i, cell) in cells.iter().enumerate() {
                *cell.borrow_mut(&mut token) += i as i32;
            }
            assert_eq!(data, [10, 21, 32, 43]);

            // Via unsized coercion `&GhostCell<'id, [T; N]>` -> `&GhostCell<'id, [T]>`.
            let arr_cell = GhostCell::new([1u64, 2, 3]);
            let coerced: &GhostCell<'_, [u64]> = &arr_cell;
            let elem_cells = coerced.as_slice_of_cells();
            elem_cells[1].replace(&mut token, 99);
            assert_eq!(*arr_cell.borrow(&token), [1, 99, 3]);

            // Empty slice edge case (Miri-clean non-null aligned dangling pointer).
            let mut empty: [u64; 0] = [];
            let empty_cell: &GhostCell<'_, [u64]> = GhostCell::from_mut(&mut empty[..]);
            assert!(GhostCell::as_slice_of_cells(empty_cell).is_empty());
        });
    }
}

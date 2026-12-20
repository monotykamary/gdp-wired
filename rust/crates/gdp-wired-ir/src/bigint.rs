//! Zero-dependency arbitrary-precision signed integer (`BigInt`) and exact rational (`BigRat`)
//! matching `gdp-wired`'s `BigInt` and `Rat` semantics without external math crate dependencies.

use serde::{Deserialize, Deserializer, Serialize, Serializer};
use std::cmp::Ordering;
use std::fmt;
use std::ops::{Add, Div, Mul, Neg, Rem, Sub};
use std::str::FromStr;

const BASE: u64 = 1_000_000_000; // 10^9 limbs (base-10^9 makes decimal parse/format trivial & fast)

#[derive(Clone, Eq, PartialEq, Hash, Default)]
pub struct BigInt {
    neg: bool,
    /// Little-endian base-10^9 digits; zero has `limbs.is_empty()` and `neg == false`.
    limbs: Vec<u32>,
}

impl BigInt {
    pub const fn zero() -> Self {
        Self { neg: false, limbs: Vec::new() }
    }

    pub fn one() -> Self {
        Self::from(1i64)
    }

    pub fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }

    pub fn is_negative(&self) -> bool {
        self.neg && !self.limbs.is_empty()
    }

    pub fn is_positive(&self) -> bool {
        !self.neg && !self.limbs.is_empty()
    }

    pub fn abs(&self) -> Self {
        Self { neg: false, limbs: self.limbs.clone() }
    }

    pub fn signum(&self) -> i8 {
        if self.limbs.is_empty() {
            0
        } else if self.neg {
            -1
        } else {
            1
        }
    }

    fn normalize(&mut self) {
        while self.limbs.last() == Some(&0) {
            self.limbs.pop();
        }
        if self.limbs.is_empty() {
            self.neg = false;
        }
    }

    pub fn to_i64(&self) -> Option<i64> {
        self.to_i128().and_then(|v| i64::try_from(v).ok())
    }

    pub fn to_u64(&self) -> Option<u64> {
        if self.neg {
            return None;
        }
        self.to_i128().and_then(|v| u64::try_from(v).ok())
    }

    pub fn to_i128(&self) -> Option<i128> {
        let mut acc: i128 = 0;
        for &d in self.limbs.iter().rev() {
            acc = acc.checked_mul(BASE as i128)?;
            if self.neg {
                acc = acc.checked_sub(d as i128)?;
            } else {
                acc = acc.checked_add(d as i128)?;
            }
        }
        Some(acc)
    }

    fn cmp_mag(a: &[u32], b: &[u32]) -> Ordering {
        match a.len().cmp(&b.len()) {
            Ordering::Equal => {
                for (&x, &y) in a.iter().rev().zip(b.iter().rev()) {
                    match x.cmp(&y) {
                        Ordering::Equal => continue,
                        ord => return ord,
                    }
                }
                Ordering::Equal
            }
            ord => ord,
        }
    }

    fn add_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
        let n = a.len().max(b.len());
        let mut out = Vec::with_capacity(n + 1);
        let mut carry = 0u64;
        for i in 0..n {
            let s = a.get(i).copied().unwrap_or(0) as u64
                + b.get(i).copied().unwrap_or(0) as u64
                + carry;
            if s >= BASE {
                out.push((s - BASE) as u32);
                carry = 1;
            } else {
                out.push(s as u32);
                carry = 0;
            }
        }
        if carry > 0 {
            out.push(carry as u32);
        }
        out
    }

    /// Assumes |a| >= |b|
    fn sub_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
        let mut out = Vec::with_capacity(a.len());
        let mut borrow = 0i64;
        for (i, &ai) in a.iter().enumerate() {
            let mut d = ai as i64 - b.get(i).copied().unwrap_or(0) as i64 - borrow;
            if d < 0 {
                d += BASE as i64;
                borrow = 1;
            } else {
                borrow = 0;
            }
            out.push(d as u32);
        }
        while out.last() == Some(&0) {
            out.pop();
        }
        out
    }

    fn mul_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
        if a.is_empty() || b.is_empty() {
            return Vec::new();
        }
        let mut out = vec![0u64; a.len() + b.len()];
        for (i, &x) in a.iter().enumerate() {
            let mut carry = 0u128;
            let x = x as u128;
            for (j, &y) in b.iter().enumerate() {
                let prod = out[i + j] as u128 + x * (y as u128) + carry;
                out[i + j] = (prod % (BASE as u128)) as u64;
                carry = prod / (BASE as u128);
            }
            let mut k = i + b.len();
            while carry > 0 {
                let sum = out[k] as u128 + carry;
                out[k] = (sum % (BASE as u128)) as u64;
                carry = sum / (BASE as u128);
                k += 1;
            }
        }
        let mut res: Vec<u32> = out.into_iter().map(|v| v as u32).collect();
        while res.last() == Some(&0) {
            res.pop();
        }
        res
    }

    fn mul_u32(a: &[u32], m: u32) -> Vec<u32> {
        if a.is_empty() || m == 0 {
            return Vec::new();
        }
        let mut out = Vec::with_capacity(a.len() + 1);
        let mut carry = 0u64;
        for &x in a {
            let p = (x as u64) * (m as u64) + carry;
            out.push((p % BASE) as u32);
            carry = p / BASE;
        }
        if carry > 0 {
            out.push(carry as u32);
        }
        out
    }

    /// Divides non-negative magnitudes `a / b`, returning `(quotient, remainder)`.
    fn div_rem_mag(a: &[u32], b: &[u32]) -> (Vec<u32>, Vec<u32>) {
        assert!(!b.is_empty(), "BigInt division by zero");
        match Self::cmp_mag(a, b) {
            Ordering::Less => return (Vec::new(), a.to_vec()),
            Ordering::Equal => return (vec![1], Vec::new()),
            Ordering::Greater => {}
        }
        if b.len() == 1 {
            let d = b[0] as u64;
            let mut q = vec![0u32; a.len()];
            let mut rem = 0u64;
            for i in (0..a.len()).rev() {
                let cur = rem * BASE + a[i] as u64;
                q[i] = (cur / d) as u32;
                rem = cur % d;
            }
            while q.last() == Some(&0) {
                q.pop();
            }
            let r = if rem == 0 { Vec::new() } else { vec![rem as u32] };
            return (q, r);
        }

        // Knuth-style long division using binary search per base-10^9 digit (simple, exact, zero overflow bugs)
        let mut rem: Vec<u32> = Vec::new();
        let mut q = vec![0u32; a.len()];
        for i in (0..a.len()).rev() {
            if !rem.is_empty() {
                rem.insert(0, a[i]);
            } else if a[i] != 0 {
                rem.push(a[i]);
            }
            if Self::cmp_mag(&rem, b) == Ordering::Less {
                q[i] = 0;
                continue;
            }
            // Binary search digit in [1, BASE - 1]
            let mut lo = 1u32;
            let mut hi = (BASE - 1) as u32;
            let mut best = 1u32;
            while lo <= hi {
                let mid = lo + (hi - lo) / 2;
                let prod = Self::mul_u32(b, mid);
                match Self::cmp_mag(&prod, &rem) {
                    Ordering::Less | Ordering::Equal => {
                        best = mid;
                        lo = mid + 1;
                    }
                    Ordering::Greater => {
                        if mid == 0 {
                            break;
                        }
                        hi = mid - 1;
                    }
                }
            }
            q[i] = best;
            let prod = Self::mul_u32(b, best);
            rem = Self::sub_mag(&rem, &prod);
        }
        while q.last() == Some(&0) {
            q.pop();
        }
        (q, rem)
    }

    /// Truncated division matching JS BigInt `/` and `%` (remainder has sign of dividend).
    pub fn div_rem(&self, other: &Self) -> (Self, Self) {
        let (q_limbs, r_limbs) = Self::div_rem_mag(&self.limbs, &other.limbs);
        let mut q = Self { neg: self.neg ^ other.neg, limbs: q_limbs };
        q.normalize();
        let mut r = Self { neg: self.neg, limbs: r_limbs };
        r.normalize();
        (q, r)
    }

    /// Ceiling division `ceil(a / b)` for `b > 0`, matching `check.ts`'s `bceilDiv`.
    pub fn ceil_div(&self, b: &Self) -> Self {
        assert!(b.is_positive(), "ceil_div requires positive divisor");
        if !self.is_negative() {
            let num = self + &(b - &Self::one());
            num.div_rem(b).0
        } else {
            let (q, _) = self.abs().div_rem(b);
            -q
        }
    }

    /// Floor division `floor(a / b)` for `b > 0`.
    pub fn floor_div(&self, b: &Self) -> Self {
        assert!(b.is_positive(), "floor_div requires positive divisor");
        let (q, r) = self.div_rem(b);
        if self.is_negative() && !r.is_zero() {
            q - Self::one()
        } else {
            q
        }
    }

    pub fn gcd(&self, other: &Self) -> Self {
        let mut a = self.abs();
        let mut b = other.abs();
        while !b.is_zero() {
            let r = a.div_rem(&b).1;
            a = b;
            b = r;
        }
        a
    }

    pub fn lcm(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::zero();
        }
        let g = self.gcd(other);
        (self.abs().div_rem(&g).0) * other.abs()
    }
}

impl From<i64> for BigInt {
    fn from(v: i64) -> Self {
        Self::from(v as i128)
    }
}

impl From<u64> for BigInt {
    fn from(v: u64) -> Self {
        Self::from(v as i128)
    }
}

impl From<usize> for BigInt {
    fn from(v: usize) -> Self {
        Self::from(v as u128 as i128)
    }
}

impl From<i128> for BigInt {
    fn from(v: i128) -> Self {
        if v == 0 {
            return Self::zero();
        }
        let neg = v < 0;
        let mut mag = v.unsigned_abs();
        let mut limbs = Vec::new();
        while mag > 0 {
            limbs.push((mag % (BASE as u128)) as u32);
            mag /= BASE as u128;
        }
        Self { neg, limbs }
    }
}

impl Ord for BigInt {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self.is_negative(), other.is_negative()) {
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            (false, false) => Self::cmp_mag(&self.limbs, &other.limbs),
            (true, true) => Self::cmp_mag(&other.limbs, &self.limbs),
        }
    }
}

impl PartialOrd for BigInt {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Neg for BigInt {
    type Output = Self;
    fn neg(mut self) -> Self {
        if !self.limbs.is_empty() {
            self.neg = !self.neg;
        }
        self
    }
}

impl Neg for &BigInt {
    type Output = BigInt;
    fn neg(self) -> BigInt {
        let mut out = self.clone();
        if !out.limbs.is_empty() {
            out.neg = !out.neg;
        }
        out
    }
}

impl Add for &BigInt {
    type Output = BigInt;
    fn add(self, rhs: &BigInt) -> BigInt {
        if self.neg == rhs.neg {
            let mut out = BigInt { neg: self.neg, limbs: BigInt::add_mag(&self.limbs, &rhs.limbs) };
            out.normalize();
            out
        } else {
            match BigInt::cmp_mag(&self.limbs, &rhs.limbs) {
                Ordering::Equal => BigInt::zero(),
                Ordering::Greater => {
                    let mut out = BigInt { neg: self.neg, limbs: BigInt::sub_mag(&self.limbs, &rhs.limbs) };
                    out.normalize();
                    out
                }
                Ordering::Less => {
                    let mut out = BigInt { neg: rhs.neg, limbs: BigInt::sub_mag(&rhs.limbs, &self.limbs) };
                    out.normalize();
                    out
                }
            }
        }
    }
}

impl Add for BigInt {
    type Output = BigInt;
    fn add(self, rhs: BigInt) -> BigInt {
        &self + &rhs
    }
}

impl Sub for &BigInt {
    type Output = BigInt;
    fn sub(self, rhs: &BigInt) -> BigInt {
        self + &(-rhs)
    }
}

impl Sub for BigInt {
    type Output = BigInt;
    fn sub(self, rhs: BigInt) -> BigInt {
        &self - &rhs
    }
}

impl Mul for &BigInt {
    type Output = BigInt;
    fn mul(self, rhs: &BigInt) -> BigInt {
        let mut out = BigInt {
            neg: self.neg != rhs.neg,
            limbs: BigInt::mul_mag(&self.limbs, &rhs.limbs),
        };
        out.normalize();
        out
    }
}

impl Mul for BigInt {
    type Output = BigInt;
    fn mul(self, rhs: BigInt) -> BigInt {
        &self * &rhs
    }
}

impl Div for &BigInt {
    type Output = BigInt;
    fn div(self, rhs: &BigInt) -> BigInt {
        self.div_rem(rhs).0
    }
}

impl Div for BigInt {
    type Output = BigInt;
    fn div(self, rhs: BigInt) -> BigInt {
        self.div_rem(&rhs).0
    }
}

impl Rem for &BigInt {
    type Output = BigInt;
    fn rem(self, rhs: &BigInt) -> BigInt {
        self.div_rem(rhs).1
    }
}

impl Rem for BigInt {
    type Output = BigInt;
    fn rem(self, rhs: BigInt) -> BigInt {
        self.div_rem(&rhs).1
    }
}

impl fmt::Display for BigInt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.limbs.is_empty() {
            return f.write_str("0");
        }
        if self.neg {
            f.write_str("-")?;
        }
        let mut it = self.limbs.iter().rev();
        if let Some(&top) = it.next() {
            write!(f, "{top}")?;
            for &d in it {
                write!(f, "{d:09}")?;
            }
        }
        Ok(())
    }
}

impl fmt::Debug for BigInt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl FromStr for BigInt {
    type Err = String;
    fn from_str(s: &str) -> Result<Self, Self::Err> {
        if s.is_empty() {
            return Err("empty integer".into());
        }
        let (neg, rest) = if let Some(r) = s.strip_prefix('-') {
            (true, r)
        } else {
            (false, s)
        };
        if rest.is_empty() || !rest.bytes().all(|b| b.is_ascii_digit()) {
            return Err(format!("invalid integer: {s}"));
        }
        let mut limbs = Vec::new();
        let bytes = rest.as_bytes();
        let mut end = bytes.len();
        while end > 0 {
            let start = end.saturating_sub(9);
            let chunk = std::str::from_utf8(&bytes[start..end]).unwrap();
            let v: u32 = chunk.parse().map_err(|_| format!("invalid integer: {s}"))?;
            limbs.push(v);
            end = start;
        }
        let mut out = Self { neg, limbs };
        out.normalize();
        Ok(out)
    }
}

impl Serialize for BigInt {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(&self.to_string())
    }
}

impl<'de> Deserialize<'de> for BigInt {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let s = String::deserialize(deserializer)?;
        s.parse().map_err(serde::de::Error::custom)
    }
}

/// Exact rational number `num / den` with `den > 0` and `gcd(|num|, den) == 1`.
#[derive(Clone, Eq, PartialEq, Hash, Serialize, Deserialize)]
pub struct BigRat {
    pub num: BigInt,
    pub den: BigInt,
}

impl BigRat {
    pub fn zero() -> Self {
        Self { num: BigInt::zero(), den: BigInt::one() }
    }

    pub fn one() -> Self {
        Self { num: BigInt::one(), den: BigInt::one() }
    }

    pub fn new(num: BigInt, den: BigInt) -> Self {
        assert!(!den.is_zero(), "BigRat zero denominator");
        if num.is_zero() {
            return Self::zero();
        }
        let (n, d) = if den.is_negative() { (-num, -den) } else { (num, den) };
        let g = n.gcd(&d);
        Self { num: &n / &g, den: &d / &g }
    }

    pub fn from_int(n: impl Into<BigInt>) -> Self {
        Self { num: n.into(), den: BigInt::one() }
    }

    pub fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    pub fn is_positive(&self) -> bool {
        self.num.is_positive()
    }

    pub fn is_negative(&self) -> bool {
        self.num.is_negative()
    }

    pub fn abs(&self) -> Self {
        Self { num: self.num.abs(), den: self.den.clone() }
    }

    pub fn neg(&self) -> Self {
        Self { num: -&self.num, den: self.den.clone() }
    }

    pub fn add(&self, other: &Self) -> Self {
        Self::new(&(&self.num * &other.den) + &(&other.num * &self.den), &self.den * &other.den)
    }

    pub fn sub(&self, other: &Self) -> Self {
        Self::new(&(&self.num * &other.den) - &(&other.num * &self.den), &self.den * &other.den)
    }

    pub fn mul(&self, other: &Self) -> Self {
        Self::new(&self.num * &other.num, &self.den * &other.den)
    }

    pub fn div(&self, other: &Self) -> Self {
        assert!(!other.is_zero(), "BigRat division by zero");
        Self::new(&self.num * &other.den, &self.den * &other.num)
    }
}

impl Ord for BigRat {
    fn cmp(&self, other: &Self) -> Ordering {
        (&self.num * &other.den).cmp(&(&other.num * &self.den))
    }
}

impl PartialOrd for BigRat {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for BigRat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den == BigInt::one() {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}

impl fmt::Debug for BigRat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

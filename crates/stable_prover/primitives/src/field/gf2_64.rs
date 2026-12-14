// CREDIT: https://github.com/binius-zk/binius64, Apache-2.0.
//! The base field `K = GF(2)[x] / (x^64 + x^4 + x^3 + x + 1)`, in which `x` has order `2^64 - 1`.
//!
//! A product is one carry-less 64x64 multiplication ([`mul_wide`]) followed by a reduction (`reduce`).

use core::iter::{Product, Sum};
use core::ops::{Add, AddAssign, Mul, MulAssign};

#[cfg(any(test, feature = "test-util"))]
use rand::{
    Rng,
    distr::{Distribution, StandardUniform},
};

pub use super::lanes::mul_wide;

/// Reduction constant of the base field: `x^64 = x^4 + x^3 + x + 1 = 0x1B`.
pub(crate) const R64: u64 = 0x1B;

/// A GF(2^64) element; bit i = coefficient of x^i.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
#[repr(transparent)]
pub struct F64(pub u64);

impl F64 {
    pub const ZERO: Self = Self(0);
    pub const ONE: Self = Self(1);
    /// The generator `g = x`, with `ord(g) = 2^64 - 1`, larger than every index an admissible instance uses (§sec:vm).
    ///
    /// For `k < 64`, `g^k` is the monomial `x^k` (bit `k`), which the WOTS+C encoding check relies on.
    pub const G: Self = Self(2);

    #[inline]
    pub const fn is_zero(self) -> bool {
        self.0 == 0
    }

    /// `self * g` with `g = x`: a shift, and a fold of bit 64 by `x^64 = x^4 + x^3 + x + 1`.
    ///
    /// `const`, so a table of `g^k` can be built at compile time.
    #[inline]
    #[must_use]
    pub const fn mul_by_g(self) -> Self {
        let carry = self.0 >> 63;
        Self((self.0 << 1) ^ (R64 * carry))
    }

    /// `self / g` with `g = x`, the inverse of the product by `g`.
    ///
    /// Bit 0 says whether that product folded: if so, unfold it and set bit 63.
    #[inline(always)]
    #[must_use]
    pub const fn div_by_g(self) -> Self {
        Self(if self.0 & 1 == 1 {
            (self.0 ^ R64) >> 1 | 1 << 63
        } else {
            self.0 >> 1
        })
    }

    #[inline]
    pub fn square(self) -> Self {
        self * self
    }

    /// `self^e` by square-and-multiply, low bit first: `O(log e)` products.
    ///
    /// The exponent is wider than the order `2^64 - 1`, so a caller need not reduce it first.
    #[inline]
    #[must_use]
    pub fn pow(self, mut e: u128) -> Self {
        let (mut result, mut base) = (Self::ONE, self);
        while e > 0 {
            if e & 1 == 1 {
                result *= base;
            }
            base = base.square();
            e >>= 1;
        }
        result
    }

    /// Multiplicative inverse, mapping zero to zero: the verifier's ([`verifier::K::inv`]).
    pub fn inv(self) -> Self {
        Self(verifier::K(self.0).inv().0)
    }
}

#[allow(clippy::suspicious_arithmetic_impl)]
impl Add for F64 {
    type Output = Self;
    #[inline]
    fn add(self, rhs: Self) -> Self {
        Self(self.0 ^ rhs.0)
    }
}

#[allow(clippy::suspicious_op_assign_impl)]
impl AddAssign for F64 {
    #[inline]
    fn add_assign(&mut self, rhs: Self) {
        self.0 ^= rhs.0;
    }
}

impl Mul for F64 {
    type Output = Self;
    #[inline]
    fn mul(self, rhs: Self) -> Self {
        Self(reduce(mul_wide(self.0, rhs.0)))
    }
}

impl MulAssign for F64 {
    #[inline]
    fn mul_assign(&mut self, rhs: Self) {
        *self = *self * rhs;
    }
}

impl Sum for F64 {
    #[inline]
    fn sum<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self::ZERO, |acc, x| acc + x)
    }
}

impl Product for F64 {
    #[inline]
    fn product<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self::ONE, |acc, x| acc * x)
    }
}

/// A uniform element.
#[cfg(any(test, feature = "test-util"))]
impl Distribution<F64> for StandardUniform {
    fn sample<R: Rng + ?Sized>(&self, rng: &mut R) -> F64 {
        F64(rng.random())
    }
}

/// Reduce a 128-bit carry-less product modulo `x^64 + x^4 + x^3 + x + 1`.
///
/// Write the product as `lo + hi * x^64` and substitute `x^64 = x^4 + x^3 + x + 1`:
///
/// ```text
///     hi * x^64  =  hi ^ hi<<1 ^ hi<<3 ^ hi<<4        (a 68-bit value)
///     spill      =  hi>>63 ^ hi>>61 ^ hi>>60          (its 4 bits past x^63)
///     spill * x^64 fits in 8 bits, so a second fold is exact and final.
///
///     result = lo ^ f(hi ^ spill),   f(v) = v ^ v<<1 ^ v<<3 ^ v<<4  (mod 2^64)
/// ```
///
/// The two folds merge into one because the truncated map `f` is GF(2)-linear.
#[inline]
pub(crate) const fn reduce(p: u128) -> u64 {
    let (lo, hi) = (p as u64, (p >> 64) as u64);
    let spill = (hi >> 63) ^ (hi >> 61) ^ (hi >> 60);
    let v = hi ^ spill;
    lo ^ v ^ (v << 1) ^ (v << 3) ^ (v << 4)
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{Rng, SeedableRng, rngs::StdRng};

    #[test]
    fn pow_matches_repeated_products() {
        let mut rng = StdRng::seed_from_u64(3);
        let a: F64 = rng.random();
        // Small exponents against a running product: 0 gives one, 1 gives `a`.
        let mut want = F64::ONE;
        for e in 0..70u128 {
            assert_eq!(a.pow(e), want, "a^{e}");
            want *= a;
        }
        // Exponents past 64 bits: `a^(2^64) = a` in GF(2^64), and the order `2^64 - 1` wraps.
        let order: u128 = (1 << 64) - 1;
        assert_eq!(a.pow(1 << 64), a);
        assert_eq!(a.pow(order + 5), a.pow(5));
        assert_eq!(a.pow(u128::MAX), a.pow(u128::MAX % order));
        // Zero to a positive power stays zero.
        assert_eq!(F64::ZERO.pow(order), F64::ZERO);
    }

    /// The shift by `g` is the product by `g`, and the shift back undoes it, on both sides of the fold.
    #[test]
    fn mul_by_g_is_the_product_and_div_by_g_inverts_it() {
        let mut rng = StdRng::seed_from_u64(4);
        let corners = [0, 1, u64::MAX, 1 << 63, (1 << 63) | 1, R64].map(F64);
        for a in (0..200).map(|_| rng.random()).chain(corners) {
            assert_eq!(a.mul_by_g(), a * F64::G, "{a:?}");
            assert_eq!(a.mul_by_g().div_by_g(), a, "{a:?}");
            assert_eq!(a.div_by_g().mul_by_g(), a, "{a:?}");
        }
    }
}

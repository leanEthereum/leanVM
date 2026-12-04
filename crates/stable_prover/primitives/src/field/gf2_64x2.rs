//! The extension field `F128 = K[y] / (y^2 + x*y + 1)` over the base field `K = GF(2^64)`.
//!
//! An element is `c0 + c1*y`, each coefficient a base-field element. The modulus is irreducible
//! because `Tr_K(1/x^2) = Tr_K(1/x) = 1`. A product runs in three stages:
//!
//! ```text
//!     products    carry-less 64x64 products    ->  3 coefficients of y^0..y^2, 128 bits each
//!     y-fold      y^2 = x*y + 1                ->  2 coefficients of y^0..y^1, 128 bits each
//!     reduce      x^64 = x^4 + x^3 + x + 1     ->  2 coefficients of y^0..y^1,  64 bits each
//! ```
//!
//! The y-fold multiplies the `y^2` coefficient by `x`, a one-bit shift that stays within 128 bits:
//! a 64x64 product has degree at most 126.
//!
//! Both folds are GF(2)-linear, so they commute with XOR.
//! A sum of products therefore accumulates after the y-fold and reduces once.

use core::iter::{Product, Sum};
use core::ops::{Add, AddAssign, BitXor, BitXorAssign, Mul, MulAssign};

#[cfg(any(test, feature = "test-util"))]
use rand::{
    Rng,
    distr::{Distribution, StandardUniform},
};

use super::gf2_64::{F64, mul_wide, reduce};

/// An element `c0 + c1*y`; bit `i` of each coefficient is its coefficient of `x^i`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
#[repr(C)]
pub struct F128 {
    /// The coefficient of `y^0`.
    pub c0: u64,
    /// The coefficient of `y^1`.
    pub c1: u64,
}

impl F128 {
    pub const ZERO: Self = Self { c0: 0, c1: 0 };
    pub const ONE: Self = Self { c0: 1, c1: 0 };
    /// The element `y` (root of y^2 + x*y + 1 over the base field).
    pub const Y: Self = Self { c0: 0, c1: 1 };

    #[inline]
    pub const fn new(c0: u64, c1: u64) -> Self {
        Self { c0, c1 }
    }

    /// The coefficients of `y^0` and `y^1`, in that order.
    #[inline]
    pub const fn to_limbs(self) -> [u64; 2] {
        [self.c0, self.c1]
    }

    /// The element whose coefficients of `y^0` and `y^1` are `limbs`, in that order.
    #[inline]
    pub const fn from_limbs(limbs: [u64; 2]) -> Self {
        let [c0, c1] = limbs;
        Self { c0, c1 }
    }

    #[inline]
    pub const fn is_zero(self) -> bool {
        self.c0 == 0 && self.c1 == 0
    }

    /// The base-field element this is, or `None` when the `y` coefficient is nonzero.
    #[inline]
    #[must_use]
    pub const fn as_base(self) -> Option<F64> {
        if self.c1 == 0 { Some(F64(self.c0)) } else { None }
    }

    /// Product without the base-field reduction, for XOR accumulation.
    ///
    /// Schoolbook: four base products into the coefficients of `y^0..y^2`, then the y-fold.
    #[inline]
    pub fn mul_unreduced(self, rhs: Self) -> F128Unreduced {
        let (a, b) = (self.to_limbs(), rhs.to_limbs());
        let e0 = mul_wide(a[0], b[0]);
        let e1 = mul_wide(a[0], b[1]) ^ mul_wide(a[1], b[0]);
        let e2 = mul_wide(a[1], b[1]);
        F128Unreduced([e0 ^ e2, e1 ^ (e2 << 1)])
    }

    /// Mixed product by a base-field scalar.
    #[inline]
    pub fn mul_base(self, k: F64) -> Self {
        self.mul_base_unreduced(k).reduce()
    }

    /// Mixed product by a base-field scalar without the reduction, for XOR accumulation.
    ///
    /// The scalar has no `y` component, so the two coefficients multiply independently in `K`.
    #[inline]
    pub fn mul_base_unreduced(self, k: F64) -> F128Unreduced {
        F128Unreduced(self.to_limbs().map(|c| mul_wide(c, k.0)))
    }

    /// Squaring. The cross term vanishes in characteristic 2:
    ///
    /// ```text
    ///     (c0 + c1*y)^2 = c0^2 + c1^2*y^2 = (c0^2 + c1^2) + x*c1^2*y     (y^2 = x*y + 1)
    /// ```
    #[inline]
    pub fn square(self) -> Self {
        let [s0, s1] = self.to_limbs().map(|c| mul_wide(c, c));
        F128Unreduced([s0 ^ s1, s1 << 1]).reduce()
    }

    /// Multiplicative inverse, zero mapping to zero: the verifier's ([`verifier::E::inv`]).
    pub fn inv(self) -> Self {
        verifier::E::from(self).inv().into()
    }
}

/// The verifier's element with the same coefficients.
impl From<F128> for verifier::E {
    #[inline]
    fn from(v: F128) -> Self {
        Self::new(v.c0, v.c1)
    }
}

/// The element with the verifier's element's coefficients.
impl From<verifier::E> for F128 {
    #[inline]
    fn from(v: verifier::E) -> Self {
        Self::new(v.c0, v.c1)
    }
}

impl Add for F128 {
    type Output = Self;
    #[inline]
    fn add(self, rhs: Self) -> Self {
        Self {
            c0: self.c0 ^ rhs.c0,
            c1: self.c1 ^ rhs.c1,
        }
    }
}

impl AddAssign for F128 {
    #[inline]
    fn add_assign(&mut self, rhs: Self) {
        self.c0 ^= rhs.c0;
        self.c1 ^= rhs.c1;
    }
}

impl From<F64> for F128 {
    #[inline]
    fn from(k: F64) -> Self {
        Self { c0: k.0, c1: 0 }
    }
}

/// The word whose bits are `n`'s: `c0` its low 64 bits, `c1` its high.
impl From<u128> for F128 {
    #[inline]
    fn from(n: u128) -> Self {
        Self::new(n as u64, (n >> 64) as u64)
    }
}

/// The integer whose bits spell a word's coefficients, `c0` low: the inverse of `From<u128>`.
impl From<F128> for u128 {
    #[inline]
    fn from(v: F128) -> Self {
        v.c0 as u128 | (v.c1 as u128) << 64
    }
}

impl Mul for F128 {
    type Output = Self;
    #[inline]
    fn mul(self, rhs: Self) -> Self {
        self.mul_unreduced(rhs).reduce()
    }
}

impl MulAssign for F128 {
    #[inline]
    fn mul_assign(&mut self, rhs: Self) {
        *self = *self * rhs;
    }
}

impl Sum for F128 {
    #[inline]
    fn sum<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self::ZERO, |acc, x| acc + x)
    }
}

impl<'a> Sum<&'a F128> for F128 {
    #[inline]
    fn sum<I: Iterator<Item = &'a Self>>(iter: I) -> Self {
        iter.copied().sum()
    }
}

impl Product for F128 {
    #[inline]
    fn product<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self::ONE, |acc, x| acc * x)
    }
}

/// A uniform element, its low coefficient drawn first.
#[cfg(any(test, feature = "test-util"))]
impl Distribution<F128> for StandardUniform {
    fn sample<R: Rng + ?Sized>(&self, rng: &mut R) -> F128 {
        F128::new(rng.random(), rng.random())
    }
}

/// An F128 value whose coefficients are not yet reduced modulo the base polynomial.
///
/// Coefficient `k` is the 128-bit carry-less polynomial multiplying `y^k`, for `k < 2`.
/// Products land here already folded by `y^2 = x*y + 1`, so a sum of them is a plain XOR.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct F128Unreduced([u128; 2]);

impl F128Unreduced {
    pub const ZERO: Self = Self([0; 2]);

    /// Reduce each coefficient modulo the base polynomial.
    #[inline]
    pub fn reduce(self) -> F128 {
        F128::from_limbs(self.0.map(reduce))
    }
}

impl BitXor for F128Unreduced {
    type Output = Self;
    #[inline]
    fn bitxor(mut self, rhs: Self) -> Self {
        self ^= rhs;
        self
    }
}

impl BitXorAssign for F128Unreduced {
    #[inline]
    fn bitxor_assign(&mut self, rhs: Self) {
        self.0[0] ^= rhs.0[0];
        self.0[1] ^= rhs.0[1];
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{Rng, SeedableRng, rngs::StdRng};

    #[test]
    fn unreduced_accumulation_matches_reduced_sum() {
        let mut rng = StdRng::seed_from_u64(5);
        for _ in 0..100 {
            let (mut acc, mut want) = (F128Unreduced::ZERO, F128::ZERO);
            // Sixteen full products and sixteen mixed products, summed both ways.
            for _ in 0..16 {
                let (a, b, k): (F128, F128, F64) = rng.random();
                acc ^= a.mul_unreduced(b) ^ a.mul_base_unreduced(k);
                want += a * b + a.mul_base(k);
            }
            assert_eq!(acc.reduce(), want);
        }
    }
}

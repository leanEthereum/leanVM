//! The extension field `F192 = K[y] / (y^3 + y + 1)` over the base field `K = GF(2^64)`.
//!
//! An element is `c0 + c1*y + c2*y^2`, each coefficient a base-field element. The modulus is irreducible over `K`: a
//! cubic without a root in `K`. A product runs in three stages:
//!
//! ```text
//!     products    carry-less 64x64 products    ->  5 coefficients of y^0..y^4, 128 bits each
//!     y-fold      y^3 = y + 1, y^4 = y^2 + y   ->  3 coefficients of y^0..y^2, 128 bits each
//!     reduce      x^64 = x^4 + x^3 + x + 1     ->  3 coefficients of y^0..y^2,  64 bits each
//! ```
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

/// An element `c0 + c1*y + c2*y^2`; bit `i` of each coefficient is its coefficient of `x^i`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
#[repr(C)]
pub struct F192 {
    /// The coefficient of `y^0`.
    pub c0: u64,
    /// The coefficient of `y^1`.
    pub c1: u64,
    /// The coefficient of `y^2`.
    pub c2: u64,
}

impl F192 {
    pub const ZERO: Self = Self::new(0, 0, 0);
    pub const ONE: Self = Self::new(1, 0, 0);
    /// The element `y` (root of y^3 + y + 1 over the base field).
    pub const Y: Self = Self::new(0, 1, 0);

    #[inline]
    pub const fn new(c0: u64, c1: u64, c2: u64) -> Self {
        Self { c0, c1, c2 }
    }

    /// The coefficients of `y^0`, `y^1` and `y^2`, in that order.
    #[inline]
    pub const fn to_limbs(self) -> [u64; 3] {
        [self.c0, self.c1, self.c2]
    }

    /// The element whose coefficients of `y^0`, `y^1` and `y^2` are `limbs`, in that order.
    #[inline]
    pub const fn from_limbs(limbs: [u64; 3]) -> Self {
        let [c0, c1, c2] = limbs;
        Self { c0, c1, c2 }
    }

    /// Its 24 bytes, the limbs little-endian, `c0` first: bit `64 k + i` is bit `i` of limb `k`.
    #[inline]
    pub fn to_le_bytes(self) -> [u8; 24] {
        let mut bytes = [0; 24];
        for (chunk, limb) in bytes.as_chunks_mut::<8>().0.iter_mut().zip(self.to_limbs()) {
            *chunk = limb.to_le_bytes();
        }
        bytes
    }

    /// Bit `i < 192` of [`Self::to_le_bytes`].
    #[inline]
    pub const fn bit(self, i: usize) -> u64 {
        self.to_limbs()[i / 64] >> (i % 64) & 1
    }

    /// The element whose only set bit is bit `i < 192`: `x^(i % 64) y^(i / 64)`.
    #[inline]
    pub const fn unit(i: usize) -> Self {
        let mut limbs = [0; 3];
        limbs[i / 64] = 1 << (i % 64);
        Self::from_limbs(limbs)
    }

    #[inline]
    pub const fn is_zero(self) -> bool {
        self.c0 == 0 && self.c1 == 0 && self.c2 == 0
    }

    /// The base-field element this is, or `None` when a `y` coefficient is nonzero.
    #[inline]
    #[must_use]
    pub const fn as_base(self) -> Option<F64> {
        if self.c1 == 0 && self.c2 == 0 {
            Some(F64(self.c0))
        } else {
            None
        }
    }

    /// Product without the base-field reduction, for XOR accumulation.
    ///
    /// Karatsuba: six base products into the coefficients of `y^0..y^4`, then the y-fold.
    #[inline]
    pub fn mul_unreduced(self, rhs: Self) -> F192Unreduced {
        let ([a0, a1, a2], [b0, b1, b2]) = (self.to_limbs(), rhs.to_limbs());
        let (p0, p1, p2) = (mul_wide(a0, b0), mul_wide(a1, b1), mul_wide(a2, b2));
        let e1 = mul_wide(a0 ^ a1, b0 ^ b1) ^ p0 ^ p1;
        let e2 = mul_wide(a0 ^ a2, b0 ^ b2) ^ p0 ^ p1 ^ p2;
        let e3 = mul_wide(a1 ^ a2, b1 ^ b2) ^ p1 ^ p2;
        F192Unreduced([p0 ^ e3, e1 ^ e3 ^ p2, e2 ^ p2])
    }

    /// Mixed product by a base-field scalar.
    #[inline]
    pub fn mul_base(self, k: F64) -> Self {
        self.mul_base_unreduced(k).reduce()
    }

    /// Mixed product by a base-field scalar without the reduction, for XOR accumulation.
    ///
    /// The scalar has no `y` component, so the three coefficients multiply independently in `K`.
    #[inline]
    pub fn mul_base_unreduced(self, k: F64) -> F192Unreduced {
        F192Unreduced(self.to_limbs().map(|c| mul_wide(c, k.0)))
    }

    /// Squaring. The cross terms vanish in characteristic 2:
    ///
    /// ```text
    ///     (c0 + c1*y + c2*y^2)^2 = c0^2 + c1^2*y^2 + c2^2*y^4 = c0^2 + c2^2*y + (c1^2 + c2^2)*y^2     (y^4 = y^2 + y)
    /// ```
    #[inline]
    pub fn square(self) -> Self {
        let [s0, s1, s2] = self.to_limbs().map(|c| mul_wide(c, c));
        F192Unreduced([s0, s2, s1 ^ s2]).reduce()
    }

    /// Multiplicative inverse, zero mapping to zero: the verifier's ([`verifier::E::inv`]).
    pub fn inv(self) -> Self {
        verifier::E::from(self).inv().into()
    }
}

/// The verifier's element with the same coefficients.
impl From<F192> for verifier::E {
    #[inline]
    fn from(v: F192) -> Self {
        Self::new(v.c0, v.c1, v.c2)
    }
}

/// The element with the verifier's element's coefficients.
impl From<verifier::E> for F192 {
    #[inline]
    fn from(v: verifier::E) -> Self {
        Self::new(v.c0, v.c1, v.c2)
    }
}

impl Add for F192 {
    type Output = Self;
    #[inline]
    fn add(self, rhs: Self) -> Self {
        Self::new(self.c0 ^ rhs.c0, self.c1 ^ rhs.c1, self.c2 ^ rhs.c2)
    }
}

impl AddAssign for F192 {
    #[inline]
    fn add_assign(&mut self, rhs: Self) {
        *self = *self + rhs;
    }
}

impl From<F64> for F192 {
    #[inline]
    fn from(k: F64) -> Self {
        Self::new(k.0, 0, 0)
    }
}

impl Mul for F192 {
    type Output = Self;
    #[inline]
    fn mul(self, rhs: Self) -> Self {
        self.mul_unreduced(rhs).reduce()
    }
}

impl MulAssign for F192 {
    #[inline]
    fn mul_assign(&mut self, rhs: Self) {
        *self = *self * rhs;
    }
}

impl Sum for F192 {
    #[inline]
    fn sum<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self::ZERO, |acc, x| acc + x)
    }
}

impl<'a> Sum<&'a F192> for F192 {
    #[inline]
    fn sum<I: Iterator<Item = &'a Self>>(iter: I) -> Self {
        iter.copied().sum()
    }
}

impl Product for F192 {
    #[inline]
    fn product<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self::ONE, |acc, x| acc * x)
    }
}

/// A uniform element, its low coefficient drawn first.
#[cfg(any(test, feature = "test-util"))]
impl Distribution<F192> for StandardUniform {
    fn sample<R: Rng + ?Sized>(&self, rng: &mut R) -> F192 {
        F192::new(rng.random(), rng.random(), rng.random())
    }
}

/// An F192 value whose coefficients are not yet reduced modulo the base polynomial.
///
/// Coefficient `k` is the 128-bit carry-less polynomial multiplying `y^k`, for `k < 3`.
/// Products land here already folded by `y^3 = y + 1`, so a sum of them is a plain XOR.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct F192Unreduced([u128; 3]);

impl F192Unreduced {
    pub const ZERO: Self = Self([0; 3]);

    /// Reduce each coefficient modulo the base polynomial.
    #[inline]
    pub fn reduce(self) -> F192 {
        F192::from_limbs(self.0.map(reduce))
    }
}

impl BitXor for F192Unreduced {
    type Output = Self;
    #[inline]
    fn bitxor(mut self, rhs: Self) -> Self {
        self ^= rhs;
        self
    }
}

impl BitXorAssign for F192Unreduced {
    #[inline]
    fn bitxor_assign(&mut self, rhs: Self) {
        for (a, b) in self.0.iter_mut().zip(rhs.0) {
            *a ^= b;
        }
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
            let (mut acc, mut want) = (F192Unreduced::ZERO, F192::ZERO);
            // Sixteen full products and sixteen mixed products, summed both ways.
            for _ in 0..16 {
                let (a, b, k): (F192, F192, F64) = rng.random();
                acc ^= a.mul_unreduced(b) ^ a.mul_base_unreduced(k);
                want += a * b + a.mul_base(k);
            }
            assert_eq!(acc.reduce(), want);
        }
    }

    /// The bit order of `bit` and `unit` is the byte order of `to_le_bytes`.
    #[test]
    fn bits_follow_the_bytes() {
        let v = F192::new(0x0123_4567_89ab_cdef, 0xfeed_face_dead_beef, 0x1357_9bdf_2468_ace0);
        let bytes = v.to_le_bytes();
        for i in 0..192 {
            assert_eq!(v.bit(i), u64::from(bytes[i / 8] >> (i % 8) & 1), "bit {i}");
            let unit = F192::unit(i).to_le_bytes();
            assert!(
                (0..24).all(|b| unit[b] == if b == i / 8 { 1 << (i % 8) } else { 0 }),
                "unit {i}"
            );
        }
    }
}

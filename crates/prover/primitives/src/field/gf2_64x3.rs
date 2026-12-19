//! The extension field `F192 = K[y] / (y^3 + y + 1)` over the base field `K = GF(2^64)`.
//!
//! An element is `c0 + c1*y + c2*y^2`, each coefficient a base-field element.
//! A product runs in three stages:
//!
//! ```text
//!     products    carry-less 64x64 products    ->  5 coefficients of y^0..y^4, 128 bits each
//!     y-fold      y^3 = y + 1, y^4 = y^2 + y   ->  3 coefficients of y^0..y^2, 128 bits each
//!     reduce      x^64 = x^4 + x^3 + x + 1     ->  3 coefficients of y^0..y^2,  64 bits each
//! ```
//!
//! x86 spends 6 products on Karatsuba.
//! aarch64 spends 9 on the schoolbook, since there a product costs no more than an XOR.
//!
//! Both folds are GF(2)-linear, so they commute with XOR.
//! A sum of products therefore accumulates after the y-fold and reduces once.

use core::iter::{Product, Sum};
use core::ops::{Add, AddAssign, BitXor, BitXorAssign, Mul, MulAssign};

#[cfg(feature = "test-util")]
use rand::{
    Rng,
    distr::{Distribution, StandardUniform},
};

use super::gf2_64::F64;
#[cfg(not(any(
    all(target_arch = "aarch64", target_feature = "aes"),
    all(target_arch = "x86_64", target_feature = "pclmulqdq")
)))]
use super::gf2_64::mul_wide;
#[cfg(not(all(target_arch = "aarch64", target_feature = "aes")))]
use super::gf2_64::{reduce, square_wide};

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
    pub const ZERO: Self = Self { c0: 0, c1: 0, c2: 0 };
    pub const ONE: Self = Self { c0: 1, c1: 0, c2: 0 };
    /// The element `y` (root of y^3 + y + 1 over the base field).
    pub const Y: Self = Self { c0: 0, c1: 1, c2: 0 };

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
    #[inline]
    pub fn mul_unreduced(self, rhs: Self) -> F192Unreduced {
        #[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
        {
            aarch64::mul_unreduced(self, rhs)
        }
        #[cfg(all(target_arch = "x86_64", target_feature = "pclmulqdq"))]
        {
            // SAFETY: pclmulqdq is enabled at compile time.
            unsafe { x86_64::mul_unreduced(self, rhs) }
        }
        #[cfg(not(any(
            all(target_arch = "aarch64", target_feature = "aes"),
            all(target_arch = "x86_64", target_feature = "pclmulqdq")
        )))]
        {
            software::mul_unreduced(self, rhs)
        }
    }

    /// Mixed product by a base-field scalar.
    ///
    /// The scalar has no `y` component, so the three coefficients multiply independently in `K`.
    #[inline]
    pub fn mul_base(self, k: F64) -> Self {
        #[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
        {
            aarch64::mul_base(self, k)
        }
        #[cfg(not(all(target_arch = "aarch64", target_feature = "aes")))]
        {
            self.mul_base_unreduced(k).reduce()
        }
    }

    /// Mixed product by a base-field scalar without the reduction, for XOR accumulation.
    #[inline]
    pub fn mul_base_unreduced(self, k: F64) -> F192Unreduced {
        #[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
        {
            aarch64::mul_base_unreduced(self, k)
        }
        #[cfg(all(target_arch = "x86_64", target_feature = "pclmulqdq"))]
        {
            // SAFETY: pclmulqdq is enabled at compile time.
            unsafe { x86_64::mul_base_unreduced(self, k) }
        }
        #[cfg(not(any(
            all(target_arch = "aarch64", target_feature = "aes"),
            all(target_arch = "x86_64", target_feature = "pclmulqdq")
        )))]
        {
            F192Unreduced::from_wide(self.to_limbs().map(|c| mul_wide(c, k.0)))
        }
    }

    /// Squaring, with 3 base-field squarings instead of 6 products.
    ///
    /// Cross terms vanish in characteristic 2:
    ///
    /// ```text
    ///     (c0 + c1*y + c2*y^2)^2 = c0^2 + c1^2*y^2 + c2^2*y^4
    ///                            = c0^2 + c2^2*y + (c1^2 + c2^2)*y^2     (y^4 = y^2 + y)
    /// ```
    #[inline]
    pub fn square(self) -> Self {
        #[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
        {
            aarch64::square(self)
        }
        #[cfg(not(all(target_arch = "aarch64", target_feature = "aes")))]
        {
            // Square each coefficient as a 128-bit polynomial.
            let [s0, s1, s2] = self.to_limbs().map(square_wide);
            // Fold y^4 back onto y^2 and y, then reduce each coefficient once. The spreads come out of integer
            // registers, so the reduction stays in them.
            Self {
                c0: reduce(s0),
                c1: reduce(s2),
                c2: reduce(s1 ^ s2),
            }
        }
    }

    /// The Frobenius `self^(2^64)`. Free: `K` is fixed elementwise, and
    /// `y^(2^64) = y²` (with `y⁴ = y² + y` from `y³ = y + 1`), so
    /// `c0 + c1·y + c2·y² ↦ c0 + c2·y + (c1 + c2)·y²` is a coefficient shuffle
    /// and one XOR.
    #[inline]
    pub const fn frobenius(self) -> Self {
        Self {
            c0: self.c0,
            c1: self.c2,
            c2: self.c1 ^ self.c2,
        }
    }

    /// `self^exponent` by square-and-multiply, low bit first.
    #[must_use]
    pub fn pow(self, mut exponent: u64) -> Self {
        let (mut result, mut base) = (Self::ONE, self);
        while exponent != 0 {
            if exponent & 1 == 1 {
                result *= base;
            }
            base = base.square();
            exponent >>= 1;
        }
        result
    }

    /// Multiplicative inverse: `self^(2^192 − 2)`. `ZERO.inv() == ZERO`.
    ///
    /// Via the norm to the base field. With `φ` the Frobenius and
    /// `m = φ(self)·φ²(self)`, the product `self·m` is the norm `N(self) ∈ K`,
    /// so `self⁻¹ = m·N(self)⁻¹` needs two extension multiplies, one base-field
    /// inverse and one base-field scaling. The Fermat ladder it replaces spent
    /// 190 squarings and 190 multiplies, an order of magnitude more.
    pub fn inv(self) -> Self {
        let m = self.frobenius() * self.frobenius().frobenius();
        let norm = self * m;
        debug_assert!(norm.as_base().is_some(), "the norm of an F192 element must lie in K");
        m.mul_base(F64(norm.c0).inv())
    }
}

impl Add for F192 {
    type Output = Self;
    #[inline]
    fn add(self, rhs: Self) -> Self {
        Self {
            c0: self.c0 ^ rhs.c0,
            c1: self.c1 ^ rhs.c1,
            c2: self.c2 ^ rhs.c2,
        }
    }
}

impl AddAssign for F192 {
    #[inline]
    fn add_assign(&mut self, rhs: Self) {
        self.c0 ^= rhs.c0;
        self.c1 ^= rhs.c1;
        self.c2 ^= rhs.c2;
    }
}

impl From<F64> for F192 {
    #[inline]
    fn from(k: F64) -> Self {
        Self { c0: k.0, c1: 0, c2: 0 }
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

impl Mul for F192 {
    type Output = Self;
    #[inline]
    fn mul(self, rhs: Self) -> Self {
        #[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
        {
            aarch64::mul(self, rhs)
        }
        #[cfg(not(all(target_arch = "aarch64", target_feature = "aes")))]
        {
            self.mul_unreduced(rhs).reduce()
        }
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

impl<'a> Product<&'a F192> for F192 {
    #[inline]
    fn product<I: Iterator<Item = &'a Self>>(iter: I) -> Self {
        iter.copied().product()
    }
}

/// A uniform element, its low coefficient drawn first.
#[cfg(feature = "test-util")]
impl Distribution<F192> for StandardUniform {
    fn sample<R: Rng + ?Sized>(&self, rng: &mut R) -> F192 {
        F192::new(rng.random(), rng.random(), rng.random())
    }
}

// Batched products fill the independent lanes exposed by x86 vector instructions.

/// Two independent products.
#[inline(always)]
pub fn mul2(a: [F192; 2], b: [F192; 2]) -> [F192; 2] {
    #[cfg(all(target_arch = "x86_64", target_feature = "vpclmulqdq", target_feature = "avx2"))]
    // SAFETY: both features are enabled at compile time.
    return unsafe { x86_64::mul_vec2(a, b) };
    #[cfg(not(all(target_arch = "x86_64", target_feature = "vpclmulqdq", target_feature = "avx2")))]
    [a[0] * b[0], a[1] * b[1]]
}

/// Four independent products.
#[inline(always)]
pub fn mul4(a: [F192; 4], b: [F192; 4]) -> [F192; 4] {
    #[cfg(all(target_arch = "x86_64", target_feature = "vpclmulqdq", target_feature = "avx512f"))]
    // SAFETY: both features are enabled at compile time, and `f192x8` fails the build without avx512bw.
    return unsafe { x86_64::mul_vec4(a, b) };
    #[cfg(not(all(target_arch = "x86_64", target_feature = "vpclmulqdq", target_feature = "avx512f")))]
    {
        let lo = mul2([a[0], a[1]], [b[0], b[1]]);
        let hi = mul2([a[2], a[3]], [b[2], b[3]]);
        [lo[0], lo[1], hi[0], hi[1]]
    }
}

/// Four independent products without the reduction, for a caller XOR-accumulating many products.
#[inline(always)]
pub fn mul_unreduced4(a: [F192; 4], b: [F192; 4]) -> [F192Unreduced; 4] {
    #[cfg(all(target_arch = "x86_64", target_feature = "vpclmulqdq", target_feature = "avx512f"))]
    // SAFETY: both features are enabled at compile time.
    return unsafe { x86_64::mul_unreduced_vec4(a, b) };
    #[cfg(all(
        target_arch = "x86_64",
        target_feature = "vpclmulqdq",
        target_feature = "avx2",
        not(target_feature = "avx512f")
    ))]
    // SAFETY: both features are enabled at compile time.
    return unsafe {
        let lo = x86_64::mul_unreduced_vec2([a[0], a[1]], [b[0], b[1]]);
        let hi = x86_64::mul_unreduced_vec2([a[2], a[3]], [b[2], b[3]]);
        [lo[0], lo[1], hi[0], hi[1]]
    };
    #[cfg(not(all(target_arch = "x86_64", target_feature = "vpclmulqdq", target_feature = "avx2")))]
    std::array::from_fn(|i| a[i].mul_unreduced(b[i]))
}

/// Eight `E` weights, laid out once for [`dot_base`].
///
/// Pairs share a 128-bit lane, so the kernel loads them with no shuffle:
///
/// ```text
///     lo  lane j = [w_2j.c0,   w_2j.c1  ]
///     hi  lane j = [w_2j+1.c0, w_2j+1.c1]
///     c2  lane j = [w_2j.c2,   w_2j+1.c2]
/// ```
#[derive(Clone, Copy, Debug, Default)]
#[repr(C, align(64))]
pub struct Weights8 {
    lo: [u64; 8],
    hi: [u64; 8],
    c2: [u64; 8],
}

// SAFETY: `repr(C)` over arrays of `u64` that fill its alignment, so there is no padding.
unsafe impl crate::Plain for Weights8 {}

impl Weights8 {
    /// Pack eight weights.
    pub fn new(w: &[F192; 8]) -> Self {
        let mut out = Self::default();
        for j in 0..4 {
            let (e, o) = (w[2 * j], w[2 * j + 1]);
            out.lo[2 * j..2 * j + 2].copy_from_slice(&[e.c0, e.c1]);
            out.hi[2 * j..2 * j + 2].copy_from_slice(&[o.c0, o.c1]);
            out.c2[2 * j..2 * j + 2].copy_from_slice(&[e.c2, o.c2]);
        }
        out
    }

    /// Weight `i`, unpacked.
    #[inline]
    pub fn get(&self, i: usize) -> F192 {
        let j = i / 2;
        let pair = if i.is_multiple_of(2) { &self.lo } else { &self.hi };
        F192::new(pair[2 * j], pair[2 * j + 1], self.c2[2 * j + i % 2])
    }
}

/// The mixed inner product `sum_i w_i * k_i`, unreduced.
///
/// `k.len()` must be `8 * w.len()`.
///
/// On AVX-512 the sums stay in three registers for the whole slice: six CLMULs per eight terms.
#[inline]
pub fn dot_base(w: &[Weights8], k: &[F64]) -> F192Unreduced {
    assert_eq!(k.len(), 8 * w.len());
    #[cfg(all(target_arch = "x86_64", target_feature = "vpclmulqdq", target_feature = "avx512f"))]
    // SAFETY: both features are enabled at compile time; the lengths match.
    return unsafe { x86_64::dot_base(w, k) };
    #[cfg(all(
        target_arch = "x86_64",
        target_feature = "vpclmulqdq",
        target_feature = "avx2",
        not(target_feature = "avx512f")
    ))]
    // SAFETY: both features are enabled at compile time; the lengths match.
    return unsafe { x86_64::dot_base_ymm(w, k) };
    #[cfg(not(all(target_arch = "x86_64", target_feature = "vpclmulqdq", target_feature = "avx2")))]
    w.iter()
        .zip(k.as_chunks::<8>().0)
        .fold(F192Unreduced::ZERO, |acc, (w, k)| {
            (0..8).fold(acc, |acc, i| acc ^ w.get(i).mul_base_unreduced(k[i]))
        })
}

/// An F192 value whose coefficients are not yet reduced modulo the base polynomial.
///
/// Coefficient `k` is the 128-bit carry-less polynomial multiplying `y^k`, for `k < 3`.
/// Products land here already folded by `y^3 = y + 1`, so a sum of them is a plain XOR.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct F192Unreduced {
    /// The 128-bit coefficients of `y^0`, `y^1`, `y^2`, each as its `[low, high]` words.
    ///
    /// Words rather than `u128`, so that accumulation compiles to vector XORs.
    coeffs: [[u64; 2]; 3],
}

impl F192Unreduced {
    pub const ZERO: Self = Self { coeffs: [[0; 2]; 3] };

    /// The three 128-bit coefficients as `[low, high]` words.
    #[cfg(all(target_arch = "x86_64", target_feature = "vpclmulqdq", target_feature = "avx512f"))]
    #[inline]
    pub(crate) const fn coeffs(self) -> [[u64; 2]; 3] {
        self.coeffs
    }

    /// Build from three 128-bit coefficients given as `[low, high]` words.
    #[cfg(all(target_arch = "x86_64", target_feature = "vpclmulqdq", target_feature = "avx2"))]
    #[inline]
    pub(crate) const fn from_coeffs(coeffs: [[u64; 2]; 3]) -> Self {
        Self { coeffs }
    }

    /// Build from three 128-bit coefficients.
    #[inline]
    fn from_wide(coeffs: [u128; 3]) -> Self {
        Self {
            coeffs: coeffs.map(|c| [c as u64, (c >> 64) as u64]),
        }
    }

    /// Reduce each coefficient modulo the base polynomial.
    #[inline]
    pub fn reduce(self) -> F192 {
        #[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
        {
            aarch64::reduce(self)
        }
        #[cfg(all(target_arch = "x86_64", target_feature = "pclmulqdq", target_feature = "ssse3"))]
        {
            // SAFETY: ssse3 is enabled at compile time.
            unsafe { x86_64::reduce(self) }
        }
        #[cfg(not(any(
            all(target_arch = "aarch64", target_feature = "aes"),
            all(target_arch = "x86_64", target_feature = "pclmulqdq", target_feature = "ssse3")
        )))]
        {
            let [c0, c1, c2] = self
                .coeffs
                .map(|[lo, hi]| reduce(u128::from(hi) << 64 | u128::from(lo)));
            F192 { c0, c1, c2 }
        }
    }
}

impl From<F192> for F192Unreduced {
    /// Embed a reduced element: each coefficient is its own 128-bit polynomial.
    #[inline]
    fn from(e: F192) -> Self {
        Self {
            coeffs: e.to_limbs().map(|c| [c, 0]),
        }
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
        for (acc, x) in self.coeffs.as_flattened_mut().iter_mut().zip(rhs.coeffs.as_flattened()) {
            *acc ^= x;
        }
    }
}

/// aarch64 kernels.
///
/// On Apple cores a carry-less multiply issues as fast as an XOR.
/// So these kernels trade shuffles for products, and reduce with two more products.
///
/// Moving a word between the integer and SIMD register files is slower than a product.
/// So every operand stays in SIMD registers from load to store.
///
/// An element sits in two registers:
///
/// ```text
///     register     lo qword     hi qword
///     c01          c0           c1
///     c22          c2           c2
/// ```
///
/// A product then reads any coefficient pair with the low-lane or high-lane multiply.
#[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
pub mod aarch64 {
    use super::{F192, F192Unreduced};
    use crate::field::gf2_64::{F64, R64};
    use crate::field::neon::xor3_u64;
    use core::arch::aarch64::*;
    use core::mem::transmute;

    /// Carry-less product of the low qwords.
    #[inline(always)]
    fn lo(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
        // SAFETY: the module's cfg enables aes, and both sides of the reinterpret are 128 bits.
        unsafe { transmute::<u128, uint64x2_t>(vmull_p64(vgetq_lane_u64::<0>(a), vgetq_lane_u64::<0>(b))) }
    }

    /// Carry-less product of the high qwords.
    #[inline(always)]
    fn hi(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
        // SAFETY: the module's cfg enables aes, and both sides of the reinterpret are 128 bits.
        unsafe { transmute::<u128, uint64x2_t>(vmull_high_p64(vreinterpretq_p64_u64(a), vreinterpretq_p64_u64(b))) }
    }

    /// Two-way XOR.
    #[inline(always)]
    fn xor(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
        // SAFETY: NEON is part of the aarch64 baseline.
        unsafe { veorq_u64(a, b) }
    }

    /// Three-way XOR.
    #[inline(always)]
    fn xor3(a: uint64x2_t, b: uint64x2_t, c: uint64x2_t) -> uint64x2_t {
        // SAFETY: the helper issues `EOR3` only where the cfg enables it.
        unsafe { xor3_u64(a, b, c) }
    }

    /// An element as its two registers.
    #[inline(always)]
    fn split(e: F192) -> (uint64x2_t, uint64x2_t) {
        // SAFETY: NEON is part of the aarch64 baseline.
        unsafe { (vcombine_u64(vcreate_u64(e.c0), vcreate_u64(e.c1)), vdupq_n_u64(e.c2)) }
    }

    /// The element whose coefficients are the low qwords of `c0`, `c1`, `c2`.
    #[inline(always)]
    fn join(c0: uint64x2_t, c1: uint64x2_t, c2: uint64x2_t) -> F192 {
        // SAFETY: NEON is part of the aarch64 baseline.
        unsafe {
            // One zip puts c0 and c1 side by side, so a store of the element is two stores.
            let c01 = vzip1q_u64(c0, c1);
            F192::new(
                vgetq_lane_u64::<0>(c01),
                vgetq_lane_u64::<1>(c01),
                vgetq_lane_u64::<0>(c2),
            )
        }
    }

    /// Reduce one 128-bit coefficient into its low qword.
    ///
    /// Write the coefficient as `lo + hi * x^64`, with `x^64 = 0x1B`:
    ///
    /// ```text
    ///     hi * 0x1B     = [a, s]      s has at most 4 bits
    ///     s  * 0x1B     = [b, 0]      at most 8 bits, so the fold ends here
    ///     result        = lo ^ a ^ b
    /// ```
    ///
    /// Two high-lane products and one three-way XOR.
    #[inline(always)]
    fn reduce_lane(d: uint64x2_t, r: uint64x2_t) -> uint64x2_t {
        let t = hi(d, r);
        xor3(d, t, hi(t, r))
    }

    /// Reduce the three coefficients of an unreduced element.
    #[inline(always)]
    fn reduce3([d0, d1, d2]: [uint64x2_t; 3]) -> F192 {
        // SAFETY: NEON is part of the aarch64 baseline.
        let r = unsafe { vdupq_n_u64(R64) };
        join(reduce_lane(d0, r), reduce_lane(d1, r), reduce_lane(d2, r))
    }

    /// The y-folded schoolbook product: nine base products, each read straight from the operand registers.
    ///
    /// Karatsuba saves three products but needs shuffles to build its operand sums.
    /// Here a product costs an XOR, so the nine products are cheaper.
    ///
    /// The one shuffle swaps the halves of the first operand.
    /// A loop with a shared first factor hoists it.
    ///
    /// ```text
    ///     y^0:  a0 b0 + a1 b2 + a2 b1                         (y^3 = y + 1)
    ///     y^1:  a0 b1 + a1 b0 + a1 b2 + a2 b1 + a2 b2         (y^4 = y^2 + y)
    ///     y^2:  a0 b2 + a1 b1 + a2 b0 + a2 b2
    /// ```
    #[inline(always)]
    fn schoolbook(a: F192, b: F192) -> [uint64x2_t; 3] {
        let ((a01, a22), (b01, b22)) = (split(a), split(b));
        // SAFETY: NEON is part of the aarch64 baseline.
        let a10 = unsafe { vextq_u64::<1>(a01, a01) };
        // a_i b_j for every pair, named by (i, j).
        let (m00, m11) = (lo(a01, b01), hi(a01, b01));
        let (m10, m01) = (lo(a10, b01), hi(a10, b01));
        let (m02, m12) = (lo(a01, b22), hi(a01, b22));
        let (m20, m21) = (lo(a22, b01), hi(a22, b01));
        let m22 = lo(a22, b22);
        // Both y^3 terms land on y^0 and y^1.
        let y3 = xor(m12, m21);
        [
            xor(m00, y3),
            xor3(m01, m10, xor(y3, m22)),
            xor3(m02, m11, xor(m20, m22)),
        ]
    }

    /// The product, reduced.
    #[inline(always)]
    pub fn mul(a: F192, b: F192) -> F192 {
        reduce3(schoolbook(a, b))
    }

    /// Three 128-bit coefficients as an unreduced element.
    #[inline(always)]
    fn unreduced(d: [uint64x2_t; 3]) -> F192Unreduced {
        // SAFETY: a 128-bit register and a `[u64; 2]` hold the same bits.
        F192Unreduced {
            coeffs: d.map(|d| unsafe { transmute::<uint64x2_t, [u64; 2]>(d) }),
        }
    }

    /// The product without the base-field reduction.
    #[inline(always)]
    pub fn mul_unreduced(a: F192, b: F192) -> F192Unreduced {
        unreduced(schoolbook(a, b))
    }

    /// The mixed product by a base-field scalar, without the reduction: three base products.
    #[inline(always)]
    fn mul_base_lanes(a: F192, k: F64) -> [uint64x2_t; 3] {
        let (a01, a22) = split(a);
        // SAFETY: NEON is part of the aarch64 baseline.
        let kk = unsafe { vdupq_n_u64(k.0) };
        [lo(a01, kk), hi(a01, kk), lo(a22, kk)]
    }

    /// The mixed product by a base-field scalar, reduced.
    #[inline(always)]
    pub fn mul_base(a: F192, k: F64) -> F192 {
        reduce3(mul_base_lanes(a, k))
    }

    /// The mixed product by a base-field scalar, without the reduction.
    #[inline(always)]
    pub fn mul_base_unreduced(a: F192, k: F64) -> F192Unreduced {
        unreduced(mul_base_lanes(a, k))
    }

    /// The square: three base squares, then the y-fold `y^4 = y^2 + y`.
    #[inline(always)]
    pub fn square(a: F192) -> F192 {
        let (a01, a22) = split(a);
        let (s0, s1, s2) = (lo(a01, a01), hi(a01, a01), lo(a22, a22));
        reduce3([s0, s2, xor(s1, s2)])
    }

    /// Reduce an unreduced element.
    #[inline(always)]
    pub fn reduce(u: F192Unreduced) -> F192 {
        // SAFETY: a `[u64; 2]` and a 128-bit register hold the same bits.
        reduce3(u.coeffs.map(|c| unsafe { transmute::<[u64; 2], uint64x2_t>(c) }))
    }
}

/// x86-64 kernels.
///
/// The carry-less multiplier is the scarce execution unit, so every kernel spends it only on products.
/// Reductions run as shifts and XORs.
/// A single product packs two operand coefficients per register and picks one with the CLMUL immediate:
///
/// ```text
///     register     lo qword     hi qword       imm 0x00    imm 0x11
///     r01          c0           c1             p0          p1
///     s            c0 ^ c2      c1 ^ c2        p02         p12
///     t            c2           c0 ^ c1        p2          p01
/// ```
///
/// The batched kernels instead place one product per 128-bit lane and reduce every lane at once.
#[cfg(all(target_arch = "x86_64", target_feature = "pclmulqdq"))]
pub mod x86_64 {
    use super::{F192, F192Unreduced};
    use crate::Plain;
    use crate::field::gf2_64::F64;
    use core::arch::x86_64::*;

    /// The bits of a vector as plain words of the same size.
    #[inline(always)]
    fn bits<V: Plain, W: Plain>(v: V) -> W {
        const { assert!(size_of::<V>() == size_of::<W>()) };
        // SAFETY: both types are plain and of one size, so every bit pattern is valid in each.
        unsafe { core::mem::transmute_copy(&v) }
    }

    /// Two 64-bit words as one register, `lo` in the low qword.
    #[inline(always)]
    pub(crate) fn pair(lo: u64, hi: u64) -> __m128i {
        bits::<[u64; 2], __m128i>([lo, hi])
    }

    /// The y-folded Karatsuba product of one pair.
    #[inline]
    #[target_feature(enable = "pclmulqdq")]
    fn karatsuba(a: F192, b: F192) -> [__m128i; 3] {
        // Operand registers, as in the module table.
        let (a01, b01) = (pair(a.c0, a.c1), pair(b.c0, b.c1));
        let (at, bt) = (pair(a.c2, a.c0 ^ a.c1), pair(b.c2, b.c0 ^ b.c1));
        // XOR the broadcast c2 into both qwords of r01.
        let a_s = _mm_xor_si128(a01, _mm_unpacklo_epi64(at, at));
        let b_s = _mm_xor_si128(b01, _mm_unpacklo_epi64(bt, bt));
        // The six base products, two per register pair.
        let p0 = _mm_clmulepi64_si128::<0x00>(a01, b01);
        let p1 = _mm_clmulepi64_si128::<0x11>(a01, b01);
        let p02 = _mm_clmulepi64_si128::<0x00>(a_s, b_s);
        let p12 = _mm_clmulepi64_si128::<0x11>(a_s, b_s);
        let p2 = _mm_clmulepi64_si128::<0x00>(at, bt);
        let p01 = _mm_clmulepi64_si128::<0x11>(at, bt);
        fold(p0, p1, p2, p01, p02, p12, |x, y| _mm_xor_si128(x, y))
    }

    /// Karatsuba recombination and y-fold in one step, for any register width.
    ///
    /// Composing the two linear maps leaves a short XOR network:
    ///
    /// ```text
    ///     d0 = p0 ^ p1 ^ p2 ^ p12
    ///     d1 = p0 ^ p01 ^ p12
    ///     d2 = p0 ^ p1 ^ p02
    /// ```
    #[inline(always)]
    pub(crate) fn fold<V: Copy>(p0: V, p1: V, p2: V, p01: V, p02: V, p12: V, xor: impl Fn(V, V) -> V) -> [V; 3] {
        // Shared by d0 and d1.
        let q = xor(p0, p12);
        [xor(xor(q, p1), p2), xor(q, p01), xor(xor(p0, p1), p02)]
    }

    /// One unreduced product.
    ///
    /// # Safety
    ///
    /// Callable only where pclmulqdq is enabled.
    #[inline]
    #[target_feature(enable = "pclmulqdq")]
    pub fn mul_unreduced(a: F192, b: F192) -> F192Unreduced {
        F192Unreduced {
            coeffs: karatsuba(a, b).map(bits::<__m128i, [u64; 2]>),
        }
    }

    /// One unreduced mixed product: three base products from two operand registers.
    ///
    /// # Safety
    ///
    /// Callable only where pclmulqdq is enabled.
    #[inline]
    #[target_feature(enable = "pclmulqdq")]
    pub fn mul_base_unreduced(a: F192, k: F64) -> F192Unreduced {
        // [c0, c1] and [c2, 0] against [k, 0].
        let a01 = pair(a.c0, a.c1);
        let a2 = _mm_cvtsi64_si128(a.c2 as i64);
        let k = _mm_cvtsi64_si128(k.0 as i64);
        // Immediate 0x01 multiplies the high qword of the first operand by the low qword of the second.
        let products = [
            _mm_clmulepi64_si128::<0x00>(a01, k),
            _mm_clmulepi64_si128::<0x01>(a01, k),
            _mm_clmulepi64_si128::<0x00>(a2, k),
        ];
        F192Unreduced {
            coeffs: products.map(bits::<__m128i, [u64; 2]>),
        }
    }

    /// `g(spill)` per top nibble `n` of a high word, in each 128-bit lane (see `G_SPILL`'s 512-bit
    /// form): `spill = n ^ n>>1 ^ n>>3` are the bits that `g(hi)` pushes past x^63.
    #[cfg(target_feature = "ssse3")]
    static G_SPILL_256: [u8; 32] = {
        let mut t = [0u8; 32];
        let mut i = 0;
        while i < 32 {
            let n = (i % 16) as u8;
            let spill = n ^ (n >> 1) ^ (n >> 3);
            t[i] = spill ^ (spill << 1) ^ (spill << 3) ^ (spill << 4);
            i += 1;
        }
        t
    };

    /// `lo ^ g(hi) ^ g(spill)` on two qwords, as `reduce_lanes256` does on four.
    #[cfg(target_feature = "ssse3")]
    #[inline]
    #[target_feature(enable = "ssse3")]
    fn reduce_lanes128(lo: __m128i, hi: __m128i) -> __m128i {
        // SAFETY: a 16-byte read of a 32-byte static.
        let table = unsafe { _mm_loadu_si128(G_SPILL_256.as_ptr().cast()) };
        let g_spill = _mm_shuffle_epi8(table, _mm_srli_epi64::<60>(hi));
        let z = _mm_xor_si128(hi, _mm_slli_epi64::<1>(hi));
        _mm_xor_si128(_mm_xor_si128(lo, z), _mm_xor_si128(g_spill, _mm_slli_epi64::<3>(z)))
    }

    /// The three coefficients of an unreduced element, reduced in two registers: the shifts and the lookup of
    /// `reduce_lanes256` on two qwords. [`crate::field::gf2_64::reduce`] would move six words to integer
    /// registers and three back.
    ///
    /// # Safety
    ///
    /// Requires the `ssse3` target feature.
    #[cfg(target_feature = "ssse3")]
    #[inline]
    #[target_feature(enable = "ssse3")]
    pub fn reduce(u: F192Unreduced) -> F192 {
        let [d0, d1, d2] = u.coeffs.map(bits::<[u64; 2], __m128i>);
        let c01 = reduce_lanes128(_mm_unpacklo_epi64(d0, d1), _mm_unpackhi_epi64(d0, d1));
        let c2 = reduce_lanes128(d2, _mm_unpackhi_epi64(d2, d2));
        let [c0, c1] = bits::<__m128i, [u64; 2]>(c01);
        F192 {
            c0,
            c1,
            c2: _mm_cvtsi128_si64(c2) as u64,
        }
    }

    /// Lane-wise base reduction: qword `i` of the result is the reduction of `hi[i] * x^64 + lo[i]`.
    ///
    /// `lo ^ g(hi) ^ g(spill)`, with `g(y) = y ^ y<<1 ^ y<<3 ^ y<<4 = z ^ z<<3` for `z = y ^ y<<1`, and
    /// `g(spill)` one in-lane byte lookup on the top nibble of `hi`: three shifts and a shuffle instead
    /// of the shift network's six shifts.
    ///
    /// # Safety
    ///
    /// Requires the `avx2` target feature.
    #[cfg(target_feature = "avx2")]
    #[inline]
    #[target_feature(enable = "avx2")]
    pub fn reduce_lanes256(lo: __m256i, hi: __m256i) -> __m256i {
        // SAFETY: a 32-byte read of a 32-byte static.
        let table = unsafe { _mm256_loadu_si256(G_SPILL_256.as_ptr().cast()) };
        let g_spill = _mm256_shuffle_epi8(table, _mm256_srli_epi64::<60>(hi));
        let z = _mm256_xor_si256(hi, _mm256_slli_epi64::<1>(hi));
        _mm256_xor_si256(
            _mm256_xor_si256(lo, z),
            _mm256_xor_si256(g_spill, _mm256_slli_epi64::<3>(z)),
        )
    }

    /// Qword `i` is the reduction of lane `i`'s 128-bit product, `even` holding those of the even
    /// lanes and `odd` those of the odd ones, one per 128-bit lane.
    ///
    /// # Safety
    ///
    /// Requires the `avx2` target feature.
    #[cfg(target_feature = "avx2")]
    #[inline]
    #[target_feature(enable = "avx2")]
    pub fn reduce_halves256(even: __m256i, odd: __m256i) -> __m256i {
        reduce_lanes256(_mm256_unpacklo_epi64(even, odd), _mm256_unpackhi_epi64(even, odd))
    }

    /// `g(spill)` per top nibble `n` of a high word: `spill = n ^ n>>1 ^ n>>3` are the bits that
    /// `g(hi) = hi * (x^4 + x^3 + x + 1)` pushes past x^63, and `g(spill)` fits a byte.
    #[cfg(all(target_feature = "vpclmulqdq", target_feature = "avx512f"))]
    const G_SPILL: __m512i = {
        let mut words = [0u64; 8];
        let mut n = 0;
        while n < 16 {
            let spill = n ^ (n >> 1) ^ (n >> 3);
            let g = (spill ^ (spill << 1) ^ (spill << 3) ^ (spill << 4)) as u8 as u64;
            // The table fills each 128-bit lane, as the in-lane byte shuffle reads it.
            let mut lane = 0;
            while lane < 4 {
                words[2 * lane + n / 8] |= g << (8 * (n % 8));
                lane += 1;
            }
            n += 1;
        }
        crate::simd::from_words(words)
    };

    /// Lane-wise base reduction on eight qwords:
    /// `lo ^ g(hi) ^ g(spill)`, with `g(y) = y ^ y<<1 ^ y<<3 ^ y<<4 = z ^ z<<3` for `z = y ^ y<<1`, and
    /// `g(spill)` one in-lane byte lookup on the top nibble of `hi`.
    #[cfg(all(target_feature = "vpclmulqdq", target_feature = "avx512f"))]
    #[inline]
    #[target_feature(enable = "avx512f", enable = "avx512bw")]
    pub(crate) fn reduce_lanes512(lo: __m512i, hi: __m512i) -> __m512i {
        let g_spill = _mm512_shuffle_epi8(G_SPILL, _mm512_srli_epi64::<60>(hi));
        let z = _mm512_xor_si512(hi, _mm512_slli_epi64::<1>(hi));
        _mm512_xor_si512(
            _mm512_ternarylogic_epi64::<0x96>(lo, z, g_spill),
            _mm512_slli_epi64::<3>(z),
        )
    }

    /// [`reduce_halves256`] on eight qwords.
    ///
    /// # Safety
    ///
    /// Requires the `avx512f` and `avx512bw` target features.
    #[cfg(all(target_feature = "vpclmulqdq", target_feature = "avx512f"))]
    #[inline]
    #[target_feature(enable = "avx512f", enable = "avx512bw")]
    pub fn reduce_halves512(even: __m512i, odd: __m512i) -> __m512i {
        reduce_lanes512(_mm512_unpacklo_epi64(even, odd), _mm512_unpackhi_epi64(even, odd))
    }

    /// The y-folded Karatsuba products of two pairs, one pair per 128-bit lane.
    #[cfg(all(target_feature = "vpclmulqdq", target_feature = "avx2"))]
    #[inline]
    #[target_feature(enable = "vpclmulqdq", enable = "avx2")]
    fn karatsuba_vec2(a: [F192; 2], b: [F192; 2]) -> [__m256i; 3] {
        // One coefficient of both elements, in the low qword of each lane.
        let pack = |c: [u64; 2]| _mm256_set_epi64x(0, c[1] as i64, 0, c[0] as i64);
        let (a0, a1, a2) = (pack(a.map(|e| e.c0)), pack(a.map(|e| e.c1)), pack(a.map(|e| e.c2)));
        let (b0, b1, b2) = (pack(b.map(|e| e.c0)), pack(b.map(|e| e.c1)), pack(b.map(|e| e.c2)));
        // One instruction per base product covers both lanes.
        let mul = |x, y| _mm256_clmulepi64_epi128::<0x00>(x, y);
        let xor = |x, y| _mm256_xor_si256(x, y);
        fold(
            mul(a0, b0),
            mul(a1, b1),
            mul(a2, b2),
            mul(xor(a0, a1), xor(b0, b1)),
            mul(xor(a0, a2), xor(b0, b2)),
            mul(xor(a1, a2), xor(b1, b2)),
            xor,
        )
    }

    /// Two independent products in the two 128-bit lanes of a YMM register.
    ///
    /// # Safety
    ///
    /// Callable only where vpclmulqdq and avx2 are enabled.
    #[cfg(all(target_feature = "vpclmulqdq", target_feature = "avx2"))]
    #[inline]
    #[target_feature(enable = "vpclmulqdq", enable = "avx2")]
    pub fn mul_vec2(a: [F192; 2], b: [F192; 2]) -> [F192; 2] {
        let [d0, d1, d2] = karatsuba_vec2(a, b);
        // Lane i of c01 is [c0_i, c1_i]; the low qword of lane i of c2 is c2_i.
        let c01 = reduce_halves256(d0, d1);
        let c2 = reduce_lanes256(d2, _mm256_unpackhi_epi64(d2, d2));
        let (w01, w2) = (bits::<__m256i, [u64; 4]>(c01), bits::<__m256i, [u64; 4]>(c2));
        std::array::from_fn(|i| F192::new(w01[2 * i], w01[2 * i + 1], w2[2 * i]))
    }

    /// Two independent unreduced products, packed as for the reduced version.
    ///
    /// # Safety
    ///
    /// Callable only where vpclmulqdq and avx2 are enabled.
    #[cfg(all(target_feature = "vpclmulqdq", target_feature = "avx2"))]
    #[inline]
    #[target_feature(enable = "vpclmulqdq", enable = "avx2")]
    pub fn mul_unreduced_vec2(a: [F192; 2], b: [F192; 2]) -> [F192Unreduced; 2] {
        let d = karatsuba_vec2(a, b).map(bits::<__m256i, [[u64; 2]; 2]>);
        std::array::from_fn(|i| F192Unreduced {
            coeffs: [d[0][i], d[1][i], d[2][i]],
        })
    }

    /// The y-folded Karatsuba products of four pairs, one pair per 128-bit lane.
    #[cfg(all(target_feature = "vpclmulqdq", target_feature = "avx512f"))]
    #[inline]
    #[target_feature(enable = "vpclmulqdq", enable = "avx512f")]
    fn karatsuba_vec4(a: [F192; 4], b: [F192; 4]) -> [__m512i; 3] {
        // One coefficient of all four elements, in the low qword of each lane.
        let pack = |c: [u64; 4]| _mm512_set_epi64(0, c[3] as i64, 0, c[2] as i64, 0, c[1] as i64, 0, c[0] as i64);
        let (a0, a1, a2) = (pack(a.map(|e| e.c0)), pack(a.map(|e| e.c1)), pack(a.map(|e| e.c2)));
        let (b0, b1, b2) = (pack(b.map(|e| e.c0)), pack(b.map(|e| e.c1)), pack(b.map(|e| e.c2)));
        // One instruction per base product covers all four lanes.
        let mul = |x, y| _mm512_clmulepi64_epi128::<0x00>(x, y);
        let xor = |x, y| _mm512_xor_si512(x, y);
        fold(
            mul(a0, b0),
            mul(a1, b1),
            mul(a2, b2),
            mul(xor(a0, a1), xor(b0, b1)),
            mul(xor(a0, a2), xor(b0, b2)),
            mul(xor(a1, a2), xor(b1, b2)),
            xor,
        )
    }

    /// Four independent products in the four 128-bit lanes of a ZMM register.
    ///
    /// # Safety
    ///
    /// Callable only where vpclmulqdq, avx512f and avx512bw are enabled.
    #[cfg(all(target_feature = "vpclmulqdq", target_feature = "avx512f"))]
    #[inline]
    #[target_feature(enable = "vpclmulqdq", enable = "avx512f", enable = "avx512bw")]
    pub fn mul_vec4(a: [F192; 4], b: [F192; 4]) -> [F192; 4] {
        let [d0, d1, d2] = karatsuba_vec4(a, b);
        // Lane i of c01 is [c0_i, c1_i]; the low qword of lane i of c2 is c2_i.
        let c01 = reduce_halves512(d0, d1);
        let c2 = reduce_lanes512(d2, _mm512_unpackhi_epi64(d2, d2));
        let (w01, w2) = (bits::<__m512i, [u64; 8]>(c01), bits::<__m512i, [u64; 8]>(c2));
        std::array::from_fn(|i| F192::new(w01[2 * i], w01[2 * i + 1], w2[2 * i]))
    }

    /// Four independent unreduced products, packed as for the reduced version.
    ///
    /// # Safety
    ///
    /// Callable only where vpclmulqdq and avx512f are enabled.
    #[cfg(all(target_feature = "vpclmulqdq", target_feature = "avx512f"))]
    #[inline]
    #[target_feature(enable = "vpclmulqdq", enable = "avx512f")]
    pub fn mul_unreduced_vec4(a: [F192; 4], b: [F192; 4]) -> [F192Unreduced; 4] {
        let d = karatsuba_vec4(a, b).map(bits::<__m512i, [[u64; 2]; 4]>);
        std::array::from_fn(|i| F192Unreduced {
            coeffs: [d[0][i], d[1][i], d[2][i]],
        })
    }
    /// The six products of a shared pair of operand registers against eight packed scalars.
    ///
    /// `a` lane `j` meets `k_2j` through `lo` and `k_2j+1` through `hi`.
    /// Returns the products of `(a_lo, a_hi)` by `k_2j`, then by `k_2j+1`.
    ///
    /// # Safety
    ///
    /// Callable only where vpclmulqdq and avx512f are enabled.
    #[cfg(all(target_feature = "vpclmulqdq", target_feature = "avx512f"))]
    #[inline]
    #[target_feature(enable = "vpclmulqdq", enable = "avx512f")]
    pub(crate) fn mul_by_pairs(lo: __m512i, hi: __m512i, c2: __m512i, k: __m512i) -> [__m512i; 6] {
        // Immediate bit 0 picks the qword of the first operand, bit 4 that of the second.
        [
            _mm512_clmulepi64_epi128::<0x00>(lo, k),
            _mm512_clmulepi64_epi128::<0x01>(lo, k),
            _mm512_clmulepi64_epi128::<0x10>(hi, k),
            _mm512_clmulepi64_epi128::<0x11>(hi, k),
            _mm512_clmulepi64_epi128::<0x00>(c2, k),
            _mm512_clmulepi64_epi128::<0x11>(c2, k),
        ]
    }

    /// The mixed inner product over packed weights.
    ///
    /// # Safety
    ///
    /// Callable only where vpclmulqdq and avx512f are enabled.
    #[cfg(all(target_feature = "vpclmulqdq", target_feature = "avx512f"))]
    #[inline]
    #[target_feature(enable = "vpclmulqdq", enable = "avx512f")]
    pub fn dot_base(w: &[super::Weights8], k: &[F64]) -> F192Unreduced {
        let xor = |x, y| _mm512_xor_si512(x, y);
        let mut acc = [_mm512_setzero_si512(); 3];
        for (b, w) in w.iter().enumerate() {
            let kv = crate::simd::load(&k[8 * b..], 0);
            let (lo, hi, c2) = (
                crate::simd::load(&w.lo, 0),
                crate::simd::load(&w.hi, 0),
                crate::simd::load(&w.c2, 0),
            );
            let [e0, e1, o0, o1, e2, o2] = mul_by_pairs(lo, hi, c2, kv);
            acc = [
                xor(acc[0], xor(e0, o0)),
                xor(acc[1], xor(e1, o1)),
                xor(acc[2], xor(e2, o2)),
            ];
        }
        // Fold the four 128-bit lanes of each sum into one.
        let lanes = acc.map(|a| {
            let half = _mm256_xor_si256(_mm512_castsi512_si256(a), _mm512_extracti64x4_epi64::<1>(a));
            let q = _mm_xor_si128(_mm256_castsi256_si128(half), _mm256_extracti128_si256::<1>(half));
            bits::<__m128i, [u64; 2]>(q)
        });
        F192Unreduced { coeffs: lanes }
    }

    /// The six products of `mul_by_pairs` on two lanes, for a machine with VPCLMULQDQ but no AVX-512.
    #[cfg(all(
        target_feature = "vpclmulqdq",
        target_feature = "avx2",
        not(target_feature = "avx512f")
    ))]
    #[inline]
    #[target_feature(enable = "vpclmulqdq", enable = "avx2")]
    fn mul_by_pairs_ymm(lo: __m256i, hi: __m256i, c2: __m256i, k: __m256i) -> [__m256i; 6] {
        [
            _mm256_clmulepi64_epi128::<0x00>(lo, k),
            _mm256_clmulepi64_epi128::<0x01>(lo, k),
            _mm256_clmulepi64_epi128::<0x10>(hi, k),
            _mm256_clmulepi64_epi128::<0x11>(hi, k),
            _mm256_clmulepi64_epi128::<0x00>(c2, k),
            _mm256_clmulepi64_epi128::<0x11>(c2, k),
        ]
    }

    /// [`super::dot_base`] in two YMM halves.
    ///
    /// # Safety
    ///
    /// Callable only where vpclmulqdq and avx2 are enabled.
    #[cfg(all(
        target_feature = "vpclmulqdq",
        target_feature = "avx2",
        not(target_feature = "avx512f")
    ))]
    #[inline]
    #[target_feature(enable = "vpclmulqdq", enable = "avx2")]
    pub fn dot_base_ymm(w: &[super::Weights8], k: &[F64]) -> F192Unreduced {
        let xor = |x, y| _mm256_xor_si256(x, y);
        let mut acc = [_mm256_setzero_si256(); 3];
        for (w, k) in w.iter().zip(k.as_chunks::<8>().0) {
            for half in 0..2 {
                let kv = bits::<[F64; 4], __m256i>(k.as_chunks::<4>().0[half]);
                let [lo, hi, c2] = [&w.lo, &w.hi, &w.c2].map(|c| bits::<[u64; 4], __m256i>(c.as_chunks::<4>().0[half]));
                let [e0, e1, o0, o1, e2, o2] = mul_by_pairs_ymm(lo, hi, c2, kv);
                acc = [
                    xor(acc[0], xor(e0, o0)),
                    xor(acc[1], xor(e1, o1)),
                    xor(acc[2], xor(e2, o2)),
                ];
            }
        }
        // Fold the two 128-bit lanes of each sum into one.
        let lanes = acc.map(|a| {
            let q = _mm_xor_si128(_mm256_castsi256_si128(a), _mm256_extracti128_si256::<1>(a));
            bits::<__m128i, [u64; 2]>(q)
        });
        F192Unreduced { coeffs: lanes }
    }
}

/// Portable fallback, and the reference every accelerated path is tested against.
pub mod software {
    use super::{F192, F192Unreduced};
    use crate::field::gf2_64::software::clmul;

    /// Karatsuba: six base products into the five coefficients of y^0..y^4, then the y-fold (y^3 = y + 1,
    /// y^4 = y^2 + y).
    pub fn mul_unreduced(a: F192, b: F192) -> F192Unreduced {
        let ([a0, a1, a2], [b0, b1, b2]) = (a.to_limbs(), b.to_limbs());
        let (p0, p1, p2) = (clmul(a0, b0), clmul(a1, b1), clmul(a2, b2));
        let e1 = clmul(a0 ^ a1, b0 ^ b1) ^ p0 ^ p1;
        let e2 = clmul(a0 ^ a2, b0 ^ b2) ^ p0 ^ p1 ^ p2;
        let e3 = clmul(a1 ^ a2, b1 ^ b2) ^ p1 ^ p2;
        F192Unreduced::from_wide([p0 ^ e3, e1 ^ e3 ^ p2, e2 ^ p2])
    }

    pub fn mul(a: F192, b: F192) -> F192 {
        mul_unreduced(a, b).reduce()
    }
}

// Tests: every backend against the software reference, independent Python vectors, field axioms,
// and computational irreducibility proofs for both moduli.

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::gf2_64::R64;
    use rand::{Rng, SeedableRng, rngs::StdRng};

    /// Vectors generated by an independent Python implementation
    /// (scratchpad/fieldref.py): (a, b, a·b, a·a).
    type ReferenceVector = ([u64; 3], [u64; 3], [u64; 3], [u64; 3]);
    const VECTORS: [ReferenceVector; 4] = [
        (
            [0x950e87d7f5606615, 0x2c61275c9e6b6cf8, 0x1f00bca0042db923],
            [0x6dbca290a9eab706, 0x4c10a4fe30cffdda, 0xf26fff4cc4fd394d],
            [0x888a0fc35abaf5f6, 0x68a84cbc132b0649, 0x9fdeaf613003cabe],
            [0x8fba131ad5d46b8c, 0x1c170457f537a805, 0x3632cc098ca15135],
        ),
        (
            [0x6814a2bc786a6d2d, 0xa26b351e6c8042c5, 0x54760e7fbc051c6c],
            [0xd4c08880a5a4666d, 0x29610ae0eed8f1e7, 0xc34bd8e2fe5213e5],
            [0x2ad322ebf2f9043b, 0x8ac800aa67154c80, 0x6d0f76651d3c4d0c],
            [0xcf800ef2b83bb43a, 0xefe1c6cd064dd44c, 0x57dc5c7a60e2981b],
        ),
        (
            [0x6c50afb6e9fb123d, 0x6f28d015a2aa0b9d, 0x4e385994ebac94af],
            [0x194f9545adba52ce, 0xc675ce05588f882f, 0x57de8c051d4b7ef2],
            [0xea6b9f9d23d4a1ff, 0xd82aa6058c431457, 0x5fd4d8fda2f1e74a],
            [0x8f30fe43aa05b396, 0xe3593591eccd9efe, 0x7c5a1b128788c51f],
        ),
        (
            [0xd998efd82733e933, 0x6df216c33f8f3201, 0x11dc6f3fcb57d5d8],
            [0x8860a84722025e05, 0x33176469aa6ef630, 0x607507ebc5b864d7],
            [0xfa3a0d66cdfbc1b3, 0xbd47bd3343aad307, 0xdaf50186477f6a77],
            [0x69c8d8c24f416884, 0x4b597d648a162147, 0x95603a5d95c9512a],
        ),
    ];

    /// Elements whose products drive every reduction spill: all-ones, top bits only, identities.
    const CORNERS: [F192; 5] = [
        F192::ZERO,
        F192::ONE,
        F192::Y,
        F192::new(u64::MAX, u64::MAX, u64::MAX),
        F192::new(1 << 63, 1 << 63, 1 << 63),
    ];

    /// Random pairs followed by every pair of corners.
    fn operand_pairs(seed: u64) -> Vec<(F192, F192)> {
        let mut rng = StdRng::seed_from_u64(seed);
        let random = (0..10_000).map(|_| rng.random());
        let corners = CORNERS.iter().flat_map(|&a| CORNERS.iter().map(move |&b| (a, b)));
        random.chain(corners).collect()
    }

    #[test]
    fn python_vectors_and_modulus() {
        for (a, b, c, s) in VECTORS {
            let (a, b) = (F192::from_limbs(a), F192::from_limbs(b));
            assert_eq!(a * b, F192::from_limbs(c));
            assert_eq!(a.square(), F192::from_limbs(s));
            assert_eq!(software::mul(a, b), F192::from_limbs(c));
        }
        assert_eq!(F192::Y * F192::Y * F192::Y, F192::Y + F192::ONE);
    }

    #[test]
    fn products_match_software() {
        for (a, b) in operand_pairs(2) {
            let want = software::mul(a, b);
            // Dispatched product, its unreduced form, and squaring.
            assert_eq!(a * b, want);
            assert_eq!(a.mul_unreduced(b).reduce(), want);
            assert_eq!(a.square(), software::mul(a, a));
            // A mixed product is a full product by an element with no y part.
            let k = F64(b.c1);
            let want = software::mul(a, F192::from(k));
            assert_eq!(a.mul_base(k), want);
            assert_eq!(a.mul_base_unreduced(k).reduce(), want);
        }
    }

    #[test]
    fn batched_products_match_software() {
        // Four consecutive pairs per batch.
        let pairs = operand_pairs(6);
        for batch in pairs.as_chunks::<4>().0 {
            let a = batch.map(|(a, _)| a);
            let b = batch.map(|(_, b)| b);
            let want: [F192; 4] = std::array::from_fn(|i| software::mul(a[i], b[i]));
            assert_eq!(mul4(a, b), want);
            assert_eq!(mul_unreduced4(a, b).map(F192Unreduced::reduce), want);
            assert_eq!(mul2([a[0], a[1]], [b[0], b[1]]), [want[0], want[1]]);
        }
    }

    /// `pow` is repeated products, and agrees with the verifier's `E::pow` through the conversions.
    #[test]
    fn pow_matches_repeated_products_and_the_verifiers() {
        let mut rng = StdRng::seed_from_u64(3);
        for _ in 0..8 {
            let x: F192 = rng.random();
            let mut want = F192::ONE;
            for e in 0..20 {
                assert_eq!(x.pow(e), want, "exponent {e}");
                want *= x;
            }
            let e = rng.random::<u64>();
            assert_eq!(verifier::E::from(x.pow(e)), verifier::E::from(x).pow(e));
            assert_eq!(F192::from(verifier::E::from(x)), x);
        }
    }

    #[test]
    fn square_and_inv() {
        let mut rng = StdRng::seed_from_u64(4);
        for _ in 0..1000 {
            let a: F192 = rng.random();
            assert_eq!(a.square(), a * a);
            if !a.is_zero() {
                assert_eq!(a * a.inv(), F192::ONE);
            }
            // K-valued elements are the cases `inv`'s norm path is most likely to get wrong, and the
            // interpreter's MUL back-solve inverts K-valued words exclusively.
            let k = F192::from(rng.random::<F64>());
            if !k.is_zero() {
                assert_eq!(k * k.inv(), F192::ONE);
                assert_eq!(k.inv(), F192::from(F64(k.c0).inv()));
            }
        }
        assert_eq!(F192::ZERO.inv(), F192::ZERO);
    }

    #[test]
    fn batched_mixed_products_match_scalar() {
        let mut rng = StdRng::seed_from_u64(9);
        for _ in 0..200 {
            let w: [F192; 16] = rng.random();
            let packed = [
                Weights8::new(w[..8].try_into().unwrap()),
                Weights8::new(w[8..].try_into().unwrap()),
            ];
            assert!((0..16).all(|i| packed[i / 8].get(i % 8) == w[i]));
            let k: [F64; 16] = rng.random();
            let want = (0..16).map(|i| w[i].mul_base(k[i])).sum();
            assert_eq!(dot_base(&packed, &k).reduce(), want);
        }
    }

    /// `frobenius` is the shuffle form of `self^(2^64)`, which `inv` relies on.
    #[test]
    fn frobenius_is_the_64th_squaring() {
        let mut rng = StdRng::seed_from_u64(7);
        for _ in 0..200 {
            let a: F192 = rng.random();
            let mut want = a;
            for _ in 0..64 {
                want = want.square();
            }
            assert_eq!(a.frobenius(), want);
            // Three applications return the element (Gal(F192/K) has order 3),
            // and the norm a·φ(a)·φ²(a) lands in K.
            assert_eq!(a.frobenius().frobenius().frobenius(), a);
            let n = a * a.frobenius() * a.frobenius().frobenius();
            assert_eq!((n.c1, n.c2), (0, 0));
        }
    }

    #[test]
    fn unreduced_accumulation_matches_reduced_sum() {
        let mut rng = StdRng::seed_from_u64(5);
        for _ in 0..100 {
            // Start from an embedded element: its unreduced form reduces to itself.
            let start = rng.random();
            let mut acc = F192Unreduced::from(start);
            let mut want = start;
            // Sixteen full products and sixteen mixed products, summed both ways.
            for _ in 0..16 {
                let (a, b, k): (F192, F192, F64) = rng.random();
                acc ^= a.mul_unreduced(b) ^ a.mul_base_unreduced(k);
                want += a * b + a.mul_base(k);
            }
            assert_eq!(acc.reduce(), want);
        }
    }

    // GF(2)[x] helpers on u128 for the base-polynomial irreducibility test.

    fn gf2_mod(mut a: u128, m: u128) -> u128 {
        let dm = 127 - m.leading_zeros();
        while a != 0 {
            let da = 127 - a.leading_zeros();
            if da < dm {
                break;
            }
            a ^= m << (da - dm);
        }
        a
    }

    fn gf2_gcd(mut a: u128, mut b: u128) -> u128 {
        while b != 0 {
            let r = gf2_mod(a, b);
            a = b;
            b = r;
        }
        a
    }

    /// Rabin: p64 (degree 64 = 2^6) is irreducible iff x^(2^64) ≡ x mod p64
    /// and gcd(x^(2^32) − x, p64) = 1.
    #[test]
    fn base_poly_irreducible() {
        const P64: u128 = (1u128 << 64) | (R64 as u128);
        let mut t = F64::G;
        for _ in 0..32 {
            t = t.square();
        }
        assert_eq!(gf2_gcd((t.0 as u128) ^ 2, P64), 1, "factor of degree | 32");
        for _ in 0..32 {
            t = t.square();
        }
        assert_eq!(t, F64::G, "x^(2^64) != x mod p64");
    }

    // K[y] gcd for the extension-polynomial irreducibility test.

    fn pdeg(p: &[u64]) -> Option<usize> {
        p.iter().rposition(|&c| c != 0)
    }

    fn poly_mod(mut a: Vec<u64>, b: &[u64]) -> Vec<u64> {
        let db = pdeg(b).expect("mod by zero poly");
        let lead_inv = F64(b[db]).inv();
        while let Some(da) = pdeg(&a) {
            if da < db {
                break;
            }
            let q = F64(a[da]) * lead_inv;
            for i in 0..=db {
                a[da - db + i] ^= (q * F64(b[i])).0;
            }
        }
        a
    }

    fn poly_gcd(mut a: Vec<u64>, mut b: Vec<u64>) -> Vec<u64> {
        while pdeg(&b).is_some() {
            let r = poly_mod(a, &b);
            a = b;
            b = r;
        }
        a
    }

    /// Checks `gcd(y^|K| - y, y^3+y+1) = 1`; computes `y^(2^64)` by 64
    /// squarings.
    #[test]
    fn extension_poly_irreducible_over_base() {
        let mut t = F192::Y;
        for _ in 0..64 {
            t = t.square();
        }
        let d = t + F192::Y; // y^(2^64) − y as a deg ≤ 2 poly over K
        assert!(!d.is_zero());
        let f = vec![1u64, 1, 0, 1]; // y^3 + y + 1
        let g = poly_gcd(f, d.to_limbs().to_vec());
        assert_eq!(pdeg(&g), Some(0), "y^3+y+1 has a root in GF(2^64)");
    }
}

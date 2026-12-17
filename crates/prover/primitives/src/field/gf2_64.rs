// CREDIT: https://github.com/binius-zk/binius64, Apache-2.0.
//! The base field `K = GF(2)[x] / (x^64 + x^4 + x^3 + x + 1)`, in which `x` has order `2^64 - 1`.
//!
//! A product is one carry-less 64x64 multiplication followed by a reduction.
//!
//! On AArch64 with AES, the product and the square stay in the vector register: they fold the high word by two more carry-less multiplications by `0x1B`.
//!
//! Elsewhere they are crate `field`'s: its proved assembly on x86-64 with AVX and PCLMULQDQ, its portable product otherwise.

use core::iter::{Product, Sum};
use core::ops::{Add, AddAssign, Mul, MulAssign};

#[cfg(not(all(target_arch = "aarch64", target_feature = "aes")))]
use ::field::K as FieldK;

#[cfg(feature = "test-util")]
use rand::{
    Rng,
    distr::{Distribution, StandardUniform},
};

/// Reduction constant of the base field: `x^64 = x^4 + x^3 + x + 1 = 0x1B`.
pub const R64: u64 = 0x1B;

/// A GF(2^64) element; bit i = coefficient of x^i.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
#[repr(transparent)]
pub struct F64(pub u64);

impl F64 {
    pub const ZERO: Self = Self(0);
    pub const ONE: Self = Self(1);
    /// The generator `g = x`, with `ord(g) = 2^64 - 1`, larger than every index an admissible instance uses (§cpu).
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

    /// `self * self`.
    #[inline]
    pub fn square(self) -> Self {
        #[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
        {
            self * self
        }
        #[cfg(not(all(target_arch = "aarch64", target_feature = "aes")))]
        {
            Self(FieldK(self.0).square().0)
        }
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

    /// Multiplicative inverse `x^(2^64 - 2)`, mapping zero to zero: crate `field`'s, except on AArch64 with AES.
    ///
    /// There the Itoh-Tsujii chain 1, 2, 3, 6, 12, 24, 48, 60, 63 runs on the PMULL product, its runs of 6, 12 and 24
    /// squarings one nibble-table map each.
    pub fn inv(self) -> Self {
        #[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
        {
            // Square `v` a total of `n` times.
            let sq = |mut v: Self, n: u32| {
                for _ in 0..n {
                    v = v.square();
                }
                v
            };
            let [sq6, sq12, sq24] = &FROBENIUS;
            // Each step reads t_k = x^(2^k - 1).
            let t1 = self;
            let t2 = sq(t1, 1) * t1;
            let t3 = sq(t2, 1) * t1;
            let t6 = sq(t3, 3) * t3;
            let t12 = frobenius(t6, sq6) * t6;
            let t24 = frobenius(t12, sq12) * t12;
            let t48 = frobenius(t24, sq24) * t24;
            let t60 = frobenius(t48, sq12) * t12;
            let t63 = sq(t60, 3) * t3;
            // (x^(2^63 - 1))^2 = x^(2^64 - 2).
            sq(t63, 1)
        }
        #[cfg(not(all(target_arch = "aarch64", target_feature = "aes")))]
        {
            Self(FieldK(self.0).inv().0)
        }
    }
}

/// `v^(2^k)` for `k` = 6, 12, 24: squaring is GF(2)-linear, so its `k`-fold power is too, and
/// `FROBENIUS[_][p][n]` is the image of nibble value `n` at nibble `p`.
#[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
static FROBENIUS: [[[u64; 16]; 16]; 3] = [frobenius_table(6), frobenius_table(12), frobenius_table(24)];

/// The nibble tables of `v^(2^k)`.
#[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
const fn frobenius_table(k: u32) -> [[u64; 16]; 16] {
    let mut basis = [0u64; 64];
    let mut i = 0;
    while i < 64 {
        let mut v = 1u64 << i;
        let mut s = 0;
        while s < k {
            v = reduce(software::clmul(v, v));
            s += 1;
        }
        basis[i] = v;
        i += 1;
    }
    let mut table = [[0u64; 16]; 16];
    let mut p = 0;
    while p < 16 {
        let mut n = 1;
        while n < 16 {
            let mut b = 0;
            while b < 4 {
                if (n >> b) & 1 != 0 {
                    table[p][n] ^= basis[4 * p + b];
                }
                b += 1;
            }
            n += 1;
        }
        p += 1;
    }
    table
}

/// The linear map `table` holds, applied to `v`: one lookup per nibble.
#[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
#[inline]
fn frobenius(v: F64, table: &[[u64; 16]; 16]) -> F64 {
    let flat: &[u64] = core::hint::black_box(table.as_flattened());
    let mut acc = [0u64; 2];
    for p in 0..16 {
        acc[p & 1] ^= flat[16 * p + ((v.0 >> (4 * p)) as usize & 15)];
    }
    F64(acc[0] ^ acc[1])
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
        #[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
        {
            // SAFETY: aes target feature is enabled at compile time.
            unsafe { aarch64::mul_shift_tail(self, rhs) }
        }
        #[cfg(not(all(target_arch = "aarch64", target_feature = "aes")))]
        {
            Self((FieldK(self.0) * FieldK(rhs.0)).0)
        }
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

impl<'a> Sum<&'a F64> for F64 {
    #[inline]
    fn sum<I: Iterator<Item = &'a Self>>(iter: I) -> Self {
        iter.copied().sum()
    }
}

impl Product for F64 {
    #[inline]
    fn product<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self::ONE, |acc, x| acc * x)
    }
}

impl<'a> Product<&'a F64> for F64 {
    #[inline]
    fn product<I: Iterator<Item = &'a Self>>(iter: I) -> Self {
        iter.copied().product()
    }
}

/// A uniform element.
#[cfg(feature = "test-util")]
impl Distribution<F64> for StandardUniform {
    fn sample<R: Rng + ?Sized>(&self, rng: &mut R) -> F64 {
        F64(rng.random())
    }
}

/// The carry-less product of two 64-bit polynomials, as a 128-bit polynomial.
#[inline]
pub fn mul_wide(a: u64, b: u64) -> u128 {
    #[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
    {
        // SAFETY: aes is enabled at compile time; the reinterpret is between 128-bit values.
        unsafe { core::mem::transmute::<core::arch::aarch64::uint64x2_t, u128>(aarch64::pmull(a, b)) }
    }
    #[cfg(all(target_arch = "x86_64", target_feature = "pclmulqdq"))]
    {
        // SAFETY: pclmulqdq is enabled at compile time.
        unsafe { x86_64::clmul(a, b) }
    }
    #[cfg(not(any(
        all(target_arch = "aarch64", target_feature = "aes"),
        all(target_arch = "x86_64", target_feature = "pclmulqdq")
    )))]
    {
        software::clmul(a, b)
    }
}

/// A 128-bit carry-less product reduced by `x^64 = x^4 + x^3 + x + 1`: crate `field`'s.
pub use ::field::reduce;

#[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
pub mod aarch64 {
    use super::{F64, R64};
    use crate::field::neon::xor3_u64;
    use core::arch::aarch64::*;
    use core::mem::transmute;

    /// 64x64 carry-less product as a 128-bit NEON vector.
    ///
    /// # Safety
    /// Requires the `aes` target feature (compiles to PMULL); only call where
    /// `aes` is statically enabled or has been runtime-detected.
    #[inline]
    #[target_feature(enable = "aes")]
    pub unsafe fn pmull(a: u64, b: u64) -> uint64x2_t {
        // SAFETY: u128 and uint64x2_t are both 128-bit values.
        unsafe { transmute::<u128, uint64x2_t>(vmull_p64(a, b)) }
    }

    /// Carry-less product of the two *high* lanes: PMULL2 on the register
    /// pair, no lane extraction (the lane-crossing-free way to fold a
    /// product's high half).
    ///
    /// # Safety
    /// Requires the `aes` target feature; see [`pmull`].
    #[inline]
    #[target_feature(enable = "aes")]
    pub unsafe fn pmull_hi(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
        // SAFETY: bit-level reinterprets between 128-bit vector types.
        unsafe {
            transmute::<u128, uint64x2_t>(vmull_high_p64(
                transmute::<uint64x2_t, poly64x2_t>(a),
                transmute::<uint64x2_t, poly64x2_t>(b),
            ))
        }
    }

    /// The product of the low lanes, written out: `vmull_p64` takes the lanes as scalars, so
    /// through it the compiler moves each operand over from a general register.
    ///
    /// # Safety
    /// Requires the `aes` target feature; see [`pmull`].
    #[inline(always)]
    pub unsafe fn pmull_lo_asm(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
        let out;
        // SAFETY: one PMULL on vector registers.
        unsafe {
            core::arch::asm!(
                "pmull {o:v}.1q, {a:v}.1d, {b:v}.1d",
                o = lateout(vreg) out, a = in(vreg) a, b = in(vreg) b,
                options(pure, nomem, nostack, preserves_flags),
            );
        }
        out
    }

    /// [`pmull_hi`], written out as [`pmull_lo_asm`] is.
    ///
    /// # Safety
    /// Requires the `aes` target feature; see [`pmull`].
    #[inline(always)]
    pub unsafe fn pmull_hi_asm(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
        let out;
        // SAFETY: one PMULL2 on vector registers.
        unsafe {
            core::arch::asm!(
                "pmull2 {o:v}.1q, {a:v}.2d, {b:v}.2d",
                o = lateout(vreg) out, a = in(vreg) a, b = in(vreg) b,
                options(pure, nomem, nostack, preserves_flags),
            );
        }
        out
    }

    /// Reduce two 128-bit carry-less products into one lane pair: `[reduce(p0), reduce(p1)]`.
    ///
    /// Each product reduces in place, then one zip pairs the two low lanes:
    ///
    /// ```text
    ///     t = hi * 0x1B       one high-lane multiply
    ///     u = t.hi * 0x1B     one more: t.hi has at most 4 bits, so u fits in lane 0
    ///     e = p ^ t ^ u       one three-way XOR, lane 0 is the result
    /// ```
    ///
    /// Seven instructions for the pair.
    ///
    /// # Safety
    /// Requires the `aes` target feature; see [`pmull`].
    #[inline]
    #[target_feature(enable = "aes")]
    pub unsafe fn reduce_pair_pmull4(p0: uint64x2_t, p1: uint64x2_t) -> uint64x2_t {
        // SAFETY: function carries the aes target feature.
        unsafe {
            let r = vdupq_n_u64(R64);
            let (t0, t1) = (pmull_hi(p0, r), pmull_hi(p1, r));
            let (u0, u1) = (pmull_hi(t0, r), pmull_hi(t1, r));
            let (mut e0, mut e1) = (xor3_u64(p0, t0, u0), xor3_u64(p1, t1, u1));
            // Why: only lane 0 of each sum survives the zip.
            // LLVM would gather the six low lanes with three inserts and XOR once: one instruction more.
            // An empty asm block hides the lanes from it, and emits nothing.
            core::arch::asm!(
                "/* {0:v} {1:v} */",
                inout(vreg) e0,
                inout(vreg) e1,
                options(pure, nomem, nostack, preserves_flags)
            );
            vzip1q_u64(e0, e1)
        }
    }

    /// The default `Mul` kernel on aarch64. 3-PMULL multiply: product, then two
    /// PMULL-by-0x1B folds, the second taking the first's ≤4-bit overflow
    /// exactly (`ov·0x1B` fits in 8 bits). The shift-XOR tail this replaced was
    /// chosen on the premise that the vector pipes were PMULL-saturated and the
    /// scalar ports free; PMULL retires at about the rate `eor` does here, so
    /// the extra product costs less than the lane extraction it removes.
    ///
    /// # Safety
    /// Requires the `aes` target feature; see [`pmull`].
    #[inline]
    #[target_feature(enable = "aes")]
    pub unsafe fn mul_shift_tail(a: F64, b: F64) -> F64 {
        // SAFETY: function carries the aes target feature.
        unsafe {
            let r = vdupq_n_u64(R64);
            let p = pmull(a.0, b.0);
            let t = pmull_hi(p, r);
            let u = pmull_hi(t, r);
            F64(vgetq_lane_u64::<0>(veorq_u64(veorq_u64(p, t), u)))
        }
    }
}

/// The x86-64 carry-less product.
#[cfg(target_arch = "x86_64")]
pub mod x86_64 {
    use core::arch::x86_64::*;

    /// 64x64 carry-less product.
    ///
    /// # Safety
    ///
    /// Requires the `pclmulqdq` target feature.
    #[inline]
    #[target_feature(enable = "pclmulqdq")]
    pub unsafe fn clmul(a: u64, b: u64) -> u128 {
        // Move both operands into the low qword of a vector register.
        let (a, b) = (_mm_cvtsi64_si128(a as i64), _mm_cvtsi64_si128(b as i64));
        // SAFETY: both types are 128 bits wide with no invalid bit patterns.
        unsafe { core::mem::transmute::<__m128i, u128>(_mm_clmulepi64_si128::<0x00>(a, b)) }
    }
}

pub mod software {
    /// Portable 64x64 carry-less product, crate `field`'s: the fallback paths' and the tests' reference.
    pub use ::field::clmul;
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{Rng, SeedableRng, rngs::StdRng};

    /// Independent Python reference vectors: (a, b, a * b).
    const VECTORS: [(u64, u64, u64); 3] = [
        (0x01090913877ed8ed, 0x66ab35ac2768468f, 0x50c4519dc383744a),
        (0xa7715ae18f12a3b5, 0x05743059f43fa4f5, 0xeb64cd9cd9cda6df),
        (0xbd3efb4705e79ddd, 0x3aff618604de4ae0, 0xc3d7a95fa9cb59bb),
    ];

    /// Operands that exercise the reduction's spill: the top bits set, all bits set, and the identities.
    const CORNERS: [u64; 6] = [0, 1, u64::MAX, 1 << 63, 0xF000_0000_0000_0000, R64];

    /// Reference product: schoolbook multiply, then bit-by-bit long division by the modulus.
    fn reference_mul(a: u64, b: u64) -> u64 {
        let mut p = (0..64)
            .filter(|i| (a >> i) & 1 != 0)
            .fold(0u128, |p, i| p ^ (b as u128) << i);
        // Clear bits 127..64 from the top, each with one shifted copy of x^64 + 0x1B.
        for bit in (64..128).rev() {
            if (p >> bit) & 1 != 0 {
                p ^= ((1u128 << 64) | R64 as u128) << (bit - 64);
            }
        }
        p as u64
    }

    #[test]
    fn python_vectors() {
        for (a, b, c) in VECTORS {
            assert_eq!(F64(a) * F64(b), F64(c));
            assert_eq!(reference_mul(a, b), c);
        }
    }

    #[test]
    fn mul_and_square_match_the_reference() {
        let mut rng = StdRng::seed_from_u64(1);
        // Random operands, then every pair of corners.
        let random = (0..10_000).map(|_| rng.random());
        let corners = CORNERS.iter().flat_map(|&a| CORNERS.iter().map(move |&b| (a, b)));
        for (a, b) in random.chain(corners) {
            let want = reference_mul(a, b);
            // The dispatched product and the portable composition agree with the reference.
            assert_eq!((F64(a) * F64(b)).0, want);
            assert_eq!(reduce(software::clmul(a, b)), want);
            // The widening product is the carry-less product on every backend.
            assert_eq!(mul_wide(a, b), software::clmul(a, b));
            assert_eq!(F64(a).square(), F64(reference_mul(a, a)));
        }
    }

    /// Every NEON mul variant agrees with the software reference.
    #[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
    #[test]
    fn neon_variants_match_software() {
        use core::arch::aarch64::vgetq_lane_u64;

        let mut rng = StdRng::seed_from_u64(5);
        // Random pairs, then every pair of corners.
        let random = (0..10_000).map(|_| rng.random());
        let corners = CORNERS.iter().flat_map(|&a| CORNERS.iter().map(move |&b| (a, b)));
        for (a, b) in random.chain(corners) {
            // SAFETY: aes target feature is enabled at compile time.
            unsafe {
                assert_eq!(aarch64::mul_shift_tail(F64(a), F64(b)).0, reference_mul(a, b));
                // The pair reduction takes two wide products and returns both reduced, in lane order:
                //
                //     [a * b, b * b]  ->  lane 0 = a * b,  lane 1 = b * b
                let (p0, p1) = (aarch64::pmull(a, b), aarch64::pmull(b, b));
                let pair = aarch64::reduce_pair_pmull4(p0, p1);
                assert_eq!(vgetq_lane_u64::<0>(pair), reference_mul(a, b));
                assert_eq!(vgetq_lane_u64::<1>(pair), reference_mul(b, b));
            }
        }
    }

    #[test]
    fn inverses() {
        let mut rng = StdRng::seed_from_u64(2);
        // Random elements, then the nonzero corners.
        let elements = (0..200).map(|_| rng.random()).chain(CORNERS.into_iter().skip(1));
        for a in elements.map(F64) {
            assert_eq!(a * a.inv(), F64::ONE);
        }
        // Zero has no inverse and maps to zero by convention.
        assert_eq!(F64::ZERO.inv(), F64::ZERO);
    }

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

    /// x is primitive: x^((2^64−1)/q) ≠ 1 for every prime q | 2^64 − 1.
    #[test]
    fn x_is_primitive() {
        let n: u128 = (1 << 64) - 1;
        for q in [3u128, 5, 17, 257, 641, 65537, 6700417] {
            assert_ne!(F64::G.pow(n / q), F64::ONE, "x^((2^64-1)/{q}) == 1");
        }
        // The full order closes the cycle.
        assert_eq!(F64::G.pow(n), F64::ONE);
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

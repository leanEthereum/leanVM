//! Eight-element `F192` kernels that never move a word through an integer register.
//!
//! On AVX-512 the eight elements are `x8`'s, coefficient-major in three registers.
//!
//! With VPCLMULQDQ but no AVX-512 they are two halves of four lanes in the `x4` form, a YMM plane per
//! coefficient.
//!
//! A kernel loads its operands straight from memory, so it must only read values stored before the
//! current loop iteration: a 512-bit load over a word just stored stalls on the store buffer.
//!
//! Products accumulate unreduced in [`Acc8`], one reduction per sum rather than per term.

use super::gf2_64::F64;
use super::gf2_64x3::F192;
#[cfg(not(all(target_arch = "x86_64", target_feature = "vpclmulqdq", target_feature = "avx512f")))]
use super::gf2_64x3::F192Unreduced;

#[cfg(all(target_arch = "x86_64", target_feature = "vpclmulqdq", target_feature = "avx512f"))]
pub use super::x8::{Acc8, F64x8, F192x8};
#[cfg(all(
    target_arch = "x86_64",
    target_feature = "vpclmulqdq",
    target_feature = "avx2",
    not(target_feature = "avx512f")
))]
pub use avx2::{F64x8, F192x8, Prod8};
#[cfg(not(all(target_arch = "x86_64", target_feature = "vpclmulqdq", target_feature = "avx2")))]
pub use portable::{F64x8, F192x8, Prod8};
#[cfg(not(all(target_arch = "x86_64", target_feature = "vpclmulqdq", target_feature = "avx512f")))]
pub use sum::Acc8;

/// The unreduced products of eight elements, lane by lane: what [`F192x8::mul_unreduced`] returns.
/// A sum of them is an XOR, and [`Prod8::reduce_lanes`] reduces each lane on its own.
#[cfg(all(target_arch = "x86_64", target_feature = "vpclmulqdq", target_feature = "avx512f"))]
pub type Prod8 = Acc8;

/// The eight-lane types on a target without the wide multiplier.
#[cfg(not(all(target_arch = "x86_64", target_feature = "vpclmulqdq", target_feature = "avx2")))]
mod portable {
    use super::sum::halves;
    use super::{F64, F192, F192Unreduced};
    use crate::field::gf2_64x3::{mul_unreduced4, mul4};

    #[inline(always)]
    fn join<T: Copy>(a: [T; 4], b: [T; 4]) -> [T; 8] {
        [a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3]]
    }

    /// The even lanes of `a` then of `b`, and the odd ones.
    fn even_odd<T: Copy>(a: &[T; 8], b: &[T; 8]) -> ([T; 8], [T; 8]) {
        let pick = |parity: usize| {
            core::array::from_fn(|i| {
                if i < 4 {
                    a[2 * i + parity]
                } else {
                    b[2 * (i - 4) + parity]
                }
            })
        };
        (pick(0), pick(1))
    }

    /// Eight elements, on a target without the wide multiplier. Line-aligned, so that an
    /// array of them is still published by the streaming stores where those exist.
    #[derive(Clone, Copy, Debug)]
    #[repr(C, align(64))]
    pub struct F192x8([F192; 8]);

    // SAFETY: one field, an array of plain elements.
    unsafe impl crate::Plain for F192x8 {}

    impl F192x8 {
        #[inline]
        pub fn splat(r: F192) -> Self {
            Self([r; 8])
        }

        #[inline]
        pub fn from_array(e: &[F192; 8]) -> Self {
            Self(*e)
        }

        #[inline]
        pub fn to_array(self) -> [F192; 8] {
            self.0
        }

        #[inline(always)]
        pub fn mul_unreduced(self, rhs: Self) -> Prod8 {
            let ((x0, x1), (y0, y1)) = (halves(&self.0), halves(&rhs.0));
            Prod8(join(mul_unreduced4(x0, y0), mul_unreduced4(x1, y1)))
        }

        /// `([a0, a2, a4, a6, b0, b2, b4, b6], [a1, a3, a5, a7, b1, b3, b5, b7])`.
        #[inline]
        pub fn even_odd(a: Self, b: Self) -> (Self, Self) {
            let (even, odd) = even_odd(&a.0, &b.0);
            (Self(even), Self(odd))
        }
    }

    impl core::ops::Mul for F192x8 {
        type Output = Self;

        #[inline(always)]
        fn mul(self, rhs: Self) -> Self {
            let ((x0, x1), (y0, y1)) = (halves(&self.0), halves(&rhs.0));
            Self(join(mul4(x0, y0), mul4(x1, y1)))
        }
    }

    impl core::ops::Add for F192x8 {
        type Output = Self;

        #[inline]
        fn add(self, rhs: Self) -> Self {
            Self(core::array::from_fn(|i| self.0[i] + rhs.0[i]))
        }
    }

    /// Eight base-field elements, on a target without the wide multiplier.
    #[derive(Clone, Copy, Debug)]
    #[repr(transparent)]
    pub struct F64x8([F64; 8]);

    // SAFETY: one field, an array of plain elements.
    unsafe impl crate::Plain for F64x8 {}

    impl F64x8 {
        #[inline]
        pub fn from_array(k: &[F64; 8]) -> Self {
            Self(*k)
        }
    }

    impl core::ops::Add for F64x8 {
        type Output = Self;

        #[inline]
        fn add(self, rhs: Self) -> Self {
            Self(core::array::from_fn(|i| self.0[i] + rhs.0[i]))
        }
    }

    impl F192x8 {
        /// The eight mixed products `self_i * k_i`, unreduced.
        #[inline]
        pub fn mul_base_unreduced(self, k: F64x8) -> Prod8 {
            Prod8(core::array::from_fn(|i| self.0[i].mul_base_unreduced(k.0[i])))
        }
    }

    /// The embedding of the base field.
    impl From<F64x8> for F192x8 {
        #[inline]
        fn from(k: F64x8) -> Self {
            Self(k.0.map(F192::from))
        }
    }

    /// The unreduced products of eight elements, lane by lane, on a target without the wide multiplier.
    #[derive(Clone, Copy, Debug)]
    pub struct Prod8([F192Unreduced; 8]);

    impl Prod8 {
        pub const ZERO: Self = Self([F192Unreduced::ZERO; 8]);

        /// The sum of the eight lanes, reduced.
        #[inline]
        pub fn reduce(self) -> F192 {
            self.0
                .into_iter()
                .fold(F192Unreduced::ZERO, |sum, lane| sum ^ lane)
                .reduce()
        }

        /// Every lane reduced on its own.
        #[inline]
        pub fn reduce_lanes(self) -> F192x8 {
            F192x8(self.0.map(F192Unreduced::reduce))
        }
    }

    impl core::ops::BitXorAssign for Prod8 {
        #[inline]
        fn bitxor_assign(&mut self, rhs: Self) {
            for (a, b) in self.0.iter_mut().zip(rhs.0) {
                *a ^= b;
            }
        }
    }

    impl core::ops::BitXor for Prod8 {
        type Output = Self;

        #[inline]
        fn bitxor(mut self, rhs: Self) -> Self {
            self ^= rhs;
            self
        }
    }
}

/// The dot-product accumulator on a target without the AVX-512 multiplier.
#[cfg(not(all(target_arch = "x86_64", target_feature = "vpclmulqdq", target_feature = "avx512f")))]
mod sum {
    use super::{F192, F192Unreduced};
    use crate::field::gf2_64x3::mul_unreduced4;

    /// The two quads of eight lanes. Straight-line, so a product's halves stay in registers:
    /// an `array::map` over the halves is not inlined and passes both through memory.
    #[inline(always)]
    pub(super) fn halves<T: Copy>(x: &[T; 8]) -> ([T; 4], [T; 4]) {
        ([x[0], x[1], x[2], x[3]], [x[4], x[5], x[6], x[7]])
    }

    /// The unreduced sum of eight-element products: one sum, where [`Prod8`](super::Prod8) keeps
    /// eight. A NEON register file cannot hold eight lanes of three 128-bit coefficients, and on
    /// AVX2 the dot products it sums take their operands straight from memory, with no plane
    /// transpose, so a sum read only whole is kept as one.
    #[derive(Clone, Copy, Debug)]
    pub struct Acc8(F192Unreduced);

    impl Acc8 {
        pub const ZERO: Self = Self(F192Unreduced::ZERO);

        #[inline]
        pub fn reduce(self) -> F192 {
            self.0.reduce()
        }
    }

    impl From<F192Unreduced> for Acc8 {
        #[inline]
        fn from(u: F192Unreduced) -> Self {
            Self(u)
        }
    }

    impl core::ops::BitXorAssign for Acc8 {
        #[inline]
        fn bitxor_assign(&mut self, rhs: Self) {
            self.0 ^= rhs.0;
        }
    }

    #[inline(always)]
    pub(super) fn dot_ext(x: &[F192; 8], y: &[F192; 8]) -> Acc8 {
        let ((x0, x1), (y0, y1)) = (halves(x), halves(y));
        let sum = mul_unreduced4(x0, y0)
            .into_iter()
            .chain(mul_unreduced4(x1, y1))
            .fold(F192Unreduced::ZERO, |sum, p| sum ^ p);
        Acc8(sum)
    }
}

/// `x0 + r * (x0 + x1)`, elementwise.
#[inline(always)]
pub fn fold_pairs8_ext(x0: &[F192; 8], x1: &[F192; 8], r: F192) -> [F192; 8] {
    let a = F192x8::from_array(x0);
    (a + F192x8::splat(r) * (a + F192x8::from_array(x1))).to_array()
}

/// `(sum x0*y0, sum (x0+x1)*(y0+y1))` over eight terms.
#[inline(always)]
pub fn msg_terms8_ext(x0: &[F192; 8], x1: &[F192; 8], y0: &[F192; 8], y1: &[F192; 8]) -> (Acc8, Acc8) {
    #[cfg(all(target_arch = "x86_64", target_feature = "vpclmulqdq", target_feature = "avx512f"))]
    {
        let (a0, a1) = (F192x8::from_array(x0), F192x8::from_array(x1));
        let (b0, b1) = (F192x8::from_array(y0), F192x8::from_array(y1));
        (a0.mul_unreduced(b0), (a0 + a1).mul_unreduced(b0 + b1))
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "vpclmulqdq", target_feature = "avx512f")))]
    {
        let xs: [F192; 8] = core::array::from_fn(|j| x0[j] + x1[j]);
        let ys: [F192; 8] = core::array::from_fn(|j| y0[j] + y1[j]);
        (sum::dot_ext(x0, y0), sum::dot_ext(&xs, &ys))
    }
}

/// `sum x0*y0` over eight terms.
#[inline(always)]
pub fn msg_lone8_ext(x0: &[F192; 8], y0: &[F192; 8]) -> Acc8 {
    #[cfg(all(target_arch = "x86_64", target_feature = "vpclmulqdq", target_feature = "avx512f"))]
    return F192x8::from_array(x0).mul_unreduced(F192x8::from_array(y0));
    #[cfg(not(all(target_arch = "x86_64", target_feature = "vpclmulqdq", target_feature = "avx512f")))]
    sum::dot_ext(x0, y0)
}

/// The eight mixed products `c * k_i`, unreduced.
#[inline]
pub fn mul_base_splat8(c: F192, k: &[F64; 8]) -> Prod8 {
    F192x8::splat(c).mul_base_unreduced(F64x8::from_array(k))
}

/// `out[i] += add[i]` over eight elements.
#[inline]
pub fn xor_into8(out: &mut [F192; 8], add: &[F192; 8]) {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
    for i in 0..3 {
        use crate::simd::{load, store, xor};
        let sum = xor(load(out, i), load(add, i));
        store(out, i, sum);
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f")))]
    for (o, a) in out.iter_mut().zip(add) {
        *o += *a;
    }
}

/// The eight-lane types with VPCLMULQDQ but no AVX-512: two halves of four lanes, each the `x4` form, a
/// YMM plane per coefficient, so a product is lane-wise, two lanes to an instruction.
#[cfg(all(
    target_arch = "x86_64",
    target_feature = "vpclmulqdq",
    target_feature = "avx2",
    not(target_feature = "avx512f")
))]
mod avx2 {
    use core::arch::x86_64::*;

    use super::{F64, F192};
    use crate::field::x4::{F64x4, F192x4, Mixed4};

    /// Lanes `4h ..= 4h + 3` in half `h`. Line-aligned, as the portable form is.
    #[derive(Clone, Copy, Debug)]
    #[repr(C, align(64))]
    pub struct F192x8([F192x4; 2]);

    // SAFETY: `repr(C)` over vectors that fill the alignment, so no padding and no invalid bit pattern.
    unsafe impl crate::Plain for F192x8 {}

    /// Lanes `4h ..= 4h + 3` in half `h`.
    #[derive(Clone, Copy, Debug)]
    #[repr(C)]
    pub struct F64x8([F64x4; 2]);

    // SAFETY: `repr(C)` over vectors, which have no padding and no invalid bit pattern.
    unsafe impl crate::Plain for F64x8 {}

    /// Unreduced lane-wise products, half by half.
    #[derive(Clone, Copy, Debug)]
    pub struct Prod8([Mixed4; 2]);

    impl F192x8 {
        #[inline(always)]
        pub fn splat(r: F192) -> Self {
            Self([F192x4::splat(r); 2])
        }

        #[inline(always)]
        pub fn from_array(e: &[F192; 8]) -> Self {
            let (halves, _) = e.as_chunks::<4>();
            Self([F192x4::load(&halves[0]), F192x4::load(&halves[1])])
        }

        #[inline(always)]
        pub fn to_array(self) -> [F192; 8] {
            let mut out = [F192::ZERO; 8];
            let (halves, _) = out.as_chunks_mut::<4>();
            self.0[0].store(&mut halves[0]);
            self.0[1].store(&mut halves[1]);
            out
        }

        #[inline(always)]
        pub fn mul_unreduced(self, rhs: Self) -> Prod8 {
            Prod8(std::array::from_fn(|h| self.0[h].mul_unreduced(rhs.0[h])))
        }

        /// The eight mixed products `self_i * k_i`, unreduced.
        #[inline(always)]
        pub fn mul_base_unreduced(self, k: F64x8) -> Prod8 {
            Prod8(std::array::from_fn(|h| {
                let mut p = Mixed4::ZERO;
                p.add(self.0[h], k.0[h]);
                p
            }))
        }

        /// `([a0, a2, a4, a6, b0, b2, b4, b6], [a1, a3, a5, a7, b1, b3, b5, b7])`.
        #[inline(always)]
        pub fn even_odd(a: Self, b: Self) -> (Self, Self) {
            // Per plane, `[x0, x4, x2, x6]` reordered to `[x0, x2, x4, x6]`, and the same for the odd lanes.
            let split = |x: Self| -> (F192x4, F192x4) {
                let [lo, hi] = x.0.map(|h| h.0);
                // SAFETY: the module's cfg enables avx2.
                unsafe {
                    (
                        F192x4(std::array::from_fn(|k| {
                            _mm256_permute4x64_epi64::<0xD8>(_mm256_unpacklo_epi64(lo[k], hi[k]))
                        })),
                        F192x4(std::array::from_fn(|k| {
                            _mm256_permute4x64_epi64::<0xD8>(_mm256_unpackhi_epi64(lo[k], hi[k]))
                        })),
                    )
                }
            };
            let ((ae, ao), (be, bo)) = (split(a), split(b));
            (Self([ae, be]), Self([ao, bo]))
        }

        /// Eight runs of eight consecutive elements, transposed: `out[j]` lane `p` is `src[8p + j]`.
        #[inline(always)]
        pub fn load_runs(src: &[F192; 64]) -> [Self; 8] {
            std::array::from_fn(|j| {
                Self(std::array::from_fn(|h| {
                    F192x4::load(&std::array::from_fn(|i| src[8 * (4 * h + i) + j]))
                }))
            })
        }

        /// Stores the lanes `a0 b0 a1 b1 … a7 b7`.
        #[inline(always)]
        pub fn store_interleaved(a: Self, b: Self, dst: &mut [core::mem::MaybeUninit<F192>; 16]) {
            let (a, b) = (a.to_array(), b.to_array());
            for (i, slot) in dst.iter_mut().enumerate() {
                slot.write(if i % 2 == 0 { a[i / 2] } else { b[i / 2] });
            }
        }

        /// Lanes `0..4` and `4..8`.
        #[inline(always)]
        pub fn halves(self) -> [F192x4; 2] {
            self.0
        }
    }

    impl core::ops::Add for F192x8 {
        type Output = Self;

        #[inline(always)]
        fn add(self, rhs: Self) -> Self {
            Self([self.0[0] + rhs.0[0], self.0[1] + rhs.0[1]])
        }
    }

    impl core::ops::Mul for F192x8 {
        type Output = Self;

        #[inline(always)]
        fn mul(self, rhs: Self) -> Self {
            self.mul_unreduced(rhs).reduce_lanes()
        }
    }

    /// The embedding of the base field.
    impl From<F64x8> for F192x8 {
        #[inline(always)]
        fn from(k: F64x8) -> Self {
            Self(k.0.map(F192x4::from))
        }
    }

    impl F64x8 {
        #[inline(always)]
        pub fn from_array(k: &[F64; 8]) -> Self {
            let (halves, _) = k.as_chunks::<4>();
            Self([F64x4::load(&halves[0]), F64x4::load(&halves[1])])
        }
    }

    impl core::ops::Add for F64x8 {
        type Output = Self;

        #[inline(always)]
        fn add(self, rhs: Self) -> Self {
            Self([self.0[0] + rhs.0[0], self.0[1] + rhs.0[1]])
        }
    }

    impl Prod8 {
        pub const ZERO: Self = Self([Mixed4::ZERO; 2]);

        /// The sum of the eight lanes, reduced once.
        #[inline]
        pub fn reduce(self) -> F192 {
            let [mut sum, other] = self.0;
            sum ^= other;
            sum.sum()
        }

        /// Every lane reduced on its own.
        #[inline(always)]
        pub fn reduce_lanes(self) -> F192x8 {
            F192x8(self.0.map(Mixed4::reduce))
        }
    }

    impl core::ops::BitXorAssign for Prod8 {
        #[inline(always)]
        fn bitxor_assign(&mut self, rhs: Self) {
            self.0[0] ^= rhs.0[0];
            self.0[1] ^= rhs.0[1];
        }
    }

    impl core::ops::BitXor for Prod8 {
        type Output = Self;

        #[inline(always)]
        fn bitxor(mut self, rhs: Self) -> Self {
            self ^= rhs;
            self
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::arb::{f64x8, f192, f192_uniform, f192x8};
    use proptest::array::uniform8;
    use proptest::prelude::*;

    /// The reduced dot product of eight lanes.
    fn dot(x: &[F192; 8], y: &[F192; 8]) -> F192 {
        (0..8).map(|j| x[j] * y[j]).sum()
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(2048))]

        #[test]
        fn folds_and_message_sums_match_scalar(
            x0 in f192x8(),
            x1 in f192x8(),
            y0 in f192x8(),
            y1 in f192x8(),
            r in f192(),
        ) {
            // The fold x0 + r * (x0 + x1), lane by lane.
            prop_assert_eq!(fold_pairs8_ext(&x0, &x1, r), std::array::from_fn(|j| x0[j] + r * (x0[j] + x1[j])));
            // The two sums of a sumcheck message: at 0, and of the sums of both halves.
            let (u0, u2) = msg_terms8_ext(&x0, &x1, &y0, &y1);
            let xs: [F192; 8] = std::array::from_fn(|j| x0[j] + x1[j]);
            let ys: [F192; 8] = std::array::from_fn(|j| y0[j] + y1[j]);
            prop_assert_eq!(u0.reduce(), dot(&x0, &y0));
            prop_assert_eq!(u2.reduce(), dot(&xs, &ys));
            prop_assert_eq!(msg_lone8_ext(&x0, &y0).reduce(), dot(&x0, &y0));
            // Accumulation across calls sums before the one reduction, from an embedded unreduced product.
            let mut acc = Acc8::from(r.mul_unreduced(y1[0]));
            acc ^= msg_lone8_ext(&x0, &y0);
            acc ^= msg_lone8_ext(&x1, &y1);
            prop_assert_eq!(acc.reduce(), r * y1[0] + dot(&x0, &y0) + dot(&x1, &y1));
            let mut zero = Acc8::ZERO;
            zero ^= msg_lone8_ext(&x1, &y0);
            prop_assert_eq!(zero.reduce(), dot(&x1, &y0));
            // The lane-wise sum in place.
            let mut sum = x0;
            xor_into8(&mut sum, &x1);
            prop_assert_eq!(sum, xs);
        }

        #[test]
        fn lane_products_match_scalar(
            x0 in f192x8(),
            x1 in f192x8(),
            y0 in f192x8(),
            r in f192(),
            k0 in f64x8(),
            k1 in f64x8(),
        ) {
            let (xa, xb, xc) = (F192x8::from_array(&x0), F192x8::from_array(&x1), F192x8::from_array(&y0));
            // Lane-wise sum, product and broadcast.
            prop_assert_eq!(F192x8::splat(r).to_array(), [r; 8]);
            prop_assert_eq!((xa + xb).to_array(), std::array::from_fn(|j| x0[j] + x1[j]));
            prop_assert_eq!((xa * xb).to_array(), std::array::from_fn(|j| x0[j] * x1[j]));
            // Unreduced products XOR lane by lane, then reduce per lane or across the lanes.
            let sum = (xa.mul_unreduced(xb) ^ xc.mul_unreduced(xa)).reduce_lanes();
            prop_assert_eq!(sum.to_array(), std::array::from_fn(|j| x0[j] * x1[j] + y0[j] * x0[j]));
            prop_assert_eq!(xa.mul_unreduced(xb).reduce(), dot(&x0, &x1));
            // K lanes: the sum and the embedding.
            let (ka, kb) = (F64x8::from_array(&k0), F64x8::from_array(&k1));
            prop_assert_eq!(F192x8::from(ka + kb).to_array(), std::array::from_fn(|j| F192::from(k0[j] + k1[j])));
            prop_assert_eq!(F192x8::from(ka).to_array(), k0.map(F192::from));
            // Mixed products by lanes and by a broadcast, summed before the per-lane reduction.
            prop_assert_eq!(
                xa.mul_base_unreduced(ka).reduce_lanes().to_array(),
                std::array::from_fn(|j| x0[j].mul_base(k0[j]))
            );
            let mut per = Prod8::ZERO;
            per ^= mul_base_splat8(r, &k0);
            per ^= mul_base_splat8(x0[0], &k1);
            let want: [F192; 8] = std::array::from_fn(|j| r.mul_base(k0[j]) + x0[0].mul_base(k1[j]));
            prop_assert_eq!(per.reduce_lanes().to_array(), want);
            prop_assert_eq!(per.reduce(), want.into_iter().sum::<F192>());
        }

        #[test]
        fn lane_selections_place_every_lane(a in uniform8(f192_uniform()), b in uniform8(f192_uniform())) {
            let (xa, xb) = (F192x8::from_array(&a), F192x8::from_array(&b));
            prop_assert_eq!(xa.to_array(), a);
            // Even lanes of a then of b, and the odd ones.
            let (even, odd) = F192x8::even_odd(xa, xb);
            let pick = |parity: usize| std::array::from_fn(|j| if j < 4 { a[2 * j + parity] } else { b[2 * (j - 4) + parity] });
            prop_assert_eq!(even.to_array(), pick(0));
            prop_assert_eq!(odd.to_array(), pick(1));
            #[cfg(all(
                target_arch = "x86_64",
                target_feature = "vpclmulqdq",
                target_feature = "avx2",
                not(target_feature = "avx512f")
            ))]
            {
                // The interleaved store undoes the split: a then b.
                let mut stored = [core::mem::MaybeUninit::uninit(); 16];
                F192x8::store_interleaved(even, odd, &mut stored);
                // SAFETY: `store_interleaved` writes all sixteen.
                let stored = unsafe { stored.assume_init_ref() };
                prop_assert_eq!(stored, &std::array::from_fn::<_, 16, _>(|i| if i < 8 { a[i] } else { b[i - 8] }));
                // The two four-lane halves.
                let [lo, hi] = xa.halves();
                prop_assert_eq!([lo.to_array(), hi.to_array()].concat(), a.to_vec());
            }
        }
    }

    #[cfg(all(
        target_arch = "x86_64",
        target_feature = "vpclmulqdq",
        target_feature = "avx2",
        not(target_feature = "avx512f")
    ))]
    proptest! {
        #![proptest_config(ProptestConfig::with_cases(256))]

        #[test]
        fn run_loads_transpose(src in proptest::collection::vec(f192_uniform(), 64)) {
            // Eight runs of eight: register j, lane p holds element 8p + j.
            let runs: &[F192; 64] = src.as_slice().try_into().unwrap();
            for (j, run) in F192x8::load_runs(runs).iter().enumerate() {
                prop_assert_eq!(run.to_array(), std::array::from_fn(|p| runs[8 * p + j]));
            }
        }
    }
}

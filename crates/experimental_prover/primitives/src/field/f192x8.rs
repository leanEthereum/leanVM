//! Eight-element `F192` kernels that never move a word through an integer register.
//!
//! On AVX-512 the eight elements live in three plane registers, the [`Weights8`](super::Weights8) layout:
//!
//! ```text
//!     lo  lane j = [c0, c1] of element 2j        hi  lane j = [c0, c1] of element 2j+1
//!     c2  qword i = c2 of element i
//! ```
//!
//! With VPCLMULQDQ but no AVX-512 they are two halves of four lanes in the `x4` form, a YMM plane per
//! coefficient.
//!
//! A kernel loads its operands straight from memory, so it must only read values stored before the
//! current loop iteration: a 512-bit load over a word just stored stalls on the store buffer.
//!
//! Products accumulate unreduced in [`Acc8`], one reduction per sum rather than per term.

use super::gf2_64::F64;
use super::gf2_64x3::{F192, F192Unreduced};

#[cfg(all(
    target_arch = "x86_64",
    target_feature = "vpclmulqdq",
    target_feature = "avx2",
    not(target_feature = "avx512f")
))]
pub use avx2::{F64x8, F192x8, Prod8};
#[cfg(all(target_arch = "x86_64", target_feature = "vpclmulqdq", target_feature = "avx512f"))]
pub use avx512::{Acc8, F64x8, F192x8};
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

/// `out[i] = x[2i] + r·(x[2i] + x[2i + 1])`: the adjacent pairs of `x` folded at `r`.
#[inline]
pub fn fold_adjacent<'o>(out: &'o mut [core::mem::MaybeUninit<F192>], x: &[F192], r: F192) -> &'o mut [F192] {
    assert_eq!(x.len(), 2 * out.len(), "a pair per output");
    #[cfg(all(target_arch = "x86_64", target_feature = "vpclmulqdq", target_feature = "avx2"))]
    let (out8, x16) = {
        let ((o8, o_r), (x16, x_r)) = (out.as_chunks_mut::<8>(), x.as_chunks::<16>());
        let r8 = F192x8::splat(r);
        for (o, x) in o8.iter_mut().zip(x16) {
            let (lo, hi) = x.split_at(8);
            let (first, second) = F192x8::even_odd(
                F192x8::from_array(lo.try_into().unwrap()),
                F192x8::from_array(hi.try_into().unwrap()),
            );
            for (slot, v) in o.iter_mut().zip((first + r8 * (first + second)).to_array()) {
                slot.write(v);
            }
        }
        (o_r, x_r)
    };
    #[cfg(not(all(target_arch = "x86_64", target_feature = "vpclmulqdq", target_feature = "avx2")))]
    let (out8, x16) = (&mut out[..], x);
    for (o, p) in out8.iter_mut().zip(x16.as_chunks::<2>().0) {
        o.write(p[0] + r * (p[0] + p[1]));
    }
    // SAFETY: every output was written.
    unsafe { out.assume_init_mut() }
}

/// `out[i] = lo[i] + r·(lo[i] + hi[i])`: two rows folded at `r`, with no product where they agree.
#[inline]
pub fn fold_slices(out: &mut [core::mem::MaybeUninit<F192>], lo: &[F192], hi: &[F192], r: F192) {
    assert!(lo.len() == out.len() && hi.len() == out.len(), "a pair per output");
    #[cfg(all(target_arch = "x86_64", target_feature = "vpclmulqdq", target_feature = "avx2"))]
    if let n @ 8.. = out.len() {
        let r8 = F192x8::splat(r);
        // Eight at a time, the last window overlapping the one before it where `n` is no multiple of eight.
        let starts = (0..n - 7).step_by(8).chain((n % 8 != 0).then_some(n - 8));
        for at in starts {
            let a = F192x8::from_array(lo[at..at + 8].try_into().unwrap());
            let b = F192x8::from_array(hi[at..at + 8].try_into().unwrap());
            for (slot, v) in out[at..at + 8].iter_mut().zip((a + r8 * (a + b)).to_array()) {
                slot.write(v);
            }
        }
        return;
    }
    for ((o, &a), &b) in out.iter_mut().zip(lo).zip(hi) {
        o.write(if a == b { a } else { a + r * (a + b) });
    }
}

/// `[Σ x0·y0, Σ x1·y1, Σ (x0 + x1)·(y0 + y1)]` over the adjacent pairs `(x[2i], x[2i + 1])` and `(y[2i], y[2i + 1])`
/// of two slices of one even length, unreduced.
#[inline]
pub fn adjacent_products(x: &[F192], y: &[F192]) -> [F192Unreduced; 3] {
    assert!(x.len() == y.len() && x.len().is_multiple_of(2), "pairs of one length");
    let mut sums = [F192Unreduced::ZERO; 3];
    #[cfg(all(target_arch = "x86_64", target_feature = "vpclmulqdq", target_feature = "avx2"))]
    let (x, y) = {
        let ((x16, x_r), (y16, y_r)) = (x.as_chunks::<16>(), y.as_chunks::<16>());
        if !x16.is_empty() {
            let mut acc = [Prod8::ZERO; 3];
            let split = |v: &[F192; 16]| {
                let (lo, hi) = v.split_at(8);
                F192x8::even_odd(
                    F192x8::from_array(lo.try_into().unwrap()),
                    F192x8::from_array(hi.try_into().unwrap()),
                )
            };
            for (x, y) in x16.iter().zip(y16) {
                let ((x0, x1), (y0, y1)) = (split(x), split(y));
                acc[0] ^= x0.mul_unreduced(y0);
                acc[1] ^= x1.mul_unreduced(y1);
                acc[2] ^= (x0 + x1).mul_unreduced(y0 + y1);
            }
            sums = acc.map(|a| F192Unreduced::from(a.reduce()));
        }
        (x_r, y_r)
    };
    for (p, q) in x.as_chunks::<2>().0.iter().zip(y.as_chunks::<2>().0) {
        sums[0] ^= p[0].mul_unreduced(q[0]);
        sums[1] ^= p[1].mul_unreduced(q[1]);
        sums[2] ^= (p[0] + p[1]).mul_unreduced(q[0] + q[1]);
    }
    sums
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

#[cfg(all(target_arch = "x86_64", target_feature = "vpclmulqdq", target_feature = "avx512f"))]
mod avx512 {
    use core::arch::x86_64::*;

    use super::{F64, F192, F192Unreduced};
    use crate::field::gf2_64x3::x86_64::{fold, mul_by_pairs, pair, reduce_lanes512};
    use crate::simd::{from_words, load, store, xor};

    // The kernels enable avx512bw for `reduce_lanes512`, so the build must have it.
    #[cfg(not(target_feature = "avx512bw"))]
    compile_error!("the F192x8 kernels need avx512bw, which every CPU with avx512f and vpclmulqdq has");

    /// Eight elements in their three planes.
    #[derive(Clone, Copy, Debug)]
    #[repr(C)]
    pub struct F192x8 {
        lo: __m512i,
        hi: __m512i,
        c2: __m512i,
    }

    // SAFETY: `repr(C)` over three vectors, which have no padding and no invalid bit pattern.
    unsafe impl crate::Plain for F192x8 {}

    /// The unreduced products of eight elements: the 128-bit coefficients of the even elements, lane
    /// by lane, then those of the odd ones.
    #[derive(Clone, Copy, Debug)]
    pub struct Acc8 {
        even: [__m512i; 3],
        odd: [__m512i; 3],
    }

    /// Eight base-field elements, one per qword.
    #[derive(Clone, Copy, Debug)]
    #[repr(transparent)]
    pub struct F64x8(__m512i);

    // SAFETY: `repr(transparent)` over a vector, which has no invalid bit pattern.
    unsafe impl crate::Plain for F64x8 {}

    impl F64x8 {
        #[inline(always)]
        pub fn from_array(k: &[F64; 8]) -> Self {
            Self(load(k, 0))
        }
    }

    impl core::ops::Add for F64x8 {
        type Output = Self;

        #[inline(always)]
        fn add(self, rhs: Self) -> Self {
            Self(xor(self.0, rhs.0))
        }
    }

    impl F192x8 {
        /// The eight mixed products `self_i * k_i`, unreduced: six carry-less multiplications.
        #[inline(always)]
        pub fn mul_base_unreduced(self, k: F64x8) -> Acc8 {
            // SAFETY: the module is compiled only with the features enabled.
            unsafe { mul_base(self, k.0) }
        }
    }

    /// The embedding of the base field.
    impl From<F64x8> for F192x8 {
        #[inline(always)]
        fn from(k: F64x8) -> Self {
            // SAFETY: the module is compiled only with avx512f enabled.
            unsafe {
                let zero = _mm512_setzero_si512();
                // Each word is its element's `c0`.
                Self {
                    lo: _mm512_unpacklo_epi64(k.0, zero),
                    hi: _mm512_unpackhi_epi64(k.0, zero),
                    c2: zero,
                }
            }
        }
    }

    impl Acc8 {
        pub const ZERO: Self = Self {
            even: [from_words([0; 8]); 3],
            odd: [from_words([0; 8]); 3],
        };

        /// The sum of the eight products, reduced.
        #[inline]
        pub fn reduce(self) -> F192 {
            // SAFETY: the module is compiled only with the features enabled.
            unsafe { reduce_sum(self) }
        }

        /// Every lane reduced on its own.
        #[inline(always)]
        pub fn reduce_lanes(self) -> F192x8 {
            // SAFETY: the module is compiled only with the features enabled.
            unsafe { reduce_planes(self) }
        }
    }

    impl From<F192Unreduced> for Acc8 {
        /// One scalar product, in the first even lane.
        #[inline]
        fn from(u: F192Unreduced) -> Self {
            let [c0, c1, c2] = u.coeffs();
            let lane = |[lo, hi]: [u64; 2]| from_words([lo, hi, 0, 0, 0, 0, 0, 0]);
            Self {
                even: [lane(c0), lane(c1), lane(c2)],
                odd: Self::ZERO.odd,
            }
        }
    }

    impl core::ops::BitXorAssign for Acc8 {
        #[inline(always)]
        fn bitxor_assign(&mut self, rhs: Self) {
            for i in 0..3 {
                self.even[i] = xor(self.even[i], rhs.even[i]);
                self.odd[i] = xor(self.odd[i], rhs.odd[i]);
            }
        }
    }

    impl core::ops::BitXor for Acc8 {
        type Output = Self;

        #[inline(always)]
        fn bitxor(mut self, rhs: Self) -> Self {
            self ^= rhs;
            self
        }
    }

    #[inline]
    #[target_feature(enable = "avx512f")]
    fn reduce_sum(acc: Acc8) -> F192 {
        let coeffs = core::array::from_fn(|i| {
            let a = _mm512_xor_si512(acc.even[i], acc.odd[i]);
            let half = _mm256_xor_si256(_mm512_castsi512_si256(a), _mm512_extracti64x4_epi64::<1>(a));
            let q = _mm_xor_si128(_mm256_castsi256_si128(half), _mm256_extracti128_si256::<1>(half));
            [_mm_cvtsi128_si64(q) as u64, _mm_extract_epi64::<1>(q) as u64]
        });
        F192Unreduced::from_coeffs(coeffs).reduce()
    }

    /// Eight consecutive elements, 24 qwords, into their planes: three loads, six permutes.
    #[inline]
    #[target_feature(enable = "avx512f")]
    fn load_planes(e: &[F192; 8]) -> F192x8 {
        let [z0, z1, z2] = [0, 1, 2].map(|i| load(e, i));
        // Element i is qwords 3i..3i+3; a permute index 8 + j names qword 8 + j, the third register fills the rest.
        let lo = _mm512_permutex2var_epi64(z0, _mm512_setr_epi64(0, 1, 6, 7, 12, 13, 0, 0), z1);
        let lo = _mm512_mask_permutexvar_epi64(lo, 0b1100_0000, _mm512_setr_epi64(0, 0, 0, 0, 0, 0, 2, 3), z2);
        let hi = _mm512_permutex2var_epi64(z0, _mm512_setr_epi64(3, 4, 9, 10, 15, 0, 0, 0), z1);
        let hi = _mm512_mask_permutexvar_epi64(hi, 0b1110_0000, _mm512_setr_epi64(0, 0, 0, 0, 0, 0, 5, 6), z2);
        let c2 = _mm512_permutex2var_epi64(z0, _mm512_setr_epi64(2, 5, 8, 11, 14, 0, 0, 0), z1);
        let c2 = _mm512_mask_permutexvar_epi64(c2, 0b1110_0000, _mm512_setr_epi64(0, 0, 0, 0, 0, 1, 4, 7), z2);
        F192x8 { lo, hi, c2 }
    }

    /// The inverse of [`load_planes`]: six permutes, three stores.
    #[inline]
    #[target_feature(enable = "avx512f")]
    fn store_planes(p: F192x8, out: &mut [F192; 8]) {
        let F192x8 { lo, hi, c2 } = p;
        let v0 = _mm512_permutex2var_epi64(lo, _mm512_setr_epi64(0, 1, 0, 8, 9, 0, 2, 3), hi);
        let v0 = _mm512_mask_permutexvar_epi64(v0, 0b0010_0100, _mm512_setr_epi64(0, 0, 0, 0, 0, 1, 0, 0), c2);
        let v1 = _mm512_permutex2var_epi64(lo, _mm512_setr_epi64(0, 10, 11, 0, 4, 5, 0, 12), hi);
        let v1 = _mm512_mask_permutexvar_epi64(v1, 0b0100_1001, _mm512_setr_epi64(2, 0, 0, 3, 0, 0, 4, 0), c2);
        let v2 = _mm512_permutex2var_epi64(lo, _mm512_setr_epi64(13, 0, 6, 7, 0, 14, 15, 0), hi);
        let v2 = _mm512_mask_permutexvar_epi64(v2, 0b1001_0010, _mm512_setr_epi64(0, 5, 0, 0, 6, 0, 0, 7), c2);
        [v0, v1, v2].into_iter().enumerate().for_each(|(i, v)| store(out, i, v));
    }

    impl F192x8 {
        /// One scalar in every element.
        #[inline(always)]
        pub fn splat(r: F192) -> Self {
            // SAFETY: the module is compiled only with avx512f enabled.
            unsafe {
                let lo = _mm512_broadcast_i32x4(pair(r.c0, r.c1));
                Self {
                    lo,
                    hi: lo,
                    c2: _mm512_set1_epi64(r.c2 as i64),
                }
            }
        }

        #[inline(always)]
        pub fn from_array(e: &[F192; 8]) -> Self {
            // SAFETY: the module is compiled only with the features enabled.
            unsafe { load_planes(e) }
        }

        #[inline(always)]
        pub fn to_array(self) -> [F192; 8] {
            let mut out = [F192::ZERO; 8];
            // SAFETY: the module is compiled only with the features enabled.
            unsafe { store_planes(self, &mut out) };
            out
        }

        /// The eight lane-wise products, unreduced: twelve carry-less multiplications.
        #[inline(always)]
        pub fn mul_unreduced(self, rhs: Self) -> Acc8 {
            // SAFETY: the module is compiled only with the features enabled.
            unsafe { mul(self, rhs) }
        }

        /// `([a0, a2, a4, a6, b0, b2, b4, b6], [a1, a3, a5, a7, b1, b3, b5, b7])`.
        ///
        /// Even elements are the `lo` plane and odd ones the `hi` plane, so each output plane is one
        /// 128-bit lane shuffle of two inputs, and `c2` is one two-source qword permute.
        #[inline(always)]
        pub fn even_odd(a: Self, b: Self) -> (Self, Self) {
            #[inline]
            #[target_feature(enable = "avx512f")]
            fn kernel(a: F192x8, b: F192x8) -> (F192x8, F192x8) {
                let evens = _mm512_setr_epi64(0, 2, 4, 6, 8, 10, 12, 14);
                let odds = _mm512_setr_epi64(1, 3, 5, 7, 9, 11, 13, 15);
                (
                    F192x8 {
                        lo: _mm512_shuffle_i64x2::<0x88>(a.lo, b.lo),
                        hi: _mm512_shuffle_i64x2::<0xDD>(a.lo, b.lo),
                        c2: _mm512_permutex2var_epi64(a.c2, evens, b.c2),
                    },
                    F192x8 {
                        lo: _mm512_shuffle_i64x2::<0x88>(a.hi, b.hi),
                        hi: _mm512_shuffle_i64x2::<0xDD>(a.hi, b.hi),
                        c2: _mm512_permutex2var_epi64(a.c2, odds, b.c2),
                    },
                )
            }
            // SAFETY: the module is compiled only with avx512f enabled.
            unsafe { kernel(a, b) }
        }
    }

    impl core::ops::Add for F192x8 {
        type Output = Self;

        #[inline(always)]
        fn add(self, rhs: Self) -> Self {
            Self {
                lo: xor(self.lo, rhs.lo),
                hi: xor(self.hi, rhs.hi),
                c2: xor(self.c2, rhs.c2),
            }
        }
    }

    /// The eight lane-wise products.
    impl core::ops::Mul for F192x8 {
        type Output = Self;

        #[inline(always)]
        fn mul(self, rhs: Self) -> Self {
            // SAFETY: the module is compiled only with the features enabled.
            unsafe { reduce_planes(mul(self, rhs)) }
        }
    }

    /// The Karatsuba operands of one parity: the pair plane, `c0 + c1` in both qwords, and the pair
    /// plane with that parity's `c2` added to both qwords.
    #[inline]
    #[target_feature(enable = "avx512f")]
    fn karatsuba_operands(pairs: __m512i, c2_dup: __m512i) -> (__m512i, __m512i, __m512i) {
        let swapped = _mm512_shuffle_epi32::<0x4E>(pairs);
        (pairs, _mm512_xor_si512(pairs, swapped), _mm512_xor_si512(pairs, c2_dup))
    }

    /// The six Karatsuba products of one parity, y-folded.
    #[inline]
    #[target_feature(enable = "avx512f,vpclmulqdq")]
    fn karatsuba_lanes(
        (ap, a_s, a_t): (__m512i, __m512i, __m512i),
        a2: __m512i,
        (bp, b_s, b_t): (__m512i, __m512i, __m512i),
        b2: __m512i,
    ) -> [__m512i; 3] {
        let p0 = _mm512_clmulepi64_epi128::<0x00>(ap, bp);
        let p1 = _mm512_clmulepi64_epi128::<0x11>(ap, bp);
        let p2 = _mm512_clmulepi64_epi128::<0x00>(a2, b2);
        let p01 = _mm512_clmulepi64_epi128::<0x00>(a_s, b_s);
        let p02 = _mm512_clmulepi64_epi128::<0x00>(a_t, b_t);
        let p12 = _mm512_clmulepi64_epi128::<0x11>(a_t, b_t);
        fold(p0, p1, p2, p01, p02, p12, |x, y| _mm512_xor_si512(x, y))
    }

    /// The eight lane-wise products, unreduced: twelve carry-less multiplications.
    #[inline]
    #[target_feature(enable = "avx512f,vpclmulqdq")]
    fn mul(a: F192x8, b: F192x8) -> Acc8 {
        // Each parity's c2 in both qwords of its lane.
        let (a2e, a2o) = (_mm512_shuffle_epi32::<0x44>(a.c2), _mm512_shuffle_epi32::<0xEE>(a.c2));
        let (b2e, b2o) = (_mm512_shuffle_epi32::<0x44>(b.c2), _mm512_shuffle_epi32::<0xEE>(b.c2));
        Acc8 {
            even: karatsuba_lanes(karatsuba_operands(a.lo, a2e), a2e, karatsuba_operands(b.lo, b2e), b2e),
            odd: karatsuba_lanes(karatsuba_operands(a.hi, a2o), a2o, karatsuba_operands(b.hi, b2o), b2o),
        }
    }

    /// The eight mixed products by the words of `k`, unreduced: six carry-less multiplications.
    #[inline]
    #[target_feature(enable = "avx512f,vpclmulqdq")]
    fn mul_base(a: F192x8, k: __m512i) -> Acc8 {
        let [e0, e1, o0, o1, e2, o2] = mul_by_pairs(a.lo, a.hi, a.c2, k);
        Acc8 {
            even: [e0, e1, e2],
            odd: [o0, o1, o2],
        }
    }

    /// Reduce every lane back to planes.
    #[inline]
    #[target_feature(enable = "avx512f,avx512bw")]
    fn reduce_planes(acc: Acc8) -> F192x8 {
        let [d0e, d1e, d2e] = acc.even;
        let [d0o, d1o, d2o] = acc.odd;
        let red = |x, y| reduce_lanes512(_mm512_unpacklo_epi64(x, y), _mm512_unpackhi_epi64(x, y));
        F192x8 {
            lo: red(d0e, d1e),
            hi: red(d0o, d1o),
            c2: red(d2e, d2o),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{Rng, SeedableRng, rngs::StdRng};

    #[test]
    fn kernels_match_the_scalar_forms() {
        let mut rng = StdRng::seed_from_u64(0xF192_0008);
        for _ in 0..200 {
            let x0: [F192; 8] = rng.random();
            let x1: [F192; 8] = rng.random();
            let y0: [F192; 8] = rng.random();
            let y1: [F192; 8] = rng.random();
            let k0: [F64; 8] = rng.random();
            let k1: [F64; 8] = rng.random();
            let r: F192 = rng.random();

            assert_eq!(
                fold_pairs8_ext(&x0, &x1, r),
                core::array::from_fn(|j| crate::multilinear::interp(x0[j], x1[j], r))
            );

            let dot = |x: &[F192; 8], y: &[F192; 8]| (0..8).map(|j| x[j] * y[j]).sum();
            let (u0, u2) = msg_terms8_ext(&x0, &x1, &y0, &y1);
            assert_eq!(u0.reduce(), dot(&x0, &y0));
            let xs: [F192; 8] = core::array::from_fn(|j| x0[j] + x1[j]);
            let ys: [F192; 8] = core::array::from_fn(|j| y0[j] + y1[j]);
            assert_eq!(u2.reduce(), dot(&xs, &ys));
            assert_eq!(msg_lone8_ext(&x0, &y0).reduce(), dot(&x0, &y0));

            let mut per: Prod8 = mul_base_splat8(r, &k0);
            per ^= mul_base_splat8(x0[0], &k1);
            assert_eq!(
                per.reduce_lanes().to_array(),
                core::array::from_fn(|j| r.mul_base(k0[j]) + x0[0].mul_base(k1[j]))
            );
            let mut sum = x0;
            xor_into8(&mut sum, &x1);
            assert_eq!(sum, core::array::from_fn(|j| x0[j] + x1[j]));

            let (xa, xb, xc) = (
                F192x8::from_array(&x0),
                F192x8::from_array(&x1),
                F192x8::from_array(&y0),
            );
            assert_eq!(xa.to_array(), x0);
            assert_eq!(F192x8::splat(r).to_array(), [r; 8]);
            assert_eq!((xa + xb).to_array(), core::array::from_fn(|j| x0[j] + x1[j]));
            assert_eq!((xa * xb).to_array(), core::array::from_fn(|j| x0[j] * x1[j]));
            let sum = (xa.mul_unreduced(xb) ^ xc.mul_unreduced(xa)).reduce_lanes();
            assert_eq!(sum.to_array(), core::array::from_fn(|j| x0[j] * x1[j] + y0[j] * x0[j]));
            assert_eq!(xa.mul_unreduced(xb).reduce(), dot(&x0, &x1));
            let (even, odd) = F192x8::even_odd(xa, xb);
            assert_eq!(
                even.to_array(),
                core::array::from_fn(|j| if j < 4 { x0[2 * j] } else { x1[2 * (j - 4)] })
            );
            assert_eq!(
                odd.to_array(),
                core::array::from_fn(|j| if j < 4 { x0[2 * j + 1] } else { x1[2 * (j - 4) + 1] })
            );

            let (ka, kb) = (F64x8::from_array(&k0), F64x8::from_array(&k1));
            assert_eq!(
                F192x8::from(ka + kb).to_array(),
                core::array::from_fn(|j| F192::from(k0[j] + k1[j]))
            );
            assert_eq!(F192x8::from(ka).to_array(), k0.map(F192::from));
            assert_eq!(
                xa.mul_base_unreduced(ka).reduce_lanes().to_array(),
                core::array::from_fn(|j| x0[j].mul_base(k0[j]))
            );

            // Accumulation across calls sums before the one reduction.
            let mut acc = Acc8::from(x0[0].mul_unreduced(y1[0]));
            acc ^= msg_lone8_ext(&x0, &y0);
            acc ^= msg_lone8_ext(&x1, &y1);
            assert_eq!(acc.reduce(), x0[0] * y1[0] + dot(&x0, &y0) + dot(&x1, &y1));
        }
    }

    #[test]
    fn folded_slices_match_the_scalar_fold() {
        let mut rng = StdRng::seed_from_u64(0xF01D);
        for len in [0usize, 1, 7, 8, 9, 15, 16, 17, 23, 40] {
            let lo: Vec<F192> = (0..len).map(|_| rng.random()).collect();
            let mut hi: Vec<F192> = (0..len).map(|_| rng.random()).collect();
            if len > 2 {
                hi[1] = lo[1];
            }
            let r: F192 = rng.random();
            let mut out = vec![core::mem::MaybeUninit::uninit(); len];
            fold_slices(&mut out, &lo, &hi, r);
            for (i, o) in out.iter().enumerate() {
                // SAFETY: `fold_slices` wrote every output.
                assert_eq!(
                    unsafe { o.assume_init() },
                    lo[i] + r * (lo[i] + hi[i]),
                    "length {len}, at {i}"
                );
            }
        }
    }

    #[test]
    fn adjacent_kernels_match_the_scalar_forms() {
        let mut rng = StdRng::seed_from_u64(0xAD1);
        for len in [0usize, 2, 14, 16, 18, 48, 62] {
            let (x, y): (Vec<F192>, Vec<F192>) = (0..len).map(|_| (rng.random::<F192>(), rng.random::<F192>())).unzip();
            let r: F192 = rng.random();
            let mut out = vec![core::mem::MaybeUninit::uninit(); len / 2];
            let folded = fold_adjacent(&mut out, &x, r);
            let pairs = |v: &[F192]| v.chunks(2).map(|p| (p[0], p[1])).collect::<Vec<_>>();
            let (px, py) = (pairs(&x), pairs(&y));
            assert_eq!(
                folded,
                &px.iter().map(|&(a, b)| a + r * (a + b)).collect::<Vec<_>>()[..]
            );
            let want = px.iter().zip(&py).fold([F192::ZERO; 3], |s, (&(a0, a1), &(b0, b1))| {
                [s[0] + a0 * b0, s[1] + a1 * b1, s[2] + (a0 + a1) * (b0 + b1)]
            });
            assert_eq!(
                adjacent_products(&x, &y).map(F192Unreduced::reduce),
                want,
                "length {len}"
            );
        }
    }
}

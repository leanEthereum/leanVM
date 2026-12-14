//! The lanes in NEON registers, with PMULL: two words to a register. Eight `E` elements are three planes of words,
//! one per coefficient, so a product multiplies the low and the high words of each register in place. A product is
//! Karatsuba (six carry-less multiplications), and a reduction is two more multiplies by `x^64 = x^4 + x^3 + x + 1`.
//! Every operand stays in vector registers from load to store.

use core::arch::aarch64::*;
use core::mem::transmute;

use crate::field::gf2_64::R64;
use crate::field::{F64, F192};

pub use super::portable::{ByteMap, map_fields, transpose_bits, transpose_bytes, transpose_words};

type V = uint64x2_t;

/// Eight `K` elements, two to a register.
#[derive(Clone, Copy, Debug)]
pub struct F64x8([V; 4]);

/// Eight `E` elements, a plane per coefficient: plane `k` holds coefficient `k` of the eight, as [`F64x8`] holds
/// eight words.
#[derive(Clone, Copy, Debug)]
pub struct F192x8([[V; 4]; 3]);

/// Eight unreduced `E` sums: per coefficient and register of [`F192x8`]'s planes, the 128-bit coefficients of its low
/// and of its high element.
#[derive(Clone, Copy, Debug)]
pub struct Acc8([[[V; 2]; 4]; 3]);

/// Eight sums of 128-bit carry-less products, one to a register.
#[derive(Clone, Copy, Debug)]
pub struct Wide8([V; 8]);

// SAFETY: an all-zero bit pattern is a valid vector.
const ZERO: V = unsafe { core::mem::zeroed() };

/// Eight words in registers.
#[inline(always)]
fn regs(x: [u64; 8]) -> [V; 4] {
    // SAFETY: both sides are plain bits of one size.
    unsafe { transmute(x) }
}

impl F64x8 {
    pub const ZERO: Self = Self([ZERO; 4]);

    #[inline(always)]
    pub fn splat(k: F64) -> Self {
        // SAFETY: NEON is part of the aarch64 baseline.
        Self([unsafe { vdupq_n_u64(k.0) }; 4])
    }

    #[inline(always)]
    pub fn from_array(k: &[F64; 8]) -> Self {
        Self(regs(k.map(|k| k.0)))
    }

    #[inline(always)]
    pub fn to_array(self) -> [F64; 8] {
        // SAFETY: both sides are plain bits of one size.
        unsafe { transmute::<[V; 4], [F64; 8]>(self.0) }
    }

    #[inline(always)]
    pub(super) fn xor(self, rhs: Self) -> Self {
        Self(core::array::from_fn(|q| xor(self.0[q], rhs.0[q])))
    }

    #[inline(always)]
    pub(super) fn product(self, rhs: Self) -> Self {
        Self(core::array::from_fn(|q| {
            let (a, b) = (self.0[q], rhs.0[q]);
            reduce_pair([lo(a, b), hi(a, b)])
        }))
    }
}

impl F192x8 {
    pub const ZERO: Self = Self([[ZERO; 4]; 3]);

    #[inline(always)]
    pub fn splat(e: F192) -> Self {
        // SAFETY: NEON is part of the aarch64 baseline.
        Self(e.to_limbs().map(|c| [unsafe { vdupq_n_u64(c) }; 4]))
    }

    #[inline(always)]
    pub fn from_array(e: &[F192; 8]) -> Self {
        Self(core::array::from_fn(|k| regs(e.map(|e| e.to_limbs()[k]))))
    }

    #[inline(always)]
    pub fn to_array(self) -> [F192; 8] {
        // SAFETY: both sides are plain bits of one size.
        let [c0, c1, c2] = self.0.map(|plane| unsafe { transmute::<[V; 4], [u64; 8]>(plane) });
        core::array::from_fn(|i| F192::new(c0[i], c1[i], c2[i]))
    }

    #[inline(always)]
    pub(super) fn xor(self, rhs: Self) -> Self {
        Self(core::array::from_fn(|k| {
            core::array::from_fn(|q| xor(self.0[k][q], rhs.0[k][q]))
        }))
    }

    /// The eight products, unreduced: six carry-less multiplications each.
    #[inline(always)]
    pub fn mul_unreduced(self, rhs: Self) -> Acc8 {
        let mut out = [[[ZERO; 2]; 4]; 3];
        for q in 0..4 {
            let (a, b) = (self.0.map(|plane| plane[q]), rhs.0.map(|plane| plane[q]));
            let (low, high) = (karatsuba(a, b, lo), karatsuba(a, b, hi));
            for k in 0..3 {
                out[k][q] = [low[k], high[k]];
            }
        }
        Acc8(out)
    }

    /// The eight mixed products `self[i] * k[i]`, unreduced: each plane against `k`, word by word.
    #[inline(always)]
    pub fn mul_base_unreduced(self, k: F64x8) -> Acc8 {
        Acc8(
            self.0
                .map(|plane| core::array::from_fn(|q| [lo(plane[q], k.0[q]), hi(plane[q], k.0[q])])),
        )
    }
}

impl Acc8 {
    pub const ZERO: Self = Self([[[ZERO; 2]; 4]; 3]);

    #[inline(always)]
    pub(super) fn xor(self, rhs: Self) -> Self {
        Self(core::array::from_fn(|k| {
            core::array::from_fn(|q| {
                let (a, b) = (self.0[k][q], rhs.0[k][q]);
                [xor(a[0], b[0]), xor(a[1], b[1])]
            })
        }))
    }

    /// Every lane reduced.
    #[inline(always)]
    pub fn reduce(self) -> F192x8 {
        F192x8(self.0.map(|plane| plane.map(reduce_pair)))
    }

    /// The sum of the eight lanes, reduced once.
    #[inline(always)]
    pub fn sum(self) -> F192 {
        F192::from_limbs(self.0.map(|plane| {
            let d = plane.into_iter().fold(ZERO, |s, [low, high]| xor3(s, low, high));
            // SAFETY: NEON is part of the aarch64 baseline.
            unsafe { vgetq_lane_u64::<0>(reduce_lane(d)) }
        }))
    }
}

impl Wide8 {
    pub const ZERO: Self = Self([ZERO; 8]);

    /// The eight carry-less products `a[i] * b[i]`.
    #[inline(always)]
    pub fn mul(a: [u64; 8], b: [u64; 8]) -> Self {
        let (a, b) = (regs(a), regs(b));
        Self(core::array::from_fn(|i| {
            let q = i / 2;
            if i % 2 == 0 { lo(a[q], b[q]) } else { hi(a[q], b[q]) }
        }))
    }

    #[inline(always)]
    pub(super) fn xor(self, rhs: Self) -> Self {
        Self(core::array::from_fn(|i| xor(self.0[i], rhs.0[i])))
    }

    #[inline(always)]
    pub(super) fn to_array(self) -> [u128; 8] {
        // SAFETY: both sides are plain bits of one size.
        unsafe { transmute::<[V; 8], [u128; 8]>(self.0) }
    }
}

/// The low 64 bits of the eight carry-less products `a[i] * b[i]`: one ZIP1 of each pair's low halves.
#[inline(always)]
pub fn clmul8_low(a: [u64; 8], b: [u64; 8]) -> [u64; 8] {
    let (a, b) = (regs(a), regs(b));
    // SAFETY: NEON is part of the aarch64 baseline.
    let p: [V; 4] = core::array::from_fn(|q| unsafe { vzip1q_u64(lo(a[q], b[q]), hi(a[q], b[q])) });
    // SAFETY: both sides are plain bits of one size.
    unsafe { transmute::<[V; 4], [u64; 8]>(p) }
}

/// Every byte of `x` through `m`: a table lookup per nibble.
#[inline(always)]
pub fn map_bytes(m: &ByteMap, x: [u64; 8]) -> [u64; 8] {
    // SAFETY: NEON is part of the aarch64 baseline; the loads read the two 16-byte tables, and both sides of each
    // transmute are plain bits of one size.
    unsafe {
        let (low, high) = (vld1q_u8(m.nibbles[0].as_ptr()), vld1q_u8(m.nibbles[1].as_ptr()));
        let x = transmute::<[u64; 8], [uint8x16_t; 4]>(x);
        let y = x.map(|x| {
            veorq_u8(
                vqtbl1q_u8(low, vandq_u8(x, vdupq_n_u8(15))),
                vqtbl1q_u8(high, vshrq_n_u8::<4>(x)),
            )
        });
        transmute::<[uint8x16_t; 4], [u64; 8]>(y)
    }
}

/// The 128-bit carry-less product of the low qwords.
#[inline(always)]
fn lo(a: V, b: V) -> V {
    // SAFETY: the module's cfg enables aes; both sides of the transmute are 128 plain bits.
    unsafe { transmute::<u128, V>(vmull_p64(vgetq_lane_u64::<0>(a), vgetq_lane_u64::<0>(b))) }
}

/// The 128-bit carry-less product of the high qwords.
#[inline(always)]
fn hi(a: V, b: V) -> V {
    // SAFETY: the module's cfg enables aes; both sides of the transmute are 128 plain bits.
    unsafe { transmute::<u128, V>(vmull_high_p64(vreinterpretq_p64_u64(a), vreinterpretq_p64_u64(b))) }
}

#[inline(always)]
fn xor(a: V, b: V) -> V {
    // SAFETY: NEON is part of the aarch64 baseline.
    unsafe { veorq_u64(a, b) }
}

#[inline(always)]
fn xor3(a: V, b: V, c: V) -> V {
    #[cfg(target_feature = "sha3")]
    // SAFETY: the cfg enables sha3, which carries EOR3.
    unsafe {
        veor3q_u64(a, b, c)
    }
    #[cfg(not(target_feature = "sha3"))]
    xor(a, xor(b, c))
}

/// One 128-bit coefficient `lo + hi * x^64` reduced into the low qword: `hi * 0x1B = [a, s]` with `s` of at most
/// four bits, `s * 0x1B = [b, 0]`, and the result `lo + a + b`.
#[inline(always)]
fn reduce_lane(d: V) -> V {
    // SAFETY: NEON is part of the aarch64 baseline.
    let r = unsafe { vdupq_n_u64(R64) };
    let t = hi(d, r);
    xor3(d, t, hi(t, r))
}

/// The products of a register's low words `d0` and of its high ones `d1` reduced, as the register of the two words.
#[inline(always)]
fn reduce_pair([d0, d1]: [V; 2]) -> V {
    // SAFETY: NEON is part of the aarch64 baseline.
    unsafe { vzip1q_u64(reduce_lane(d0), reduce_lane(d1)) }
}

/// The y-folded Karatsuba product of the words `mul` multiplies, the low or the high ones: with `p_k = a_k b_k` and
/// `m_jk = (a_j + a_k)(b_j + b_k)`, the coefficients of `y^1..y^3` are `e1 = m01 + p0 + p1`, `e2 = m02 + p0 + p1 + p2`
/// and `e3 = m12 + p1 + p2`, and `y^3 = y + 1`, `y^4 = y^2 + y` fold them to `[p0 + e3, e1 + e3 + p2, e2 + p2]`.
#[inline(always)]
fn karatsuba([a0, a1, a2]: [V; 3], [b0, b1, b2]: [V; 3], mul: fn(V, V) -> V) -> [V; 3] {
    let (p0, p1, p2) = (mul(a0, b0), mul(a1, b1), mul(a2, b2));
    let p12 = xor(p1, p2);
    let e1 = xor3(mul(xor(a0, a1), xor(b0, b1)), p0, p1);
    let e2 = xor3(mul(xor(a0, a2), xor(b0, b2)), p0, p12);
    let e3 = xor(mul(xor(a1, a2), xor(b1, b2)), p12);
    [xor(p0, e3), xor3(e1, e3, p2), xor(e2, p2)]
}

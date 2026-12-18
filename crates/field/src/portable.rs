//! The products on plain integers: the arm of targets without the assembly, and the tests' reference for it.

use crate::{E, K, POWERS, Unreduced};

/// The low half of a 64x64 carry-less product, by integer multiplication.
///
/// Split by bit position mod 4, a coefficient below bit 60 sums at most 15 bits, so it carries into 3 bits at most.
///
/// Those bits belong to the other classes: its carries stop below the next bit of its class.
///
/// A coefficient at bit 60 or above may sum 16 bits, whose carry lands past bit 63.
///
/// Masking each class product to its own bits then leaves the parities.
const fn clmul_low(a: u64, b: u64) -> u64 {
    const M0: u64 = 0x1111_1111_1111_1111;
    const M1: u64 = M0 << 1;
    const M2: u64 = M0 << 2;
    const M3: u64 = M0 << 3;
    let (x0, x1, x2, x3) = (a & M0, a & M1, a & M2, a & M3);
    let (y0, y1, y2, y3) = (b & M0, b & M1, b & M2, b & M3);
    let z0 = x0.wrapping_mul(y0) ^ x1.wrapping_mul(y3) ^ x2.wrapping_mul(y2) ^ x3.wrapping_mul(y1);
    let z1 = x0.wrapping_mul(y1) ^ x1.wrapping_mul(y0) ^ x2.wrapping_mul(y3) ^ x3.wrapping_mul(y2);
    let z2 = x0.wrapping_mul(y2) ^ x1.wrapping_mul(y1) ^ x2.wrapping_mul(y0) ^ x3.wrapping_mul(y3);
    let z3 = x0.wrapping_mul(y3) ^ x1.wrapping_mul(y2) ^ x2.wrapping_mul(y1) ^ x3.wrapping_mul(y0);
    z0 & M0 | z1 & M1 | z2 & M2 | z3 & M3
}

/// The 64x64 carry-less product.
///
/// The high half is the low half of the bit-reversed operands' product, reversed back and shifted right by one.
pub const fn clmul(a: u64, b: u64) -> u128 {
    let low = clmul_low(a, b);
    let high = clmul_low(a.reverse_bits(), b.reverse_bits()).reverse_bits() >> 1;
    (high as u128) << 64 | low as u128
}

/// The carry-less square: the bits of `a` spread to the even positions.
const fn spread(a: u64) -> u128 {
    let mut x = a as u128;
    x = (x | x << 32) & 0x0000_0000_FFFF_FFFF_0000_0000_FFFF_FFFF;
    x = (x | x << 16) & 0x0000_FFFF_0000_FFFF_0000_FFFF_0000_FFFF;
    x = (x | x << 8) & 0x00FF_00FF_00FF_00FF_00FF_00FF_00FF_00FF;
    x = (x | x << 4) & 0x0F0F_0F0F_0F0F_0F0F_0F0F_0F0F_0F0F_0F0F;
    x = (x | x << 2) & 0x3333_3333_3333_3333_3333_3333_3333_3333;
    (x | x << 1) & 0x5555_5555_5555_5555_5555_5555_5555_5555
}

/// A 128-bit carry-less product reduced by `x^64 = x^4 + x^3 + x + 1`.
#[inline]
pub const fn reduce(p: u128) -> u64 {
    let (lo, hi) = (p as u64, (p >> 64) as u64);
    // The bits of `hi * 0x1B` past x^63 fold once more, and that second fold is final.
    let v = hi ^ (hi >> 63) ^ (hi >> 61) ^ (hi >> 60);
    lo ^ v ^ (v << 1) ^ (v << 3) ^ (v << 4)
}

/// `a * b` in `K`.
#[inline]
pub const fn k_mul(a: K, b: K) -> K {
    K(reduce(clmul(a.0, b.0)))
}

/// `a * a` in `K`.
#[inline]
pub fn k_square(a: K) -> K {
    K(reduce(spread(a.0)))
}

/// Word `i` of `POWERS`, little-endian.
pub(crate) fn word(i: usize) -> u64 {
    u64::from_le_bytes(core::array::from_fn(|b| POWERS.0[8 * i + b]))
}

/// `v^(2^r)`, `r` table `j`'s squaring run: one word of the table per nibble of `v`.
fn power(v: K, j: usize) -> K {
    K((0..16).fold(0, |acc, p| {
        acc ^ word(256 * j + 16 * p + ((v.0 >> (4 * p)) & 15) as usize)
    }))
}

/// `a^(2^64 - 2)` by the chain `u1, u2, u3, u6, u7, u14, u15, u30, u31, u62, u63` of `u_n = a^(2^n - 1)`, as the fragments.
pub fn k_inv(a: K) -> K {
    let (sq, mul) = (k_square, k_mul);
    let u1 = a;
    let u2 = mul(sq(u1), u1);
    let u3 = mul(sq(u2), u1);
    let u6 = mul(sq(sq(sq(u3))), u3);
    let u7 = mul(sq(u6), u1);
    let u14 = mul(power(u7, 0), u7);
    let u15 = mul(sq(u14), u1);
    let u30 = mul(power(u15, 1), u15);
    let u31 = mul(sq(u30), u1);
    let u62 = mul(power(u31, 2), u31);
    let u63 = mul(sq(u62), u1);
    sq(u63)
}

/// `a^(2^64)`: `K` is fixed, and `y` maps to `y^2`.
pub(crate) const fn frobenius(a: E) -> E {
    E::new(a.c0, a.c2, a.c1 ^ a.c2)
}

/// `a^(2^192 - 2)` as the fragments: `m = s * frob(s)` for `s = frob(a)`, then `m` times the inverse of `(a * m).c0`.
pub fn e_inv(a: E) -> E {
    let s = frobenius(a);
    let m = e_mul(s, frobenius(s));
    e_mul_k(m, k_inv(K(e_mul(a, m).c0)))
}

/// `a * b` in `E`: six Karatsuba products folded by `y^3 = y + 1`.
#[inline]
pub const fn e_mul(a: E, b: E) -> E {
    let (p0, p1, p2) = (clmul(a.c0, b.c0), clmul(a.c1, b.c1), clmul(a.c2, b.c2));
    let e1 = clmul(a.c0 ^ a.c1, b.c0 ^ b.c1) ^ p0 ^ p1;
    let e2 = clmul(a.c0 ^ a.c2, b.c0 ^ b.c2) ^ p0 ^ p2 ^ p1;
    let e3 = clmul(a.c1 ^ a.c2, b.c1 ^ b.c2) ^ p1 ^ p2;
    E::new(reduce(p0 ^ e3), reduce(e1 ^ e3 ^ p2), reduce(e2 ^ p2))
}

/// `a * b` in `E` before the reductions of `K`.
#[inline]
pub const fn e_mul_unreduced(a: E, b: E) -> Unreduced {
    let (p0, p1, p2) = (clmul(a.c0, b.c0), clmul(a.c1, b.c1), clmul(a.c2, b.c2));
    let e1 = clmul(a.c0 ^ a.c1, b.c0 ^ b.c1) ^ p0 ^ p1;
    let e2 = clmul(a.c0 ^ a.c2, b.c0 ^ b.c2) ^ p0 ^ p2 ^ p1;
    let e3 = clmul(a.c1 ^ a.c2, b.c1 ^ b.c2) ^ p1 ^ p2;
    [words(p0 ^ e3), words(e1 ^ e3 ^ p2), words(e2 ^ p2)]
}

/// `a * k` in `E` before the reductions of `K`.
#[inline]
pub const fn e_mul_k_unreduced(a: E, k: K) -> Unreduced {
    [
        words(clmul(a.c0, k.0)),
        words(clmul(a.c1, k.0)),
        words(clmul(a.c2, k.0)),
    ]
}

/// Each coefficient of `u` reduced.
#[inline]
pub const fn e_reduce(u: Unreduced) -> E {
    E::new(reduce(wide(u[0])), reduce(wide(u[1])), reduce(wide(u[2])))
}

/// The 128-bit value of `[low, high]` words.
const fn wide([lo, hi]: [u64; 2]) -> u128 {
    (hi as u128) << 64 | lo as u128
}

/// A 128-bit value's `[low, high]` words.
const fn words(v: u128) -> [u64; 2] {
    [v as u64, (v >> 64) as u64]
}

/// `a * a` in `E`, folded by `y^4 = y^2 + y`.
#[inline]
pub const fn e_square(a: E) -> E {
    let (s0, s1, s2) = (spread(a.c0), spread(a.c1), spread(a.c2));
    E::new(reduce(s0), reduce(s2), reduce(s1 ^ s2))
}

/// `a * k` in `E`.
#[inline]
pub const fn e_mul_k(a: E, k: K) -> E {
    E::new(
        reduce(clmul(a.c0, k.0)),
        reduce(clmul(a.c1, k.0)),
        reduce(clmul(a.c2, k.0)),
    )
}

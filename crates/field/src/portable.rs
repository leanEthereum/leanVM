//! The products on plain integers: the arm of targets without the assembly, and the tests' reference for it.

use crate::{E, K};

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
pub const fn k_square(a: K) -> K {
    K(reduce(spread(a.0)))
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

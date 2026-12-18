//! The products by the fragments of `asm/aarch64`.
//!
//! `formal/Proofs/field_asm` proves each fragment writes only the vector registers its `asm!` names.
//!
//! It writes no memory or flag either, and no register `v8` to `v15`, whose low halves the callee saves.
//!
//! The inverses alone read memory, `POWERS`, and write the general registers their `asm!` names.
//!
//! `formal/tools/field-operand-scan.py` checks each `asm!` against its contract, and reads this file in a narrow form.

use core::arch::aarch64::{uint64x2_t, vcombine_u64, vcreate_u64, vdupq_n_u64, vgetq_lane_u64};
use core::arch::asm;

use crate::{E, K, POWERS, Unreduced};

/// The `K` inverse: with SHA3, three-way XORs fuse into `eor3`.
#[cfg(target_feature = "sha3")]
macro_rules! k_inv_fragment {
    () => {
        include_str!("../asm/aarch64/k_inv_neon_sha3.s")
    };
}

/// The `K` inverse.
#[cfg(not(target_feature = "sha3"))]
macro_rules! k_inv_fragment {
    () => {
        include_str!("../asm/aarch64/k_inv_neon.s")
    };
}

/// The `E` product before the reductions of `K`: with SHA3, three-way XORs fuse into `eor3`.
#[cfg(target_feature = "sha3")]
macro_rules! e_mul_unreduced_fragment {
    () => {
        include_str!("../asm/aarch64/e_mul_unreduced_neon_sha3.s")
    };
}

/// The `E` product before the reductions of `K`.
#[cfg(not(target_feature = "sha3"))]
macro_rules! e_mul_unreduced_fragment {
    () => {
        include_str!("../asm/aarch64/e_mul_unreduced_neon.s")
    };
}

/// The reductions of `K` of an unreduced `E` element: with SHA3, three-way XORs fuse into `eor3`.
#[cfg(target_feature = "sha3")]
macro_rules! e_reduce_fragment {
    () => {
        include_str!("../asm/aarch64/e_reduce_neon_sha3.s")
    };
}

/// The reductions of `K` of an unreduced `E` element.
#[cfg(not(target_feature = "sha3"))]
macro_rules! e_reduce_fragment {
    () => {
        include_str!("../asm/aarch64/e_reduce_neon.s")
    };
}

/// The `K` product: with SHA3, three-way XORs fuse into `eor3`.
#[cfg(target_feature = "sha3")]
macro_rules! k_mul_fragment {
    () => {
        include_str!("../asm/aarch64/k_mul_neon_sha3.s")
    };
}

/// The `K` product.
#[cfg(not(target_feature = "sha3"))]
macro_rules! k_mul_fragment {
    () => {
        include_str!("../asm/aarch64/k_mul_neon.s")
    };
}

/// The `E` product: with SHA3, three-way XORs fuse into `eor3`.
#[cfg(target_feature = "sha3")]
macro_rules! e_mul_fragment {
    () => {
        include_str!("../asm/aarch64/e_mul_neon_sha3.s")
    };
}

/// The `E` product.
#[cfg(not(target_feature = "sha3"))]
macro_rules! e_mul_fragment {
    () => {
        include_str!("../asm/aarch64/e_mul_neon.s")
    };
}

/// The `E` square: with SHA3, three-way XORs fuse into `eor3`.
#[cfg(target_feature = "sha3")]
macro_rules! e_square_fragment {
    () => {
        include_str!("../asm/aarch64/e_square_neon_sha3.s")
    };
}

/// The `E` square.
#[cfg(not(target_feature = "sha3"))]
macro_rules! e_square_fragment {
    () => {
        include_str!("../asm/aarch64/e_square_neon.s")
    };
}

/// The `E` product by `K`: with SHA3, three-way XORs fuse into `eor3`.
#[cfg(target_feature = "sha3")]
macro_rules! e_mul_k_fragment {
    () => {
        include_str!("../asm/aarch64/e_mul_k_neon_sha3.s")
    };
}

/// The `E` product by `K`.
#[cfg(not(target_feature = "sha3"))]
macro_rules! e_mul_k_fragment {
    () => {
        include_str!("../asm/aarch64/e_mul_k_neon.s")
    };
}

/// `[lo, hi]`.
#[inline(always)]
fn pair(lo: u64, hi: u64) -> uint64x2_t {
    // SAFETY: NEON is part of the AArch64 baseline.
    unsafe { vcombine_u64(vcreate_u64(lo), vcreate_u64(hi)) }
}

/// `[a, 0]`.
#[inline(always)]
fn single(a: u64) -> uint64x2_t {
    pair(a, 0)
}

/// `[a, a]`.
#[inline(always)]
fn splat(a: u64) -> uint64x2_t {
    // SAFETY: NEON is part of the AArch64 baseline.
    unsafe { vdupq_n_u64(a) }
}

/// The low doubleword.
#[inline(always)]
fn low(v: uint64x2_t) -> u64 {
    // SAFETY: NEON is part of the AArch64 baseline.
    unsafe { vgetq_lane_u64::<0>(v) }
}

/// The high doubleword.
#[inline(always)]
fn high(v: uint64x2_t) -> u64 {
    // SAFETY: NEON is part of the AArch64 baseline.
    unsafe { vgetq_lane_u64::<1>(v) }
}

/// A 128-bit value's `[low, high]` words.
#[inline(always)]
fn words(v: uint64x2_t) -> [u64; 2] {
    [low(v), high(v)]
}

/// `x^64 = x^4 + x^3 + x + 1` in both doublewords, the fragments' `v2` or `v4`.
#[inline(always)]
fn modulus() -> uint64x2_t {
    splat(0x1B)
}

/// `a * b` in `K`: `k_mul_neon_sha3.s` or `k_mul_neon.s`.
#[inline(always)]
pub fn k_mul(a: K, b: K) -> K {
    let c: uint64x2_t;
    // SAFETY: the fragment writes only the registers listed, and no memory, stack or flag.
    unsafe {
        asm!(
            k_mul_fragment!(),
            inout("v0") single(a.0) => c,
            in("v1") single(b.0),
            in("v2") modulus(),
            out("v3") _, out("v4") _, out("v5") _,
            options(pure, nomem, nostack, preserves_flags),
        );
    }
    K(low(c))
}

/// `a * a` in `K`.
#[inline(always)]
pub fn k_square(a: K) -> K {
    k_mul(a, a)
}

/// `a^(2^64 - 2)` in `K`, zero to zero: `k_inv_neon_sha3.s` or `k_inv_neon.s`, which read `POWERS`.
#[inline(always)]
pub fn k_inv(a: K) -> K {
    let c: uint64x2_t;
    // SAFETY: the fragment writes only the registers listed, and reads only `POWERS`, which `x0` points to.
    unsafe {
        asm!(
            k_inv_fragment!(),
            inout("v0") single(a.0) => c,
            in("v2") modulus(),
            in("x0") &raw const POWERS,
            out("v3") _, out("v4") _, out("v5") _, out("v6") _, out("v7") _,
            out("x9") _, out("x10") _, out("x11") _, out("x12") _, out("x13") _,
            options(pure, readonly, nostack, preserves_flags),
        );
    }
    K(low(c))
}

/// `a * b` in `E`: `e_mul_neon_sha3.s` or `e_mul_neon.s`.
#[inline(always)]
pub fn e_mul(a: E, b: E) -> E {
    let (c01, c2): (uint64x2_t, uint64x2_t);
    // SAFETY: the fragment writes only the registers listed, and no memory, stack or flag.
    unsafe {
        asm!(
            e_mul_fragment!(),
            inout("v0") pair(a.c0, a.c1) => c01,
            inout("v1") splat(a.c2) => c2,
            in("v2") pair(b.c0, b.c1),
            in("v3") splat(b.c2),
            in("v4") modulus(),
            out("v5") _, out("v6") _, out("v7") _, out("v16") _, out("v17") _, out("v18") _, out("v19") _,
            out("v20") _, out("v21") _, out("v22") _, out("v23") _, out("v24") _, out("v25") _, out("v26") _,
            out("v27") _, out("v28") _,
            options(pure, nomem, nostack, preserves_flags),
        );
    }
    E::new(low(c01), high(c01), low(c2))
}

/// `a * a` in `E`: `e_square_neon_sha3.s` or `e_square_neon.s`.
#[inline(always)]
pub fn e_square(a: E) -> E {
    let (c01, c2): (uint64x2_t, uint64x2_t);
    // SAFETY: the fragment writes only the registers listed, and no memory, stack or flag.
    unsafe {
        asm!(
            e_square_fragment!(),
            inout("v0") pair(a.c0, a.c1) => c01,
            inout("v1") single(a.c2) => c2,
            in("v4") modulus(),
            out("v5") _, out("v6") _, out("v7") _, out("v23") _, out("v24") _, out("v25") _, out("v26") _,
            out("v27") _, out("v28") _,
            options(pure, nomem, nostack, preserves_flags),
        );
    }
    E::new(low(c01), high(c01), low(c2))
}

/// `a * k` in `E`: `e_mul_k_neon_sha3.s` or `e_mul_k_neon.s`.
#[inline(always)]
pub fn e_mul_k(a: E, k: K) -> E {
    let (c01, c2): (uint64x2_t, uint64x2_t);
    // SAFETY: the fragment writes only the registers listed, and no memory, stack or flag.
    unsafe {
        asm!(
            e_mul_k_fragment!(),
            inout("v0") pair(a.c0, a.c1) => c01,
            inout("v1") single(a.c2) => c2,
            in("v2") splat(k.0),
            in("v4") modulus(),
            out("v5") _, out("v6") _, out("v7") _, out("v23") _, out("v24") _, out("v25") _, out("v26") _,
            out("v27") _, out("v28") _,
            options(pure, nomem, nostack, preserves_flags),
        );
    }
    E::new(low(c01), high(c01), low(c2))
}

/// `a^(2^192 - 2)` in `E`, zero to zero: `m = s * frob(s)` for `s = frob(a)`, then `m` times the inverse of
/// `(a * m).c0`, the fragments in turn, which read `POWERS`.
#[inline(always)]
pub fn e_inv(a: E) -> E {
    let (c01, c2): (uint64x2_t, uint64x2_t);
    // SAFETY: the fragments write only the registers listed, and read only `POWERS`, which `x0` points to.
    unsafe {
        asm!(
            include_str!("../asm/aarch64/e_inv_frob_neon.s"),
            e_mul_fragment!(),
            include_str!("../asm/aarch64/e_inv_norm_neon.s"),
            e_mul_fragment!(),
            include_str!("../asm/aarch64/e_inv_modulus_neon.s"),
            k_inv_fragment!(),
            include_str!("../asm/aarch64/e_inv_mul_neon.s"),
            e_mul_k_fragment!(),
            inout("v0") pair(a.c0, a.c1) => c01,
            inout("v1") single(a.c2) => c2,
            inout("v4") modulus() => _,
            in("x0") &raw const POWERS,
            out("v2") _, out("v3") _, out("v5") _, out("v6") _, out("v7") _, out("v16") _, out("v17") _,
            out("v18") _, out("v19") _, out("v20") _, out("v21") _, out("v22") _, out("v23") _, out("v24") _,
            out("v25") _, out("v26") _, out("v27") _, out("v28") _, out("v29") _, out("v30") _,
            out("x9") _, out("x10") _, out("x11") _, out("x12") _, out("x13") _,
            options(pure, readonly, nostack, preserves_flags),
        );
    }
    E::new(low(c01), high(c01), low(c2))
}

/// `a * b` in `E` before the reductions of `K`: `e_mul_unreduced_neon_sha3.s` or `e_mul_unreduced_neon.s`.
#[inline(always)]
pub fn e_mul_unreduced(a: E, b: E) -> Unreduced {
    let (d0, d1, d2): (uint64x2_t, uint64x2_t, uint64x2_t);
    // SAFETY: the fragment writes only the registers listed, and no memory, stack or flag.
    unsafe {
        asm!(
            e_mul_unreduced_fragment!(),
            in("v0") pair(a.c0, a.c1),
            in("v1") splat(a.c2),
            in("v2") pair(b.c0, b.c1),
            in("v3") splat(b.c2),
            out("v5") _, out("v6") d0, out("v7") _, out("v16") _, out("v17") d1, out("v18") d2, out("v19") _,
            out("v20") _, out("v21") _, out("v22") _,
            options(pure, nomem, nostack, preserves_flags),
        );
    }
    [words(d0), words(d1), words(d2)]
}

/// `a * k` in `E` before the reductions of `K`: `e_mul_k_unreduced_neon.s`.
#[inline(always)]
pub fn e_mul_k_unreduced(a: E, k: K) -> Unreduced {
    let (d0, d1, d2): (uint64x2_t, uint64x2_t, uint64x2_t);
    // SAFETY: the fragment writes only the registers listed, and no memory, stack or flag.
    unsafe {
        asm!(
            include_str!("../asm/aarch64/e_mul_k_unreduced_neon.s"),
            in("v0") pair(a.c0, a.c1),
            in("v1") single(a.c2),
            in("v2") splat(k.0),
            out("v5") d0, out("v6") d1, out("v7") d2,
            options(pure, nomem, nostack, preserves_flags),
        );
    }
    [words(d0), words(d1), words(d2)]
}

/// Each coefficient of `u` reduced: `e_reduce_neon_sha3.s` or `e_reduce_neon.s`.
#[inline(always)]
pub fn e_reduce(u: Unreduced) -> E {
    let [d0, d1, d2] = u;
    let (c01, c2): (uint64x2_t, uint64x2_t);
    // SAFETY: the fragment writes only the registers listed, and no memory, stack or flag.
    unsafe {
        asm!(
            e_reduce_fragment!(),
            inout("v0") pair(d0[0], d0[1]) => c01,
            inout("v1") pair(d1[0], d1[1]) => c2,
            in("v2") pair(d2[0], d2[1]),
            in("v4") modulus(),
            out("v5") _, out("v6") _, out("v23") _, out("v24") _, out("v25") _, out("v26") _, out("v27") _,
            out("v28") _,
            options(pure, nomem, nostack, preserves_flags),
        );
    }
    E::new(low(c01), high(c01), low(c2))
}

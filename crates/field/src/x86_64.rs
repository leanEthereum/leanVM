//! The products by the fragments of `asm/x86_64`.
//!
//! `formal/Proofs/field_asm` proves each fragment writes only the vector registers its `asm!` names.
//!
//! It writes no memory, general register or flag either.
//!
//! Its instructions write no mask register, MXCSR or x87 state, which Kraken does not model.
//!
//! `formal/tools/field-operand-scan.py` checks each `asm!` against its contract, and reads this file in a narrow form.

use core::arch::asm;
use core::arch::x86_64::{__m128i, _mm_cvtsi64_si128, _mm_cvtsi128_si64, _mm_extract_epi64, _mm_set_epi64x};

use crate::{E, K};

/// Byte `n` is `(n ^ n >> 1 ^ n >> 3) * 0x1B`, carry-less.
///
/// It reduces what `hi * 0x1B` carries past `x^63`, for `n` the top nibble of `hi`.
///
/// It equals the contract's `spill`, which `formal/tools/field-operand-scan.py` checks.
const SPILL: u128 = 0xc3d8_eef5_9982_b4af_6c77_415a_362d_1b00;

/// The `E` product: with AVX-512VL, three-way XORs fuse into `vpternlogq`.
#[cfg(target_feature = "avx512vl")]
macro_rules! e_mul_fragment {
    () => {
        include_str!("../asm/x86_64/e_mul_avx512.s")
    };
}

/// The `E` product.
#[cfg(not(target_feature = "avx512vl"))]
macro_rules! e_mul_fragment {
    () => {
        include_str!("../asm/x86_64/e_mul_avx.s")
    };
}

/// `[lo, hi]`.
#[inline(always)]
fn pair(lo: u64, hi: u64) -> __m128i {
    // SAFETY: this module builds only with AVX, which implies SSE2 and SSE4.1.
    unsafe { _mm_set_epi64x(hi as i64, lo as i64) }
}

/// `[a, 0]`.
#[inline(always)]
fn single(a: u64) -> __m128i {
    // SAFETY: this module builds only with AVX, which implies SSE2 and SSE4.1.
    unsafe { _mm_cvtsi64_si128(a as i64) }
}

/// The low quadword.
#[inline(always)]
pub(crate) fn low(v: __m128i) -> u64 {
    // SAFETY: this module builds only with AVX, which implies SSE2 and SSE4.1.
    unsafe { _mm_cvtsi128_si64(v) as u64 }
}

/// The high quadword.
#[inline(always)]
pub(crate) fn high(v: __m128i) -> u64 {
    // SAFETY: this module builds only with AVX, which implies SSE2 and SSE4.1.
    unsafe { _mm_extract_epi64::<1>(v) as u64 }
}

/// The spill table, the fragments' `xmm4`.
#[inline(always)]
pub(crate) fn spill() -> __m128i {
    pair(SPILL as u64, (SPILL >> 64) as u64)
}

/// `a * b` in `K`: `k_mul_avx.s`.
#[inline(always)]
pub fn k_mul(a: K, b: K) -> K {
    let c: __m128i;
    // SAFETY: the fragment writes only the registers listed, and no memory, stack or flag.
    unsafe {
        asm!(
            include_str!("../asm/x86_64/k_mul_avx.s"),
            inout("xmm0") single(a.0) => c,
            inout("xmm1") single(b.0) => _,
            in("xmm4") spill(),
            out("xmm2") _, out("xmm3") _, out("xmm5") _,
            options(att_syntax, pure, nomem, nostack, preserves_flags),
        );
    }
    K(low(c))
}

/// `a * a` in `K`.
#[inline(always)]
pub fn k_square(a: K) -> K {
    k_mul(a, a)
}

/// `a * b` in `E`: `e_mul_avx512.s` or `e_mul_avx.s`.
#[inline(always)]
pub fn e_mul(a: E, b: E) -> E {
    let (c01, c2): (__m128i, __m128i);
    // SAFETY: the fragment writes only the registers listed, and no memory, stack or flag.
    unsafe {
        asm!(
            e_mul_fragment!(),
            inout("xmm0") pair(a.c0, a.c1) => c01,
            inout("xmm1") pair(a.c2, a.c2) => c2,
            inout("xmm2") pair(b.c0, b.c1) => _,
            inout("xmm3") pair(b.c2, b.c2) => _,
            in("xmm4") spill(),
            out("xmm5") _, out("xmm6") _, out("xmm7") _, out("xmm8") _, out("xmm9") _,
            out("xmm10") _, out("xmm11") _, out("xmm12") _, out("xmm13") _, out("xmm14") _,
            options(att_syntax, pure, nomem, nostack, preserves_flags),
        );
    }
    E::new(low(c01), high(c01), low(c2))
}

/// `a * a` in `E`: `e_square_avx.s`.
#[inline(always)]
pub fn e_square(a: E) -> E {
    let (c01, c2): (__m128i, __m128i);
    // SAFETY: the fragment writes only the registers listed, and no memory, stack or flag.
    unsafe {
        asm!(
            include_str!("../asm/x86_64/e_square_avx.s"),
            inout("xmm0") pair(a.c0, a.c1) => c01,
            inout("xmm1") single(a.c2) => c2,
            in("xmm4") spill(),
            out("xmm2") _, out("xmm3") _, out("xmm5") _, out("xmm6") _, out("xmm7") _, out("xmm8") _,
            options(att_syntax, pure, nomem, nostack, preserves_flags),
        );
    }
    E::new(low(c01), high(c01), low(c2))
}

/// `a * k` in `E`: `e_mul_k_avx.s`.
#[inline(always)]
pub fn e_mul_k(a: E, k: K) -> E {
    let (c01, c2): (__m128i, __m128i);
    // SAFETY: the fragment writes only the registers listed, and no memory, stack or flag.
    unsafe {
        asm!(
            include_str!("../asm/x86_64/e_mul_k_avx.s"),
            inout("xmm0") pair(a.c0, a.c1) => c01,
            inout("xmm1") single(a.c2) => c2,
            inout("xmm2") single(k.0) => _,
            in("xmm4") spill(),
            out("xmm3") _, out("xmm5") _, out("xmm6") _, out("xmm7") _, out("xmm8") _,
            options(att_syntax, pure, nomem, nostack, preserves_flags),
        );
    }
    E::new(low(c01), high(c01), low(c2))
}

//! Eight lanes of `K` in an AVX-512 register, and of `E` in three.
//!
//! Its fragments are `asm/x86_64/*8_*_avx512.s`, `e4_*_avx512.s` and `dot_base_avx512.s`.
//!
//! Register `k` of an `E` value holds coefficient `k` of every lane.
//!
//! `dot_base` alone reads memory, its two slices, in a loop, and writes the general registers its `asm!` names.
//!
//! `formal/Proofs/field_asm` proves each fragment's contract, as for `x86_64`'s.

use core::arch::asm;
use core::arch::x86_64::{__m128i, __m512i, _mm512_broadcast_i32x4};

use crate::x86_64::spill;
use crate::x86_64::{high, low};
use crate::{E, Unreduced};

/// The spill table in each 128-bit block, the fragments' `zmm4`.
#[inline(always)]
fn spill8() -> __m512i {
    // SAFETY: this module builds only with AVX-512F.
    unsafe { _mm512_broadcast_i32x4(spill()) }
}

/// `a * b` lane by lane: `e8_mul_avx512.s`.
#[inline(always)]
pub fn e8_mul(a: [__m512i; 3], b: [__m512i; 3]) -> [__m512i; 3] {
    let (c0, c1, c2): (__m512i, __m512i, __m512i);
    // SAFETY: the fragment writes only the registers listed, and no memory, stack or flag.
    unsafe {
        asm!(
            include_str!("../asm/x86_64/e8_mul_avx512.s"),
            inout("zmm0") a[0] => c0,
            inout("zmm1") a[1] => c1,
            inout("zmm2") a[2] => c2,
            in("zmm4") spill8(),
            in("zmm5") b[0],
            in("zmm6") b[1],
            in("zmm7") b[2],
            out("zmm8") _, out("zmm9") _, out("zmm10") _, out("zmm11") _, out("zmm12") _, out("zmm13") _,
            out("zmm14") _, out("zmm15") _, out("zmm16") _, out("zmm17") _, out("zmm18") _, out("zmm19") _,
            out("zmm20") _, out("zmm21") _, out("zmm22") _,
            options(att_syntax, pure, nomem, nostack, preserves_flags),
        );
    }
    [c0, c1, c2]
}

/// `a * b` lane by lane: `k8_mul_avx512.s`.
#[inline(always)]
pub fn k8_mul(a: __m512i, b: __m512i) -> __m512i {
    let c: __m512i;
    // SAFETY: the fragment writes only the registers listed, and no memory, stack or flag.
    unsafe {
        asm!(
            include_str!("../asm/x86_64/k8_mul_avx512.s"),
            inout("zmm0") a => c,
            inout("zmm1") b => _,
            in("zmm4") spill8(),
            out("zmm2") _, out("zmm3") _, out("zmm5") _, out("zmm6") _,
            options(att_syntax, pure, nomem, nostack, preserves_flags),
        );
    }
    c
}

/// `a * b` lane by lane, unreduced, summed over the two lanes of each 128-bit block: `e8_mul_sum_avx512.s`.
#[inline(always)]
pub fn e8_mul_sum(a: [__m512i; 3], b: [__m512i; 3]) -> [__m512i; 3] {
    let (s0, s1, s2): (__m512i, __m512i, __m512i);
    // SAFETY: the fragment writes only the registers listed, and no memory, stack or flag.
    unsafe {
        asm!(
            include_str!("../asm/x86_64/e8_mul_sum_avx512.s"),
            inout("zmm0") a[0] => _,
            inout("zmm1") a[1] => _,
            inout("zmm2") a[2] => _,
            in("zmm5") b[0],
            in("zmm6") b[1],
            in("zmm7") b[2],
            out("zmm8") _, out("zmm9") _, out("zmm10") _, out("zmm11") _, out("zmm12") _, out("zmm13") _,
            out("zmm14") _, out("zmm15") _, out("zmm16") s0, out("zmm17") s1, out("zmm18") s2, out("zmm19") _,
            options(att_syntax, pure, nomem, nostack, preserves_flags),
        );
    }
    [s0, s1, s2]
}

/// `a * b` lane by lane before the reductions of `K`: the even lanes' coefficients, then the odd lanes'.
///
/// Block `j` of each is the 128-bit coefficient of lane `2j` or `2j + 1`: `e8_mul_unreduced_avx512.s`.
#[inline(always)]
pub fn e8_mul_unreduced(a: [__m512i; 3], b: [__m512i; 3]) -> ([__m512i; 3], [__m512i; 3]) {
    let (e0, e1, e2, o0, o1, o2): (__m512i, __m512i, __m512i, __m512i, __m512i, __m512i);
    // SAFETY: the fragment writes only the registers listed, and no memory, stack or flag.
    unsafe {
        asm!(
            include_str!("../asm/x86_64/e8_mul_unreduced_avx512.s"),
            in("zmm0") a[0],
            in("zmm1") a[1],
            in("zmm2") a[2],
            in("zmm5") b[0],
            in("zmm6") b[1],
            in("zmm7") b[2],
            out("zmm8") e0, out("zmm9") o0, out("zmm10") _, out("zmm14") _, out("zmm15") _, out("zmm16") _,
            out("zmm17") _, out("zmm18") _, out("zmm19") _, out("zmm20") e1, out("zmm21") e2, out("zmm22") _,
            out("zmm23") o1, out("zmm24") o2, out("zmm25") _,
            options(att_syntax, pure, nomem, nostack, preserves_flags),
        );
    }
    ([e0, e1, e2], [o0, o1, o2])
}

/// `c * k` lane by lane, unreduced, the even lanes' coefficients then the odd lanes': `mixed8_mul_avx512.s`.
#[inline(always)]
pub fn mixed8_mul(c: [__m512i; 3], k: __m512i) -> ([__m512i; 3], [__m512i; 3]) {
    let (e0, e1, e2, o0, o1, o2): (__m512i, __m512i, __m512i, __m512i, __m512i, __m512i);
    // SAFETY: the fragment writes only the registers listed, and no memory, stack or flag.
    unsafe {
        asm!(
            include_str!("../asm/x86_64/mixed8_mul_avx512.s"),
            in("zmm0") c[0],
            in("zmm1") c[1],
            in("zmm2") c[2],
            in("zmm3") k,
            out("zmm8") e0, out("zmm9") e1, out("zmm10") e2, out("zmm11") o0, out("zmm12") o1, out("zmm13") o2,
            options(att_syntax, pure, nomem, nostack, preserves_flags),
        );
    }
    ([e0, e1, e2], [o0, o1, o2])
}

/// The sum of each accumulator's 128-bit blocks, reduced: `sum8_reduce_avx512.s`.
#[inline]
pub fn sum8_reduce(s: [__m512i; 3]) -> E {
    let (c01, c2): (__m128i, __m128i);
    // SAFETY: the fragment writes only the registers listed, and no memory, stack or flag.
    unsafe {
        asm!(
            include_str!("../asm/x86_64/sum8_reduce_avx512.s"),
            in("zmm4") spill8(),
            inout("zmm16") s[0] => _,
            inout("zmm17") s[1] => _,
            inout("zmm18") s[2] => _,
            out("xmm0") c01, out("xmm1") c2, out("zmm2") _, out("zmm3") _, out("zmm5") _, out("zmm6") _,
            out("zmm7") _, out("zmm8") _,
            options(att_syntax, pure, nomem, nostack, preserves_flags),
        );
    }
    E::new(low(c01), high(c01), low(c2))
}

/// `c * k` lane by lane, unreduced, added to the even lanes' sums `e` and the odd lanes' `o`: `mixed8_add_avx512.s`.
#[inline(always)]
pub fn mixed8_add(e: &mut [__m512i; 3], o: &mut [__m512i; 3], c: [__m512i; 3], k: __m512i) {
    // SAFETY: the fragment writes only the registers listed, and no memory, stack or flag.
    unsafe {
        asm!(
            include_str!("../asm/x86_64/mixed8_add_avx512.s"),
            inout("zmm0") c[0] => _,
            inout("zmm1") c[1] => _,
            inout("zmm2") c[2] => _,
            in("zmm3") k,
            inout("zmm8") e[0],
            inout("zmm9") e[1],
            inout("zmm10") e[2],
            inout("zmm11") o[0],
            inout("zmm12") o[1],
            inout("zmm13") o[2],
            out("zmm14") _, out("zmm15") _, out("zmm16") _,
            options(att_syntax, pure, nomem, nostack, preserves_flags),
        );
    }
}

/// The even and odd lanes' sums `e` and `o`, reduced lane by lane: `mixed8_reduce_avx512.s`.
#[inline(always)]
pub fn mixed8_reduce(e: [__m512i; 3], o: [__m512i; 3]) -> [__m512i; 3] {
    let (c0, c1, c2): (__m512i, __m512i, __m512i);
    // SAFETY: the fragment writes only the registers listed, and no memory, stack or flag.
    unsafe {
        asm!(
            include_str!("../asm/x86_64/mixed8_reduce_avx512.s"),
            in("zmm4") spill8(),
            in("zmm8") e[0],
            in("zmm9") e[1],
            in("zmm10") e[2],
            inout("zmm11") o[0] => _,
            inout("zmm12") o[1] => _,
            inout("zmm13") o[2] => _,
            out("zmm0") c0, out("zmm1") c1, out("zmm2") c2,
            out("zmm14") _, out("zmm15") _, out("zmm16") _, out("zmm17") _, out("zmm18") _, out("zmm19") _,
            out("zmm20") _, out("zmm21") _, out("zmm22") _,
            options(att_syntax, pure, nomem, nostack, preserves_flags),
        );
    }
    [c0, c1, c2]
}

/// `sum_i w_i * k_i` before the reductions of `K`, over blocks of eight laid out as `dot_base_avx512.s` reads them.
#[inline]
pub fn dot_base(w: &[[::core::primitive::u64; 24]], k: &[[::core::primitive::u64; 8]]) -> Unreduced {
    ::core::assert_eq!(w.len(), k.len());
    let (c0, c1, c2): (__m128i, __m128i, __m128i);
    // SAFETY: the fragment reads `w.len()` blocks of `w` and `k`, and writes only the registers listed and the flags.
    unsafe {
        asm!(
            include_str!("../asm/x86_64/dot_base_avx512.s"),
            inout("rdi") w.as_ptr() => _,
            inout("rsi") k.as_ptr() => _,
            inout("rdx") w.len() => _,
            out("xmm0") c0, out("xmm1") c1, out("xmm2") c2,
            out("zmm3") _, out("zmm4") _, out("zmm5") _, out("zmm6") _, out("zmm7") _, out("zmm8") _,
            out("zmm9") _, out("zmm10") _, out("zmm11") _, out("zmm12") _,
            options(att_syntax, pure, readonly, nostack),
        );
    }
    [c0, c1, c2].map(|c| [low(c), high(c)])
}

/// Four `E` products before the reductions of `K`, block `j` of each register coefficient `k` of product `j`:
/// `e4_mul_unreduced_avx512.s`.
#[inline(always)]
pub fn e4_mul_unreduced(a: [__m512i; 3], b: [__m512i; 3]) -> [__m512i; 3] {
    let (d0, d1, d2): (__m512i, __m512i, __m512i);
    // SAFETY: the fragment writes only the registers listed, and no memory, stack or flag.
    unsafe {
        asm!(
            include_str!("../asm/x86_64/e4_mul_unreduced_avx512.s"),
            in("zmm0") a[0],
            in("zmm1") a[1],
            in("zmm2") a[2],
            in("zmm5") b[0],
            in("zmm6") b[1],
            in("zmm7") b[2],
            out("zmm8") d0, out("zmm9") d1, out("zmm10") d2,
            out("zmm11") _, out("zmm12") _, out("zmm13") _, out("zmm14") _, out("zmm15") _, out("zmm16") _,
            out("zmm17") _, out("zmm18") _, out("zmm19") _,
            options(att_syntax, pure, nomem, nostack, preserves_flags),
        );
    }
    [d0, d1, d2]
}

/// Four `E` products, block `j` of the first register `[c0, c1]` of product `j` and of the second `[c2, _]`:
/// `e4_mul_unreduced_avx512.s` then `e4_reduce_avx512.s`.
#[inline(always)]
pub fn e4_mul(a: [__m512i; 3], b: [__m512i; 3]) -> [__m512i; 2] {
    let (c01, c2): (__m512i, __m512i);
    // SAFETY: the fragments write only the registers listed, and no memory, stack or flag.
    unsafe {
        asm!(
            include_str!("../asm/x86_64/e4_mul_unreduced_avx512.s"),
            include_str!("../asm/x86_64/e4_reduce_avx512.s"),
            inout("zmm0") a[0] => c01,
            inout("zmm1") a[1] => c2,
            in("zmm2") a[2],
            in("zmm4") spill8(),
            in("zmm5") b[0],
            in("zmm6") b[1],
            in("zmm7") b[2],
            out("zmm8") _, out("zmm9") _, out("zmm10") _, out("zmm11") _, out("zmm12") _, out("zmm13") _,
            out("zmm14") _, out("zmm15") _, out("zmm16") _, out("zmm17") _, out("zmm18") _, out("zmm19") _,
            out("zmm20") _,
            options(att_syntax, pure, nomem, nostack, preserves_flags),
        );
    }
    [c01, c2]
}

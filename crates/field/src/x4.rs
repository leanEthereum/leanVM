//! Four lanes of `K` and `E` products, two `E` products at once and the mixed inner product, with AVX2 and VPCLMULQDQ.
//!
//! Its fragments are `asm/x86_64/*_avx2.s`.
//!
//! Register `k` of four `E` lanes holds coefficient `k` of every lane; two products hold element `j` in block `j`.
//!
//! `dot_base` alone reads memory, its two slices, in a loop, and writes the general registers its `asm!` names.
//!
//! `formal/Proofs/field_asm` proves each fragment's contract, as for `x86_64`'s.

use core::arch::asm;
use core::arch::x86_64::{__m128i, __m256i, _mm256_broadcastsi128_si256};

use crate::x86_64::spill;
use crate::x86_64::{high, low};
use crate::{E, Unreduced};

/// The spill table in each 128-bit block, the fragments' `ymm4`.
#[inline(always)]
fn spill4() -> __m256i {
    // SAFETY: this module builds only with AVX2.
    unsafe { _mm256_broadcastsi128_si256(spill()) }
}

/// Two `E` products before the reductions of `K`, block `j` of each register coefficient `k` of product `j`:
/// `e2_mul_unreduced_avx2.s`.
#[inline(always)]
pub fn e2_mul_unreduced(a: [__m256i; 3], b: [__m256i; 3]) -> [__m256i; 3] {
    let (d0, d1, d2): (__m256i, __m256i, __m256i);
    // SAFETY: the fragment writes only the registers listed, and no memory, stack or flag.
    unsafe {
        asm!(
            include_str!("../asm/x86_64/e2_mul_unreduced_avx2.s"),
            inout("ymm0") a[0] => _,
            inout("ymm1") a[1] => _,
            inout("ymm2") a[2] => _,
            inout("ymm5") b[0] => _,
            inout("ymm6") b[1] => _,
            in("ymm7") b[2],
            out("ymm8") d1, out("ymm9") d0, out("ymm10") d2, out("ymm11") _,
            options(att_syntax, pure, nomem, nostack, preserves_flags),
        );
    }
    [d0, d1, d2]
}

/// Two `E` products, block `j` of the first register `[c0, c1]` of product `j` and of the second `c2`:
/// `e2_mul_unreduced_avx2.s` then `e2_reduce_avx2.s`.
#[inline(always)]
pub fn e2_mul(a: [__m256i; 3], b: [__m256i; 3]) -> [__m256i; 2] {
    let (c01, c2): (__m256i, __m256i);
    // SAFETY: the fragments write only the registers listed, and no memory, stack or flag.
    unsafe {
        asm!(
            include_str!("../asm/x86_64/e2_mul_unreduced_avx2.s"),
            include_str!("../asm/x86_64/e2_reduce_avx2.s"),
            inout("ymm0") a[0] => c01,
            inout("ymm1") a[1] => c2,
            inout("ymm2") a[2] => _,
            in("ymm4") spill4(),
            inout("ymm5") b[0] => _,
            inout("ymm6") b[1] => _,
            inout("ymm7") b[2] => _,
            out("ymm8") _, out("ymm9") _, out("ymm10") _, out("ymm11") _,
            options(att_syntax, pure, nomem, nostack, preserves_flags),
        );
    }
    [c01, c2]
}

/// `sum_i w_i * k_i` before the reductions of `K`, over blocks of eight laid out as `dot_base_avx2.s` reads them.
#[inline]
pub fn dot_base(w: &[[::core::primitive::u64; 24]], k: &[[::core::primitive::u64; 8]]) -> Unreduced {
    ::core::assert_eq!(w.len(), k.len());
    let (c0, c1, c2): (__m128i, __m128i, __m128i);
    // SAFETY: the fragment reads `w.len()` blocks of `w` and `k`, and writes only the registers listed and the flags.
    unsafe {
        asm!(
            include_str!("../asm/x86_64/dot_base_avx2.s"),
            inout("rdi") w.as_ptr() => _,
            inout("rsi") k.as_ptr() => _,
            inout("rdx") w.len() => _,
            out("xmm0") c0, out("xmm1") c1, out("xmm2") c2,
            out("ymm3") _, out("ymm4") _, out("ymm5") _, out("ymm6") _, out("ymm7") _, out("ymm8") _,
            out("ymm9") _, out("ymm10") _, out("ymm11") _, out("ymm12") _,
            options(att_syntax, pure, readonly, nostack),
        );
    }
    [c0, c1, c2].map(|c| [low(c), high(c)])
}

/// `a * b` lane by lane: `k4_mul_avx2.s`.
#[inline(always)]
pub fn k4_mul(a: __m256i, b: __m256i) -> __m256i {
    let c: __m256i;
    // SAFETY: the fragment writes only the registers listed, and no memory, stack or flag.
    unsafe {
        asm!(
            include_str!("../asm/x86_64/k4_mul_avx2.s"),
            inout("ymm0") a => c,
            inout("ymm1") b => _,
            out("ymm2") _, out("ymm3") _,
            in("ymm4") spill4(),
            out("ymm5") _, out("ymm6") _,
            options(att_syntax, pure, nomem, nostack, preserves_flags),
        );
    }
    c
}

/// `a * b` lane by lane before the reductions of `K`: the even lanes' coefficients, then the odd lanes'.
///
/// Block `j` of each is the 128-bit coefficient of lane `2j` or `2j + 1`: `e4_mul_split_avx2.s`.
#[inline(always)]
pub fn e4_mul_split(a: [__m256i; 3], b: [__m256i; 3]) -> ([__m256i; 3], [__m256i; 3]) {
    let (e0, e1, e2, o0, o1, o2): (__m256i, __m256i, __m256i, __m256i, __m256i, __m256i);
    // SAFETY: the fragment writes only the registers listed, and no memory, stack or flag.
    unsafe {
        asm!(
            include_str!("../asm/x86_64/e4_mul_split_avx2.s"),
            inout("ymm0") a[0] => _,
            inout("ymm1") a[1] => _,
            in("ymm2") a[2],
            out("ymm3") _,
            inout("ymm5") b[0] => _,
            inout("ymm6") b[1] => _,
            in("ymm7") b[2],
            out("ymm8") e0, out("ymm9") e1, out("ymm10") e2, out("ymm11") o0, out("ymm12") o1, out("ymm13") o2,
            out("ymm14") _, out("ymm15") _,
            options(att_syntax, pure, nomem, nostack, preserves_flags),
        );
    }
    ([e0, e1, e2], [o0, o1, o2])
}

/// `a * b` lane by lane: `e4_mul_split_avx2.s` then `mixed4_reduce_avx2.s`.
#[inline(always)]
pub fn e4_mul(a: [__m256i; 3], b: [__m256i; 3]) -> [__m256i; 3] {
    let (c0, c1, c2): (__m256i, __m256i, __m256i);
    // SAFETY: the fragments write only the registers listed, and no memory, stack or flag.
    unsafe {
        asm!(
            include_str!("../asm/x86_64/e4_mul_split_avx2.s"),
            include_str!("../asm/x86_64/mixed4_reduce_avx2.s"),
            inout("ymm0") a[0] => c0,
            inout("ymm1") a[1] => c1,
            inout("ymm2") a[2] => c2,
            out("ymm3") _,
            in("ymm4") spill4(),
            inout("ymm5") b[0] => _,
            inout("ymm6") b[1] => _,
            in("ymm7") b[2],
            out("ymm8") _, out("ymm9") _, out("ymm10") _, out("ymm11") _, out("ymm12") _, out("ymm13") _,
            out("ymm14") _, out("ymm15") _,
            options(att_syntax, pure, nomem, nostack, preserves_flags),
        );
    }
    [c0, c1, c2]
}

/// `a * b` lane by lane before the reductions of `K`, block `j` the sum of lanes `2j` and `2j + 1`:
/// `e4_mul_sum_avx2.s`.
#[inline(always)]
pub fn e4_mul_sum(a: [__m256i; 3], b: [__m256i; 3]) -> [__m256i; 3] {
    let (s0, s1, s2): (__m256i, __m256i, __m256i);
    // SAFETY: the fragment writes only the registers listed, and no memory, stack or flag.
    unsafe {
        asm!(
            include_str!("../asm/x86_64/e4_mul_sum_avx2.s"),
            inout("ymm0") a[0] => _,
            inout("ymm1") a[1] => _,
            in("ymm2") a[2],
            out("ymm3") _,
            inout("ymm5") b[0] => _,
            inout("ymm6") b[1] => _,
            in("ymm7") b[2],
            out("ymm8") s0, out("ymm9") s1, out("ymm10") s2, out("ymm11") _, out("ymm12") _,
            options(att_syntax, pure, nomem, nostack, preserves_flags),
        );
    }
    [s0, s1, s2]
}

/// The sum of the two blocks of each of `s`, reduced: `sum4_reduce_avx2.s`.
#[inline]
pub fn sum4_reduce(s: [__m256i; 3]) -> E {
    let (c01, c2): (__m128i, __m128i);
    // SAFETY: the fragment writes only the registers listed, and no memory, stack or flag.
    unsafe {
        asm!(
            include_str!("../asm/x86_64/sum4_reduce_avx2.s"),
            in("ymm4") spill4(),
            inout("ymm8") s[0] => _,
            in("ymm9") s[1],
            in("ymm10") s[2],
            out("xmm0") c01, out("xmm1") c2, out("ymm2") _, out("ymm3") _, out("ymm5") _, out("ymm6") _,
            out("ymm7") _,
            options(att_syntax, pure, nomem, nostack, preserves_flags),
        );
    }
    E::new(low(c01), high(c01), low(c2))
}

/// `c * k` lane by lane, unreduced: the even lanes' coefficients, then the odd lanes', as for `e4_mul_split`:
/// `mixed4_mul_avx2.s`.
#[inline(always)]
pub fn mixed4_mul(c: [__m256i; 3], k: __m256i) -> ([__m256i; 3], [__m256i; 3]) {
    let (e0, e1, e2, o0, o1, o2): (__m256i, __m256i, __m256i, __m256i, __m256i, __m256i);
    // SAFETY: the fragment writes only the registers listed, and no memory, stack or flag.
    unsafe {
        asm!(
            include_str!("../asm/x86_64/mixed4_mul_avx2.s"),
            inout("ymm0") c[0] => o0,
            inout("ymm1") c[1] => o1,
            inout("ymm2") c[2] => o2,
            in("ymm3") k,
            out("ymm8") e0, out("ymm9") e1, out("ymm10") e2,
            options(att_syntax, pure, nomem, nostack, preserves_flags),
        );
    }
    ([e0, e1, e2], [o0, o1, o2])
}

/// `c * k` lane by lane, unreduced, added to the even lanes' sums `e` and the odd lanes' `o`: `mixed4_add_avx2.s`.
#[inline(always)]
pub fn mixed4_add(e: &mut [__m256i; 3], o: &mut [__m256i; 3], c: [__m256i; 3], k: __m256i) {
    // SAFETY: the fragment writes only the registers listed, and no memory, stack or flag.
    unsafe {
        asm!(
            include_str!("../asm/x86_64/mixed4_add_avx2.s"),
            inout("ymm0") c[0] => _,
            inout("ymm1") c[1] => _,
            inout("ymm2") c[2] => _,
            in("ymm3") k,
            inout("ymm8") e[0],
            inout("ymm9") e[1],
            inout("ymm10") e[2],
            inout("ymm11") o[0],
            inout("ymm12") o[1],
            inout("ymm13") o[2],
            out("ymm14") _,
            options(att_syntax, pure, nomem, nostack, preserves_flags),
        );
    }
}

/// The even and odd lanes' sums `e` and `o`, reduced lane by lane: `mixed4_reduce_avx2.s`.
#[inline(always)]
pub fn mixed4_reduce(e: [__m256i; 3], o: [__m256i; 3]) -> [__m256i; 3] {
    let (c0, c1, c2): (__m256i, __m256i, __m256i);
    // SAFETY: the fragment writes only the registers listed, and no memory, stack or flag.
    unsafe {
        asm!(
            include_str!("../asm/x86_64/mixed4_reduce_avx2.s"),
            out("ymm0") c0, out("ymm1") c1, out("ymm2") c2,
            in("ymm4") spill4(),
            inout("ymm8") e[0] => _,
            inout("ymm9") e[1] => _,
            inout("ymm10") e[2] => _,
            inout("ymm11") o[0] => _,
            inout("ymm12") o[1] => _,
            inout("ymm13") o[2] => _,
            out("ymm14") _,
            options(att_syntax, pure, nomem, nostack, preserves_flags),
        );
    }
    [c0, c1, c2]
}

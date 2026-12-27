//! `K` and `E` on machine words (`NativeVm/Model/Field.lean`): a `K` element is its lane, an `E`
//! element its three limb lanes (`EW`). The products are `crates/verifier/src/field.rs`'s: the
//! carry-less product by integer multiplication, then the reduction. With the feature `hw-clmul`
//! the carry-less product is the processor's instruction instead (`pclmulqdq` on x86-64, `pmull` on
//! AArch64), the rest unchanged.

/// The low 64 bits of a 64x64 carry-less product, by integer multiplication of the four classes
/// of bit positions mod 4 (`clmul_low`, `crates/verifier/src/field.rs`).
#[cfg(not(feature = "hw-clmul"))]
#[inline(always)]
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

/// The 128-bit carry-less product, low and high words: the high half is the low half of the
/// bit-reversed operands' product, reversed back (`clmul`).
#[cfg(not(feature = "hw-clmul"))]
#[inline(always)]
const fn clmul_words(a: u64, b: u64) -> (u64, u64) {
    let low = clmul_low(a, b);
    let high = clmul_low(a.reverse_bits(), b.reverse_bits()).reverse_bits() >> 1;
    (low, high)
}

/// The 128-bit carry-less product, low and high words, by `pclmulqdq` on `xmm0` and `xmm1`. The
/// registers are named in the template: where the target has SSE they are declared clobbered, and
/// on `x86_64-unknown-none`, which disables SSE, the compiled code holds nothing in them.
#[cfg(all(feature = "hw-clmul", target_arch = "x86_64"))]
#[inline(always)]
fn clmul_words(a: u64, b: u64) -> (u64, u64) {
    let (low, high): (u64, u64);
    // SAFETY: register moves and a carry-less product, on the operands' registers and `xmm0`,
    // `xmm1` only.
    unsafe {
        core::arch::asm!(
            "movq xmm0, {a}",
            "movq xmm1, {b}",
            "pclmulqdq xmm0, xmm1, 0",
            "movq {low}, xmm0",
            "pextrq {high}, xmm0, 1",
            a = in(reg) a,
            b = in(reg) b,
            low = lateout(reg) low,
            high = lateout(reg) high,
            #[cfg(target_feature = "sse2")]
            out("xmm0") _,
            #[cfg(target_feature = "sse2")]
            out("xmm1") _,
            options(pure, nomem, nostack, preserves_flags),
        );
    }
    (low, high)
}

/// The 128-bit carry-less product, low and high words, by `pmull` on `v0` and `v1`. The registers
/// are named in the template: where the target has NEON they are declared clobbered, and on
/// `aarch64-unknown-none-softfloat`, which disables it, the compiled code holds nothing in them.
/// The directive lets the assembler accept the instructions there.
#[cfg(all(feature = "hw-clmul", target_arch = "aarch64"))]
#[inline(always)]
fn clmul_words(a: u64, b: u64) -> (u64, u64) {
    let (low, high): (u64, u64);
    // SAFETY: register moves and a carry-less product, on the operands' registers and `v0`, `v1`
    // only.
    unsafe {
        core::arch::asm!(
            ".arch_extension aes",
            "fmov d0, {a}",
            "fmov d1, {b}",
            "pmull v0.1q, v0.1d, v1.1d",
            "fmov {low}, d0",
            "mov {high}, v0.d[1]",
            a = in(reg) a,
            b = in(reg) b,
            low = lateout(reg) low,
            high = lateout(reg) high,
            #[cfg(target_feature = "neon")]
            out("v0") _,
            #[cfg(target_feature = "neon")]
            out("v1") _,
            options(pure, nomem, nostack, preserves_flags),
        );
    }
    (low, high)
}

/// Keep the software carry-less product out of line in the extension's Karatsuba multiplication.
#[cfg_attr(not(feature = "hw-clmul"), inline(never))]
#[cfg_attr(feature = "hw-clmul", inline(always))]
fn clmul(a: u64, b: u64) -> (u64, u64) {
    clmul_words(a, b)
}

/// A 128-bit carry-less product modulo `x^64 + x^4 + x^3 + x + 1` (`reduce`).
#[inline(always)]
const fn reduce(lo: u64, hi: u64) -> u64 {
    let spill = (hi >> 63) ^ (hi >> 61) ^ (hi >> 60);
    let v = hi ^ spill;
    lo ^ v ^ (v << 1) ^ (v << 3) ^ (v << 4)
}

/// `kmul`: the product in `K`.
#[inline(never)]
pub fn kmul(a: u64, b: u64) -> u64 {
    let (lo, hi) = clmul_words(a, b);
    reduce(lo, hi)
}

/// The bits of the low 32 bits of `a` at the even positions of a word, the odd ones `0`: the
/// carry-less square of a 32-bit value.
#[inline(always)]
const fn spread(a: u64) -> u64 {
    let mut x = a & 0x0000_0000_FFFF_FFFF;
    x = (x | x << 16) & 0x0000_FFFF_0000_FFFF;
    x = (x | x << 8) & 0x00FF_00FF_00FF_00FF;
    x = (x | x << 4) & 0x0F0F_0F0F_0F0F_0F0F;
    x = (x | x << 2) & 0x3333_3333_3333_3333;
    (x | x << 1) & 0x5555_5555_5555_5555
}

/// `kmul a a`: the carry-less square is the bits of `a` spread to the even positions (`K::square`,
/// `crates/verifier/src/field.rs`), the low half from the low 32 bits, the high half from the high
/// ones.
#[inline(never)]
pub const fn ksquare(a: u64) -> u64 {
    reduce(spread(a), spread(a >> 32))
}

/// `x·a` in `K`: a shift, and the modulus's low terms where `x^63` spills.
#[inline(always)]
const fn times_x(a: u64) -> u64 {
    a << 1 ^ (0u64.wrapping_sub(a >> 63) & 0x1B)
}

/// `kpow`: `a^n` in `K`, square-and-multiply from the low bit (`kpowAux`).
#[inline(never)]
pub fn kpow(a: u64, n: u64) -> u64 {
    let (mut base, mut acc, mut n) = (a, 1u64, n);
    while n != 0 {
        if n & 1 == 1 {
            acc = kmul(acc, base);
        }
        base = ksquare(base);
        n >>= 1;
    }
    acc
}

/// `kinv`: `a^(2^64 - 2)`, `0` at `0`, by Itoh-Tsujii (`K::inv`, `crates/verifier/src/field.rs`).
#[inline(never)]
pub fn kinv(a: u64) -> u64 {
    #[inline(never)]
    fn sq(mut v: u64, n: u32) -> u64 {
        let mut i = 0;
        while i < n {
            v = ksquare(v);
            i += 1;
        }
        v
    }
    let t1 = a;
    let t2 = kmul(sq(t1, 1), t1);
    let t3 = kmul(sq(t2, 1), t1);
    let t6 = kmul(sq(t3, 3), t3);
    let t12 = kmul(sq(t6, 6), t6);
    let t24 = kmul(sq(t12, 12), t12);
    let t48 = kmul(sq(t24, 24), t24);
    let t60 = kmul(sq(t48, 12), t12);
    let t63 = kmul(sq(t60, 3), t3);
    sq(t63, 1)
}

/// `gpowK`: `g^n` as a lane.
#[inline(always)]
pub fn gpow_k(n: u64) -> u64 {
    kpow(2, n)
}

/// `EW`: an `E` element as its three limb lanes, limb `0` first.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
#[repr(C)]
pub struct EW {
    pub c0: u64,
    pub c1: u64,
    pub c2: u64,
}

pub const ZERO: EW = EW::of_k(0);
pub const ONE: EW = EW::of_k(1);
/// `gen`: `g` in limb `0`.
pub const GEN: EW = EW::of_k(2);

impl EW {
    #[inline(always)]
    pub const fn new(c0: u64, c1: u64, c2: u64) -> Self {
        Self { c0, c1, c2 }
    }

    /// `EW.ofK`.
    #[inline(always)]
    pub const fn of_k(a: u64) -> Self {
        Self::new(a, 0, 0)
    }

    /// `EW.add`.
    #[inline(always)]
    pub const fn add(self, b: Self) -> Self {
        Self::new(self.c0 ^ b.c0, self.c1 ^ b.c1, self.c2 ^ b.c2)
    }

    /// `EW.mul`: six carry-less products into the coefficients of `y⁰` through `y⁴`, then
    /// `y³ = y + 1` folds them into three limbs before reduction.
    #[inline(never)]
    pub fn mul(self, b: Self) -> Self {
        let (p0l, p0h) = clmul(self.c0, b.c0);
        let (p1l, p1h) = clmul(self.c1, b.c1);
        let (p2l, p2h) = clmul(self.c2, b.c2);
        let (e1l, e1h) = clmul(self.c0 ^ self.c1, b.c0 ^ b.c1);
        let (e2l, e2h) = clmul(self.c0 ^ self.c2, b.c0 ^ b.c2);
        let (e3l, e3h) = clmul(self.c1 ^ self.c2, b.c1 ^ b.c2);
        let (e1l, e1h) = (e1l ^ p0l ^ p1l, e1h ^ p0h ^ p1h);
        let (e2l, e2h) = (e2l ^ p0l ^ p2l ^ p1l, e2h ^ p0h ^ p2h ^ p1h);
        let (e3l, e3h) = (e3l ^ p1l ^ p2l, e3h ^ p1h ^ p2h);
        Self::new(
            reduce(p0l ^ e3l, p0h ^ e3h),
            reduce(e1l ^ e3l ^ p2l, e1h ^ e3h ^ p2h),
            reduce(e2l ^ p2l, e2h ^ p2h),
        )
    }

    /// `EW.mul x x`: `(c0 + c1·y + c2·y²)² = c0² + c2²·y + (c1² + c2²)·y²`, as `y⁴ = y² + y`.
    #[inline(never)]
    pub fn square(self) -> Self {
        let (s0, s1, s2) = (ksquare(self.c0), ksquare(self.c1), ksquare(self.c2));
        Self::new(s0, s2, s1 ^ s2)
    }

    /// `EW.scale`: the product by a `K` lane, limb by limb.
    #[inline(always)]
    pub fn scale(k: u64, x: Self) -> Self {
        Self::new(kmul(k, x.c0), kmul(k, x.c1), kmul(k, x.c2))
    }

    /// `EW.sqIter`: `x^(2^k)`.
    #[inline(never)]
    pub fn sq_iter(k: usize, mut x: Self) -> Self {
        let mut i = 0;
        while i < k {
            x = x.square();
            i += 1;
        }
        x
    }
}

impl core::ops::Add for EW {
    type Output = Self;
    #[inline(always)]
    fn add(self, b: Self) -> Self {
        EW::add(self, b)
    }
}

impl core::ops::Mul for EW {
    type Output = Self;
    #[inline(always)]
    fn mul(self, b: Self) -> Self {
        EW::mul(self, b)
    }
}

/// How many bits of the other operand one [`Scaled`] lookup consumes.
const WINDOW: usize = 6;
/// The windows of a limb.
const WINDOWS: usize = 64usize.div_ceil(WINDOW);
/// The base-2 log of the products by one scalar from which a [`Scaled`] table of it pays.
const SCALED_LOG: usize = 8;

/// The product by one fixed `r`, which is `F2`-linear (`Scaled`, `crates/verifier/src/field.rs`):
/// table `WINDOWS·t + j` holds `r·x^(WINDOW·j)·y^t·n` for every window value `n`, so a product is
/// the sum of one entry per window of the other operand's limbs, with nothing to reduce.
#[repr(C)]
pub struct Scaled {
    pub tables: [[EW; 1 << WINDOW]; 3 * WINDOWS],
}

impl Scaled {
    /// The tables of `r`, every entry written.
    #[inline(never)]
    pub fn fill(&mut self, r: EW) {
        let (limb0, rest) = self.tables.split_at_mut(WINDOWS);
        let (limb1, limb2) = rest.split_at_mut(WINDOWS);
        // `r·y^t·x^k`, `k` ascending: each step multiplies every limb by `x`.
        let mut monomial = r;
        for limb_tables in [limb0, limb1, limb2] {
            let mut power = monomial;
            for table in limb_tables.iter_mut() {
                table[0] = ZERO;
                for bit in 0..WINDOW {
                    for low in 0..1 << bit {
                        table[1 << bit | low] = table[low] + power;
                    }
                    power = EW::new(times_x(power.c0), times_x(power.c1), times_x(power.c2));
                }
            }
            // `·y`, as `y³ = y + 1`.
            monomial = EW::new(monomial.c2, monomial.c0 ^ monomial.c2, monomial.c1);
        }
    }

    /// `r·a`: one entry per window of `a`'s limbs.
    #[inline(never)]
    pub fn mul(&self, a: EW) -> EW {
        let (limb0, rest) = self.tables.split_at(WINDOWS);
        let (limb1, limb2) = rest.split_at(WINDOWS);
        let mut product = ZERO;
        for (j, ((t0, t1), t2)) in limb0.iter().zip(limb1).zip(limb2).enumerate() {
            let shift = WINDOW * j;
            product = product
                + t0[(a.c0 >> shift) as usize % (1 << WINDOW)]
                + t1[(a.c1 >> shift) as usize % (1 << WINDOW)]
                + t2[(a.c2 >> shift) as usize % (1 << WINDOW)];
        }
        product
    }
}

/// `gpow`: `g^index` in limb `0`.
#[inline(always)]
pub fn gpow(index: u64) -> EW {
    EW::of_k(gpow_k(index))
}

/// `sumE`.
#[inline(never)]
pub fn sum_e(values: &[EW]) -> EW {
    values.iter().fold(ZERO, |acc, &v| acc + v)
}

/// `prodE`.
#[inline(never)]
pub fn prod_e(values: &[EW]) -> EW {
    values.iter().fold(ONE, |acc, &v| acc * v)
}

/// `powers`: `1, base, base², …`, as many as `out` holds.
#[inline(never)]
pub fn powers(base: EW, out: &mut [EW]) {
    let mut power = ONE;
    for slot in out.iter_mut() {
        *slot = power;
        power = power * base;
    }
}

/// `eqKernel`: the `2^|point|` equality weights, the first coordinate the lowest bit; `None` when
/// `out` is shorter. The kernel fills `out[..2^|point|]`.
#[inline(never)]
pub fn eq_kernel(point: &[EW], out: &mut [EW]) -> Option<usize> {
    let size = 1usize.checked_shl(u32::try_from(point.len()).ok()?)?;
    if out.len() < size {
        return None;
    }
    let first = out.first_mut()?;
    *first = ONE;
    let mut n = 1;
    for &r in point {
        // out.map (· * (1 + r)) ++ out.map (· * r), in place: the high half first, then
        // `lo·(1 + r) = lo + lo·r`, one product a pair.
        let (low, high) = out.split_at_mut_checked(n)?;
        for (lo, hi) in low.iter_mut().zip(high.iter_mut()) {
            *hi = *lo * r;
            *lo = *lo + *hi;
        }
        n *= 2;
    }
    Some(size)
}

/// `eqKernel` with the products of each level of at least `2^SCALED_LOG` pairs by `scaled`, refilled
/// with the level's coordinate.
#[inline(never)]
pub fn eq_kernel_scaled(point: &[EW], out: &mut [EW], scaled: &mut Scaled) -> Option<usize> {
    let plain = point.len().min(SCALED_LOG);
    let mut n = eq_kernel(point.get(..plain)?, out)?;
    let size = 1usize.checked_shl(u32::try_from(point.len()).ok()?)?;
    if out.len() < size {
        return None;
    }
    for &r in point.get(plain..)? {
        scaled.fill(r);
        let (low, high) = out.split_at_mut_checked(n)?;
        for (lo, hi) in low.iter_mut().zip(high.iter_mut()) {
            *hi = scaled.mul(*lo);
            *lo = *lo + *hi;
        }
        n *= 2;
    }
    Some(size)
}

/// `multilinearEval`: `point.foldl foldPairs mle`, its first entry or `0`. Folded as the entries
/// arrive, one pending entry per level: entry `i` of level `k` pairs with entry `i + 1` when `i` is
/// even, as `foldPairs` pairs them, and an unpaired last entry is dropped as `foldPairs` drops it.
#[inline(never)]
pub fn multilinear_eval_by(n: usize, entry: impl Fn(usize) -> EW, point: &[EW]) -> EW {
    let m = point.len();
    if m >= 64 {
        // Level `m` would need `2^m` entries.
        return ZERO;
    }
    let mut pending = [ZERO; 64];
    let mut full = [false; 64]; // level `k` holds a pending entry
    for i in 0..n {
        let mut value = entry(i);
        let mut level = 0;
        loop {
            if level >= m {
                // The first entry to reach level `m` is the result.
                return value;
            }
            let Some(f) = full.get_mut(level) else { return ZERO };
            if !*f {
                *f = true;
                if let Some(slot) = pending.get_mut(level) {
                    *slot = value;
                }
                break;
            }
            *f = false;
            let (a, r) = match (pending.get(level), point.get(level)) {
                (Some(&a), Some(&r)) => (a, r),
                _ => return ZERO,
            };
            value = a * (ONE + r) + value * r;
            level += 1;
        }
    }
    ZERO
}

/// `multilinearEval` of an array.
#[inline(always)]
pub fn multilinear_eval(mle: &[EW], point: &[EW]) -> EW {
    multilinear_eval_by(mle.len(), |i| mle.get(i).copied().unwrap_or(ZERO), point)
}

/// `eqEval`: `Π (1 + x + y)` over the common length.
#[inline(never)]
pub fn eq_eval(left: &[EW], right: &[EW]) -> EW {
    left.iter().zip(right).fold(ONE, |acc, (&x, &z)| acc * (ONE + x + z))
}

/// `eqEval` with its left side given by index, `n` entries of it.
#[inline(never)]
pub fn eq_eval_fn(n: usize, left: impl Fn(usize) -> EW, right: &[EW]) -> EW {
    right
        .iter()
        .take(n)
        .enumerate()
        .fold(ONE, |acc, (k, &z)| acc * (ONE + left(k) + z))
}

/// `dot`: `Σ x·y` over the common length.
#[inline(never)]
pub fn dot(left: &[EW], right: &[EW]) -> EW {
    left.iter().zip(right).fold(ZERO, |acc, (&x, &y)| acc + x * y)
}

/// The bit length of `v` (`0` at `0`), by halving the range: no bit-scan instruction (`bsr`,
/// `bsf`, `clz`), which Kraken's x86-64 lacks.
#[inline(never)]
pub const fn bit_length(v: u64) -> usize {
    let (mut n, mut v, mut s) = (0, v, 32);
    while s > 0 {
        if v >> s != 0 {
            n += s;
            v >>= s;
        }
        s /= 2;
    }
    n + (v != 0) as usize
}

/// `n >>> s` on `Nat`s below `2^64`.
#[inline(always)]
pub fn shr(n: u64, s: usize) -> u64 {
    if s >= 64 { 0 } else { n >> s }
}

/// `EW.ofNat ((n >>> k) % 2)`.
#[inline(always)]
pub fn bit_e(n: u64, k: usize) -> EW {
    EW::of_k(shr(n, k) & 1)
}

/// `paddingWeight`: the multilinear extension of `[z ≥ n]`, from the low bit.
#[inline(never)]
pub fn padding_weight(point: &[EW], n: u64) -> EW {
    let mut pad = ONE;
    for (k, &r) in point.iter().enumerate() {
        let b = bit_e(n, k);
        pad = (ONE + b) * r + (ONE + b + r) * pad;
    }
    (ONE + bit_e(n, point.len())) * pad
}

/// `indexMleFrom`.
#[inline(never)]
pub fn index_mle_from(generator_power: EW, point: &[EW]) -> EW {
    let (mut acc, mut power) = (ONE, generator_power);
    for &r in point {
        acc = acc * (ONE + r * (ONE + power));
        power = power.square();
    }
    acc
}

/// `indexMle`.
#[inline(always)]
pub fn index_mle(point: &[EW]) -> EW {
    index_mle_from(GEN, point)
}

/// `polyEval`: Horner's rule, constant first.
#[inline(never)]
pub fn poly_eval(coefficients: &[EW], point: EW) -> EW {
    coefficients.iter().rev().fold(ZERO, |acc, &c| acc * point + c)
}

/// `selectorPoint`: the low `out.len()` bits of `selector`, lowest first.
#[inline(never)]
pub fn selector_point(selector: u64, out: &mut [EW]) {
    for (bit, slot) in out.iter_mut().enumerate() {
        *slot = bit_e(selector, bit);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Pseudo-random words, xorshift, with the reduction's corner operands first.
    fn words(n: usize) -> impl Iterator<Item = u64> {
        let mut state = 0x9E37_79B9_7F4A_7C15u64;
        let corners = [
            0,
            1,
            2,
            u64::MAX,
            1 << 63,
            0xF000_0000_0000_0000,
            0x1B,
            0xFFFF_FFFF,
            0xFFFF_FFFF_0000_0000,
        ];
        corners
            .into_iter()
            .chain(core::iter::repeat_with(move || {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                state
            }))
            .take(n)
    }

    /// Schoolbook carry-less product, then bit-by-bit long division by the modulus.
    fn reference_mul(a: u64, b: u64) -> u64 {
        let mut p = (0..64)
            .filter(|i| (a >> i) & 1 != 0)
            .fold(0u128, |p, i| p ^ (b as u128) << i);
        for bit in (64..128).rev() {
            if (p >> bit) & 1 != 0 {
                p ^= ((1u128 << 64) | 0x1B) << (bit - 64);
            }
        }
        p as u64
    }

    #[test]
    fn products_match_the_reference() {
        let operands: [u64; 100] = core::array::from_fn({
            let mut w = words(100);
            move |_| w.next().unwrap_or(0)
        });
        for &a in &operands {
            for &b in &operands {
                assert_eq!(kmul(a, b), reference_mul(a, b), "kmul {a:#x} {b:#x}");
            }
        }
        let y = EW::new(0, 1, 0);
        assert_eq!(y * y * y, y + ONE);
        for pair in operands.chunks_exact(6) {
            let (a, b) = (EW::new(pair[0], pair[1], pair[2]), EW::new(pair[3], pair[4], pair[5]));
            // Schoolbook product over K followed by `y³ = y + 1`, independently of Karatsuba.
            let mut p = [0; 5];
            for (i, x) in [a.c0, a.c1, a.c2].into_iter().enumerate() {
                for (j, y) in [b.c0, b.c1, b.c2].into_iter().enumerate() {
                    p[i + j] ^= reference_mul(x, y);
                }
            }
            assert_eq!(
                a * b,
                EW::new(p[0] ^ p[3], p[1] ^ p[3] ^ p[4], p[2] ^ p[4]),
                "{a:?} times {b:?}"
            );
            assert_eq!(EW::scale(b.c0, a), a * EW::of_k(b.c0));
        }
    }

    #[test]
    fn squares_are_products() {
        for a in words(10_000) {
            assert_eq!(ksquare(a), kmul(a, a), "ksquare {a:#x}");
        }
        let limbs: [u64; 200] = core::array::from_fn({
            let mut w = words(200);
            move |_| w.next().unwrap_or(0)
        });
        for (i, &c0) in limbs.iter().enumerate() {
            for (j, &c1) in limbs.iter().enumerate() {
                let x = EW::new(c0, c1, limbs[(i + j) % limbs.len()]);
                assert_eq!(x.square(), x.mul(x), "square {x:?}");
            }
        }
    }

    #[test]
    fn scaled_products_are_products() {
        let limbs: [u64; 64] = core::array::from_fn({
            let mut w = words(64);
            move |_| w.next().unwrap_or(0)
        });
        let mut scaled = Scaled {
            tables: [[ZERO; 1 << WINDOW]; 3 * WINDOWS],
        };
        for coeffs in limbs.chunks_exact(3) {
            let r = EW::new(coeffs[0], coeffs[1], coeffs[2]);
            scaled.fill(r);
            for (i, &c0) in limbs.iter().enumerate() {
                for (j, &c1) in limbs.iter().enumerate() {
                    let a = EW::new(c0, c1, limbs[(i + j) % limbs.len()]);
                    assert_eq!(scaled.mul(a), r.mul(a), "{r:?} times {a:?}");
                }
            }
        }
    }
}

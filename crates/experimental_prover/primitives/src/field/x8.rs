//! Eight `F128` lanes held coefficient-major in two AVX-512 registers: register `k` holds
//! coefficient `k` of every lane, so a product is lane-wise and needs no packing.
//!
//! A product is Karatsuba's three CLMULs on the even lanes and three on the odd ones,
//! each CLMUL selecting one qword per 128-bit lane. The even and odd halves come back
//! as 128-bit partials, which interleave into the lanes again for the reduction. A sum
//! that is itself summed across lanes ([`Sum8`]) skips the interleave and the reduction.

use core::arch::x86_64::*;
use core::mem::MaybeUninit;
use core::ops::{Add, AddAssign, BitXor, BitXorAssign, Mul};

use super::gf2_64::{F64, reduce};
use super::gf2_64x2::F128;
use super::gf2_64x2::x86_64::{fold, reduce_halves512, times_x512};
use crate::simd::transpose8;

/// Eight elements; register `k` is coefficient `k` of lanes `0..8`.
#[derive(Clone, Copy, Debug)]
#[repr(C, align(64))]
pub struct F128x8([__m512i; 2]);

// SAFETY: two `__m512i`, plain data with no padding.
unsafe impl crate::Plain for F128x8 {}

/// The sum over lanes of unreduced products, as four 128-bit partials per coefficient.
#[derive(Clone, Copy, Debug)]
pub struct Sum8([__m512i; 2]);

/// Eight `K` elements in one register.
#[derive(Clone, Copy, Debug)]
pub struct F64x8(__m512i);

/// Per-lane unreduced sums of mixed products `c · k`, `c ∈ E` and `k ∈ K`.
#[derive(Clone, Copy, Debug)]
pub struct Mixed8 {
    even: [__m512i; 2],
    odd: [__m512i; 2],
}

#[inline(always)]
fn xor(a: __m512i, b: __m512i) -> __m512i {
    // SAFETY: the module's cfg enables avx512f.
    unsafe { _mm512_xor_si512(a, b) }
}

#[inline(always)]
fn vector(v: [i64; 8]) -> __m512i {
    // SAFETY: the module's cfg enables avx512f; the array is eight qwords.
    unsafe { _mm512_loadu_si512(v.as_ptr().cast()) }
}

/// # Safety
/// `src` points to eight readable qwords.
#[inline(always)]
unsafe fn load_u64x8(src: *const u64) -> __m512i {
    // SAFETY: the module's cfg enables avx512f, and the caller passes eight readable qwords.
    unsafe { _mm512_loadu_si512(src.cast()) }
}

/// Qword `i` of the result is `a[idx[i]]` for `idx[i] < 8`, else `b[idx[i] - 8]`.
#[inline(always)]
fn select(a: __m512i, idx: [i64; 8], b: __m512i) -> __m512i {
    // SAFETY: the module's cfg enables avx512f.
    unsafe { _mm512_permutex2var_epi64(a, vector(idx), b) }
}

const EVEN: [i64; 8] = [0, 2, 4, 6, 8, 10, 12, 14];
const ODD: [i64; 8] = [1, 3, 5, 7, 9, 11, 13, 15];
const LO: [i64; 8] = [0, 8, 1, 9, 2, 10, 3, 11];
const HI: [i64; 8] = [4, 12, 5, 13, 6, 14, 7, 15];

impl F128x8 {
    #[inline(always)]
    pub fn splat(e: F128) -> Self {
        // SAFETY: the module's cfg enables avx512f.
        unsafe { Self([_mm512_set1_epi64(e.c0 as i64), _mm512_set1_epi64(e.c1 as i64)]) }
    }

    /// Eight consecutive elements, under `f128x8`'s name.
    #[inline(always)]
    pub fn from_array(src: &[F128; 8]) -> Self {
        Self::load(src)
    }

    /// Eight consecutive elements.
    #[inline(always)]
    pub fn load(src: &[F128; 8]) -> Self {
        let q = src.as_ptr().cast::<u64>();
        // SAFETY: the block is 16 qwords.
        let (v0, v1) = unsafe { (load_u64x8(q), load_u64x8(q.add(8))) };
        Self([select(v0, EVEN, v1), select(v0, ODD, v1)])
    }

    /// The lanes as eight consecutive elements.
    #[inline(always)]
    pub fn store(self, dst: &mut [F128; 8]) {
        // SAFETY: the block is 16 writable qwords.
        unsafe { self.store_raw(dst.as_mut_ptr().cast()) }
    }

    /// [`store`](Self::store) into memory not yet written.
    #[inline(always)]
    pub fn write(self, dst: &mut [MaybeUninit<F128>; 8]) {
        // SAFETY: the block is 16 writable qwords.
        unsafe { self.store_raw(dst.as_mut_ptr().cast()) }
    }

    /// # Safety
    ///
    /// `q` is valid for 16 qword writes.
    #[inline(always)]
    unsafe fn store_raw(self, q: *mut u64) {
        let [c0, c1] = self.0;
        // SAFETY: by the caller's contract.
        unsafe {
            _mm512_storeu_si512(q.cast(), select(c0, LO, c1));
            _mm512_storeu_si512(q.add(8).cast(), select(c0, HI, c1));
        }
    }

    pub fn to_array(self) -> [F128; 8] {
        let mut out = [F128::ZERO; 8];
        self.store(&mut out);
        out
    }

    /// Eight runs of eight consecutive elements, transposed: `out[j]` lane `p` is `src[8p + j]`.
    #[inline(always)]
    pub fn load_runs(src: &[F128; 64]) -> [Self; 8] {
        let q = src.as_ptr().cast::<u64>();
        // Block `b` of run `p` is its qwords `8b..8b+8`; transposing a block across runs
        // gives every run's qword `8b + i` in one register.
        // SAFETY: the 64 elements are 128 readable qwords.
        let blocks: [[__m512i; 8]; 2] =
            std::array::from_fn(|b| transpose8(std::array::from_fn(|p| unsafe { load_u64x8(q.add(16 * p + 8 * b)) })));
        std::array::from_fn(|j| Self(std::array::from_fn(|k| blocks[(2 * j + k) / 8][(2 * j + k) % 8])))
    }

    /// The even lanes of `a` then of `b`, and the odd lanes of `a` then of `b`.
    #[inline(always)]
    pub fn even_odd(a: Self, b: Self) -> (Self, Self) {
        (
            Self(std::array::from_fn(|k| select(a.0[k], EVEN, b.0[k]))),
            Self(std::array::from_fn(|k| select(a.0[k], ODD, b.0[k]))),
        )
    }

    /// Stores the lanes `a0 b0 a1 b1 … a7 b7`, the inverse of [`even_odd`](Self::even_odd).
    #[inline(always)]
    pub fn store_interleaved(a: Self, b: Self, dst: &mut [MaybeUninit<F128>; 16]) {
        let (halves, _) = dst.as_chunks_mut::<8>();
        Self(std::array::from_fn(|k| select(a.0[k], LO, b.0[k]))).write(&mut halves[0]);
        Self(std::array::from_fn(|k| select(a.0[k], HI, b.0[k]))).write(&mut halves[1]);
    }

    /// The even-lane and odd-lane unreduced products, y-folded.
    #[inline(always)]
    fn products(self, b: Self) -> ([__m512i; 2], [__m512i; 2]) {
        let [a0, a1] = self.0;
        let [b0, b1] = b.0;
        let (a01, b01) = (xor(a0, a1), xor(b0, b1));
        // SAFETY: the module's cfg enables avx512f and vpclmulqdq, and `f128x8` requires avx512bw with them.
        unsafe {
            let even = fold(
                _mm512_clmulepi64_epi128::<0x00>(a0, b0),
                _mm512_clmulepi64_epi128::<0x00>(a1, b1),
                _mm512_clmulepi64_epi128::<0x00>(a01, b01),
                xor,
                |p| times_x512(p),
            );
            let odd = fold(
                _mm512_clmulepi64_epi128::<0x11>(a0, b0),
                _mm512_clmulepi64_epi128::<0x11>(a1, b1),
                _mm512_clmulepi64_epi128::<0x11>(a01, b01),
                xor,
                |p| times_x512(p),
            );
            (even, odd)
        }
    }

    /// The lane-wise products, summed over the lanes and left unreduced.
    #[inline(always)]
    pub fn mul_sum(self, b: Self) -> Sum8 {
        let (even, odd) = self.products(b);
        Sum8(std::array::from_fn(|k| xor(even[k], odd[k])))
    }

    /// The lane-wise products by base field elements.
    #[inline(always)]
    pub fn mul_base(self, k: F64x8) -> Self {
        let mut product = Mixed8::ZERO;
        product.add(self, k);
        product.reduce()
    }

    /// [`mul_sum`](Self::mul_sum) by base field elements: no `y²` term, so two products and no fold.
    #[inline(always)]
    pub fn mul_sum_base(self, k: F64x8) -> Sum8 {
        // SAFETY: the module's cfg enables avx512f and vpclmulqdq.
        Sum8(self.0.map(|c| unsafe {
            xor(
                _mm512_clmulepi64_epi128::<0x00>(c, k.0),
                _mm512_clmulepi64_epi128::<0x11>(c, k.0),
            )
        }))
    }
}

/// The embedding of the base field.
impl From<F64x8> for F128x8 {
    #[inline(always)]
    fn from(k: F64x8) -> Self {
        // SAFETY: the module's cfg enables avx512f.
        Self([k.0, unsafe { _mm512_setzero_si512() }])
    }
}

impl Add for F128x8 {
    type Output = Self;
    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        Self(std::array::from_fn(|k| xor(self.0[k], rhs.0[k])))
    }
}

impl AddAssign for F128x8 {
    #[inline(always)]
    fn add_assign(&mut self, rhs: Self) {
        *self = *self + rhs;
    }
}

impl Mul for F128x8 {
    type Output = Self;
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        let (even, odd) = self.products(rhs);
        // SAFETY: the module's cfg enables avx512f and vpclmulqdq, and `f128x8` requires avx512bw with them.
        Self(std::array::from_fn(|k| unsafe { reduce_halves512(even[k], odd[k]) }))
    }
}

impl Sum8 {
    // SAFETY: an all-zero bit pattern is a valid `__m512i`.
    pub const ZERO: Self = Self(unsafe { std::mem::zeroed() });

    /// The lane sum, reduced.
    #[inline]
    pub fn reduce(self) -> F128 {
        let [c0, c1] = self.0.map(|s| {
            // SAFETY: both are 64 bytes.
            let words: [u64; 8] = unsafe { std::mem::transmute(s) };
            let (lo, hi) = (
                words[0] ^ words[2] ^ words[4] ^ words[6],
                words[1] ^ words[3] ^ words[5] ^ words[7],
            );
            reduce(u128::from(hi) << 64 | u128::from(lo))
        });
        F128::new(c0, c1)
    }
}

impl BitXor for Sum8 {
    type Output = Self;
    #[inline(always)]
    fn bitxor(self, rhs: Self) -> Self {
        Self(std::array::from_fn(|k| xor(self.0[k], rhs.0[k])))
    }
}

impl BitXorAssign for Sum8 {
    #[inline(always)]
    fn bitxor_assign(&mut self, rhs: Self) {
        *self = *self ^ rhs;
    }
}

impl F64x8 {
    #[inline(always)]
    pub fn new(k: [F64; 8]) -> Self {
        Self::load(&k)
    }

    #[inline(always)]
    pub fn load(k: &[F64; 8]) -> Self {
        // SAFETY: `k` is eight qwords.
        Self(unsafe { load_u64x8(k.as_ptr().cast()) })
    }

    /// Eight consecutive elements, under `f128x8`'s name.
    #[inline(always)]
    pub fn from_array(k: &[F64; 8]) -> Self {
        Self::load(k)
    }

    /// Eight runs of eight consecutive elements, transposed: `out[j]` lane `p` is `src[8p + j]`.
    #[inline(always)]
    pub fn load_runs(src: &[F64; 64]) -> [Self; 8] {
        let q = src.as_ptr().cast::<u64>();
        // SAFETY: the 64 elements are 64 readable qwords.
        transpose8(std::array::from_fn(|p| unsafe { load_u64x8(q.add(8 * p)) })).map(Self)
    }

    /// Eight runs of four consecutive elements, transposed: `out[j]` lane `i` is `src[4i + j]`.
    #[inline(always)]
    pub fn load_transposed(src: &[F64; 32]) -> [Self; 4] {
        let q = src.as_ptr().cast::<u64>();
        // SAFETY: the 32 elements are 32 readable qwords.
        let z: [__m512i; 4] = std::array::from_fn(|k| unsafe { load_u64x8(q.add(8 * k)) });
        // Elements `0, 2` then `1, 3` of runs `0..4` and `4..8`, then of all eight runs.
        let [even, odd] = [EVEN, ODD].map(|idx| [select(z[0], idx, z[1]), select(z[2], idx, z[3])]);
        [(even, EVEN), (odd, EVEN), (even, ODD), (odd, ODD)].map(|(v, idx)| Self(select(v[0], idx, v[1])))
    }

    #[inline(always)]
    pub fn splat(k: F64) -> Self {
        // SAFETY: the module's cfg enables avx512f.
        Self(unsafe { _mm512_set1_epi64(k.0 as i64) })
    }

    pub fn to_array(self) -> [F64; 8] {
        // SAFETY: both are 64 bytes.
        unsafe { std::mem::transmute(self.0) }
    }
}

impl Add for F64x8 {
    type Output = Self;
    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        Self(xor(self.0, rhs.0))
    }
}

impl Mul for F64x8 {
    type Output = Self;
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        // SAFETY: the module's cfg enables avx512f and vpclmulqdq, and `f128x8` requires avx512bw with them.
        Self(unsafe {
            reduce_halves512(
                _mm512_clmulepi64_epi128::<0x00>(self.0, rhs.0),
                _mm512_clmulepi64_epi128::<0x11>(self.0, rhs.0),
            )
        })
    }
}

impl Default for Mixed8 {
    fn default() -> Self {
        Self::ZERO
    }
}

impl Mixed8 {
    // SAFETY: an all-zero bit pattern is a valid `__m512i`.
    pub const ZERO: Self = Self {
        even: unsafe { std::mem::zeroed() },
        odd: unsafe { std::mem::zeroed() },
    };

    /// Add `c[i] · k[i]` to lane `i`.
    #[inline(always)]
    pub fn add(&mut self, c: F128x8, k: F64x8) {
        for i in 0..2 {
            // SAFETY: the module's cfg enables avx512f and vpclmulqdq.
            unsafe {
                self.even[i] = xor(self.even[i], _mm512_clmulepi64_epi128::<0x00>(c.0[i], k.0));
                self.odd[i] = xor(self.odd[i], _mm512_clmulepi64_epi128::<0x11>(c.0[i], k.0));
            }
        }
    }

    #[inline(always)]
    pub fn reduce(self) -> F128x8 {
        // SAFETY: the module's cfg enables avx512f and vpclmulqdq, and `f128x8` requires avx512bw with them.
        F128x8(std::array::from_fn(|i| unsafe {
            reduce_halves512(self.even[i], self.odd[i])
        }))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_rng::Rng;

    fn elements(rng: &mut Rng) -> [F128; 8] {
        let mut e: [F128; 8] = std::array::from_fn(|_| rng.ext());
        e[3] = F128::new(u64::MAX, u64::MAX);
        e[5] = F128::ZERO;
        e[6] = F128::new(1 << 63, 1 << 63);
        e
    }

    #[test]
    fn lanes_match_scalar() {
        let mut rng = Rng::new(17);
        for _ in 0..200 {
            let (a, b) = (elements(&mut rng), elements(&mut rng));
            let (va, vb) = (F128x8::load(&a), F128x8::load(&b));
            assert_eq!(va.to_array(), a);
            assert_eq!((va * vb).to_array(), std::array::from_fn(|i| a[i] * b[i]));
            assert_eq!((va + vb).to_array(), std::array::from_fn(|i| a[i] + b[i]));
            let dot = (0..8).map(|i| a[i] * b[i]).sum();
            assert_eq!(va.mul_sum(vb).reduce(), dot);
            assert_eq!((va.mul_sum(vb) ^ vb.mul_sum(va)).reduce(), F128::ZERO);
            assert_eq!(F128x8::splat(a[0]).to_array(), [a[0]; 8]);

            let (even, odd) = F128x8::even_odd(va, vb);
            let both: Vec<F128> = a.iter().chain(&b).copied().collect();
            assert_eq!(even.to_array(), std::array::from_fn(|i| both[2 * i]));
            assert_eq!(odd.to_array(), std::array::from_fn(|i| both[2 * i + 1]));
            let mut stored = [MaybeUninit::uninit(); 16];
            F128x8::store_interleaved(even, odd, &mut stored);
            // SAFETY: `store_interleaved` writes all sixteen.
            assert_eq!(unsafe { stored.assume_init_ref() }, both);

            let runs: [F64; 64] = std::array::from_fn(|_| F64(rng.ext().c0));
            for (j, run) in F64x8::load_runs(&runs).into_iter().enumerate() {
                assert_eq!(
                    F128x8::from(run).to_array(),
                    std::array::from_fn(|p| F128::from(runs[8 * p + j]))
                );
            }
            let k = F64x8::load(runs[..8].try_into().unwrap());
            assert_eq!(
                va.mul_base(k).to_array(),
                std::array::from_fn(|i| a[i].mul_base(runs[i]))
            );
            assert_eq!(
                va.mul_sum_base(k).reduce(),
                (0..8).map(|i| a[i].mul_base(runs[i])).sum()
            );
            for (j, column) in F64x8::load_transposed(runs[..32].try_into().unwrap())
                .iter()
                .enumerate()
            {
                assert_eq!(column.to_array(), std::array::from_fn(|i| runs[4 * i + j]));
            }

            let c = rng.ext();
            let k: [F64; 8] = std::array::from_fn(|_| F64(rng.ext().c0));
            let l: [F64; 8] = std::array::from_fn(|_| F64(rng.ext().c1));
            let mut acc = Mixed8::ZERO;
            acc.add(F128x8::splat(c), F64x8::new(k));
            acc.add(F128x8::splat(a[1]), F64x8::new(k) * F64x8::load(&l));
            acc.add(vb, F64x8::load(&l));
            let want = std::array::from_fn(|i| c.mul_base(k[i]) + a[1].mul_base(k[i] * l[i]) + b[i].mul_base(l[i]));
            assert_eq!(acc.reduce().to_array(), want);
            assert_eq!((F64x8::new(k) * F64x8::splat(l[0])).to_array(), k.map(|k| k * l[0]));
        }
    }

    #[test]
    fn runs_transpose() {
        let mut rng = Rng::new(5);
        let src: [F128; 64] = std::array::from_fn(|_| rng.ext());
        let runs = F128x8::load_runs(&src);
        for (j, run) in runs.iter().enumerate() {
            assert_eq!(run.to_array(), std::array::from_fn(|p| src[8 * p + j]));
        }
    }
}

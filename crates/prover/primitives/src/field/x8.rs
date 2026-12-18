//! Eight `F192` lanes held coefficient-major in three AVX-512 registers: register `k`
//! holds coefficient `k` of every lane, so a product is lane-wise and needs no packing.
//!
//! A product is Karatsuba's six CLMULs on the even lanes and six on the odd ones,
//! each CLMUL selecting one qword per 128-bit lane. The even and odd halves come back
//! as 128-bit partials, which interleave into the lanes again for the reduction. A sum
//! that is itself summed across lanes ([`Sum8`]) skips the interleave and the reduction.

use core::arch::x86_64::*;
use core::mem::MaybeUninit;
use core::ops::{Add, AddAssign, BitXor, BitXorAssign, Mul};

use super::gf2_64::F64;
use super::gf2_64x3::{F192, F192Unreduced};
use crate::simd::transpose8;

// The fragments of crate `field` this module inlines are built only with avx512bw.
#[cfg(not(target_feature = "avx512bw"))]
compile_error!("the eight-lane kernels need avx512bw, which every CPU with avx512f and vpclmulqdq has");

/// Eight elements; register `k` is coefficient `k` of lanes `0..8`.
#[derive(Clone, Copy, Debug)]
#[repr(C, align(64))]
pub struct F192x8([__m512i; 3]);

// SAFETY: three `__m512i`, plain data with no padding.
unsafe impl crate::Plain for F192x8 {}

/// The sum over lanes of unreduced products, as four 128-bit partials per coefficient.
#[derive(Clone, Copy, Debug)]
pub struct Sum8([__m512i; 3]);

/// Eight `K` elements in one register.
#[derive(Clone, Copy, Debug)]
#[repr(transparent)]
pub struct F64x8(__m512i);

// SAFETY: `repr(transparent)` over a vector, which has no invalid bit pattern.
unsafe impl crate::Plain for F64x8 {}

/// Unreduced products of eight elements, lane by lane: block `j` of `even[k]` is the 128-bit coefficient `k` of lane
/// `2j`, and of `odd[k]` of lane `2j + 1`.
#[derive(Clone, Copy, Debug)]
pub struct Acc8 {
    even: [__m512i; 3],
    odd: [__m512i; 3],
}

/// Per-lane unreduced sums of mixed products `c · k`, `c ∈ E` and `k ∈ K`.
#[derive(Clone, Copy, Debug)]
pub struct Mixed8 {
    even: [__m512i; 3],
    odd: [__m512i; 3],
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
const LOW_HALVES: [i64; 8] = [0, 1, 2, 3, 8, 9, 10, 11];
const HIGH_HALVES: [i64; 8] = [4, 5, 6, 7, 12, 13, 14, 15];

/// Qword `i` of the result is `c[idx[i]]` where `mask` has bit `i`, else `src[i]`.
#[inline(always)]
fn select_masked(src: __m512i, mask: u8, idx: [i64; 8], c: __m512i) -> __m512i {
    // SAFETY: the module's cfg enables avx512f.
    unsafe { _mm512_mask_permutexvar_epi64(src, mask, vector(idx), c) }
}

/// The permutes of an eight-element block between its 24 interleaved qwords and the
/// three coefficient registers. Qword `q` of the block is coefficient `q % 3` of
/// element `q / 3`.
const fn aos_to_planes(k: usize) -> ([i64; 8], u8, [i64; 8]) {
    let (mut pair, mut mask, mut third) = ([0i64; 8], 0u8, [0i64; 8]);
    let mut e = 0;
    while e < 8 {
        let q = 3 * e + k;
        if q < 16 {
            pair[e] = q as i64;
        } else {
            mask |= 1 << e;
            third[e] = (q - 16) as i64;
        }
        e += 1;
    }
    (pair, mask, third)
}

const fn planes_to_aos(o: usize) -> ([i64; 8], u8, [i64; 8]) {
    let (mut pair, mut mask, mut third) = ([0i64; 8], 0u8, [0i64; 8]);
    let mut i = 0;
    while i < 8 {
        let q = 8 * o + i;
        let (e, k) = (q / 3, q % 3);
        if k < 2 {
            pair[i] = (e + 8 * k) as i64;
        } else {
            mask |= 1 << i;
            third[i] = e as i64;
        }
        i += 1;
    }
    (pair, mask, third)
}

const LOAD: [([i64; 8], u8, [i64; 8]); 3] = [aos_to_planes(0), aos_to_planes(1), aos_to_planes(2)];
const STORE: [([i64; 8], u8, [i64; 8]); 3] = [planes_to_aos(0), planes_to_aos(1), planes_to_aos(2)];

impl F192x8 {
    #[inline(always)]
    pub fn splat(e: F192) -> Self {
        // SAFETY: the module's cfg enables avx512f.
        unsafe {
            Self([
                _mm512_set1_epi64(e.c0 as i64),
                _mm512_set1_epi64(e.c1 as i64),
                _mm512_set1_epi64(e.c2 as i64),
            ])
        }
    }

    /// Eight consecutive elements, under `f192x8`'s name.
    #[inline(always)]
    pub fn from_array(src: &[F192; 8]) -> Self {
        Self::load(src)
    }

    /// Eight consecutive elements.
    #[inline(always)]
    pub fn load(src: &[F192; 8]) -> Self {
        let q = src.as_ptr().cast::<u64>();
        // SAFETY: the block is 24 qwords.
        let v = unsafe { [load_u64x8(q), load_u64x8(q.add(8)), load_u64x8(q.add(16))] };
        Self(std::array::from_fn(|k| {
            let (pair, mask, third) = LOAD[k];
            select_masked(select(v[0], pair, v[1]), mask, third, v[2])
        }))
    }

    /// The lanes as eight consecutive elements.
    #[inline(always)]
    pub fn store(self, dst: &mut [F192; 8]) {
        // SAFETY: the block is 24 writable qwords.
        unsafe { self.store_raw(dst.as_mut_ptr().cast()) }
    }

    /// [`store`](Self::store) into memory not yet written.
    #[inline(always)]
    pub fn write(self, dst: &mut [MaybeUninit<F192>; 8]) {
        // SAFETY: the block is 24 writable qwords.
        unsafe { self.store_raw(dst.as_mut_ptr().cast()) }
    }

    /// # Safety
    ///
    /// `q` is valid for 24 qword writes.
    #[inline(always)]
    unsafe fn store_raw(self, q: *mut u64) {
        for (o, &(pair, mask, third)) in STORE.iter().enumerate() {
            let v = select_masked(select(self.0[0], pair, self.0[1]), mask, third, self.0[2]);
            // SAFETY: by the caller's contract.
            unsafe { _mm512_storeu_si512(q.add(8 * o).cast(), v) };
        }
    }

    pub fn to_array(self) -> [F192; 8] {
        let mut out = [F192::ZERO; 8];
        self.store(&mut out);
        out
    }

    /// Eight runs of eight consecutive elements, transposed: `out[j]` lane `p` is `src[8p + j]`.
    #[inline(always)]
    pub fn load_runs(src: &[F192; 64]) -> [Self; 8] {
        let q = src.as_ptr().cast::<u64>();
        // Block `b` of run `p` is its qwords `8b..8b+8`; transposing a block across runs
        // gives every run's qword `8b + i` in one register.
        // SAFETY: the 64 elements are 192 readable qwords.
        let blocks: [[__m512i; 8]; 3] =
            std::array::from_fn(|b| transpose8(std::array::from_fn(|p| unsafe { load_u64x8(q.add(24 * p + 8 * b)) })));
        std::array::from_fn(|j| Self(std::array::from_fn(|k| blocks[(3 * j + k) / 8][(3 * j + k) % 8])))
    }

    /// Eight runs of sixteen consecutive elements, transposed into `dst`: `dst[e]` lane `l` is `src[16l + e]`.
    #[inline(always)]
    pub fn load_blocks(src: &[F192; 128], dst: &mut [Self; 16]) {
        let q = src.as_ptr().cast::<u64>();
        // Qwords `8b..8b+8` of every run, transposed across the runs as in `load_runs`, one octet at a time so that
        // only eight registers are live.
        for b in 0..6 {
            // SAFETY: the 128 elements are 384 readable qwords.
            let words = transpose8(std::array::from_fn(|l| unsafe { load_u64x8(q.add(48 * l + 8 * b)) }));
            for (i, word) in words.into_iter().enumerate() {
                let w = 8 * b + i;
                dst[w / 3].0[w % 3] = word;
            }
        }
    }

    /// Lanes `0..4` of `a` then of `b`, and lanes `4..8` of `a` then of `b`.
    #[inline(always)]
    pub fn low_high(a: Self, b: Self) -> (Self, Self) {
        (
            Self(std::array::from_fn(|k| select(a.0[k], LOW_HALVES, b.0[k]))),
            Self(std::array::from_fn(|k| select(a.0[k], HIGH_HALVES, b.0[k]))),
        )
    }

    /// The product by `y`: a permutation of the coefficients and one sum, as `y^3 = y + 1`.
    #[inline(always)]
    pub fn mul_y(self) -> Self {
        let [c0, c1, c2] = self.0;
        Self([c2, xor(c0, c2), c1])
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
    pub fn store_interleaved(a: Self, b: Self, dst: &mut [MaybeUninit<F192>; 16]) {
        let (halves, _) = dst.as_chunks_mut::<8>();
        Self(std::array::from_fn(|k| select(a.0[k], LO, b.0[k]))).write(&mut halves[0]);
        Self(std::array::from_fn(|k| select(a.0[k], HI, b.0[k]))).write(&mut halves[1]);
    }

    /// The lane-wise products, unreduced.
    #[inline(always)]
    pub fn mul_unreduced(self, b: Self) -> Acc8 {
        let (even, odd) = ::field::x8::e8_mul_unreduced(self.0, b.0);
        Acc8 { even, odd }
    }

    /// The lane-wise products by `k`, unreduced.
    #[inline(always)]
    pub fn mul_base_unreduced(self, k: F64x8) -> Acc8 {
        let (even, odd) = ::field::x8::mixed8_mul(self.0, k.0);
        Acc8 { even, odd }
    }

    /// The lane-wise products, summed over the lanes and left unreduced.
    #[inline(always)]
    pub fn mul_sum(self, b: Self) -> Sum8 {
        Sum8(::field::x8::e8_mul_sum(self.0, b.0))
    }
}

impl Add for F192x8 {
    type Output = Self;
    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        Self(std::array::from_fn(|k| xor(self.0[k], rhs.0[k])))
    }
}

impl AddAssign for F192x8 {
    #[inline(always)]
    fn add_assign(&mut self, rhs: Self) {
        *self = *self + rhs;
    }
}

/// The embedding of the base field.
impl From<F64x8> for F192x8 {
    #[inline(always)]
    fn from(k: F64x8) -> Self {
        let zero = crate::simd::from_words([0; 8]);
        Self([k.0, zero, zero])
    }
}

impl Mul for F192x8 {
    type Output = Self;
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        Self(::field::x8::e8_mul(self.0, rhs.0))
    }
}

impl Sum8 {
    // SAFETY: an all-zero bit pattern is a valid `__m512i`.
    pub const ZERO: Self = Self(unsafe { std::mem::zeroed() });

    /// The lane sum, reduced.
    #[inline]
    pub fn reduce(self) -> F192 {
        let e = ::field::x8::sum8_reduce(self.0);
        F192::new(e.c0, e.c1, e.c2)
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
    /// Eight consecutive elements, under `f192x8`'s name.
    #[inline(always)]
    pub fn from_array(k: &[F64; 8]) -> Self {
        Self::load(k)
    }

    #[inline(always)]
    pub fn new(k: [F64; 8]) -> Self {
        Self::load(&k)
    }

    #[inline(always)]
    pub fn load(k: &[F64; 8]) -> Self {
        // SAFETY: `k` is eight qwords.
        Self(unsafe { load_u64x8(k.as_ptr().cast()) })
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

impl Acc8 {
    /// No product.
    pub const ZERO: Self = Self {
        even: [crate::simd::from_words([0; 8]); 3],
        odd: [crate::simd::from_words([0; 8]); 3],
    };

    /// The sum of the eight lanes, reduced.
    #[inline]
    pub fn reduce(self) -> F192 {
        let e = ::field::x8::sum8_reduce(std::array::from_fn(|k| xor(self.even[k], self.odd[k])));
        F192::new(e.c0, e.c1, e.c2)
    }

    /// Every lane reduced on its own.
    #[inline(always)]
    pub fn reduce_lanes(self) -> F192x8 {
        F192x8(::field::x8::mixed8_reduce(self.even, self.odd))
    }
}

impl From<F192Unreduced> for Acc8 {
    /// One scalar product, in lane 0.
    #[inline]
    fn from(u: F192Unreduced) -> Self {
        let lane = |[lo, hi]: [u64; 2]| crate::simd::from_words([lo, hi, 0, 0, 0, 0, 0, 0]);
        let [c0, c1, c2] = u.coeffs();
        Self {
            even: [lane(c0), lane(c1), lane(c2)],
            odd: Self::ZERO.odd,
        }
    }
}

impl BitXorAssign for Acc8 {
    #[inline(always)]
    fn bitxor_assign(&mut self, rhs: Self) {
        for k in 0..3 {
            self.even[k] = xor(self.even[k], rhs.even[k]);
            self.odd[k] = xor(self.odd[k], rhs.odd[k]);
        }
    }
}

impl BitXor for Acc8 {
    type Output = Self;
    #[inline(always)]
    fn bitxor(mut self, rhs: Self) -> Self {
        self ^= rhs;
        self
    }
}

impl Mul for F64x8 {
    type Output = Self;
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        Self(::field::x8::k8_mul(self.0, rhs.0))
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
    pub fn add(&mut self, c: F192x8, k: F64x8) {
        ::field::x8::mixed8_add(&mut self.even, &mut self.odd, c.0, k.0);
    }

    #[inline(always)]
    pub fn reduce(self) -> F192x8 {
        F192x8(::field::x8::mixed8_reduce(self.even, self.odd))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::arb::{f64x8, f192, f192_uniform, f192x8};
    use proptest::array::uniform8;
    use proptest::collection::vec;
    use proptest::prelude::*;

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(2048))]

        #[test]
        fn lane_products_and_sums_match_scalar(a in f192x8(), b in f192x8(), c in f192()) {
            let (va, vb) = (F192x8::load(&a), F192x8::load(&b));
            // Lane-wise sum, product, product by y and broadcast.
            prop_assert_eq!((va + vb).to_array(), std::array::from_fn(|i| a[i] + b[i]));
            let mut sum = va;
            sum += vb;
            prop_assert_eq!(sum.to_array(), std::array::from_fn(|i| a[i] + b[i]));
            prop_assert_eq!((va * vb).to_array(), std::array::from_fn(|i| a[i] * b[i]));
            prop_assert_eq!(va.mul_y().to_array(), a.map(|x| x * F192::Y));
            prop_assert_eq!(F192x8::splat(c).to_array(), [c; 8]);
            // The lane sum of the products, reduced once, and the sum of two such sums.
            let dot = |x: &[F192; 8], y: &[F192; 8]| (0..8).map(|i| x[i] * y[i]).sum::<F192>();
            prop_assert_eq!(va.mul_sum(vb).reduce(), dot(&a, &b));
            let vc = F192x8::splat(c);
            let mut acc = Sum8::ZERO;
            acc ^= va.mul_sum(vb);
            prop_assert_eq!((acc ^ vc.mul_sum(va)).reduce(), dot(&a, &b) + dot(&[c; 8], &a));
        }

        #[test]
        fn mixed_products_match_scalar(c in f192(), a in f192x8(), k in f64x8(), l in f64x8()) {
            // K lanes: the product and the broadcast.
            let (vk, vl) = (F64x8::new(k), F64x8::load(&l));
            prop_assert_eq!(vk.to_array(), k);
            prop_assert_eq!((vk * vl).to_array(), std::array::from_fn(|i| k[i] * l[i]));
            prop_assert_eq!((vk * F64x8::splat(l[0])).to_array(), k.map(|k| k * l[0]));
            // Three mixed products per lane, by a broadcast and by lanes, summed before the one reduction.
            let mut acc = Mixed8::default();
            acc.add(F192x8::splat(c), vk);
            acc.add(F192x8::splat(a[1]), vk * vl);
            acc.add(F192x8::load(&a), vl);
            let want = std::array::from_fn(|i| c.mul_base(k[i]) + a[1].mul_base(k[i] * l[i]) + a[i].mul_base(l[i]));
            prop_assert_eq!(acc.reduce().to_array(), want);
        }

        #[test]
        fn loads_stores_and_lane_selections_place_every_lane(
            a in uniform8(f192_uniform()),
            b in uniform8(f192_uniform()),
        ) {
            let (va, vb) = (F192x8::load(&a), F192x8::load(&b));
            // Load, then store, write and the array view, round trip.
            prop_assert_eq!(va.to_array(), a);
            prop_assert_eq!(F192x8::from_array(&a).to_array(), a);
            let mut stored = [F192::ZERO; 8];
            va.store(&mut stored);
            prop_assert_eq!(stored, a);
            let mut written = [MaybeUninit::uninit(); 8];
            va.write(&mut written);
            // SAFETY: `write` writes all eight.
            prop_assert_eq!(unsafe { written.assume_init_ref() }, &a);
            // Even then odd lanes of the concatenation a ++ b, and the interleaved store that undoes it.
            let both: Vec<F192> = a.iter().chain(&b).copied().collect();
            let (even, odd) = F192x8::even_odd(va, vb);
            prop_assert_eq!(even.to_array(), std::array::from_fn(|i| both[2 * i]));
            prop_assert_eq!(odd.to_array(), std::array::from_fn(|i| both[2 * i + 1]));
            let mut interleaved = [MaybeUninit::uninit(); 16];
            F192x8::store_interleaved(even, odd, &mut interleaved);
            // SAFETY: `store_interleaved` writes all sixteen.
            prop_assert_eq!(unsafe { interleaved.assume_init_ref() }, &both);
            // Lanes 0..4 of a then of b, and lanes 4..8 of a then of b.
            let (low, high) = F192x8::low_high(va, vb);
            let half = |h: usize| std::array::from_fn(|i| if i < 4 { a[4 * h + i] } else { b[4 * h + i - 4] });
            prop_assert_eq!((low.to_array(), high.to_array()), (half(0), half(1)));
        }
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(256))]

        #[test]
        fn run_and_block_loads_transpose(src in vec(f192_uniform(), 128)) {
            // Eight runs of eight: register j, lane p holds element 8p + j.
            let runs: &[F192; 64] = src[..64].try_into().unwrap();
            for (j, run) in F192x8::load_runs(runs).iter().enumerate() {
                prop_assert_eq!(run.to_array(), std::array::from_fn(|p| runs[8 * p + j]));
            }
            // Eight runs of sixteen: register e, lane l holds element 16l + e.
            let src: &[F192; 128] = src.as_slice().try_into().unwrap();
            let mut blocks = [F192x8::splat(F192::ZERO); 16];
            F192x8::load_blocks(src, &mut blocks);
            for (e, lanes) in blocks.iter().enumerate() {
                prop_assert_eq!(lanes.to_array(), std::array::from_fn(|l| src[16 * l + e]));
            }
        }
    }
}

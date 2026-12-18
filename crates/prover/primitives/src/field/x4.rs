//! Four lanes of products in YMM registers, for a machine with VPCLMULQDQ but no AVX-512: the
//! 256-bit counterpart of the AVX-512 `x8`'s `F64x8`, `F192x8` and `Mixed8` for the leaf builder,
//! and the halves of the eight-lane `f192x8` types.

use core::arch::x86_64::*;
use core::mem::MaybeUninit;
use core::ops::{Add, BitXor, BitXorAssign, Mul};

use super::gf2_64::F64;
use super::gf2_64x3::x86_64::{fold, reduce_halves256 as reduce_halves};
use super::gf2_64x3::{F192, F192Unreduced};

/// Four `K` elements in one register.
#[derive(Clone, Copy, Debug)]
#[repr(transparent)]
pub struct F64x4(__m256i);

/// Four `E` elements; register `k` is coefficient `k` of lanes `0..4`.
#[derive(Clone, Copy, Debug)]
#[repr(transparent)]
pub struct F192x4(pub(super) [__m256i; 3]);

/// Per-lane unreduced sums of products, the even lanes' 128-bit partials apart from the odd ones'.
#[derive(Clone, Copy, Debug)]
pub struct Mixed4 {
    even: [__m256i; 3],
    odd: [__m256i; 3],
}

/// The sum over lanes of unreduced products, y-folded: per coefficient, two 128-bit partials.
#[derive(Clone, Copy, Debug)]
pub struct Sum4([__m256i; 3]);

#[inline(always)]
fn xor(a: __m256i, b: __m256i) -> __m256i {
    // SAFETY: the module's cfg enables avx2.
    unsafe { _mm256_xor_si256(a, b) }
}

/// The products of the even lanes (`I = 0x00`) or the odd ones (`I = 0x11`) of two registers.
#[inline(always)]
fn clmul<const I: i32>(a: __m256i, b: __m256i) -> __m256i {
    // SAFETY: the module's cfg enables vpclmulqdq.
    unsafe { _mm256_clmulepi64_epi128::<I>(a, b) }
}

/// The y-folded Karatsuba product, its three coefficient products taken by `product`.
#[inline(always)]
fn karatsuba(a: [__m256i; 3], b: [__m256i; 3], product: impl Fn(__m256i, __m256i) -> __m256i) -> [__m256i; 3] {
    let sum = |i: usize, j: usize| product(xor(a[i], a[j]), xor(b[i], b[j]));
    let (m0, m1, m2) = (product(a[0], b[0]), product(a[1], b[1]), product(a[2], b[2]));
    fold(m0, m1, m2, sum(0, 1), sum(0, 2), sum(1, 2), xor)
}

/// The sum of the lanes of a coefficient pair, reduced once.
#[inline(always)]
fn reduce_lanes(c: [__m256i; 3]) -> F192 {
    // SAFETY: the module's cfg enables avx2, and a vector and two qwords hold the same bits.
    let coeffs = c.map(|v| unsafe {
        std::mem::transmute::<__m128i, [u64; 2]>(_mm_xor_si128(
            _mm256_castsi256_si128(v),
            _mm256_extracti128_si256::<1>(v),
        ))
    });
    F192Unreduced::from_coeffs(coeffs).reduce()
}

impl F64x4 {
    #[inline(always)]
    pub fn new(k: [F64; 4]) -> Self {
        Self::load(&k)
    }

    #[inline(always)]
    pub fn load(k: &[F64; 4]) -> Self {
        // SAFETY: the module's cfg enables avx2; the array is four qwords.
        Self(unsafe { _mm256_loadu_si256(k.as_ptr().cast()) })
    }

    #[inline(always)]
    pub fn splat(k: F64) -> Self {
        // SAFETY: the module's cfg enables avx2.
        Self(unsafe { _mm256_set1_epi64x(k.0 as i64) })
    }

    pub fn to_array(self) -> [F64; 4] {
        // SAFETY: both are 32 bytes.
        unsafe { std::mem::transmute(self.0) }
    }
}

impl Add for F64x4 {
    type Output = Self;
    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        Self(xor(self.0, rhs.0))
    }
}

impl Mul for F64x4 {
    type Output = Self;
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        // SAFETY: the module's cfg enables avx2 and vpclmulqdq.
        Self(unsafe {
            reduce_halves(
                _mm256_clmulepi64_epi128::<0x00>(self.0, rhs.0),
                _mm256_clmulepi64_epi128::<0x11>(self.0, rhs.0),
            )
        })
    }
}

impl F192x4 {
    #[inline(always)]
    pub fn splat(e: F192) -> Self {
        // SAFETY: the module's cfg enables avx2.
        unsafe {
            Self([
                _mm256_set1_epi64x(e.c0 as i64),
                _mm256_set1_epi64x(e.c1 as i64),
                _mm256_set1_epi64x(e.c2 as i64),
            ])
        }
    }

    /// Four consecutive elements.
    #[inline(always)]
    pub fn load(e: &[F192; 4]) -> Self {
        let plane = |c: fn(&F192) -> u64| {
            // SAFETY: the module's cfg enables avx2.
            unsafe { _mm256_set_epi64x(c(&e[3]) as i64, c(&e[2]) as i64, c(&e[1]) as i64, c(&e[0]) as i64) }
        };
        Self([plane(|e| e.c0), plane(|e| e.c1), plane(|e| e.c2)])
    }

    /// The lanes as four consecutive elements.
    #[inline(always)]
    pub fn store(self, dst: &mut [F192; 4]) {
        // SAFETY: both are 32 bytes.
        let [c0, c1, c2] = self.0.map(|v| unsafe { std::mem::transmute::<__m256i, [u64; 4]>(v) });
        *dst = std::array::from_fn(|i| F192::new(c0[i], c1[i], c2[i]));
    }

    /// [`store`](Self::store) into memory not yet written.
    #[inline(always)]
    pub fn write(self, dst: &mut [MaybeUninit<F192>; 4]) {
        // SAFETY: both are 32 bytes.
        let [c0, c1, c2] = self.0.map(|v| unsafe { std::mem::transmute::<__m256i, [u64; 4]>(v) });
        *dst = std::array::from_fn(|i| MaybeUninit::new(F192::new(c0[i], c1[i], c2[i])));
    }

    pub fn to_array(self) -> [F192; 4] {
        let mut out = [F192::ZERO; 4];
        self.store(&mut out);
        out
    }
}

impl F192x4 {
    /// The four lane-wise products, unreduced.
    #[inline(always)]
    pub fn mul_unreduced(self, rhs: Self) -> Mixed4 {
        Mixed4 {
            even: karatsuba(self.0, rhs.0, clmul::<0x00>),
            odd: karatsuba(self.0, rhs.0, clmul::<0x11>),
        }
    }

    /// The lane-wise products, summed over the lanes and left unreduced. Karatsuba's products are summed
    /// before their one fold.
    #[inline(always)]
    pub fn mul_sum(self, rhs: Self) -> Sum4 {
        Sum4(karatsuba(self.0, rhs.0, |x, y| {
            xor(clmul::<0x00>(x, y), clmul::<0x11>(x, y))
        }))
    }
}

impl Mul for F192x4 {
    type Output = Self;
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        self.mul_unreduced(rhs).reduce()
    }
}

impl Sum4 {
    // SAFETY: an all-zero bit pattern is a valid `__m256i`.
    pub const ZERO: Self = Self(unsafe { std::mem::zeroed() });

    /// The lane sum, reduced.
    #[inline]
    pub fn reduce(self) -> F192 {
        reduce_lanes(self.0)
    }
}

impl BitXorAssign for Sum4 {
    #[inline(always)]
    fn bitxor_assign(&mut self, rhs: Self) {
        self.0 = std::array::from_fn(|k| xor(self.0[k], rhs.0[k]));
    }
}

impl BitXor for Sum4 {
    type Output = Self;
    #[inline(always)]
    fn bitxor(mut self, rhs: Self) -> Self {
        self ^= rhs;
        self
    }
}

/// The embedding of the base field.
impl From<F64x4> for F192x4 {
    #[inline(always)]
    fn from(k: F64x4) -> Self {
        // SAFETY: the module's cfg enables avx2.
        let zero = unsafe { _mm256_setzero_si256() };
        Self([k.0, zero, zero])
    }
}

impl Add for F192x4 {
    type Output = Self;
    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        Self(std::array::from_fn(|k| xor(self.0[k], rhs.0[k])))
    }
}

impl Mixed4 {
    // SAFETY: an all-zero bit pattern is a valid `__m256i`.
    pub const ZERO: Self = Self {
        even: unsafe { std::mem::zeroed() },
        odd: unsafe { std::mem::zeroed() },
    };

    /// Add `c[i] · k[i]` to lane `i`.
    #[inline(always)]
    pub fn add(&mut self, c: F192x4, k: F64x4) {
        for i in 0..3 {
            // SAFETY: the module's cfg enables avx2 and vpclmulqdq.
            unsafe {
                self.even[i] = xor(self.even[i], _mm256_clmulepi64_epi128::<0x00>(c.0[i], k.0));
                self.odd[i] = xor(self.odd[i], _mm256_clmulepi64_epi128::<0x11>(c.0[i], k.0));
            }
        }
    }

    /// The sum of the four lanes, reduced once.
    #[inline]
    pub fn sum(self) -> F192 {
        reduce_lanes(std::array::from_fn(|i| xor(self.even[i], self.odd[i])))
    }

    #[inline(always)]
    pub fn reduce(self) -> F192x4 {
        // SAFETY: the module's cfg enables avx2.
        F192x4(std::array::from_fn(|i| unsafe {
            reduce_halves(self.even[i], self.odd[i])
        }))
    }
}

impl BitXorAssign for Mixed4 {
    #[inline(always)]
    fn bitxor_assign(&mut self, rhs: Self) {
        for i in 0..3 {
            self.even[i] = xor(self.even[i], rhs.even[i]);
            self.odd[i] = xor(self.odd[i], rhs.odd[i]);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::arb::{f64, f192, f192_uniform, f192x4};
    use proptest::array::uniform4;
    use proptest::prelude::*;

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(2048))]

        #[test]
        fn mixed_products_match_scalar(
            c in f192(),
            d in f192(),
            a in f192x4(),
            k in uniform4(f64()),
            l in uniform4(f64()),
        ) {
            // K lanes: the product, the broadcast and the embedding.
            let (vk, vl) = (F64x4::new(k), F64x4::load(&l));
            prop_assert_eq!(vk.to_array(), k);
            prop_assert_eq!((vk * vl).to_array(), std::array::from_fn(|i| k[i] * l[i]));
            prop_assert_eq!((vk * F64x4::splat(l[0])).to_array(), k.map(|k| k * l[0]));
            prop_assert_eq!(F192x4::from(vk).to_array(), k.map(F192::from));
            // Three mixed products per lane, by broadcasts and by lanes, summed before the one reduction.
            let mut acc = Mixed4::ZERO;
            acc.add(F192x4::splat(c), vk);
            acc.add(F192x4::splat(d), vk * vl);
            acc.add(F192x4::load(&a), vl);
            let want: [F192; 4] =
                std::array::from_fn(|i| c.mul_base(k[i]) + d.mul_base(k[i] * l[i]) + a[i].mul_base(l[i]));
            prop_assert_eq!(acc.reduce().to_array(), want);
            prop_assert_eq!(acc.sum(), want.into_iter().sum::<F192>());
        }

        #[test]
        fn lane_products_and_sums_match_scalar(a in f192x4(), b in f192x4(), c in f192()) {
            let (va, vb) = (F192x4::load(&a), F192x4::load(&b));
            // Lane-wise sum, product and broadcast.
            prop_assert_eq!((va + vb).to_array(), std::array::from_fn(|i| a[i] + b[i]));
            prop_assert_eq!((va * vb).to_array(), std::array::from_fn(|i| a[i] * b[i]));
            prop_assert_eq!(va.mul_unreduced(vb).reduce().to_array(), std::array::from_fn(|i| a[i] * b[i]));
            prop_assert_eq!(F192x4::splat(c).to_array(), [c; 4]);
            // Unreduced products XOR lane by lane: a*b + b*a cancels, leaving a*a.
            let mut acc = va.mul_unreduced(vb);
            acc ^= vb.mul_unreduced(va);
            acc ^= va.mul_unreduced(va);
            prop_assert_eq!(acc.sum(), (0..4).map(|i| a[i] * a[i]).sum::<F192>());
            // The lane sum of the products, reduced once, and the sum of two such sums.
            let dot = (0..4).map(|i| a[i] * b[i]).sum::<F192>();
            prop_assert_eq!(va.mul_sum(vb).reduce(), dot);
            let mut sum = Sum4::ZERO;
            sum ^= va.mul_sum(vb);
            prop_assert_eq!((sum ^ vb.mul_sum(va)).reduce(), F192::ZERO);
        }

        #[test]
        fn loads_and_stores_place_every_lane(a in uniform4(f192_uniform())) {
            let va = F192x4::load(&a);
            prop_assert_eq!(va.to_array(), a);
            let mut stored = [F192::ZERO; 4];
            va.store(&mut stored);
            prop_assert_eq!(stored, a);
            let mut written = [MaybeUninit::uninit(); 4];
            va.write(&mut written);
            // SAFETY: `write` writes all four.
            prop_assert_eq!(unsafe { written.assume_init_ref() }, &a);
        }
    }
}

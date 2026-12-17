//! The fields of leanVM: `K = GF(2)[x]/(x^64 + x^4 + x^3 + x + 1)` and `E = K[y]/(y^3 + y + 1)`.
//!
//! On x86-64 with AVX and PCLMULQDQ, each product is an assembly fragment of `asm/x86_64`.
//!
//! With AVX-512F, AVX-512BW and VPCLMULQDQ, so are eight products at once (`x8`).
//!
//! `formal/Proofs/field_asm` proves each fragment computes the product of `formal/Spec/Field.lean`.
//!
//! On AArch64 with AES, each product is an assembly fragment of `asm/aarch64`.
//!
//! Elsewhere, the same products run on plain integers.

#![no_std]

use core::iter::{Product, Sum};
use core::ops::{Add, AddAssign, Mul, MulAssign};

#[cfg_attr(
    all(
        any(
            all(target_arch = "x86_64", target_feature = "avx", target_feature = "pclmulqdq"),
            all(target_arch = "aarch64", target_feature = "aes"),
        ),
        not(test)
    ),
    expect(dead_code, reason = "the assembly replaces its products; the tests compare them")
)]
mod portable;

pub use portable::{clmul, reduce};

#[cfg(all(target_arch = "x86_64", target_feature = "avx", target_feature = "pclmulqdq"))]
mod x86_64;

#[cfg(all(target_arch = "x86_64", target_feature = "avx", target_feature = "pclmulqdq"))]
use x86_64 as arch;

#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx512f",
    target_feature = "avx512bw",
    target_feature = "vpclmulqdq"
))]
pub mod x8;

#[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
mod aarch64;

#[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
use aarch64 as arch;

#[cfg(not(any(
    all(target_arch = "x86_64", target_feature = "avx", target_feature = "pclmulqdq"),
    all(target_arch = "aarch64", target_feature = "aes"),
)))]
use portable as arch;

/// `GF(2)[x]/(x^64 + x^4 + x^3 + x + 1)`, bit `i` the coefficient of `x^i`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct K(pub u64);

impl K {
    /// The additive identity.
    pub const ZERO: Self = Self(0);

    /// The multiplicative identity.
    pub const ONE: Self = Self(1);

    /// Its transport image: one 64-bit little-endian word.
    pub fn to_bytes(self) -> [u8; 8] {
        self.0.to_le_bytes()
    }

    /// `self * self`.
    #[inline]
    pub fn square(self) -> Self {
        arch::k_square(self)
    }

    /// `self^(2^64 - 2)` by Itoh-Tsujii, each `t_k = self^(2^k - 1)`; zero maps to zero.
    ///
    /// The chain 1, 2, 3, 6, 12, 24, 48, 60, 63 spends 63 squarings and 8 products.
    ///
    /// The runs of 6, 12 and 24 squarings are one nibble-table map each.
    pub fn inv(self) -> Self {
        let sq = |mut v: Self, n: u32| {
            for _ in 0..n {
                v = v.square();
            }
            v
        };
        let [sq6, sq12, sq24] = &SQUARINGS;
        let t1 = self;
        let t2 = sq(t1, 1) * t1;
        let t3 = sq(t2, 1) * t1;
        let t6 = sq(t3, 3) * t3;
        let t12 = linear(t6, sq6) * t6;
        let t24 = linear(t12, sq12) * t12;
        let t48 = linear(t24, sq24) * t24;
        let t60 = linear(t48, sq12) * t12;
        let t63 = sq(t60, 3) * t3;
        sq(t63, 1)
    }
}

/// `v^(2^k)` for `k` = 6, 12, 24, a GF(2)-linear map: entry `[p][n]` is the image of nibble value `n` at nibble `p`.
static SQUARINGS: [[[u64; 16]; 16]; 3] = [squarings(6), squarings(12), squarings(24)];

/// The table of `v -> v^(2^k)`.
const fn squarings(k: u32) -> [[u64; 16]; 16] {
    let mut basis = [0u64; 64];
    let mut i = 0;
    while i < 64 {
        let mut v = 1u64 << i;
        let mut s = 0;
        while s < k {
            v = reduce(clmul(v, v));
            s += 1;
        }
        basis[i] = v;
        i += 1;
    }
    let mut table = [[0u64; 16]; 16];
    let mut p = 0;
    while p < 16 {
        let mut n = 1;
        while n < 16 {
            let mut b = 0;
            while b < 4 {
                if (n >> b) & 1 != 0 {
                    table[p][n] ^= basis[4 * p + b];
                }
                b += 1;
            }
            n += 1;
        }
        p += 1;
    }
    table
}

/// The linear map `table` holds, applied to `v`: one lookup per nibble.
///
/// The hidden length keeps bounds checks that stop the lookups becoming AVX-512 gathers, which lose to scalar loads.
#[inline]
fn linear(v: K, table: &[[u64; 16]; 16]) -> K {
    let flat: &[u64] = core::hint::black_box(table.as_flattened());
    let mut acc = [0u64; 2];
    for p in 0..16 {
        acc[p & 1] ^= flat[16 * p + ((v.0 >> (4 * p)) & 15) as usize];
    }
    K(acc[0] ^ acc[1])
}

impl Add for K {
    type Output = Self;

    #[expect(clippy::suspicious_arithmetic_impl, reason = "addition in characteristic 2 is XOR")]
    #[inline]
    fn add(self, rhs: Self) -> Self {
        Self(self.0 ^ rhs.0)
    }
}

impl Mul for K {
    type Output = Self;

    #[inline]
    fn mul(self, rhs: Self) -> Self {
        arch::k_mul(self, rhs)
    }
}

/// `K[y]/(y^3 + y + 1)`: `c0 + c1 y + c2 y^2`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct E {
    /// The coefficient of `1`.
    pub c0: u64,

    /// The coefficient of `y`.
    pub c1: u64,

    /// The coefficient of `y^2`.
    pub c2: u64,
}

impl E {
    /// The additive identity.
    pub const ZERO: Self = Self::new(0, 0, 0);

    /// The multiplicative identity.
    pub const ONE: Self = Self::new(1, 0, 0);

    /// The generator `g = x` of `K^*`, of order `2^64 - 1` (§sec:vm).
    pub const GEN: Self = Self::new(2, 0, 0);

    /// `c0 + c1 y + c2 y^2`.
    pub const fn new(c0: u64, c1: u64, c2: u64) -> Self {
        Self { c0, c1, c2 }
    }

    /// Its transport image: its three words, `c0` first.
    pub fn to_bytes(self) -> [u8; 24] {
        let mut bytes = [0; 24];
        for (chunk, limb) in bytes.as_chunks_mut::<8>().0.iter_mut().zip([self.c0, self.c1, self.c2]) {
            *chunk = limb.to_le_bytes();
        }
        bytes
    }

    /// `self * self`.
    #[inline]
    pub fn square(self) -> Self {
        arch::e_square(self)
    }

    /// `self^(2^64)`: `K` is fixed, and `y` maps to `y^2`.
    const fn frobenius(self) -> Self {
        Self::new(self.c0, self.c2, self.c1 ^ self.c2)
    }

    /// `self^exponent`, by square and multiply.
    pub fn pow(self, exponent: u64) -> Self {
        let (mut base, mut out, mut n) = (self, Self::ONE, exponent);
        while n != 0 {
            if n & 1 == 1 {
                out *= base;
            }
            base = base.square();
            n >>= 1;
        }
        out
    }

    /// `self^(2^192 - 2)` through the norm to `K`; zero maps to zero.
    ///
    /// With `m` the product of the two other conjugates, `self * m` lies in `K`.
    pub fn inv(self) -> Self {
        let conjugate = self.frobenius();
        let m = conjugate * conjugate.frobenius();
        let norm = self * m;
        m * K(norm.c0).inv()
    }
}

impl From<K> for E {
    #[inline]
    fn from(value: K) -> Self {
        Self::new(value.0, 0, 0)
    }
}

impl Add for E {
    type Output = Self;

    #[inline]
    fn add(self, rhs: Self) -> Self {
        Self::new(self.c0 ^ rhs.c0, self.c1 ^ rhs.c1, self.c2 ^ rhs.c2)
    }
}

impl AddAssign for E {
    #[inline]
    fn add_assign(&mut self, rhs: Self) {
        *self = *self + rhs;
    }
}

impl Mul for E {
    type Output = Self;

    #[inline]
    fn mul(self, rhs: Self) -> Self {
        arch::e_mul(self, rhs)
    }
}

impl Mul<K> for E {
    type Output = Self;

    #[inline]
    fn mul(self, rhs: K) -> Self {
        arch::e_mul_k(self, rhs)
    }
}

impl MulAssign for E {
    #[inline]
    fn mul_assign(&mut self, rhs: Self) {
        *self = *self * rhs;
    }
}

impl Sum for E {
    fn sum<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self::ZERO, Add::add)
    }
}

impl<'a> Sum<&'a E> for E {
    fn sum<I: Iterator<Item = &'a E>>(iter: I) -> Self {
        iter.copied().sum()
    }
}

impl<'a> Product<&'a E> for E {
    fn product<I: Iterator<Item = &'a E>>(iter: I) -> Self {
        iter.fold(Self::ONE, |acc, &x| acc * x)
    }
}

#[cfg(test)]
mod tests;

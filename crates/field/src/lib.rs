//! The fields of leanVM: `K = GF(2)[x]/(x^64 + x^4 + x^3 + x + 1)` and `E = K[y]/(y^3 + y + 1)`.
//!
//! On x86-64 with AVX and PCLMULQDQ, each product, reduction and inverse is an assembly fragment of `asm/x86_64`.
//!
//! With AVX-512F, AVX-512BW and VPCLMULQDQ, so are eight products at once and the mixed inner product (`x8`).
//!
//! With AVX2 and VPCLMULQDQ, so are four products at once, two `E` products and the mixed inner product (`x4`).
//!
//! `formal/Proofs/field_asm` proves each fragment computes what `formal/Spec/Field.lean` defines.
//!
//! On AArch64 with AES, each product, reduction and inverse is an assembly fragment of `asm/aarch64`.
//!
//! Elsewhere, the same operations run on plain integers.

#![no_std]

use core::ops::{Add, Mul};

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

#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    target_feature = "pclmulqdq",
    target_feature = "vpclmulqdq"
))]
pub mod x4;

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

    /// `self * self`.
    #[inline]
    pub fn square(self) -> Self {
        arch::k_square(self)
    }

    /// `self^(2^64 - 2)`, zero to zero: the addition chain of `formal/Spec/Field.lean`'s `K.inv`.
    ///
    /// Its table loads depend on `self`, so it is not constant time: public values only.
    #[inline]
    pub fn inv(self) -> Self {
        arch::k_inv(self)
    }
}

/// The `K` inverse's three tables, `powers.bin`'s little-endian words: word `16 p + n` of table `j` is
/// `(n x^(4p))^(2^r)`, `r` the `j`th of 7, 15 and 31.
static POWERS: [[u64; 256]; 3] = words(include_bytes!("../powers.bin"));

/// The bytes as three rows of 256 little-endian words.
const fn words(bytes: &[u8; 6144]) -> [[u64; 256]; 3] {
    let mut table = [[0; 256]; 3];
    let mut w = 0;
    while w < 768 {
        let mut word = [0; 8];
        let mut b = 0;
        while b < 8 {
            word[b] = bytes[8 * w + b];
            b += 1;
        }
        table[w / 256][w % 256] = <u64>::from_le_bytes(word);
        w += 1;
    }
    table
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

/// An `E` value before the reductions of `K`: coefficient `k` is a 128-bit carry-less sum, its `[low, high]` words.
pub type Unreduced = [[u64; 2]; 3];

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

    /// `c0 + c1 y + c2 y^2`.
    pub const fn new(c0: u64, c1: u64, c2: u64) -> Self {
        Self { c0, c1, c2 }
    }

    /// `self * self`.
    #[inline]
    pub fn square(self) -> Self {
        arch::e_square(self)
    }

    /// `self * rhs` folded by `y^3 = y + 1`, before the reductions of `K`.
    #[inline]
    pub fn mul_unreduced(self, rhs: Self) -> Unreduced {
        arch::e_mul_unreduced(self, rhs)
    }

    /// `self * k` before the reductions of `K`.
    #[inline]
    pub fn mul_k_unreduced(self, k: K) -> Unreduced {
        arch::e_mul_k_unreduced(self, k)
    }

    /// `u` reduced by `x^64 = x^4 + x^3 + x + 1` in each coefficient.
    #[inline]
    pub fn reduce(u: Unreduced) -> Self {
        arch::e_reduce(u)
    }

    /// `self^(2^192 - 2)`, zero to zero: `formal/Spec/Field.lean`'s `E.inv`, through the norm to `K`.
    ///
    /// Its table loads depend on `self`, so it is not constant time: public values only.
    #[inline]
    pub fn inv(self) -> Self {
        arch::e_inv(self)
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

#[cfg(test)]
mod tests;

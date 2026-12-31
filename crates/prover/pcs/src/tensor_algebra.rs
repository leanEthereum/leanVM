// CREDIT: https://github.com/succinctlabs/flock (flock-core), MIT OR Apache-2.0.
// CREDIT: https://github.com/binius-zk/binius64, Apache-2.0.
// Copyright 2025 The Binius Developers
// Copyright 2025 Irreducible, Inc.
// Modifications copyright 2026 Succinct Labs, Benedikt Bunz, William Wang
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// Port of binius64's `crates/math/src/tensor_algebra.rs` for the 64-bit
// transition: K = F_{2^64} packing, E = GF(2^192) = K[y]/(y^3 + y + 1) opening field.

//! The rectangular `K ⊗ E` tensor-algebra transpose used by ring switching.

use primitives::field::{F64, F192};

use crate::pack::PACKING_WIDTH;

/// The degree of E = GF(2^192) over F_2 (the opening degree e).
pub const DEGREE_E: usize = 192;

/// Rectangular tensor-algebra transpose: `s_hat_v` (64 E-elements, the row
/// view of a `K (x)_F2 E` element) to `s_hat_u` (192 K-elements, the column
/// view).
///
/// ```text
///     bit i of s_hat_u[w]  ==  bit w of s_hat_v[i],   i in 0..64, w in 0..192
/// ```
///
/// `s_hat_u[w] = t_w` in the ring-switching construction.
pub fn transpose_s_hat(s_hat_v: &[F192; PACKING_WIDTH]) -> [F64; DEGREE_E] {
    let mut s_hat_u = [F64::ZERO; DEGREE_E];
    for (i, elem) in s_hat_v.iter().enumerate() {
        // Deposit bit w of elem into bit i of s_hat_u[w]; scan set bits only.
        for (limb, mut bits) in elem.to_limbs().into_iter().enumerate() {
            while bits != 0 {
                s_hat_u[64 * limb + bits.trailing_zeros() as usize].0 |= 1u64 << i;
                bits &= bits - 1;
            }
        }
    }
    s_hat_u
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{Rng, SeedableRng, rngs::StdRng};

    /// Bit w of an E element in the basis `x^i y^j`, `w = 64 j + i` (w in 0..192).
    fn ext_bit(e: F192, w: usize) -> u64 {
        e.to_limbs()[w / 64] >> (w % 64) & 1
    }

    #[test]
    fn rect_transpose_bit_relation() {
        let mut rng = StdRng::seed_from_u64(1);
        let s_hat_v = rng.random();
        let s_hat_u = transpose_s_hat(&s_hat_v);
        for i in 0..PACKING_WIDTH {
            for w in 0..DEGREE_E {
                assert_eq!(
                    (s_hat_u[w].0 >> i) & 1,
                    ext_bit(s_hat_v[i], w),
                    "bit ({i}, {w}) not transposed"
                );
            }
        }
    }
}

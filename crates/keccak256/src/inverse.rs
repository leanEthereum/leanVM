//! The inverse of Keccak-f\[1600\], for the provers of `KECCAK`'s place mode, whose input is the preimage of the state
//! it reads.
//!
//! θ is the one dense step. On the column parities `C`, θ is `C -> P C` in the ring
//! `GF(2)[X, Z] / (X^5 + 1, Z^64 + 1)`, a parity row `x` the coefficient of `X^x` and its bit `z` that of `Z^z`, with
//! `P = 1 + X + X^4 Z`. The ring's units have exponent dividing 960 (residue fields `GF(2)` and `GF(16)`, and
//! `(1 + m)^64 = 1` on the maximal ideals), so `P^-1 = P^959`.

use crate::{PI, RC, RHO, STATE_LANES};

/// Rows of the state, and lanes of a row.
const ROWS: usize = 5;

/// `sum over the set bits z of v of u rotated left by z`: the product of two words in `GF(2)[Z] / (Z^64 + 1)`.
const fn rotations(u: u64, v: u64) -> u64 {
    let mut sum = 0;
    let mut z = 0;
    while z < 64 {
        if v >> z & 1 == 1 {
            sum ^= u.rotate_left(z);
        }
        z += 1;
    }
    sum
}

/// The product of two ring elements, each its five coefficients of `X^x`.
const fn ring_mul(a: [u64; ROWS], b: [u64; ROWS]) -> [u64; ROWS] {
    let mut product = [0; ROWS];
    let mut i = 0;
    while i < ROWS {
        let mut k = 0;
        while k < ROWS {
            product[(i + k) % ROWS] ^= rotations(a[i], b[k]);
            k += 1;
        }
        i += 1;
    }
    product
}

/// `P^959 = P^-1`, by square and multiply.
const THETA_INV: [u64; ROWS] = {
    let p = [1, 1, 0, 0, 1 << 1];
    let mut power = [1, 0, 0, 0, 0];
    let mut bit = 10;
    while bit > 0 {
        bit -= 1;
        power = ring_mul(power, power);
        if 959 >> bit & 1 == 1 {
            power = ring_mul(power, p);
        }
    }
    power
};

/// `rotations(b, THETA_INV[i])` for every byte `b`, so that a word's product is eight lookups.
static THETA_INV_BYTES: [[u64; 256]; ROWS] = {
    let mut table = [[0; 256]; ROWS];
    let mut i = 0;
    while i < ROWS {
        let mut b = 0;
        while b < 256 {
            table[i][b] = rotations(b as u64, THETA_INV[i]);
            b += 1;
        }
        i += 1;
    }
    table
};

/// `rotations(u, THETA_INV[i])`, a byte at a time.
fn theta_inv_word(u: u64, i: usize) -> u64 {
    u.to_le_bytes().iter().enumerate().fold(0, |sum, (p, &b)| {
        sum ^ THETA_INV_BYTES[i][b as usize].rotate_left(8 * p as u32)
    })
}

/// The inverse of [`crate::keccak_f`], in place.
pub fn keccak_f_inv(a: &mut [u64; STATE_LANES]) {
    for &rc in RC.iter().rev() {
        // ι.
        a[0] ^= rc;
        // χ, a row at a time: `a[x] = b[x] + (1 + b[x + 1]) (b[x + 2] + (1 + b[x + 3]) b[x + 4])`.
        for row in a.as_chunks_mut::<ROWS>().0 {
            let b = *row;
            for (x, lane) in row.iter_mut().enumerate() {
                *lane = b[x] ^ (!b[(x + 1) % ROWS] & (b[(x + 2) % ROWS] ^ (!b[(x + 3) % ROWS] & b[(x + 4) % ROWS])));
            }
        }
        // π and ρ.
        let b = *a;
        for (i, lane) in a.iter_mut().enumerate() {
            *lane = b[PI[i]].rotate_right(RHO[i]);
        }
        // θ: the parities after it are `P C`, those before `C`, and θ added `C + P C` to each lane of a column.
        let after: [u64; ROWS] = core::array::from_fn(|x| (0..ROWS).fold(0, |sum, y| sum ^ a[x + ROWS * y]));
        let before: [u64; ROWS] =
            core::array::from_fn(|x| (0..ROWS).fold(0, |sum, i| sum ^ theta_inv_word(after[(x + ROWS - i) % ROWS], i)));
        for (j, lane) in a.iter_mut().enumerate() {
            *lane ^= after[j % ROWS] ^ before[j % ROWS];
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keccak_f;

    /// `THETA_INV` is `P`'s inverse.
    #[test]
    fn theta_inv_inverts_the_parity_map() {
        assert_eq!(ring_mul(THETA_INV, [1, 1, 0, 0, 1 << 1]), [1, 0, 0, 0, 0]);
    }

    /// The inverse undoes the permutation on random states and the zero state, and the permutation undoes it.
    #[test]
    fn keccak_f_inv_inverts_keccak_f() {
        let mut x = 0x9E37_79B9_7F4A_7C15u64;
        let mut next = move || {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            x
        };
        for k in 0..64 {
            let state: [u64; STATE_LANES] = if k == 0 {
                [0; STATE_LANES]
            } else {
                core::array::from_fn(|_| next())
            };
            let mut s = state;
            keccak_f(&mut s);
            keccak_f_inv(&mut s);
            assert_eq!(s, state);
            keccak_f_inv(&mut s);
            keccak_f(&mut s);
            assert_eq!(s, state);
        }
    }
}

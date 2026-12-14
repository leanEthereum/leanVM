//! Weighted sums of packed bit rows, the fold that turns witness bits into F192 values.
//!
//! A row is `8 * CHUNKS` bits and every bit carries a fixed F192 weight:
//!
//! ```text
//!     fold(row) = sum_{s : bit s of row is set} w_s
//! ```
//!
//! The map is GF(2)-linear in the row's bits, so it splits into one 8-bit piece per byte: a 256-entry
//! subset-sum table per byte, one lookup per byte.

use crate::field::F192;

/// Rows per [`BitFold::fold_columns`].
pub const BLOCK: usize = 64;

/// The weights of every bit of a row, prepared for folding.
#[derive(Clone, Debug)]
pub struct BitFold {
    /// One subset-sum table per byte of a row: entry `[j][v]` sums the weights of the set bits of `v` at byte `j`.
    tables: Vec<[F192; 256]>,
}

impl BitFold {
    /// Prepare `weights`, one per bit of a row.
    ///
    /// # Panics
    ///
    /// Panics unless a row is a whole number of bytes.
    pub fn new(weights: &[F192]) -> Self {
        let (bytes, rest) = weights.as_chunks::<8>();
        assert!(rest.is_empty(), "a row is a whole number of bytes");
        let tables = bytes
            .iter()
            .map(|w| {
                let mut sums = [F192::ZERO; 256];
                // Each entry adds its lowest set bit's weight to an entry already built.
                for v in 1..256usize {
                    let low = v.isolate_lowest_one();
                    sums[v] = sums[v ^ low] + w[low.trailing_zeros() as usize];
                }
                sums
            })
            .collect();
        Self { tables }
    }

    /// The fold of one row: one lookup per byte.
    #[inline]
    pub fn fold_row(&self, row: &[u8]) -> F192 {
        debug_assert_eq!(row.len(), self.tables.len(), "a row's width");
        row.iter()
            .zip(&self.tables)
            .fold(F192::ZERO, |sum, (&v, sums)| sum + sums[usize::from(v)])
    }

    /// Fold 64 rows given as byte columns: `cols[j][p]` is byte `j` of row `p`.
    #[inline]
    pub fn fold_columns<const CHUNKS: usize>(&self, cols: &[[u8; BLOCK]; CHUNKS], out: &mut [F192; BLOCK]) {
        assert_eq!(CHUNKS, self.tables.len());
        for (p, o) in out.iter_mut().enumerate() {
            *o = cols
                .iter()
                .zip(&self.tables)
                .fold(F192::ZERO, |sum, (col, sums)| sum + sums[usize::from(col[p])]);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{Rng, SeedableRng, rngs::StdRng};

    /// The definition: the sum of the weights of the set bits, bit `s` being bit `s % 8` of byte `s / 8`.
    fn direct(weights: &[F192], row: &[u8]) -> F192 {
        (0..weights.len())
            .filter(|s| (row[s / 8] >> (s % 8)) & 1 == 1)
            .map(|s| weights[s])
            .sum()
    }

    /// Every row width, the rows given whole and as byte columns.
    #[test]
    fn folds_match_definition() {
        fn check<const CHUNKS: usize>(rng: &mut impl Rng) {
            let weights: Vec<F192> = (0..8 * CHUNKS).map(|_| rng.random()).collect();
            let fold = BitFold::new(&weights);
            let rows: Vec<[u8; CHUNKS]> = (0..BLOCK).map(|_| rng.random()).collect();
            let cols: [[u8; BLOCK]; CHUNKS] = std::array::from_fn(|j| std::array::from_fn(|p| rows[p][j]));
            let mut out = [F192::ZERO; BLOCK];
            fold.fold_columns(&cols, &mut out);
            for (p, row) in rows.iter().enumerate() {
                assert_eq!(out[p], direct(&weights, row), "CHUNKS={CHUNKS}, column row {p}");
                assert_eq!(fold.fold_row(row), out[p], "CHUNKS={CHUNKS}, row {p}");
            }
        }
        let mut rng = StdRng::seed_from_u64(0xB17_F01D);
        check::<8>(&mut rng);
        check::<16>(&mut rng);
        check::<32>(&mut rng);
        check::<64>(&mut rng);
        check::<128>(&mut rng);
    }
}

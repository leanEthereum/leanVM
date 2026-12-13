//! Sums against `eq(point, ·)`, with the table split in two so that none of the hypercube's size is built.

use crate::{load_e, load_k};
use primitives::field::{Acc8, F64, F192, F192x8};
use primitives::multilinear::eq_table;

/// `eq(point, z) = lo[z mod 2^lo_bits]·hi[z >> lo_bits]`: a table over the low variables, up to [`Self::LO_BITS`]
/// of them, and one over the rest.
pub(crate) struct SplitEq {
    pub(crate) lo: Vec<F192>,
    pub(crate) hi: Vec<F192>,
    lo_bits: usize,
}

impl SplitEq {
    /// The low table's variables: a few kilobytes, which stay in cache.
    const LO_BITS: usize = 10;

    pub(crate) fn new(point: &[F192]) -> Self {
        let lo_bits = point.len().min(Self::LO_BITS);
        Self {
            lo: eq_table(&point[..lo_bits]),
            hi: eq_table(&point[lo_bits..]),
            lo_bits,
        }
    }

    /// `eq` at `8k..8k + 8`, zero past the hypercube.
    #[inline(always)]
    pub(crate) fn lanes(&self, k: usize) -> F192x8 {
        let (block, at) = ((8 * k) >> self.lo_bits, (8 * k) & (self.lo.len() - 1));
        match (self.hi.get(block), self.lo.get(at..at + 8)) {
            (Some(&hi), Some(lo)) => F192x8::load(lo) * F192x8::splat(hi),
            (Some(&hi), None) => F192x8::from_array(&std::array::from_fn(|p| {
                self.lo.get(at + p).map_or(F192::ZERO, |&lo| lo * hi)
            })),
            (None, _) => F192x8::ZERO,
        }
    }
}

/// `Σ_z eq(point, z)·column(z)` for every column, in one pass over the rows. A column shorter than `2^point.len()` is
/// zero past its end.
///
/// A task is a row of the high table: its columns are summed against the low one and scaled once.
pub(crate) fn eq_sums(point: &[F192], columns: &[&[F64]]) -> Vec<F192> {
    let SplitEq { lo, hi, lo_bits } = SplitEq::new(point);
    let row = |h: usize| -> Vec<F192> {
        let z0 = h << lo_bits;
        // `Σ_i lo[i]·column(z0 + i)`.
        let sum = |column: &[F64]| {
            (0..lo.len().div_ceil(8))
                .fold(Acc8::ZERO, |acc, v| {
                    let (i, z) = (8 * v, z0 + 8 * v);
                    let values = load_k(column, z, column.len().saturating_sub(z));
                    acc + load_e(&lo, i, lo.len() - i).mul_base_unreduced(values)
                })
                .sum()
        };
        columns.iter().map(|&column| hi[h] * sum(column)).collect()
    };
    let add = |a: Vec<F192>, b: Vec<F192>| a.iter().zip(b).map(|(&a, b)| a + b).collect();
    let zero = || vec![F192::ZERO; columns.len()];
    if hi.len() * lo.len() < 8 * crate::SERIAL_BELOW {
        (0..hi.len()).map(row).fold(zero(), add)
    } else {
        parallel::map_reduce(hi.len(), zero, row, add)
    }
}

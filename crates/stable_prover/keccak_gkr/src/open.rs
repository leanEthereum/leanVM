//! From the claim the layers leave to an opening of the commitment.
//!
//! The claim weighs every bit of the committed inputs. The commitment holds those bits as lanes,
//! 64 positions to a word, so an opening is the 64 partial evaluations along `z` at one point of
//! the word index, an instance then a slot. A short sumcheck over the instances of a pack, then
//! over the slot, gets there.

use primitives::bit_fold::BitFold;
use primitives::field::{F64, F128, dot};
use primitives::multilinear::{eq_table, product_sumcheck};
use primitives::transcript::ProverState;
use verifier::keccak::LANE_BITS;

use crate::protocol::Claim;
use crate::witness::{Shape, transpose64};

/// Every slot of the committed block at a pack `point`, keeping the sixteen instances of a pack
/// apart: entry `(i + 16 * slot) * 64 + z` is the sum over packs `y` of `eq(point, y)` times bit
/// `z` of slot `slot` of instance `16 * y + i`. An opening is of the whole block, so the slots the
/// claim puts no weight on are evaluated too: the spare ones past the input lanes carry other
/// columns (`lean_vm_core::cpu::keccak_value`), and the fold that follows must see them.
///
/// The words of 64 packs, bit-transposed, give per `z` a row of 64 bits, one per pack, whose weighted sum is a
/// [`BitFold`] of those packs' weights.
fn slices(shape: Shape, committed: &[F64], point: &[F128]) -> Vec<F128> {
    let n = shape.n();
    let eq = eq_table(point);
    let chunks = eq.len().div_ceil(64);
    let folds: Vec<BitFold> = parallel::map_collect(chunks, |chunk| {
        let weights: [F128; 64] = std::array::from_fn(|t| eq.get(64 * chunk + t).copied().unwrap_or(F128::ZERO));
        BitFold::new(&weights)
    });
    let slots: Vec<Vec<F128>> = parallel::map_collect(1 << LANE_BITS, |slot| {
        let words = &committed[slot * n..][..n];
        let mut out = vec![F128::ZERO; 16 * 64];
        for (i, out) in out.as_chunks_mut::<64>().0.iter_mut().enumerate() {
            for chunk in 0..chunks {
                let mut rows: [u64; 64] =
                    std::array::from_fn(|t| words.get(16 * (64 * chunk + t) + i).map_or(0, |w| w.0));
                transpose64(&mut rows);
                for (out, row) in out.iter_mut().zip(rows) {
                    *out += folds[chunk].fold_row(&row.to_le_bytes());
                }
            }
        }
        out
    });
    slots.concat()
}

/// Open the claim on the inputs: the instances of a pack first, then the slot. Returns the opening's point.
pub fn open_inputs(ps: &mut ProverState, shape: Shape, committed: &[F64], claim: &Claim) -> Vec<F128> {
    let pack = &claim.point[..];
    let folded = slices(shape, committed, pack);
    // The weight on `(slot, z)`: lane `l` is slot `l`, and the spare slots weigh nothing.
    let mut weights = claim.weights.clone();
    weights.resize(64 << LANE_BITS, F128::ZERO);
    // Per instance of a pack, the weighted sum over slots and positions.
    let per_instance: Vec<F128> = (0..16)
        .map(|i| {
            (0..1usize << LANE_BITS)
                .map(|slot| dot(&folded[(i + 16 * slot) * 64..][..64], &weights[slot * 64..][..64]))
                .sum()
        })
        .collect();
    let (_, mu, low) = product_sumcheck(ps, per_instance, claim.mu.to_vec(), 1, F128::ONE);
    // The slots of the stack at that instance: entry `(i + 16 * slot) * 64 + z` folds over `i`.
    let mut at_instance = vec![F128::ZERO; 64 << LANE_BITS];
    let low_eq = eq_table(&low);
    for (slot, out) in at_instance.as_chunks_mut::<64>().0.iter_mut().enumerate() {
        for i in 0..16 {
            for z in 0..64 {
                out[z] += low_eq[i] * folded[(i + 16 * slot) * 64 + z];
            }
        }
    }
    let (slices, _, slot) = product_sumcheck(ps, at_instance, weights, 64, mu[0]);
    ps.add_scalars(&slices);
    [&low, pack, &slot].concat()
}

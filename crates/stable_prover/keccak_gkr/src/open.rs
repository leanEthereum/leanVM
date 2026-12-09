//! From the claims the layers leave to one opening of the commitment.
//!
//! A claim weighs every bit of the committed states it speaks of. The commitment holds those
//! bits as lanes, 64 positions to a word, so an opening is the 64 partial evaluations along `z`
//! at one point of the word index, a step then a slot. Three claims meet there: the inputs' the
//! layers leave, and at the caller's instance point the committed outputs' part of the first
//! claim and the caller's own claim on the block. Batched, one sumcheck over the step and then
//! the slot takes them to one point.

use primitives::bit_fold::BitFold;
use primitives::field::{F64, F128};
use primitives::hash::STATE_LANES;
use primitives::multilinear::{eq_table, product_sumcheck};
use primitives::transcript::ProverState;
use verifier::keccak::BITS;

use crate::protocol::Claim;
use crate::witness::{Shape, transpose64};

/// The weight a claim puts on each `(slot, z)`: its position weights, on the slots of the states
/// it speaks of, scaled by the segment. `first` is the state segment 0 claims, and only the first
/// `count` segments' states are committed.
pub fn slot_weights(shape: Shape, claim: &Claim, first: usize, count: usize) -> Vec<F128> {
    let segments = eq_table(&claim.point[shape.pack_vars()..]);
    let mut out = vec![F128::ZERO; 64 << shape.slot_log()];
    for segment in 0..count {
        let base = 64 * STATE_LANES * (first + segment);
        for j in 0..BITS {
            out[base + j] = segments[segment] * claim.weights[j];
        }
    }
    out
}

/// Every slot of the committed block at a pack `point`, keeping the sixteen instances of a pack
/// apart: entry `(i + 16 * slot) * 64 + z` is the sum over packs `y` of `eq(point, y)` times bit
/// `z` of slot `slot` of instance `16 * y + i`. An opening is of the whole block, so the slots the
/// claim puts no weight on are evaluated too: the spare ones past [`Shape::slots`] carry other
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
    let slots: Vec<Vec<F128>> = parallel::map_collect(1 << shape.slot_log(), |slot| {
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

/// Every slot of the committed block as its 64 bit slices at an instance point: entry `64 * slot + z`, [`slices`] at the
/// pack point folded over the pack's instances.
pub fn slot_slices(shape: Shape, committed: &[F64], instance: &[F128]) -> Vec<F128> {
    let folded = slices(shape, committed, &instance[4..]);
    let low = eq_table(&instance[..4]);
    let mut out = vec![F128::ZERO; 64 << shape.slot_log()];
    for (slot, out) in out.as_chunks_mut::<64>().0.iter_mut().enumerate() {
        for (i, &weight) in low.iter().enumerate() {
            for z in 0..64 {
                out[z] += weight * folded[(i + 16 * slot) * 64 + z];
            }
        }
    }
    out
}

/// Each step's sum of the committed block's bits under `weights`, which weighs bit `z` of slot `s` at `64 s + z`.
pub fn step_sums(shape: Shape, committed: &[F64], weights: &[F128]) -> Vec<F128> {
    let n = shape.n();
    let slots: Vec<(usize, BitFold)> = (0..1 << shape.slot_log())
        .filter(|&slot| weights[64 * slot..][..64].iter().any(|&w| w != F128::ZERO))
        .map(|slot| (slot, BitFold::new(&weights[64 * slot..][..64])))
        .collect();
    parallel::map_collect(n, |step| {
        slots
            .iter()
            .map(|(slot, fold)| fold.fold_row(&committed[slot * n + step].0.to_le_bytes()))
            .sum()
    })
}

/// The two claims at the instance point, per step: the committed outputs' part of the first claim and the caller's
/// claim on the block, each with its weights on the block's bits.
pub struct AtInstance {
    pub committed: Vec<F128>,
    committed_weights: Vec<F128>,
    block: Vec<F128>,
    block_weights: Vec<F128>,
}

impl AtInstance {
    pub fn new(shape: Shape, committed: &[F64], first: &Claim, block_weights: &[F128]) -> Self {
        let committed_weights = slot_weights(shape, first, 1, shape.segments() - 1);
        Self {
            committed: step_sums(shape, committed, &committed_weights),
            committed_weights,
            block: step_sums(shape, committed, block_weights),
            block_weights: block_weights.to_vec(),
        }
    }
}

/// Open the claim on the inputs, `claim`, with the two at the instance point, whose `eq` table is `eq`: batched by the
/// powers of `gamma`, a sumcheck over the step, then over the slot of the slices there. Returns the opening's point.
pub fn open(
    ps: &mut ProverState,
    shape: Shape,
    committed: &[F64],
    claim: &Claim,
    eq: Vec<F128>,
    at_instance: AtInstance,
) -> Vec<F128> {
    ps.grind(fiat_shamir::grinding_bits(2));
    let gamma = ps.sample();
    let inputs = slot_weights(shape, claim, 0, shape.segments());
    let input_sums = step_sums(shape, committed, &inputs);
    let AtInstance {
        committed: committed_sums,
        committed_weights,
        block,
        block_weights,
    } = at_instance;
    // Rows of two per step: the inputs' step weight and the instance's, against each one's sum.
    let pack = eq_table(&claim.point[..shape.pack_vars()]);
    let weights = (0..shape.n())
        .flat_map(|step| [claim.mu[step % 16] * pack[step / 16], eq[step]])
        .collect();
    let sums = (0..shape.n())
        .flat_map(|step| [input_sums[step], gamma * (committed_sums[step] + gamma * block[step])])
        .collect();
    let (at_step, _, step) = product_sumcheck(ps, weights, sums, 2, F128::ONE);
    let slices = slot_slices(shape, committed, &step);
    let weights = (0..inputs.len())
        .map(|k| at_step[0] * inputs[k] + at_step[1] * gamma * (committed_weights[k] + gamma * block_weights[k]))
        .collect();
    let (slices, _, slot) = product_sumcheck(ps, slices, weights, 64, F128::ONE);
    ps.add_scalars(&slices);
    [step, slot].concat()
}

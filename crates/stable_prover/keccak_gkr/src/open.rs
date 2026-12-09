//! From the two claims the layers leave to openings of the commitment.
//!
//! A claim weighs every bit of the committed states it speaks of. The commitment holds those
//! bits as lanes, 64 positions to a word, so an opening is the 64 partial evaluations along `z`
//! at one point of the word index, an instance then a slot. A short sumcheck over the slot (and,
//! for a claim whose instance weights are not an `eq`, over the instances of a pack) gets there.
//! The committed outputs' part of the first claim and the caller's input words both have instance weights
//! `eq(instance, .)`, so they open together, batched, at one point.

use pcs::RingSwitchOpen;
use primitives::bit_fold::BitFold;
use primitives::field::{F64, F128, dot};
use primitives::hash::STATE_LANES;
use primitives::multilinear::{eq_table, product_sumcheck};
use primitives::transcript::ProverState;
use verifier::keccak::BITS;

use crate::protocol::Claim;
use crate::witness::{Shape, transpose64};

/// What the reduction leaves for the commitment to answer, both sent: the inputs' 64 slices (bit `z` of every word, as
/// a multilinear) at the point `inputs`, and the committed outputs' with the input words' at the point `values`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Openings {
    pub inputs: Vec<F128>,
    pub values: Vec<F128>,
}

impl Openings {
    /// The openings as ring-switched claims on the committed states, placed at `offset` of the stack: the inputs',
    /// then the values'.
    pub fn into_pcs_claims(self, offset: usize) -> RingSwitchOpen {
        RingSwitchOpen {
            offset,
            points: vec![self.inputs, self.values],
        }
    }
}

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

/// Open the committed outputs' part of the first claim and the input words `input_values` at the instance point,
/// batched by `lambda` after `rho` combines the words: one sumcheck over the slot of the bit-weighted sum of
/// [`slot_slices`], `slices`. Returns the opening's point.
pub fn open_values(
    ps: &mut ProverState,
    shape: Shape,
    instance: &[F128],
    first: &Claim,
    input_values: &[F128],
    slices: Vec<F128>,
) -> Vec<F128> {
    ps.grind(fiat_shamir::grinding_bits((verifier::keccak::WORD_BITS + 1) as u128));
    // The words past the claimed ones weigh nothing.
    let rho = eq_table(&ps.sample_vec(verifier::keccak::WORD_BITS));
    let lambda = ps.sample();
    let mut weights = slot_weights(shape, first, 1, shape.segments() - 1);
    for (v, &r) in rho.iter().enumerate().take(input_values.len()) {
        for win in verifier::keccak::input_word_windows(v) {
            for z in 0..win.len {
                weights[64 * win.slot + win.from + z] += lambda * r * F128::new(1 << (win.to + z), 0);
            }
        }
    }
    let (slices, _, slot) = product_sumcheck(ps, slices, weights, 64, F128::ONE);
    ps.add_scalars(&slices);
    [instance, &slot].concat()
}

/// Open the claim on the inputs: the instances of a pack first, then the slot. Returns the opening's point.
pub fn open_inputs(ps: &mut ProverState, shape: Shape, committed: &[F64], claim: &Claim) -> Vec<F128> {
    let pack = &claim.point[..shape.pack_vars()];
    let folded = slices(shape, committed, pack);
    let weights = slot_weights(shape, claim, 0, shape.segments());
    // Per instance of a pack, the weighted sum over slots and positions.
    let per_instance: Vec<F128> = (0..16)
        .map(|i| {
            (0..1usize << shape.slot_log())
                .map(|slot| dot(&folded[(i + 16 * slot) * 64..][..64], &weights[slot * 64..][..64]))
                .sum()
        })
        .collect();
    let (_, mu, low) = product_sumcheck(ps, per_instance, claim.mu.to_vec(), 1, F128::ONE);
    // The slots of the stack at that instance: entry `(i + 16 * slot) * 64 + z` folds over `i`.
    let mut at_instance = vec![F128::ZERO; 64 << shape.slot_log()];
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

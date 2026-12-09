//! A GKR proof of batched Keccak-f\[1600\], one layer per round: `doc/leanvm` Annex C, checked by
//! `crates/verifier`'s `keccak.rs`.
//!
//! Credit: Hashcaster 2 (<https://github.com/levs57/hashcaster2>)
//!
//! The prover commits a state every `depth` rounds, as lanes: the input of each of the `24 / depth` segments, for
//! every instance of the batch. The last segment's output is not committed: the caller holds a claim on it
//! ([`OutputClaim`]), in the VM the shift sumcheck's claim on the `KECCAK` table's output words. A combination of the
//! segments' outputs goes through `depth` layers, one per round, to a claim on their committed inputs, which ends with
//! the committed outputs' part and the caller's claim on the block in one opening of the commitment ([`Opening`]):
//! the protocol of Annex C (`keccak:statement`, `keccak:segments`), whose soundness is `keccak:soundness`.
//!
//! # Prover
//!
//! The witness holds every round's state before `chi`, sliced by bit position: a word is one position of 64
//! instances, a block one of 512 (`witness.rs`). A layer (`layer.rs`, whose steps the items name) walks it three
//! times:
//!
//! - `product.rs`, step 1: each product meets its position's weight bit by bit, as byte maps of the weights;
//! - `skip.rs`, the first four rounds of step 3, over the sixteen packs of half a block: the summand at every point
//!   of `{0, 1, infinity}^4` they read, where a product of two packs and its weight as a polynomial in `s` are
//!   carry-less products;
//! - `table.rs`, the rest of step 3: one field element per half block and position, the packs folded at those four
//!   rounds' challenges, a table each round folds in half.
//!
//! Step 4 runs on tables of the 1600 positions. The blocks past the last input all equal the padding block, which
//! every pass walks once, at their summed weight.

use primitives::field::{F64, F128};
use primitives::hash::STATE_LANES;
use primitives::multilinear::eq_table;
use primitives::transcript::ProverState;
use protocol::first_claim;
use verifier::keccak::BITS;

mod kernels;
mod layer;
mod open;
mod product;
mod protocol;
mod skip;
mod table;
mod witness;

#[cfg(test)]
mod tests;

pub use witness::{Shape, Witness, commit_states};

/// A claim on the permutation's output, from outside the reduction, at `instance` (an instance index's low four
/// variables first): `weights` weighs the output's bits, bit `j` being bit `j % 64` of lane `j / 64`, its value being
/// the weighted sum of their multilinears there. With it, the caller's claim on the committed block at `instance`:
/// `block_weights` weighs bit `z` of slot `s` at `64 s + z`, all zero if the caller claims nothing. The caller binds
/// both claims' values to the transcript before [`Witness::prove`] runs, the point being a challenge drawn after the
/// commitment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OutputClaim {
    pub instance: Vec<F128>,
    pub weights: Vec<F128>,
    pub block_weights: Vec<F128>,
}

impl OutputClaim {
    /// The true claim at `instance` on the batch of `inputs`, padded with all-zero inputs, and its value, by running the
    /// permutation, its lanes combined by the `eq` table of `lane_point`, bit `z` of a lane weighing `x^z`, and nothing
    /// claimed on the block: what a caller without a claim of its own (a test, a benchmark) binds and passes.
    pub fn of_inputs(
        shape: Shape,
        inputs: &[[u64; STATE_LANES]],
        instance: Vec<F128>,
        lane_point: &[F128],
    ) -> (Self, F128) {
        let lanes = eq_table(lane_point);
        let permute = |mut state: [u64; STATE_LANES]| {
            primitives::hash::keccak_f(&mut state);
            state
        };
        let padding = permute([0; STATE_LANES]);
        let eq = eq_table(&instance);
        let value = parallel::fold_reduce(
            shape.n(),
            || F128::ZERO,
            |acc, i| {
                let output = inputs.get(i).map_or(padding, |&x| permute(x));
                let word: F128 = lanes.iter().zip(&output).map(|(lane, &w)| lane.mul_base(F64(w))).sum();
                *acc += eq[i] * word;
            },
            |a, b| a + b,
        );
        let claim = Self {
            instance,
            weights: (0..BITS).map(|j| lanes[j / 64] * F128::new(1 << (j % 64), 0)).collect(),
            block_weights: vec![F128::ZERO; 64 << shape.slot_log()],
        };
        (claim, value)
    }
}

/// What the reduction leaves for the commitment to answer: the 64 slices of the committed block (bit `z` of every
/// word, as a multilinear) at `point`, sent.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Opening {
    pub point: Vec<F128>,
}

impl Opening {
    /// The opening as a ring-switched claim on the committed block, placed at `offset` of the stack.
    pub fn into_pcs_claims(self, offset: usize) -> pcs::RingSwitchOpen {
        pcs::RingSwitchOpen {
            offset,
            points: vec![self.point],
        }
    }
}

impl Witness {
    /// Reduce "the committed states follow Keccak-f, to an output satisfying `output`" to one opening of the
    /// commitment, as `crates/verifier`'s `verify_keccak` reads it. `committed` is the whole committed block, its
    /// state slots the ones this witness was built from or wrote: the opening is a claim on all of it, so it folds
    /// whatever rides the spare slots (`lean_vm_core::cpu::keccak_value`).
    pub fn prove(&self, ps: &mut ProverState, committed: &[F64], output: &OutputClaim) -> Opening {
        let shape = self.shape;
        assert_eq!(output.instance.len(), shape.n_log);
        assert_eq!(
            committed.len(),
            1 << shape.stack_log(),
            "the opening is a claim on the whole committed block"
        );
        // The first claim is multilinear in the segment.
        ps.grind(fiat_shamir::grinding_bits(shape.seg_log() as u128));
        let segment = ps.sample_vec(shape.seg_log());
        let first = first_claim(&output.instance, &segment, output.weights.clone());
        // The committed outputs' part of the first claim, its value at the instance sent.
        let committed_weights = open::slot_weights(shape, &first, 1, shape.segments() - 1);
        let eq = eq_table(&output.instance);
        let committed_sums = open::step_sums(shape, committed, &committed_weights);
        ps.add_scalar(committed_sums.iter().zip(&eq).map(|(&c, &e)| c * e).sum());
        drop(committed_sums);

        let mut tables = table::Tables::new(shape);
        let mut claim = first;
        for step in 0..shape.depth {
            claim =
                tracing::info_span!("Layer", step).in_scope(|| layer::prove_layer(ps, self, step, &claim, &mut tables));
        }
        drop(tables);

        let _span = tracing::info_span!("Opening").entered();
        let point = open::open(
            ps,
            shape,
            committed,
            &claim,
            eq,
            &committed_weights,
            &output.block_weights,
        );
        Opening { point }
    }
}

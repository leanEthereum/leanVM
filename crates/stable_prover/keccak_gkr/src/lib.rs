//! A GKR proof of batched Keccak-f\[1600\], one layer per round: `doc/leanvm` Annex C, checked by
//! `crates/verifier`'s `keccak.rs`.
//!
//! Credit: Hashcaster 2 (<https://github.com/levs57/hashcaster2>)
//!
//! The prover commits every instance's input, as lanes. The output is not committed: the caller holds a claim on it
//! ([`OutputClaim`]), in the VM the memory bus's claim on the `KECCAK` table's output words. A random combination of
//! the output words goes through 24 layers, one per round, to a claim on the committed inputs, which ends as an
//! opening of the commitment: the protocol of Annex C (`keccak:statement`), whose soundness is `keccak:soundness`.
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
use primitives::hash::ROUNDS;
use primitives::transcript::ProverState;
use protocol::first_claim;
use verifier::keccak::{OUTPUT_WORD_BITS, OUTPUT_WORDS};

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

pub use witness::{Shape, Witness, commit_inputs};

/// A claim on the permutation's output, from outside the reduction: `words[w]` is output word `w`
/// (`verifier::keccak::output_words`) over the instances, evaluated at `instance` (an instance index's low four
/// variables first). Both must be bound to the transcript before [`Witness::prove`] runs, the point being a challenge
/// drawn after the commitment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OutputClaim {
    pub instance: Vec<F128>,
    pub words: [F128; OUTPUT_WORDS],
}

impl Witness {
    /// Reduce "the committed inputs permute to an output satisfying `output`" to an opening of the commitment, as
    /// `crates/verifier`'s `verify_keccak` reads it, and return its point: the inputs' 64 slices (bit `z` of every
    /// word, as a multilinear) are sent, and the caller ring-switches them. `committed` is the whole committed block,
    /// its input slots the ones this witness was built from: the opening is a claim on all of it, so it folds
    /// whatever rides the spare slots (`lean_vm_core::cpu::keccak_value`).
    pub fn prove(&self, ps: &mut ProverState, committed: &[F64], output: &OutputClaim) -> Vec<F128> {
        let shape = self.shape;
        assert_eq!(output.instance.len(), shape.n_log);
        assert_eq!(
            committed.len(),
            1 << shape.stack_log(),
            "the opening is a claim on the whole committed block"
        );
        // The first claim is multilinear in the output word.
        ps.grind(fiat_shamir::grinding_bits(OUTPUT_WORD_BITS as u128));
        let r_word = ps.sample_vec(OUTPUT_WORD_BITS);
        let mut claim = first_claim(&output.instance, &r_word);

        let mut tables = table::Tables::new(shape);
        for step in 0..ROUNDS {
            claim =
                tracing::info_span!("Layer", step).in_scope(|| layer::prove_layer(ps, self, step, &claim, &mut tables));
        }
        drop(tables);

        let _span = tracing::info_span!("Opening").entered();
        open::open_inputs(ps, shape, committed, &claim)
    }
}

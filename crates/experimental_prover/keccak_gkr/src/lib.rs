//! A GKR proof of batched Keccak-f\[1600\], one layer per round.
//!
//! Credit: Hashcaster 2 (<https://github.com/levs57/hashcaster2>)
//!
//! # Statement
//!
//! The prover commits the input of every instance of the batch, as lanes. The output is not
//! committed: the caller holds a claim on it ([`OutputClaim`]), in the VM the memory bus's claim
//! on the `KECCAK` table's output words (`verifier::keccak::output_words`). The proof is that every instance's output is the
//! permutation of its committed input, as the caller's claim says.
//!
//! # Claims
//!
//! A claim (`protocol::Claim`) is a weighted sum of the bits of one state. An instance index
//! splits into a pack (its high bits) and one of the pack's sixteen instances, and the weight of
//! a bit is a product of three: `eq` of a point at the pack, a weight per bit position, and a
//! weight per instance of the pack.
//!
//! The first claim is on the output at the caller's instance point: a random combination of its
//! words, its lanes and the pieces of its six values, bit `z` of a word weighing `x^z`. A lane's
//! weights are a basis of the word field over the bits, so the combination vanishes on no nonzero
//! difference of two bit tables. The caller's word values give its value. One layer per round turns the claim into one on the
//! committed inputs, which ends as an opening of the commitment (`open`): the inputs as their 64
//! bit slices at one point. The caller's instance point is a challenge drawn after the
//! commitment, and the claim's word challenges after the caller's word values are bound, so a
//! batch that breaks the permutation anywhere makes the first claim false of what the inputs
//! imply, except with the probability a nonzero multilinear vanishes at a random point.
//!
//! # A layer
//!
//! A round is `chi` after a linear map. On the state `u` the linear map produces, `chi` sets
//! position `j` to `u[j] + (1 + u[j + 1]) * u[j + 2]`, with `j + k` the position `k` columns
//! along. A claim on a round's output becomes one on its input in six steps (the
//! verifier's are `crates/verifier`'s `keccak.rs`, the prover's `prover::prove_layer`):
//!
//! 1. **Product polynomial.** Sixteen bits embed in a binary polynomial of degree at most 23, in
//!    such a way that a fixed linear map sends a product of two embeddings to the embedding of
//!    the bitwise AND ([`rmfe`]). Embedding every pack of `u`, `chi` becomes one polynomial
//!    product per pack and position. The prover sends the claim's weighted sum of those
//!    products, a polynomial `U` of 47 coefficients, and the verifier checks that the linear map
//!    takes it to the claimed value.
//! 2. **Evaluation.** The verifier draws `s`. A wrong `U` differs from the true one at `s`, and
//!    at `s` a pack is a single field element, so `U(s)` is a sum over packs and positions of
//!    products of two field elements: a sumcheck claim.
//! 3. **Packs.** A sumcheck binds the pack.
//! 4. **Positions.** A second sumcheck binds the position, the claim's position weights being
//!    one more multilinear factor of its summand. It leaves `u` at the positions `0`, `1` and `2`
//!    columns along from one point, and the weights at that point, which the verifier computes.
//! 5. **Batching.** A random combination makes the three one claim on `u`, at the instance
//!    weights `s` gives: the value at `s` of each instance's embedding.
//! 6. **Linear map.** The claim on `u` is the claim on the round's input under the transposed
//!    map, with no interaction.
//!
//! The position weights of every claim after the first are therefore the transposed linear map
//! applied to a combination of three shifted `eq` tables of one point. A verifier that cannot
//! afford 1600 weights a layer evaluates them from the two points alone, as the recursion guest
//! does: `eq` factors into a lane table and a slice table, the map moves lanes and rotates
//! slices, and a rotation of one `eq` table against another is a carry chain over six bits.
//!
//! `iota` flips known positions, which shifts a claim by a constant the verifier adds.
//!
//! # Soundness
//!
//! Every step loses at most a polynomial's degree over the field size: 46 for step 2, three per
//! round of steps 3 and 4, two for step 5. The word challenges add one per variable, the opening
//! two per round. With `n` instances, seven word variables and five slot variables, that is at most
//! `7 + 24 (69 + 3 log n) + 2 (4 + 5)`, so `(72 log n + 1681) / 2^128`, next to the commitment
//! scheme's own error (`doc/leanvm` Annex C, `keccak:soundness`).
//!
//! # Prover
//!
//! The witness holds every round's `u` sliced by bit position, 64 instances to a word
//! ([`witness`]). A layer walks it three times (`prover`): once for `U`, once for the first
//! four rounds of step 3, which are sums of products of bit-level combinations of packs, and
//! once to fold those four rounds' challenges into field elements. Everything after `s` is
//! arithmetic in the power basis of `s`, where a pack's value is its embedding's bits and a
//! weighted sum is a carry-less product (`basis`, `power`).
//!
//! `U`'s weighted bit sums are outer products: with AVX2 and GFNI, one affine byte map per byte of eight
//! positions' weights applied to the bit-transposed values of the products at six points of GF(2^8), which
//! the inverse evaluation map turns into coefficients once a layer (`products_gfni`); elsewhere, the
//! positions grouped by each byte of their weight (`prover`'s digit buckets).
//!
//! The four rounds' sums are binary polynomials of degree at most 173. With AVX2 and GFNI they
//! are taken on residues modulo 24 irreducibles of degree 8, where a product is a byte product
//! (`skip_gfni`); with AVX2 and PCLMULQDQ but no GFNI, by carry-less products on a row's shared
//! cofactors (`skip_clmul`).
//!
//! With AVX2, the third walk weights each byte of a block's bits by a byte map, a GFNI affine map or two nibble
//! lookups, into its field element (`table_maps`).
//!
//! The rounds that remain fold a table of one field element per half block and position. A pass over it
//! binds two rounds' variables: over each quad of the rows it writes it sums the next round and, as a
//! quadratic in that round's challenge, the round after, so the table is read once per two rounds (`prover`).

use primitives::field::{F64, F128, F128Unreduced};
use primitives::hash::{ROUNDS, STATE_LANES};
use primitives::multilinear::eq_table;
use primitives::transcript::ProverState;
use protocol::{dot, first_claim};
use verifier::keccak::{OUTPUT_WORD_BITS, OUTPUT_WORDS, output_words};

mod basis;
#[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "pclmulqdq"))]
mod clmul;
pub mod kernels;
mod open;
mod power;
#[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "gfni"))]
mod products_gfni;
mod protocol;
mod prover;
pub mod rmfe;
#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    target_feature = "pclmulqdq",
    not(target_feature = "gfni")
))]
mod skip_clmul;
#[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "gfni"))]
mod skip_gfni;
#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
mod table_maps;
pub mod witness;

#[cfg(test)]
mod tests;

pub use open::Opening;
pub use witness::{Shape, Witness, commit_inputs};

/// A claim on the permutation's output, from outside the reduction: `words[w]` is output word
/// `w` (`verifier::keccak::output_words`) over the instances, evaluated at `instance` (an instance
/// index's low four variables first). Both must be bound to the transcript before
/// [`Witness::prove`] runs, the point being a challenge drawn after the commitment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OutputClaim {
    pub instance: Vec<F128>,
    pub words: [F128; OUTPUT_WORDS],
}

impl OutputClaim {
    /// The true claim at `instance` on the batch of `inputs`, padded with all-zero inputs, by
    /// running the permutation: what a caller without a claim of its own (a test, a benchmark)
    /// binds and passes.
    pub fn of_inputs(shape: Shape, inputs: &[[u64; STATE_LANES]], instance: Vec<F128>) -> Self {
        let permute = |mut state: [u64; STATE_LANES]| {
            primitives::hash::keccak_f(&mut state);
            output_words(&state)
        };
        let padding = permute([0; STATE_LANES]);
        let eq = eq_table(&instance);
        let words = parallel::fold_reduce(
            shape.n(),
            || [F128Unreduced::ZERO; OUTPUT_WORDS],
            |acc, i| {
                let output = inputs.get(i).map_or(padding, |&x| permute(x));
                for (acc, word) in acc.iter_mut().zip(output) {
                    *acc ^= eq[i].mul_base_unreduced(F64(word));
                }
            },
            |mut a, b| {
                for (a, b) in a.iter_mut().zip(b) {
                    *a ^= b;
                }
                a
            },
        );
        Self {
            instance,
            words: words.map(F128Unreduced::reduce),
        }
    }
}

impl Witness {
    /// Reduce "the committed inputs permute to an output satisfying `output`" to an opening of
    /// the commitment. `committed` is the WHOLE committed block, spare slots and all, not just
    /// the inputs [`commit_inputs`] wrote: the opening it leaves is a claim on all of it, so it
    /// folds whatever rides those slots (§cpu).
    pub fn prove(&self, ps: &mut ProverState, committed: &[F64], output: &OutputClaim) -> Opening {
        let shape = self.shape;
        assert_eq!(output.instance.len(), shape.n_log);
        assert_eq!(
            committed.len(),
            1 << shape.stack_log(),
            "the opening is a claim on the whole committed block"
        );
        // The first claim is multilinear in the output word's coordinates.
        ps.grind(fiat_shamir::grinding_bits(OUTPUT_WORD_BITS as u128));
        let r_word = ps.sample_vec(OUTPUT_WORD_BITS);
        let instance = &output.instance;
        let mut claim = first_claim(shape, &instance[..4], instance[4..].to_vec(), &r_word);
        claim.value = dot(&eq_table(&r_word)[..OUTPUT_WORDS], &output.words);

        let mut scratch = prover::Scratch::new(shape);
        for step in 0..ROUNDS {
            claim = tracing::info_span!("Layer", step)
                .in_scope(|| prover::prove_layer(ps, self, &mut scratch, step, &claim));
        }
        drop(scratch);
        let _span = tracing::info_span!("Openings").entered();
        open::open_inputs(ps, self, committed, &claim)
    }
}

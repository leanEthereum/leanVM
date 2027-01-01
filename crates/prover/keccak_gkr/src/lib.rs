//! A GKR proof of batched Keccak-f\[1600\], one layer per round.
//!
//! Credit: Hashcaster 2 (<https://github.com/levs57/hashcaster2>)
//!
//! # Statement
//!
//! The prover commits a state every `depth` rounds, as lanes: the input of each of the
//! `24 / depth` segments, for every instance of the batch. A segment's output is the next
//! segment's committed input, except the last segment's, which is the permutation's output and is
//! not committed: the caller holds a claim on it ([`OutputClaim`]), in the VM the table
//! sumcheck's claim on the `KECCAK` table's output words. Nothing between two committed states is
//! committed.
//! The proof is that every segment of every instance follows the permutation, the last one ending
//! where the caller's claim says.
//!
//! # Claims
//!
//! A claim (`protocol::Claim`) is a weighted sum of the bits of one state per segment. An
//! instance index splits into a pack (its high bits) and one of the pack's sixteen instances,
//! and the weight of a bit is a product of four: `eq` of a point at the pack and segment, a
//! weight per bit position, and a weight per instance of the pack.
//!
//! The first claim is on every segment's output at the caller's instance point, with the
//! caller's bit weights, at a random segment. Its value is the committed outputs' part, which the
//! prover sends, plus the last segment's, which the caller's claim gives. `depth` layers turn the
//! claim into one on the committed inputs. That claim, the committed outputs' part and the
//! caller's own claim on the committed block meet in one opening of the commitment (`open`): a
//! sumcheck over the step, then over the slot, to the 64 bit slices of the block at one point.
//! The caller's instance point is a challenge drawn after the commitment, and the claim's segment
//! after the caller's value is bound, so a batch that breaks the permutation anywhere makes the
//! first claim false of what the inputs imply, except with the probability a nonzero multilinear
//! vanishes at a random point.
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
//! 2. **Evaluation.** The verifier draws `t`, which gives the point `s`
//!    (`verifier::keccak::layer_point`). A wrong `U` differs from the true one at `s`, and at `s`
//!    a pack is a single field element, so `U(s)` is a sum over packs and positions of products
//!    of two field elements: a sumcheck claim.
//! 3. **Packs.** A sumcheck binds the pack and the segment.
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
//! Every step loses at most a polynomial's degree over the field size: 92 for step 2, where `U`
//! has degree 46 and `s` has degree two in `t`, three per round of steps 3 and 4, two for step 5.
//! The segment challenges add one per variable, the opening two for its batching challenge and
//! two per round of its sumcheck, one round per step and slot variable: `doc/leanvm` Annex D
//! (`keccak:soundness`).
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
//! The four rounds' sums are binary polynomials of degree at most 237. With AVX2 and GFNI they
//! are taken on residues modulo the 30 irreducibles of degree 8, where a product is a byte product
//! (`skip_gfni`); with AVX2 and PCLMULQDQ but no GFNI, by carry-less products on a row's shared
//! cofactors (`skip_clmul`).
//!
//! With AVX2, the third walk weights each byte of a block's bits by a byte map, a GFNI affine map or two nibble
//! lookups, into its field element (`table_maps`).
//!
//! The rounds that remain fold a table of one field element per half block and position. A pass over it
//! binds two rounds' variables: over each quad of the rows it writes it sums the next round and, as a
//! quadratic in that round's challenge, the round after, so the table is read once per two rounds (`prover`).

// A CPU tier's copy links the crate it copies (`crates/tiers/generate.sh`).
#[cfg(leanvm_tier)]
extern crate base as _;

use fiat_shamir_prover::ProverState;
use primitives::field::{F64, F192, F192Unreduced};
use primitives::hash::STATE_LANES;
use primitives::multilinear::eq_table;
use protocol::first_claim;
use verifier::keccak::BITS;

mod basis;
#[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "pclmulqdq"))]
mod clmul;
#[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "gfni"))]
mod gf2p8;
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
pub use witness::{Shape, Witness};

/// A claim on the permutation's output, from outside the reduction, at `instance` (an instance index's low four
/// variables first): `weights` weighs the output's bits, bit `j` being bit `j % 64` of lane `j / 64`, and `value` is
/// the weighted sum of their multilinears there. With it, the caller's claim on the committed block at `instance`:
/// `block_weights` weighs bit `z` of slot `s` at `64 s + z`, all zero if the caller claims nothing. Both claims' values
/// are bound to the transcript before [`Witness::prove`] runs, the point being a challenge drawn after the commitment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OutputClaim {
    pub instance: Vec<F192>,
    pub weights: Vec<F192>,
    pub value: F192,
    pub block_weights: Vec<F192>,
}

impl OutputClaim {
    /// The true claim at `instance` on the batch of `inputs`, padded with all-zero inputs, by running the permutation,
    /// its lanes combined by the `eq` table of `lane_point`, bit `z` of a lane weighing `x^z`, and nothing claimed on
    /// the block: what a caller without a claim of its own (a test, a benchmark) binds and passes.
    pub fn of_inputs(shape: Shape, inputs: &[[u64; STATE_LANES]], instance: Vec<F192>, lane_point: &[F192]) -> Self {
        let lanes = eq_table(lane_point);
        let permute = |mut state: [u64; STATE_LANES]| {
            primitives::hash::keccak_f(&mut state);
            state
        };
        let padding = permute([0; STATE_LANES]);
        let eq = eq_table(&instance);
        let value = parallel::fold_reduce(
            shape.n(),
            || F192Unreduced::ZERO,
            |acc, i| {
                let output = inputs.get(i).map_or(padding, |&x| permute(x));
                let word: F192 = lanes.iter().zip(&output).map(|(lane, &w)| lane.mul_base(F64(w))).sum();
                *acc ^= eq[i].mul_unreduced(word);
            },
            |a, b| a ^ b,
        );
        Self {
            instance,
            weights: (0..BITS)
                .map(|j| lanes[j / 64] * F192::new(1 << (j % 64), 0, 0))
                .collect(),
            value: value.reduce(),
            block_weights: vec![F192::ZERO; 64 << shape.slot_log()],
        }
    }
}

impl Witness {
    /// Reduce "the committed states follow Keccak-f, to an output satisfying `output`" to one opening of the
    /// commitment, as `crates/verifier`'s `verify_keccak` reads it. `committed` is the WHOLE committed block, spare
    /// slots and all, not just the states [`Witness::generate`] wrote: the opening is a claim on all of it, so it
    /// folds whatever rides those slots (§cpu).
    pub fn prove(&self, ps: &mut ProverState, committed: &[F64], output: &OutputClaim) -> Opening {
        let shape = self.shape;
        assert_eq!(output.instance.len(), shape.n_log);
        assert_eq!(
            committed.len(),
            1 << shape.stack_log(),
            "the opening is a claim on the whole committed block"
        );
        let instance = &output.instance;
        // The first claim is multilinear in the segment.
        let segment = ps.sample_vec(shape.seg_log());
        let point = [&instance[4..], &segment[..]].concat();
        let mut first = first_claim(shape, &instance[..4], point, output.weights.clone());
        // Per step, the committed outputs' part of the first claim and the caller's claim on the block; the first's
        // value at the instance, sent.
        let eq = eq_table(instance);
        let at_instance = open::AtInstance::new(shape, committed, &first, &output.block_weights);
        let committed_value = at_instance.value(&eq);
        ps.add_scalar(committed_value);
        first.value = committed_value + eq_table(&segment)[shape.segments() - 1] * output.value;

        let mut claim = first.clone();
        let mut scratch = prover::Scratch::new(shape);
        for step in 0..shape.depth {
            claim = tracing::info_span!("Layer", step)
                .in_scope(|| prover::prove_layer(ps, self, &mut scratch, step, &claim));
        }
        drop(scratch);
        let _span = tracing::info_span!("Opening").entered();
        open::open(ps, shape, committed, &claim, eq, at_instance)
    }
}

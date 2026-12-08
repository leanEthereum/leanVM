use pcs::Committed;
use primitives::field::{F64, F128};
use primitives::hash::STATE_LANES;
use primitives::multilinear::eq_table;
use primitives::transcript::ProverState;
use rand::{Rng, SeedableRng, rngs::StdRng};
use verifier::MIN_LOG_INV_RATE;
use verifier::VerifierError;
use verifier::keccak::{LANE_BITS, LOCAL_BITS, PRODUCT_BITS};

use crate::witness::{BLOCK, Shape, Witness, commit_states, run_block};
use crate::{Openings, OutputClaim};

const LABEL: &[u8] = b"keccak-gkr-test";

/// Write the committed states of `inputs` over the first `slots * n` words of `committed`, and rebuild the witness from
/// them, as the VM does.
fn generate(shape: Shape, inputs: &[[u64; STATE_LANES]], committed: &mut [F64]) -> Witness {
    let states = &mut committed[..shape.slots() * shape.n()];
    commit_states(shape, inputs, states);
    Witness::from_committed(shape, inputs.len(), states)
}

/// The transcript of a batch proved alone, as `verifier::verify_keccak_batch` reads it: seeded from the label and, as
/// its public input, the shape and the PCS rate.
fn batch_transcript(shape: Shape) -> ProverState {
    let iv = verifier::Digest(primitives::hash::hash(LABEL)).words();
    let statement = [shape.n_log(), shape.depth(), MIN_LOG_INV_RATE, 0].map(|w| w as u64);
    ProverState::new(iv, statement)
}

/// The true claim on the batch of `inputs`, padded with all-zero inputs, at the instance drawn after its grind: the
/// point pins the committed middle states, a multilinear identity of degree `n_log` in it. The caller binds the lanes.
fn output_claim(ps: &mut ProverState, shape: Shape, inputs: &[[u64; STATE_LANES]]) -> OutputClaim {
    ps.grind(fiat_shamir::grinding_bits(shape.n_log() as u128));
    let instance = ps.sample_vec(shape.n_log());
    let permute = |mut state: [u64; STATE_LANES]| {
        primitives::hash::keccak_f(&mut state);
        state
    };
    let padding = permute([0; STATE_LANES]);
    let mut lanes = [F128::ZERO; verifier::keccak::OUTPUT_WORDS];
    for (i, eq) in eq_table(&instance).into_iter().enumerate() {
        let output = inputs.get(i).map_or(padding, |&x| permute(x));
        for (lane, word) in lanes.iter_mut().zip(verifier::keccak::output_words(&output)) {
            *lane += eq.mul_base(F64(word));
        }
    }
    OutputClaim { instance, lanes }
}

/// Discharge the reduction's openings and the OOD sample's claim, after them, against the commitment to `stack`, the
/// committed block's held words: its claims sit at offset 0.
fn open_commitment(ps: &mut ProverState, committed: Committed, stack: Vec<F64>, openings: Openings) {
    let (ring, outputs) = openings.into_pcs_claims(0);
    pcs::open(ps, committed, stack, outputs.as_slice(), &ring);
}

fn verify(shape: Shape, proof: &[u8]) -> Result<(), VerifierError> {
    let iv = primitives::hash::hash(LABEL);
    verifier::verify_keccak_batch(&iv, shape.n_log(), shape.depth(), MIN_LOG_INV_RATE, proof)
}

/// A proof of the batch `inputs`, its output claim offset by `lane_error` in one lane.
fn prove(shape: Shape, inputs: &[[u64; STATE_LANES]], committed: &[F64], lane_error: F128) -> Vec<u8> {
    let mut honest = vec![F64(0); 1 << shape.stack_log()];
    let witness = generate(shape, inputs, &mut honest);
    let mut ps = batch_transcript(shape);
    let held = &committed[..shape.committed_len()];
    let commitment = pcs::commit(&mut ps, held, shape.stack_log(), MIN_LOG_INV_RATE);
    let mut output = output_claim(&mut ps, shape, inputs);
    output.lanes[7] += lane_error;
    ps.add_scalars(&output.lanes);
    let openings = witness.prove(&mut ps, committed, &output);
    open_commitment(&mut ps, commitment, held.to_vec(), openings);
    ps.into_proof()
}

/// The scalars the reduction sends, and the Keccak check that rejects a change to scalar `at`, if one meets it before
/// any grind does (a grind of few bits may still pass a changed transcript, so what catches those is left open). After
/// the root, the OOD sample's nonce and value and the instance's nonce come the output lanes, the segment and lane
/// nonce, the committed outputs' value, which the first layer's product check meets, then the layers, then the two
/// openings. A round is its scalars and its nonce, and a grind of zero bits sends none.
fn keccak_checks(shape: Shape) -> (usize, impl Fn(usize) -> Option<VerifierError>) {
    let nonce = |numerator: usize| usize::from(fiat_shamir::grinding_bits(numerator as u128) > 0);
    let committed = usize::from(shape.segments() > 1);
    // A sumcheck round of degree 2 or 3 sends two scalars; the bit position's, of degree 3 with no eq factor, three.
    let (round2, round3) = (2 + nonce(2), 2 + nonce(3));
    let layer = PRODUCT_BITS
        + nonce(PRODUCT_BITS - 1)
        + round3 * (shape.pack_vars() + shape.seg_log())
        + (round3 + 1) * LOCAL_BITS
        + 3
        + nonce(2);
    let ood = usize::from(verifier::OOD_GRINDING_BITS > 0);
    // The output words, then the committed segments' pieces.
    let first = 2 + ood + 1 + nonce(shape.n_log()) + verifier::keccak::OUTPUT_WORDS + shape.segments() - 1
        + nonce(shape.seg_log() + LANE_BITS);
    let layers = first + committed;
    let outputs = layers + shape.depth() * layer;
    let word = outputs + committed * round2 * shape.slot_log();
    let inputs = word + committed;
    let slices = inputs + round2 * (4 + shape.slot_log());
    let check = move |at: usize| {
        let in_layer = at.wrapping_sub(layers) % layer;
        Some(match at {
            _ if (first..layers).contains(&at) => VerifierError::KeccakProduct,
            _ if (layers..outputs).contains(&at) && in_layer < PRODUCT_BITS => VerifierError::KeccakProduct,
            _ if (layers..outputs).contains(&at) && (layer - 3 - nonce(2)..layer - nonce(2)).contains(&in_layer) => {
                VerifierError::KeccakLayer
            }
            _ if (word..inputs).contains(&at) => VerifierError::KeccakOutputOpening,
            _ if (slices..slices + 64).contains(&at) => VerifierError::KeccakInputOpening,
            _ => return None,
        })
    };
    (slices + 64, check)
}

fn end_to_end(n_instances: usize, depth: usize) {
    let mut rng = StdRng::seed_from_u64(77);
    let inputs: Vec<[u64; STATE_LANES]> = (0..n_instances).map(|_| rng.random()).collect();
    let shape = Shape::new(n_instances, depth);
    let mut committed = vec![F64(0); 1 << shape.stack_log()];
    let states = shape.slots() * shape.n();
    commit_states(shape, &inputs, &mut committed[..states]);
    // Other columns ride the slots the states leave free (`lean_vm_core::cpu::keccak_value`). The reduction weighs
    // nothing there, but its openings are claims on the whole committed block, so they have to fold whatever sits in
    // them: junk here, and the checks against the commitment below are what say the fold did. The lanes past the
    // states' last one are not committed, so they stay zero.
    for word in &mut committed[states..shape.committed_len()] {
        *word = rng.random();
    }
    let proof = prove(shape, &inputs, &committed, F128::ZERO);
    verify(shape, &proof).expect("an honest proof verifies");
    // The reduction's scalars come first, 16 bytes each, then the opening's, then its Merkle data.
    let (reduction, keccak_check) = keccak_checks(shape);
    let scalars = (2..reduction).step_by(reduction / 31 + 1).map(|at| 16 * at);
    let rest = (16 * reduction..proof.len()).step_by(proof.len() / 31 + 1);
    for byte in scalars.chain(rest) {
        let mut bad = proof.clone();
        bad[byte] ^= 1;
        let err = verify(shape, &bad).expect_err("a changed byte is rejected");
        if let Some(check) = keccak_check(byte / 16) {
            assert_eq!(err, check, "byte {byte}");
        }
    }
}

/// Both openings are claims on the whole committed block, so the spare slots the reduction folds
/// have to be the ones that were committed: a prover that folds any other word is rejected, which
/// is what lets other columns ride there at all.
#[test]
fn spare_slots_must_be_the_committed_ones() {
    let mut rng = StdRng::seed_from_u64(81);
    // At depth 8 the states end inside their last lane, whose rest is committed spare slots.
    let (n, depth) = (600, 8);
    let inputs: Vec<[u64; STATE_LANES]> = (0..n).map(|_| rng.random()).collect();
    let shape = Shape::new(n, depth);
    let states = shape.slots() * shape.n();
    assert!(states < shape.committed_len(), "a spare slot is committed");
    let mut committed = vec![F64(0); 1 << shape.stack_log()];
    let witness = generate(shape, &inputs, &mut committed[..states]);
    for word in &mut committed[states..shape.committed_len()] {
        *word = rng.random();
    }
    // One word of the spare slots apart from what the commitment holds.
    let mut folded = committed.clone();
    folded[states] = F64(folded[states].0 ^ 1);

    let mut ps = batch_transcript(shape);
    let held = committed[..shape.committed_len()].to_vec();
    let commitment = pcs::commit(&mut ps, &held, shape.stack_log(), MIN_LOG_INV_RATE);
    let output = output_claim(&mut ps, shape, &inputs);
    ps.add_scalars(&output.lanes);
    let openings = witness.prove(&mut ps, &folded, &output);
    open_commitment(&mut ps, commitment, held, openings);
    verify(shape, &ps.into_proof()).expect_err("a spare slot that was not committed is rejected");
}

#[test]
fn proof_verifies_against_the_commitment() {
    // The states end inside their last lane at depths 8, 4, 2 and 1, so the junk rides the rest of that lane.
    end_to_end(600, 8);
    end_to_end(600, 4);
    end_to_end(1100, 2);
    end_to_end(600, 1);
    // One segment, so no committed output.
    end_to_end(2048, 24);
    // The VM's depth, over enough blocks that the input opening folds more than one run.
    end_to_end(8192, 12);
}

/// The witness of every block run, the padding ones included.
fn dense(shape: Shape, inputs: &[[u64; STATE_LANES]]) -> Witness {
    let blocks = (0..shape.n_blocks())
        .map(|g| {
            let inputs = &inputs[(g * BLOCK).min(inputs.len())..((g + 1) * BLOCK).min(inputs.len())];
            run_block(shape.depth(), inputs, true).1
        })
        .collect();
    Witness {
        shape,
        blocks,
        written: shape.n_blocks(),
    }
}

/// The padding block, run once for the blocks after the last input, proves what running each
/// of them does, whichever variables the boundary between them falls on.
#[test]
fn padding_proves_as_the_blocks_it_stands_for() {
    let mut rng = StdRng::seed_from_u64(79);
    for (n, depth) in [(0, 12), (300, 24), (1100, 8), (2600, 12), (4700, 6)] {
        let inputs: Vec<[u64; STATE_LANES]> = (0..n).map(|_| rng.random()).collect();
        let shape = Shape::new(n, depth);
        let mut committed = vec![F64(0); 1 << shape.stack_log()];
        let padded = generate(shape, &inputs, &mut committed);
        let stream = |witness: &Witness| {
            let mut ps = ProverState::from_label(LABEL);
            let output = output_claim(&mut ps, shape, &inputs);
            ps.add_scalars(&output.lanes);
            let openings = witness.prove(&mut ps, &committed, &output);
            (openings, ps.into_proof())
        };
        assert!(stream(&padded) == stream(&dense(shape, &inputs)), "{n} instances");
    }
}

/// A committed state that does not follow the permutation is rejected, whichever state it
/// is, and so is an output claim the inputs do not give: the honest prover run on a column
/// with one bit flipped, or on a perturbed claim, fails the reduction or the commitment's
/// opening.
#[test]
fn a_broken_committed_state_is_rejected() {
    let mut rng = StdRng::seed_from_u64(78);
    let inputs: Vec<[u64; STATE_LANES]> = (0..600).map(|_| rng.random()).collect();
    let shape = Shape::new(inputs.len(), 6);
    let mut committed = vec![F64(0); 1 << shape.stack_log()];
    commit_states(shape, &inputs, &mut committed[..shape.slots() * shape.n()]);
    let accepts =
        |committed: &[F64], lane_error: F128| verify(shape, &prove(shape, &inputs, committed, lane_error)).is_ok();
    assert!(accepts(&committed, F128::ZERO), "the honest column");
    // A lane of the input and of each state between.
    for slot in [3, 30, 60, 80, 99] {
        let mut bad = committed.clone();
        bad[slot * shape.n() + 17].0 ^= 1 << 40;
        assert!(!accepts(&bad, F128::ZERO), "slot {slot}");
    }
    assert!(!accepts(&committed, F128::ONE), "the output");
}

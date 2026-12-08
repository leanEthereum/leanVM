use pcs::{Committed, RingSwitchOpen};
use primitives::field::{F64, F128};
use primitives::hash::{ROUNDS, STATE_LANES};
use primitives::multilinear::eq_table;
use primitives::transcript::ProverState;
use rand::{Rng, SeedableRng, rngs::StdRng};
use verifier::MIN_LOG_INV_RATE;
use verifier::VerifierError;
use verifier::keccak::{LANE_BITS, LOCAL_BITS, OUTPUT_WORD_BITS, OUTPUT_WORDS, PRODUCT_BITS, output_words};

use crate::OutputClaim;
use crate::witness::{BLOCK, Shape, Witness, commit_inputs, run_block};

const LABEL: &[u8] = b"keccak-gkr-test";

/// Write `inputs` over the first `25 n` words of `committed`, and rebuild the witness from them, as the VM does.
fn generate(shape: Shape, inputs: &[[u64; STATE_LANES]], committed: &mut [F64]) -> Witness {
    let states = &mut committed[..STATE_LANES * shape.n()];
    commit_inputs(shape, inputs, states);
    Witness::from_committed(shape, inputs.len(), states)
}

/// The transcript of a batch proved alone, as `verifier::verify_keccak_batch` reads it: seeded from the label and, as
/// its public input, the shape and the PCS rate.
fn batch_transcript(shape: Shape) -> ProverState {
    let iv = verifier::Digest(primitives::hash::hash(LABEL)).words();
    let statement = [shape.n_log(), MIN_LOG_INV_RATE, 0, 0].map(|w| w as u64);
    ProverState::new(iv, statement)
}

/// The true claim on the batch of `inputs`, padded with all-zero inputs, at the instance drawn after its grind, a
/// multilinear identity of degree `n_log` in it. The caller binds the words.
fn output_claim(ps: &mut ProverState, shape: Shape, inputs: &[[u64; STATE_LANES]]) -> OutputClaim {
    ps.grind(fiat_shamir::grinding_bits(shape.n_log() as u128));
    let instance = ps.sample_vec(shape.n_log());
    let permute = |mut state: [u64; STATE_LANES]| {
        primitives::hash::keccak_f(&mut state);
        output_words(&state)
    };
    let padding = permute([0; STATE_LANES]);
    let mut words = [F128::ZERO; OUTPUT_WORDS];
    for (i, eq) in eq_table(&instance).into_iter().enumerate() {
        let output = inputs.get(i).map_or(padding, |&x| permute(x));
        for (claim, word) in words.iter_mut().zip(output) {
            *claim += eq.mul_base(F64(word));
        }
    }
    OutputClaim { instance, words }
}

/// Discharge the reduction's opening at `point` and the OOD sample's claim, after it, against the commitment to
/// `stack`, the committed block's held words: its claims sit at offset 0.
fn open_commitment(ps: &mut ProverState, committed: Committed, stack: Vec<F64>, point: Vec<F128>) {
    let ring = RingSwitchOpen {
        offset: 0,
        points: vec![point],
    };
    pcs::open(ps, committed, stack, &[], &ring);
}

fn verify(shape: Shape, proof: &[u8]) -> Result<(), VerifierError> {
    let iv = primitives::hash::hash(LABEL);
    verifier::verify_keccak_batch(&iv, shape.n_log(), MIN_LOG_INV_RATE, proof)
}

/// A proof of the batch `inputs`, its output claim offset by `error` in output word `word`.
fn prove(shape: Shape, inputs: &[[u64; STATE_LANES]], committed: &[F64], word: usize, error: F128) -> Vec<u8> {
    let mut honest = vec![F64(0); 1 << shape.stack_log()];
    let witness = generate(shape, inputs, &mut honest);
    let mut ps = batch_transcript(shape);
    let held = &committed[..shape.committed_len()];
    let commitment = pcs::commit(&mut ps, held, shape.stack_log(), MIN_LOG_INV_RATE);
    let mut output = output_claim(&mut ps, shape, inputs);
    output.words[word] += error;
    ps.add_scalars(&output.words);
    let point = witness.prove(&mut ps, committed, &output);
    open_commitment(&mut ps, commitment, held.to_vec(), point);
    ps.into_proof()
}

/// The scalars the reduction sends, and the Keccak check that rejects a change to scalar `at`, if one meets it before
/// any grind does (a grind of few bits may still pass a changed transcript, so what catches those is left open). After
/// the root, the OOD sample's nonce and value and the instance's nonce come the output words, the word nonce, the
/// layers, then the opening. A round is its scalars and its nonce, and a grind of zero bits sends none.
fn keccak_checks(shape: Shape) -> (usize, impl Fn(usize) -> Option<VerifierError>) {
    let nonce = |numerator: usize| usize::from(fiat_shamir::grinding_bits(numerator as u128) > 0);
    // A sumcheck round of degree 2 or 3 sends two scalars; the bit position's, of degree 3 with no eq factor, three.
    let (round2, round3) = (2 + nonce(2), 2 + nonce(3));
    let layer = PRODUCT_BITS
        + nonce(PRODUCT_BITS - 1)
        + round3 * (shape.n_log() - 4)
        + (round3 + 1) * LOCAL_BITS
        + 3
        + nonce(2);
    let ood = usize::from(verifier::OOD_GRINDING_BITS > 0);
    let layers = 2 + ood + 1 + nonce(shape.n_log()) + OUTPUT_WORDS + nonce(OUTPUT_WORD_BITS);
    let opening = layers + ROUNDS * layer;
    let slices = opening + round2 * (4 + LANE_BITS);
    let check = move |at: usize| {
        let in_layer = at.wrapping_sub(layers) % layer;
        Some(match at {
            _ if (layers..opening).contains(&at) && in_layer < PRODUCT_BITS => VerifierError::KeccakProduct,
            _ if (layers..opening).contains(&at) && (layer - 3 - nonce(2)..layer - nonce(2)).contains(&in_layer) => {
                VerifierError::KeccakLayer
            }
            _ if (slices..slices + 64).contains(&at) => VerifierError::KeccakInputOpening,
            _ => return None,
        })
    };
    (slices + 64, check)
}

fn end_to_end(n_instances: usize) {
    let mut rng = StdRng::seed_from_u64(77);
    let inputs: Vec<[u64; STATE_LANES]> = (0..n_instances).map(|_| rng.random()).collect();
    let shape = Shape::new(n_instances);
    let mut committed = vec![F64(0); 1 << shape.stack_log()];
    commit_inputs(shape, &inputs, &mut committed[..STATE_LANES * shape.n()]);
    let proof = prove(shape, &inputs, &committed, 0, F128::ZERO);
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

/// The opening is a claim on the whole committed block, so the spare slots the reduction folds
/// have to be the ones that were committed: a prover that folds any other word is rejected, which
/// is what lets other columns ride there at all.
#[test]
fn spare_slots_must_be_the_committed_ones() {
    let mut rng = StdRng::seed_from_u64(81);
    let inputs: Vec<[u64; STATE_LANES]> = (0..1100).map(|_| rng.random()).collect();
    let shape = Shape::new(inputs.len());
    let states = STATE_LANES * shape.n();
    let mut committed = vec![F64(0); 1 << shape.stack_log()];
    let witness = generate(shape, &inputs, &mut committed[..states]);
    // One word of the spare slots apart from what the commitment holds.
    let mut folded = committed.clone();
    folded[states] = F64(folded[states].0 ^ 1);

    let mut ps = batch_transcript(shape);
    let held = committed[..shape.committed_len()].to_vec();
    let commitment = pcs::commit(&mut ps, &held, shape.stack_log(), MIN_LOG_INV_RATE);
    let output = output_claim(&mut ps, shape, &inputs);
    ps.add_scalars(&output.words);
    let point = witness.prove(&mut ps, &folded, &output);
    open_commitment(&mut ps, commitment, held, point);
    verify(shape, &ps.into_proof()).expect_err("a spare slot that was not committed is rejected");
}

#[test]
fn proof_verifies_against_the_commitment() {
    // The fewest instances whose committed block fills the PCS's least stack, padding blocks after them.
    end_to_end(1100);
    // Enough blocks that the opening folds more than one run.
    end_to_end(8192);
}

/// The witness of every block run, the padding ones included.
fn dense(shape: Shape, inputs: &[[u64; STATE_LANES]]) -> Witness {
    let blocks = (0..shape.n_blocks())
        .map(|g| {
            let inputs = &inputs[(g * BLOCK).min(inputs.len())..((g + 1) * BLOCK).min(inputs.len())];
            run_block(inputs)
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
    for n in [0, 300, 1100, 2600, 4700] {
        let inputs: Vec<[u64; STATE_LANES]> = (0..n).map(|_| rng.random()).collect();
        let shape = Shape::new(n);
        let mut committed = vec![F64(0); 1 << shape.stack_log()];
        let padded = generate(shape, &inputs, &mut committed);
        let stream = |witness: &Witness| {
            let mut ps = ProverState::from_label(LABEL);
            let output = output_claim(&mut ps, shape, &inputs);
            ps.add_scalars(&output.words);
            let point = witness.prove(&mut ps, &committed, &output);
            (point, ps.into_proof())
        };
        assert!(stream(&padded) == stream(&dense(shape, &inputs)), "{n} instances");
    }
}

/// A committed input that does not permute to the claimed output is rejected, and so is an
/// output claim the inputs do not give: the honest prover run on a column with one bit flipped,
/// or on a claim perturbed in a lane or a piece, fails the reduction or the commitment's opening.
#[test]
fn a_broken_committed_input_is_rejected() {
    let mut rng = StdRng::seed_from_u64(78);
    let inputs: Vec<[u64; STATE_LANES]> = (0..1100).map(|_| rng.random()).collect();
    let shape = Shape::new(inputs.len());
    let mut committed = vec![F64(0); 1 << shape.stack_log()];
    commit_inputs(shape, &inputs, &mut committed[..STATE_LANES * shape.n()]);
    let accepts = |committed: &[F64], word: usize, error: F128| {
        verify(shape, &prove(shape, &inputs, committed, word, error)).is_ok()
    };
    assert!(accepts(&committed, 0, F128::ZERO), "the honest column");
    for slot in [0, 3, 24] {
        let mut bad = committed.clone();
        bad[slot * shape.n() + 17].0 ^= 1 << 40;
        assert!(!accepts(&bad, 0, F128::ZERO), "slot {slot}");
    }
    for word in [7, STATE_LANES, OUTPUT_WORDS - 1] {
        assert!(!accepts(&committed, word, F128::ONE), "output word {word}");
    }
}

use pcs::stack_open::StackClaim;
use pcs::whir::ProverData;
use primitives::field::F128;
use primitives::hash::positions::iota_bit;
use primitives::hash::{ROUNDS, STATE_LANES};
use primitives::multilinear::eq_table;
use primitives::transcript::ProverState;
use rand::{Rng, SeedableRng, rngs::StdRng};
use verifier::keccak::{BITS, LANE_BITS, LOCAL_BITS, OUTPUT_WORD_BITS, OUTPUT_WORDS, along};
use verifier::{MIN_LOG_INV_RATE, VerifierError, WhirConfig};

use crate::Opening;
use crate::kernels::SKIP;
use crate::protocol::{Claim, first_claim};
use crate::prover::prove_layer;
use crate::witness::{BLOCK, BLOCK_LEN, BLOCK_WORDS, Extent, Shape, Witness, block, words};
use verifier::keccak::PRODUCT_BITS;

/// The eight words of position `j` in block `g` of the state after `round` rounds: the input for
/// round 0, else `chi` and `iota` on the layer `round` applies them to.
fn state_words(witness: &Witness, round: usize, g: usize, j: usize) -> [u64; BLOCK_WORDS] {
    let block = witness.layer(round, g);
    let a = words(block, j);
    if round == 0 {
        return *a;
    }
    let (b, c) = (words(block, along(j, 1)), words(block, along(j, 2)));
    let iota = if j < 64 && iota_bit(round, j) { !0 } else { 0 };
    std::array::from_fn(|w| a[w] ^ (!b[w] & c[w]) ^ iota)
}

/// The sliced state after `round` rounds.
fn state_after(witness: &Witness, round: usize) -> Vec<u64> {
    (0..witness.shape.n_blocks())
        .flat_map(|g| (0..BITS).flat_map(move |j| state_words(witness, round, g, j)))
        .collect()
}

/// A claim's value, from its definition.
fn evaluate(state: &[u64], claim: &Claim) -> F128 {
    let eq = eq_table(&claim.point);
    let mut acc = F128::ZERO;
    for (g, block) in state.as_chunks::<BLOCK_LEN>().0.iter().enumerate() {
        for j in 0..BITS {
            let mut inner = F128::ZERO;
            for w in 0..BLOCK_WORDS {
                let word = block[j * BLOCK_WORDS + w];
                for p in 0..4 {
                    let pack = 4 * w + p + 32 * g;
                    for i in 0..16 {
                        if word >> (16 * p + i) & 1 == 1 {
                            inner += eq[pack] * claim.mu[i];
                        }
                    }
                }
            }
            acc += inner * claim.weights[j];
        }
    }
    acc
}

/// The prover's layers end on a claim the committed inputs satisfy, the first claim's coordinates `zeros` set to zero.
fn layers_round_trip(n_instances: usize, zeros: &[usize]) {
    let mut rng = StdRng::seed_from_u64(21);
    let inputs: Vec<[u64; STATE_LANES]> = (0..n_instances).map(|_| rng.random()).collect();
    let shape = Shape::new(n_instances);
    let mut committed = vec![primitives::field::F64(0); 1 << shape.stack_log()];
    let witness = Witness::generate_over(shape, &inputs, &mut committed);

    let mut ps = ProverState::from_label(b"keccak-gkr-test");
    let (r_low, mut point, r_word) = (
        ps.sample_vec(4),
        ps.sample_vec(shape.pack_vars()),
        ps.sample_vec(OUTPUT_WORD_BITS),
    );
    for &i in zeros {
        point[i] = F128::ZERO;
    }
    let mut claim = first_claim(shape, &r_low, point, &r_word);
    claim.value = evaluate(&state_after(&witness, ROUNDS), &claim);
    let mut scratch = crate::prover::Scratch::new(shape);
    for step in 0..ROUNDS {
        claim = prove_layer(&mut ps, &witness, &mut scratch, step, &claim);
    }
    assert_eq!(
        claim.value,
        evaluate(&state_after(&witness, 0), &claim),
        "the prover's last claim holds"
    );
}

#[test]
fn layers_reduce_outputs_to_inputs() {
    layers_round_trip(700, &[]);
}

#[test]
fn layers_reduce_at_zero_coordinates() {
    for i in SKIP..Shape::new(1500).pack_vars() {
        layers_round_trip(1500, &[i]);
    }
    layers_round_trip(1500, &[SKIP, SKIP + 1]);
}

const LABEL: &[u8] = b"keccak-gkr-test";

/// The transcript of a batch proved alone, as `verifier::verify_keccak_batch` reads it: seeded from the label and, as
/// its public input, the shape and the PCS rate.
fn batch_transcript(shape: Shape) -> ProverState {
    let iv = verifier::Digest(primitives::hash::hash(LABEL)).words();
    let statement = [shape.n_log(), MIN_LOG_INV_RATE, 0, 0].map(|w| w as u64);
    ProverState::new(iv, statement)
}

/// Commit to `stack`, the committed block's held words, send the root and take its OOD sample ([`pcs::ood`]): what
/// precedes the output claim.
fn commit_stack(ps: &mut ProverState, shape: Shape, stack: &[primitives::field::F64]) -> (ProverData, StackClaim) {
    let (commitment, prover_data) = pcs::whir::commit(stack, shape.stack_log(), MIN_LOG_INV_RATE);
    ps.add_root(&commitment.root);
    let ood = pcs::ood::ood_sample(ps, stack, shape.stack_log());
    (prover_data, ood)
}

/// The instance a batch's output is claimed at, after its grind: the output claim is a multilinear identity of
/// degree `n_log` in it.
fn batch_instance(ps: &mut ProverState, shape: Shape) -> Vec<F128> {
    ps.grind(fiat_shamir::grinding_bits(shape.n_log() as u128));
    ps.sample_vec(shape.n_log())
}

/// Discharge the reduction's opening and the OOD sample's claim, after it, against the commitment to `stack`, the
/// committed block's held words: its claims sit at offset 0.
fn open_commitment(
    ps: &mut ProverState,
    shape: Shape,
    stack: Vec<primitives::field::F64>,
    prover_data: ProverData,
    config: &WhirConfig,
    opening: Opening,
    ood: StackClaim,
) {
    let ring = opening.into_pcs_claim(0);
    pcs::stack_open::open_batch_mixed_whir_stacked(ps, shape.stack_log(), stack, prover_data, config, &[ood], &ring);
}

fn verify(shape: Shape, proof: &[u8]) -> Result<(), VerifierError> {
    let iv = primitives::hash::hash(LABEL);
    verifier::verify_keccak_batch(&iv, shape.n_log(), MIN_LOG_INV_RATE, proof)
}

/// A proof of the batch `inputs`, its output claim offset by `error` in output word `word`.
fn prove(
    shape: Shape,
    inputs: &[[u64; STATE_LANES]],
    committed: &[primitives::field::F64],
    word: usize,
    error: F128,
) -> Vec<u8> {
    let mut honest = vec![primitives::field::F64(0); 1 << shape.stack_log()];
    let witness = Witness::generate_over(shape, inputs, &mut honest);
    let config = verifier::derive_config(shape.stack_log(), MIN_LOG_INV_RATE).expect("WHIR configuration");
    let mut ps = batch_transcript(shape);
    let held = &committed[..shape.committed_len()];
    let (prover_data, ood) = commit_stack(&mut ps, shape, held);
    let mut output = crate::OutputClaim::of_inputs(shape, inputs, batch_instance(&mut ps, shape));
    output.words[word] += error;
    ps.add_scalars(&output.words);
    let opening = witness.prove(&mut ps, committed, &output);
    // The inputs must be the honest ones; what rides the spare slots past them is free.
    let lanes = STATE_LANES * shape.n();
    if error == F128::ZERO && committed[..lanes] == honest[..lanes] {
        // The opening is what the commitment scheme means by it.
        let mut stack = committed.to_vec();
        stack.resize(1 << shape.stack_log(), primitives::field::F64(0));
        let slices = pcs::ring_switch::fold_1b_rows(&stack, &eq_table(&opening.point));
        assert!(opening.slices == slices, "inputs");
    }
    open_commitment(&mut ps, shape, held.to_vec(), prover_data, &config, opening, ood);
    ps.into_proof()
}

/// The scalars the reduction sends, and the Keccak check that rejects a change to scalar `at`, if one meets it before
/// any grind does (a grind of few bits may still pass a changed transcript, so what catches those is left open). After
/// the root, the OOD sample's nonce and value and the instance's nonce come the output words and the word nonce, then
/// the layers, then the opening. A round is its scalars and its nonce, and a grind of zero bits sends none.
fn keccak_checks(shape: Shape) -> (usize, impl Fn(usize) -> Option<VerifierError>) {
    let nonce = |numerator: usize| usize::from(fiat_shamir::grinding_bits(numerator as u128) > 0);
    // A sumcheck round of degree 2 or 3 sends two scalars; the bit position's, of degree 3 with no eq factor, three.
    let (round2, round3) = (2 + nonce(2), 2 + nonce(3));
    let layer =
        PRODUCT_BITS + nonce(PRODUCT_BITS - 1) + round3 * shape.pack_vars() + (round3 + 1) * LOCAL_BITS + 3 + nonce(2);
    let ood = usize::from(verifier::OOD_GRINDING_BITS > 0);
    let layers = 2 + ood + 1 + nonce(shape.n_log()) + OUTPUT_WORDS + nonce(OUTPUT_WORD_BITS);
    let inputs = layers + ROUNDS * layer;
    let slices = inputs + round2 * (4 + LANE_BITS);
    let check = move |at: usize| {
        let in_layer = at.wrapping_sub(layers) % layer;
        Some(match at {
            _ if (layers..inputs).contains(&at) && in_layer < PRODUCT_BITS => VerifierError::KeccakProduct,
            _ if (layers..inputs).contains(&at) && (layer - 3 - nonce(2)..layer - nonce(2)).contains(&in_layer) => {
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
    let mut committed = vec![primitives::field::F64(0); 1 << shape.stack_log()];
    Witness::generate_over(shape, &inputs, &mut committed);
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
/// is what lets other columns ride there at all. A batch proved alone commits its inputs' lanes
/// only, so its spare slots are zero.
#[test]
fn spare_slots_must_be_the_committed_ones() {
    let mut rng = StdRng::seed_from_u64(81);
    let n = 1100;
    let inputs: Vec<[u64; STATE_LANES]> = (0..n).map(|_| rng.random()).collect();
    let shape = Shape::new(n);
    let lanes = STATE_LANES * shape.n();
    let mut committed = vec![primitives::field::F64(0); 1 << shape.stack_log()];
    let witness = Witness::generate_over(shape, &inputs, &mut committed[..lanes]);
    // One word of the spare slots apart from what the commitment holds.
    let mut folded = committed.clone();
    folded[lanes] = primitives::field::F64(folded[lanes].0 ^ 1);

    let config = verifier::derive_config(shape.stack_log(), MIN_LOG_INV_RATE).expect("WHIR configuration");
    let mut ps = batch_transcript(shape);
    committed.truncate(shape.committed_len());
    let (prover_data, ood) = commit_stack(&mut ps, shape, &committed);
    let output = crate::OutputClaim::of_inputs(shape, &inputs, batch_instance(&mut ps, shape));
    ps.add_scalars(&output.words);
    let opening = witness.prove(&mut ps, &folded, &output);
    open_commitment(&mut ps, shape, committed, prover_data, &config, opening, ood);
    verify(shape, &ps.into_proof()).expect_err("a spare slot that was not committed is rejected");
}

#[test]
fn proof_verifies_against_the_commitment() {
    // The least batch whose stack the PCS takes.
    end_to_end(1100);
    // Over enough blocks that the input opening folds more than one run.
    end_to_end(8192);
}

/// The witness of every block run, the padding ones included.
fn dense(shape: Shape, inputs: &[[u64; STATE_LANES]]) -> Witness {
    let mut extent = Extent::new(0, shape.n_blocks());
    for g in 0..shape.n_blocks() {
        let inputs = &inputs[(g * BLOCK).min(inputs.len())..((g + 1) * BLOCK).min(inputs.len())];
        // SAFETY: each block's slot, written once.
        unsafe { block(inputs, extent.slot(g)) };
    }
    // SAFETY: every block was written just above.
    unsafe { Witness::from_extents(shape, vec![extent], shape.n_blocks(), None) }
}

/// The padding block, run once for the blocks after the last input, proves what running each
/// of them does, whichever variables the boundary between them falls on.
#[test]
fn padding_proves_as_the_blocks_it_stands_for() {
    let mut rng = StdRng::seed_from_u64(79);
    for n in [0, 300, 1100, 2600, 4700] {
        let inputs: Vec<[u64; STATE_LANES]> = (0..n).map(|_| rng.random()).collect();
        let shape = Shape::new(n);
        let mut committed = vec![primitives::field::F64(0); 1 << shape.stack_log()];
        let padded = Witness::generate_over(shape, &inputs, &mut committed);
        let stream = |witness: &Witness| {
            let mut ps = ProverState::from_label(LABEL);
            let output = crate::OutputClaim::of_inputs(shape, &inputs, batch_instance(&mut ps, shape));
            ps.add_scalars(&output.words);
            let opening = witness.prove(&mut ps, &committed, &output);
            (opening, ps.into_proof())
        };
        assert!(stream(&padded) == stream(&dense(shape, &inputs)), "{n} instances");
    }
}

/// A committed input that does not permute to the claimed output is rejected, whichever lane it
/// is, and so is an output claim the inputs do not give: the honest prover run on a column with
/// one bit flipped, or on a claim perturbed in a lane or a piece, fails the reduction or the commitment's opening.
#[test]
fn a_broken_committed_input_is_rejected() {
    let mut rng = StdRng::seed_from_u64(78);
    let inputs: Vec<[u64; STATE_LANES]> = (0..1100).map(|_| rng.random()).collect();
    let shape = Shape::new(inputs.len());
    let mut committed = vec![primitives::field::F64(0); 1 << shape.stack_log()];
    Witness::generate_over(shape, &inputs, &mut committed);
    let accepts = |committed: &[primitives::field::F64], word: usize, error: F128| {
        verify(shape, &prove(shape, &inputs, committed, word, error)).is_ok()
    };
    assert!(accepts(&committed, 0, F128::ZERO), "the honest column");
    for lane in [0, 3, 17, 24] {
        let mut bad = committed.clone();
        bad[lane * shape.n() + 17].0 ^= 1 << 40;
        assert!(!accepts(&bad, 0, F128::ZERO), "lane {lane}");
    }
    for word in [7, STATE_LANES, OUTPUT_WORDS - 1] {
        assert!(!accepts(&committed, word, F128::ONE), "output word {word}");
    }
}

/// An extent whose size would wrap is refused, not allocated short.
#[test]
#[should_panic(expected = "fit in memory")]
fn an_extent_too_large_to_address_is_refused() {
    Extent::new(0, 1 << 55);
}

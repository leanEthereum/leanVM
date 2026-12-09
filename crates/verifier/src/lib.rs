//! A self-contained verifier for leanVM execution proofs: single threaded, std only, plain integer arithmetic.
//!
//! Kept close enough to the Lean transcription (`formal/Statement/Verifier/`, a file per file of this crate, its constants in `formal/Statement/LeanVmVerifier.lean`) to read side by side: the same functions, in the same order, with the same constants.
//!
//! What the transcription has no counterpart for sits in modules of its own: the prepared [`Bytecode`] and what the statement of an aggregate adds, [`da`].
//!
//! One walk of the protocol serves two entry points. [`verify_execution`] checks the proof. [`replay_unchecked`] reads the same [`Summary`] out of it and checks nothing: every check it leaves out is behind `Transcript::checked`.

#![forbid(unsafe_code)]

mod bus;
mod bytecode;
pub mod da;
mod field;
mod hash;
pub mod keccak;
pub mod layout;
mod merkle;
mod multilinear;
mod ring_switch;
mod transcript;
mod whir;

pub use bytecode::{Bytecode, keccak_flags_are_valid};
pub use field::{E, K};
pub use layout::{
    MAX_LOG_BYTECODE, MAX_LOG_MEMORY, MAX_STACKED_LOG, MAX_TABLE_LOG, MIN_LOG_MEMORY, MIN_STACKED_LOG, TAG,
    min_execution_stacked_log,
};
pub use merkle::MerklePath;
pub use transcript::{RATE_SCALARS, Read, SECURITY_BITS, grinding_bits};
pub use whir::{
    BATCH_GRINDING_BITS, FOLD_GRINDING_BITS, INITIAL_FOLDING_FACTOR, MAX_LOG_INV_RATE, MIN_LOG_INV_RATE,
    OOD_GRINDING_BITS, QUERY_GRINDING_BITS, RESIDUAL_MAX_LOG, RS_DOMAIN_INITIAL_REDUCTION_FACTOR,
    RS_DOMAIN_SUBSEQUENT_REDUCTION_FACTOR, SUBSEQUENT_FOLDING_FACTOR, whir_queries,
};

// What the provers and the aggregation's guest constants and witness read of the protocol.
pub use bus::{N_TREES as N_BUS_TREES, bus_grinding_bits};
pub use hash::Digest;
pub use multilinear::stack_offsets;
pub use whir::{Subspace, WhirConfig, derive_config, subspace_roots};

use bus::{ColumnClaim, N_TREES, table_sumcheck, verify_bus_balance};
use field::powers;
use hash::{ROUNDS, STATE_LANES};
use keccak::{INPUT_WORDS, KeccakShape, OUTPUT_WORDS, PREV_WORDS, verify_keccak};
use layout::{
    GLOBAL_COLUMN_BASES, KECCAK_INW, KECCAK_OUT, KECCAK_PREV, MEMORY_0, MEMORY_1, N_TABLES, OP_KECCAK, QKECCAK,
    build_layout,
};
use multilinear::{dot, eq_eval, eq_kernel, multilinear_eval, next_eval};
use ring_switch::ring_switch;
use std::ops::Range;
use transcript::Transcript;
use transcript::sumcheck;
use whir::verify_whir;

/// Why a proof was rejected.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerifierError {
    MultilinearSize,
    NotPowerOfTwo,
    ProofExhausted,
    GrindingNonce,
    MerkleRootMismatch,
    ProofNotConsumed,
    /// The GKR layer whose children do not match its sumcheck.
    GkrLayer(usize),
    BusCountZero,
    BytecodeShare,
    BytecodeValue,
    TableSumcheckTerminal,
    AnnouncedTableSizes,
    WhirShape,
    QueryCountLadder,
    InducedBasisDimensions,
    WhirFinalQuery,
    WhirTerminal,
    WhirNoTerminalLevel,
    KeccakProduct,
    KeccakLayer,
    KeccakOutputOpening,
    KeccakInputOpening,
    KeccakShift,
    AnnouncedHighLimb,
    PcsInverseRate,
    CommittedSize,
    StackedClaims,
    BytecodeShape,
}

impl std::fmt::Display for VerifierError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let message = match self {
            Self::MultilinearSize => "multilinear table has the wrong size",
            Self::NotPowerOfTwo => "expected a power of two",
            Self::ProofExhausted => "proof too short",
            Self::GrindingNonce => "invalid grinding nonce",
            Self::MerkleRootMismatch => "Merkle root mismatch",
            Self::ProofNotConsumed => "proof longer than the protocol reads",
            Self::GkrLayer(layer) => return write!(f, "GKR layer {layer}: children do not match the sumcheck"),
            Self::BusCountZero => "a bus count is zero",
            Self::BytecodeShare => "bytecode sumcheck terminal mismatch",
            Self::BytecodeValue => "bytecode evaluation mismatch",
            Self::TableSumcheckTerminal => "table sumcheck terminal mismatch",
            Self::AnnouncedTableSizes => "invalid announced table sizes",
            Self::WhirShape => "invalid WHIR shape",
            Self::QueryCountLadder => "tabulated query count does not match the ladder",
            Self::InducedBasisDimensions => "bad induced-basis dimensions",
            Self::WhirFinalQuery => "WHIR final query does not match the final polynomial",
            Self::WhirTerminal => "WHIR terminal check failed",
            Self::WhirNoTerminalLevel => "WHIR verification ended without a terminal level",
            Self::KeccakProduct => "Keccak product polynomial does not carry the claim",
            Self::KeccakLayer => "Keccak layer evaluations do not match the sumcheck",
            Self::KeccakOutputOpening => "Keccak output opening ends on the wrong value",
            Self::KeccakInputOpening => "Keccak input opening ends on the wrong value",
            Self::KeccakShift => "Keccak shift sumcheck ends on the wrong value",
            Self::AnnouncedHighLimb => "announced size has a nonzero high limb",
            Self::PcsInverseRate => "invalid PCS inverse rate",
            Self::CommittedSize => "committed size outside the PCS window",
            Self::StackedClaims => "too many stacked claims",
            Self::BytecodeShape => "bytecode is not the encoding of a program",
        };
        f.write_str(message)
    }
}

impl std::error::Error for VerifierError {}

fn require(condition: bool, error: VerifierError) -> Result<(), VerifierError> {
    if condition { Ok(()) } else { Err(error) }
}

/// The stacked opening's batching is accounted for up to this many claims, the ring-switched one included. The count
/// follows from the announced shape, so a replay checks it too, like the committed size.
pub const MAX_STACKED_CLAIMS: usize = 512;

/// The weight a claim puts on the stack, and the value it claims for it.
type StackClaim<'a> = (Box<dyn Fn(&[E]) -> E + 'a>, E);

/// Discharge every claim on the committed stack in one opening: the same powers of one challenge
/// batch the values into the target, and the weights into the basis WHIR evaluates at its terminal point.
///
/// The challenge is drawn right after the ring switch's map challenges, one verifier message under their one grind
/// (`BATCH_GRINDING_BITS`), so it takes no grind of its own.
fn verify_stacked_opening(
    transcript: &mut Transcript,
    root: Digest,
    stack_log: usize,
    lanes: usize,
    log_inv_rate: usize,
    claims: &[StackClaim],
) -> Result<(), VerifierError> {
    let values: Vec<E> = claims.iter().map(|(_, value)| *value).collect();
    require(claims.len() <= MAX_STACKED_CLAIMS, VerifierError::StackedClaims)?;
    let scales = powers(transcript.sample(), claims.len());
    let evaluate_basis = |point: &[E]| {
        let weights: Vec<E> = claims.iter().map(|(weight, _)| weight(point)).collect();
        dot(&scales, &weights)
    };
    let target = dot(&scales, &values);
    verify_whir(
        transcript,
        stack_log,
        lanes,
        log_inv_rate,
        target,
        root,
        &evaluate_basis,
    )
}

/// An OOD sample, read right after its commitment: a grind of `bits`, a point `z` of the committed variables, then the
/// committed multilinear at `z`. Level 0's claim follows every other stacked claim.
fn read_ood(transcript: &mut Transcript, vars: usize, bits: u32) -> Result<StackClaim<'static>, VerifierError> {
    transcript.grind_check(bits)?;
    let z = transcript.samples(vars);
    let value = transcript.next_scalar()?;
    Ok((Box::new(move |x| eq_eval(&z, x)), value))
}

/// What a walk of the proof leaves behind, for a prover that proves this verification in turn.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Summary {
    /// The announced sizes: the memory's log size and each table's row count.
    pub log_memory: usize,
    pub table_rows: Vec<u64>,
    pub log_inv_rate: usize,
    /// Where the bus's bytecode sumcheck leaves the stacked bytecode, `(zeta_low, r)`. Its value there is the claim an aggregate defers.
    pub bytecode_point: Vec<E>,
    /// The positions of the scalars the Keccak reduction reads, in [`Read::scalars`].
    pub keccak_scalars: Range<usize>,
    /// What the walk read of the proof.
    pub read: Read,
}

/// Verify that `proof` shows an execution of `bytecode` (the stacked bytecode multilinear) on the 256-bit `public_input`.
pub fn verify_execution(bytecode: &Bytecode, public_input: &[u8; 32], proof: &[u8]) -> Result<Summary, VerifierError> {
    walk(bytecode, public_input, proof, true)
}

/// NOT a verification: the [`Summary`] of `proof`, read out without checking it. An invalid proof is accepted.
///
/// For a prover that reads its guest's witness out of a proof the guest then verifies in full. It walks the same transcript as [`verify_execution`] and leaves out every check: the sumcheck, GKR, constraint, Keccak and WHIR terminal identities, the bus count's nonzero check, the proof of work, the bytecode evaluation and the Merkle roots. It still fails on a proof it cannot walk: announced sizes out of range, or a proof that ends early or has bytes left over.
pub fn replay_unchecked(bytecode: &Bytecode, public_input: &[u8; 32], proof: &[u8]) -> Result<Summary, VerifierError> {
    walk(bytecode, public_input, proof, false)
}

/// Exposed for the Keccak reduction's benchmark and tests: a batch of `2^log_steps` permutations proved alone, a state
/// committed every `depth` rounds, the committed states the stack's first words and zero past their last lane.
///
/// The proof is the commitment root and its OOD sample, the output lanes claimed at a challenge point, the reduction, then the ring
/// switch and its opening, as in an execution proof. Its public input is the shape, the words `log_steps`, `depth`,
/// `log_inv_rate` and zero, so a proof of one shape verifies for no other.
pub fn verify_keccak_batch(
    fiat_shamir_iv: &[u8; 32],
    log_steps: usize,
    depth: usize,
    log_inv_rate: usize,
    proof: &[u8],
) -> Result<(), VerifierError> {
    require(
        log_steps >= layout::KECCAK_MIN_STEPS_LOG && depth > 0 && ROUNDS.is_multiple_of(depth),
        VerifierError::CommittedSize,
    )?;
    let shape = KeccakShape { log_steps, depth };
    let Some(stack_log) = log_steps.checked_add(shape.slot_bits()) else {
        return Err(VerifierError::CommittedSize);
    };
    require(
        (MIN_STACKED_LOG..=MAX_STACKED_LOG).contains(&stack_log),
        VerifierError::CommittedSize,
    )?;
    let mut statement = [0u8; 32];
    for (bytes, word) in statement
        .as_chunks_mut::<8>()
        .0
        .iter_mut()
        .zip([log_steps, depth, log_inv_rate])
    {
        *bytes = (word as u64).to_le_bytes();
    }
    let mut transcript = Transcript::new(proof, Digest(*fiat_shamir_iv), Digest(statement), true);
    let halves = transcript.next_scalars(2)?;
    let root = Digest::from_halves(halves[0], halves[1]);
    let ood = read_ood(&mut transcript, stack_log, OOD_GRINDING_BITS)?;
    // The instance pins the committed middle states, a multilinear identity of degree `log_steps` in it.
    transcript.grind_check(grinding_bits(log_steps as u128))?;
    let instance = transcript.samples(log_steps);
    let output = transcript.next_scalars(OUTPUT_WORDS)?;
    let openings = verify_keccak(&mut transcript, shape, &instance, &output, &[])?;
    let mut claims: Vec<StackClaim> = ring_switch(vec![openings.inputs, openings.values], &mut transcript)?
        .into_iter()
        .map(|(target, weight)| -> StackClaim { (weight, target) })
        .collect();
    claims.push(ood);
    // The commitment encodes the lanes the states fill, as an execution proof's does.
    let states = (STATE_LANES * shape.segments()) as u64;
    let lanes = layout::committed_lanes(states << log_steps, stack_log);
    verify_stacked_opening(&mut transcript, root, stack_log, lanes, log_inv_rate, &claims)?;
    transcript.finish().map(drop)
}

/// Variables of the word index the shift sumcheck batches its claims with: the output words at 0, the input words
/// from [`SHIFT_INPUT_BASE`], the previous row's words from [`SHIFT_PREV_BASE`].
pub const SHIFT_WORD_BITS: usize = 7;
pub const SHIFT_INPUT_BASE: usize = 48;
pub const SHIFT_PREV_BASE: usize = 96;
const _: () = assert!(
    OUTPUT_WORDS <= SHIFT_INPUT_BASE
        && SHIFT_INPUT_BASE + INPUT_WORDS <= SHIFT_PREV_BASE
        && SHIFT_PREV_BASE + PREV_WORDS.len() <= 1 << SHIFT_WORD_BITS
);

/// The KECCAK table's claims at its point `tau` on the output words, `out`, the input words, `input`, and the previous
/// row's words, `prev`, become claims on the output and input words at a fresh point: what the Keccak reduction takes.
///
/// `prev(r) = out(r - 1)`, zero at row 0, so `prev(tau) = sum_r next(r, tau) out(r)`, `next` the successor multilinear.
/// An `eq` table over [`SHIFT_WORD_BITS`] challenges batches the claims, degree 7 in them. A sumcheck over the row binds
/// `sum_r eq(tau, r) O(r) + next(r, tau) P(r)`, `O` and `P` the two weighted sums of words, degree 2 a round and one
/// more for the committed states the reduction pins at its end point. The prover then sends the output words and the
/// input words there.
#[allow(clippy::type_complexity)]
fn verify_shift(
    transcript: &mut Transcript,
    tau: &[E],
    out: &[E],
    input: &[E],
    prev: &[E],
) -> Result<(Vec<E>, Vec<E>, Vec<E>), VerifierError> {
    let weights = eq_kernel(&transcript.samples(SHIFT_WORD_BITS));
    let (w_in, w_prev) = (&weights[SHIFT_INPUT_BASE..], &weights[SHIFT_PREV_BASE..]);
    let claim =
        dot(&weights[..OUTPUT_WORDS], out) + dot(&w_in[..INPUT_WORDS], input) + dot(&w_prev[..PREV_WORDS.len()], prev);
    // A round's error is 3/|E|; `sumcheck` grinds for the round polynomial's degree, 2, which grinds as many bits.
    const _: () = assert!(grinding_bits(3) == grinding_bits(2));
    let (point, value) = sumcheck(transcript, claim, 3, &vec![None; tau.len()])?;
    let words = transcript.next_scalars(OUTPUT_WORDS)?;
    let inputs = transcript.next_scalars(INPUT_WORDS)?;
    if transcript.checked() {
        let own = dot(&weights[..OUTPUT_WORDS], &words) + dot(&w_in[..INPUT_WORDS], &inputs);
        let previous = PREV_WORDS.iter().zip(w_prev).map(|(&w, &e)| e * words[w]).sum::<E>();
        require(
            eq_eval(tau, &point) * own + next_eval(&point, tau) * previous == value,
            VerifierError::KeccakShift,
        )?;
    }
    Ok((point, words, inputs))
}

fn walk(bytecode: &Bytecode, public_input: &[u8; 32], proof: &[u8], checked: bool) -> Result<Summary, VerifierError> {
    let public_input = Digest(*public_input);
    let mut transcript = Transcript::new(proof, bytecode.fiat_shamir_iv, public_input, checked);

    // 1] memory log-size, table row counts, and log-inv-rate in WHIR
    let announced = transcript.next_scalars(2 + N_TABLES)?;
    require(
        announced.iter().all(|value| value.c1 == 0),
        VerifierError::AnnouncedHighLimb,
    )?;
    let log_memory = announced[0].c0;
    let table_rows: Vec<u64> = announced[1..1 + N_TABLES].iter().map(|value| value.c0).collect();
    let log_inverse_rate = announced[1 + N_TABLES].c0;
    require(
        (MIN_LOG_INV_RATE as u64..=MAX_LOG_INV_RATE as u64).contains(&log_inverse_rate),
        VerifierError::PcsInverseRate,
    )?;
    let layout = build_layout(bytecode, log_memory, &table_rows)?;
    require(
        (MIN_STACKED_LOG..=MAX_STACKED_LOG).contains(&layout.stack_log),
        VerifierError::CommittedSize,
    )?;

    // 2] parse WHIR commitment: one Merkle root (its OOD sample follows, outside the PCS).
    let halves = transcript.next_scalars(2)?;
    let root = Digest::from_halves(halves[0], halves[1]);
    let ood = read_ood(&mut transcript, layout.stack_log, OOD_GRINDING_BITS)?;

    // 3] Bus: one batched GKR over the push, pull and count trees, then the leaf decomposition, which leaves each table
    // a degree-2 claim per tree.
    let bus = verify_bus_balance(&layout, &mut transcript)?;

    // 4] One batched (back-loaded) "table sumcheck" over every table, at the bus point, proving the target the
    // trees' leaf claims derive and that constraints vanish. Every table takes a disjoint range of xi powers for its
    // constraints, then one power per bus tree, shared by every table. The batch is degree n_powers - 1 in xi.
    let n_constraints: usize = layout.tables.iter().map(|table| table.n_constraints()).sum();
    let n_powers = n_constraints + N_TREES;
    transcript.grind_check(grinding_bits(n_powers as u128 - 1))?;
    let xi = transcript.sample();
    let xi_powers = powers(xi, n_powers);
    let (constraint_powers, form_powers) = xi_powers.split_at(n_constraints);
    let target = dot(form_powers, &bus.totals);
    let evaluations = table_sumcheck(
        &layout.tables,
        &layout.table_log_heights,
        &bus.forms,
        constraint_powers,
        form_powers,
        &bus.point,
        target,
        &mut transcript,
    )?;
    let mut claims = bus.claims;
    for (base, (point, values)) in GLOBAL_COLUMN_BASES.into_iter().zip(&evaluations) {
        claims.extend(values.iter().enumerate().map(|(local, &value)| ColumnClaim {
            column: base + local,
            point: point.clone(),
            value,
        }));
    }

    // 5] binding the public input: each memory limb's claim is that limb's public line at the challenge, which the verifier
    // evaluates itself, so the prover sends nothing. A line: numerator one, no grind.
    let public_challenge = transcript.sample();
    let (first, second) = public_input.halves();
    let mut public_point = vec![E::ZERO; layout.placements[MEMORY_0].expect("memory is committed").variables];
    public_point[0] = public_challenge;
    let public_pairs = [(first.c0, second.c0), (first.c1, second.c1)];
    for (column, (low, high)) in [MEMORY_0, MEMORY_1].into_iter().zip(public_pairs) {
        claims.push(ColumnClaim {
            column,
            point: public_point.clone(),
            value: multilinear_eval(&[K(low), K(high)], &[public_challenge])?,
        });
    }

    // 6] KECCAK validity. The table's claims on its output words and on the previous
    // row's output lanes become one claim on the output words at a fresh point (`verify_shift`), which is the reduction's
    // claim on the permutation's output: they leave the batch, their columns having no placement.
    let (point, values) = &evaluations[OP_KECCAK];
    let keccak_start = transcript.scalars_read();
    let (instance, output, input) = verify_shift(
        &mut transcript,
        point,
        &values[KECCAK_OUT..KECCAK_OUT + OUTPUT_WORDS],
        &values[KECCAK_INW..KECCAK_INW + INPUT_WORDS],
        &values[KECCAK_PREV..KECCAK_PREV + PREV_WORDS.len()],
    )?;
    let openings = verify_keccak(&mut transcript, layout.keccak, &instance, &output, &input)?;
    let keccak_scalars = keccak_start..transcript.scalars_read();

    // 7] Ring-switching: the inputs' slices, then the committed states' and input words'. Those claims are supported
    // on q_keccak's region of the stack, so their weights carry the placement's selector, and they lead the batch,
    // taking the first powers.
    let qkeccak = layout.placements[QKECCAK].expect("q_keccak is committed");
    let mut stack_claims: Vec<StackClaim> = ring_switch(vec![openings.inputs, openings.values], &mut transcript)?
        .into_iter()
        .map(|(target, weight)| -> StackClaim {
            (
                Box::new(move |x| qkeccak.eq_above(x) * weight(&x[..qkeccak.variables])),
                target,
            )
        })
        .collect();
    stack_claims.extend(claims.iter().filter_map(|claim| claim.on_stack(&layout)));
    stack_claims.push(ood);
    verify_stacked_opening(
        &mut transcript,
        root,
        layout.stack_log,
        layout.stack_lanes,
        log_inverse_rate as usize,
        &stack_claims,
    )?;

    // 8] The bus's bytecode claim, last: a pass over the bytecode.
    if transcript.checked() {
        require(
            layout.bytecode.evaluate(&bus.bytecode_point)? == bus.bytecode_value,
            VerifierError::BytecodeValue,
        )?;
    }
    let read = transcript.finish()?;
    Ok(Summary {
        log_memory: layout.log_memory,
        table_rows,
        log_inv_rate: log_inverse_rate as usize,
        bytecode_point: bus.bytecode_point,
        keccak_scalars,
        read,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn verify_keccak_batch_rejects_overflowing_log_steps() {
        assert_eq!(
            verify_keccak_batch(&[0; 32], usize::MAX, 12, MIN_LOG_INV_RATE, &[]),
            Err(VerifierError::CommittedSize)
        );
    }
}

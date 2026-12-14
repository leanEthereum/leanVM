//! Pins the portable `verifier` crate against `cpu::prove` on the shared fixture: it accepts the honest proof at every
//! rate, replays it to the summary `cpu::verify` leaves, and rejects tampered scalars at the expected check. The Lean
//! transcription (`formal/Statement/Verifier/`) is pinned against this crate by `formal/`'s differential tests.

use crate::fixture::fixture;
use lean_vm_core::cpu::prove;
use verifier::{VerifierError, replay_unchecked, verify_execution};

/// The replay reads out of an honest proof what verifying it leaves.
#[test]
fn replay_reads_the_summary_unchecked() {
    let fixture = fixture();
    assert_eq!(
        replay_unchecked(fixture.program.bytecode(), &fixture.public_input_bytes, &fixture.proof).as_ref(),
        Ok(&fixture.summary)
    );
}

/// The proof verifies at every rate: each walks other rows of the tabulated query counts and another ladder of level
/// rates.
#[test]
fn verifies_at_every_rate() {
    let fixture = fixture();
    for log_inv_rate in 1..=4 {
        let proof = match log_inv_rate {
            1 => fixture.proof.clone(),
            _ => {
                prove(&fixture.program, &[], fixture.public_input, log_inv_rate)
                    .unwrap()
                    .0
            }
        };
        assert_eq!(
            verify_execution(fixture.program.bytecode(), &fixture.public_input_bytes, &proof).map(|_| ()),
            Ok(()),
            "rate {log_inv_rate}"
        );
    }
}

/// A tampered scalar fails the check that reads it: a high limb on an announced size, each check of the Keccak reduction
/// tripped by the scalar it reads last, and in the WHIR opening the last level's OOD value, a coefficient of the folded
/// polynomial and a query nonce, each caught by the grind that follows it, and the last tail scalar by the terminal
/// check.
#[test]
fn tampers_fail_their_check() {
    let fixture = fixture();
    // A sumcheck round of degree 2 or 3 sends two scalars.
    let round = 2;
    // The reduction's stream: the committed outputs' claim, then each layer opening on its product polynomial and
    // ending on three evaluations. The opening follows: a sumcheck over the step and the slot, then the slices.
    const PRODUCT_COEFFICIENTS: usize = 47; // a product of two degree-23 embeddings
    const SLOT_BITS: usize = 6; // 25 lanes of the 2 segments' states
    const SLICES: usize = 64;
    let keccak = fixture.summary.keccak_scalars.clone();
    let summary = &fixture.summary;
    let layout = verifier::layout::build_layout(
        fixture.program.bytecode(),
        summary.log_memory as u64,
        &summary.table_rows,
    )
    .unwrap();
    let opening = round * (layout.keccak.log_steps + SLOT_BITS) + SLICES;
    let last_layer = keccak.end - opening;
    // The WHIR opening ends the stream. A level is its `k` rounds; below the last, the next root's two halves, the
    // OOD value and the query nonce; the last, the `2^mu` coefficients of the folded polynomial, the query nonce,
    // then the tail rounds.
    let folds = verifier::derive_config(layout.stack_log, 1).unwrap().folds;
    let mu = layout.stack_log - folds.iter().sum::<usize>();
    let stream = &summary.read.scalars;
    let end = stream.len();
    let tail = round * mu;
    let final_level = round * folds[folds.len() - 1] + (1 << mu) + 1 + tail;
    // The roots' first halves in the stream, each 32 bytes of the proof rather than two scalars: the commitment's,
    // after the announced sizes (the memory, every table and the rate), then each level's but the last.
    let mut roots = vec![verifier::layout::N_TABLES + 2];
    let mut level_end = end - final_level;
    for &k in folds[..folds.len() - 1].iter().rev() {
        roots.push(level_end - 4);
        level_end -= 4 + round * k;
    }
    let byte = |position: usize| 24 * position - 16 * roots.iter().filter(|&&r| r + 2 <= position).count();
    let cases = [
        (0, VerifierError::AnnouncedHighLimb),
        (end - final_level - 2, VerifierError::GrindingNonce),
        (end - tail - 2, VerifierError::GrindingNonce),
        (end - tail - 1, VerifierError::GrindingNonce),
        (end - 1, VerifierError::WhirTerminal),
        (keccak.start + PRODUCT_COEFFICIENTS, VerifierError::KeccakProduct),
        (last_layer - 1, VerifierError::KeccakLayer),
        (keccak.end - SLICES, VerifierError::KeccakOpening),
        (keccak.end - 1, VerifierError::KeccakOpening),
    ];
    // The scalars come first, 24 bytes each and a root 32, the openings after them.
    for (position, error) in cases {
        let at = byte(position) + 16;
        // A tamper that the query grind after it lets through moves every later challenge and fails elsewhere: each
        // case takes the first tamper that reaches its check: one of the top limb's low bits.
        let found = (1..=64u64).any(|delta| {
            let mut proof = fixture.proof.clone();
            let top = u64::from_le_bytes(proof[at..at + 8].try_into().unwrap()) ^ delta;
            proof[at..at + 8].copy_from_slice(&top.to_le_bytes());
            verify_execution(fixture.program.bytecode(), &fixture.public_input_bytes, &proof) == Err(error)
        });
        assert!(found, "no tamper of scalar {position} fails with {error}");
    }
}

/// A flipped bit fails the proof, at pseudo-random positions over the whole of it.
#[test]
fn a_flipped_bit_anywhere_fails() {
    let fixture = fixture();
    let mut state = 0x9E37_79B9_7F4A_7C15u64;
    for _ in 0..256 {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        let mut proof = fixture.proof.clone();
        let at = (state % proof.len() as u64) as usize;
        proof[at] ^= 1 << (state >> 61);
        assert!(
            verify_execution(fixture.program.bytecode(), &fixture.public_input_bytes, &proof).is_err(),
            "byte {at}"
        );
    }
}

/// The index side's value at `r` (the memory term) and each of the pointer columns' bit-slices, tampered, is rejected.
#[test]
fn tampered_link_values_fail() {
    let fixture = fixture();
    let summary = &fixture.summary;
    assert_eq!(summary.values_at_r.len(), 1);
    assert_eq!(summary.bit_slices.len(), 64);
    // The scalars come first, 24 bytes each, the commitment's root (two scalars of the summary) 32.
    let root = verifier::layout::N_TABLES + 2;
    let byte = |position: usize| 24 * position - if position >= root + 2 { 16 } else { 0 };
    for position in summary.values_at_r.clone().chain(summary.bit_slices.clone()) {
        let mut proof = fixture.proof.clone();
        proof[byte(position) + 8] ^= 1;
        assert!(
            verify_execution(fixture.program.bytecode(), &fixture.public_input_bytes, &proof).is_err(),
            "scalar {position}"
        );
    }
}

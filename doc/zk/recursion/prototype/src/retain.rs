//! One ordinary outer proof. Nothing about discarded attempts is part of the
//! output. The driver reports diagnostics privately for benchmark runs.

use crate::{P, filter, opening::Streams, profiles, tape, wide};
use isa::Prover;
use std::io::Read;
use verifier::{E, VerifierError, layout::Layout};

#[cfg(feature = "bounded")]
const _: () = assert!(fiat_shamir_prover::NONCE_LIMIT == 1 << 25);

/// A slow run consumes at most 2^480 attempts, including the first one.
fn advance(count: &mut [u32; 15]) -> bool {
    for limb in count {
        *limb = limb.wrapping_add(1);
        if *limb != 0 {
            return true;
        }
    }
    false
}

pub fn controls() {
    let mut final_two = [u32::MAX; 15];
    final_two[0] -= 1;
    assert!(advance(&mut final_two));
    assert!(!advance(&mut final_two));
    assert_eq!(final_two, [0; 15]);
    assert!(!profiles::joint::fast_route(&mut std::io::repeat(0)));
}

/// Only the input streams for the check of the child persist across attempts.
/// The private stream models independent uniform bytes throughout the run.
pub fn sample(
    schedule: &wide::Large,
    check: &Layout<'_>,
    hints: &Streams,
    pi: [E; 2],
    public: [u8; 32],
    stream: &mut impl Read,
) -> Option<Vec<u8>> {
    let _sample = tracing::info_span!("large_retained").entered();
    let fast = profiles::joint::fast_route(stream);
    let mut counter = [0; 15];
    loop {
        let mut trial = hints.clone();
        schedule.randomize(&mut trial, stream);
        let (outer, stats) = P::prove(&schedule.program, &trial, pi, 4).unwrap();
        drop(trial);
        assert_eq!(stats.table_heights, wide::ROWS);
        assert_eq!(stats.memory_used, 1 << 27);
        let result = tracing::info_span!("large_verify")
            .in_scope(|| verifier::verify_execution(check.bytecode, &public, &outer));
        let passed = match result {
            Ok(summary) => {
                assert_eq!(summary.log_memory, 27);
                let c = tape::read(check, public, &summary);
                let weights = tracing::info_span!("large_public_weights")
                    .in_scope(|| profiles::joint::check(&c, &schedule.tests, !fast));
                weights && filter::large(&c, check, &schedule.arithmetic)
            }
            Err(VerifierError::GrindingNonce) => false,
            Err(err) => panic!("verification failed: {err}"),
        };
        if fast {
            println!("large attempt {}, fast {fast}, tests pass {passed}", counter[0] + 1);
        } else {
            println!("large attempt on slow path, tests pass {passed}");
        }
        if passed {
            return Some(outer);
        }
        if !advance(&mut counter) || (fast && counter[0] == 1 << 26) {
            return None;
        }
    }
}

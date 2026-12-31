//! `soundness-verifier-dos`: what a peer's proof can make a verifier spend. `aggregate` replays an untrusted child
//! with `replay_unchecked` before anything checks it, and a node verifies what peers send, so neither may cost more
//! than a bound linear in the proof's size, whatever sizes it announces.
//!
//! The adversary announces sizes up to the caps and fills the rest with random bytes. A replay reads the same number
//! of bytes for every proof with that front, whatever the back holds, so a bisection on the length finds the proof
//! the replay walks to its end: the deepest walk those sizes buy, measured in both walks.

use super::draw;
use crate::mutate_proof::{check_only, judge_forgery};
use crate::resources::{measure, within};
use crate::{Ctx, Finding, Outcome, Source, catch};
use std::time::Duration;
use verifier::{E, MAX_LOG_MEMORY, MAX_TABLE_LOG, VerifierError};

/// A walk may hold this much beyond a multiple of the proof's length, and take this long beyond a multiple of it. A
/// real denial of service is far past both; the slack absorbs a loaded machine.
const BASE_BYTES: usize = 1 << 29;
const BYTES_PER_BYTE: usize = 64;
const BASE_TIME: Duration = Duration::from_secs(10);
const NANOS_PER_BYTE: u64 = 2000;

/// A size near the cap `2^cap_log`, or past it.
fn big(src: &mut Source, cap_log: usize) -> u64 {
    match src.below(5) {
        0 => 1 << src.below(cap_log + 1),
        1 => (1 << src.below(cap_log + 1)) + 1,
        2 => (1u64 << cap_log) - src.below(3) as u64,
        3 => (1u64 << cap_log) + src.below(3) as u64,
        _ => src.edgy_u64(),
    }
}

pub fn run(src: &mut Source, ctx: &Ctx) -> Outcome {
    let Some(honest) = draw(src, ctx)? else {
        return Ok(());
    };
    let bytecode = honest.fixture.program.bytecode();
    // The announcement: the memory's log size, the table row counts, the rate.
    let mut sizes: Vec<u64> = std::iter::once(honest.summary.log_memory as u64)
        .chain(honest.summary.table_rows.iter().copied())
        .chain([honest.log_inv_rate as u64])
        .collect();
    let last = sizes.len() - 1;
    let announce =
        |sizes: &[u64]| -> Vec<u8> { sizes.iter().flat_map(|&size| E::new(size, 0, 0).to_bytes()).collect() };
    if src.bool() {
        // Each of some sizes in turn, grown to the largest the verifier admits with the others: an admitted
        // announcement walks on to read the root, which an announcement alone lacks.
        let admitted = |sizes: &[u64]| {
            catch(|| verifier::replay_unchecked(bytecode, &honest.public_input, &announce(sizes)))
                .map(|walk| walk == Err(VerifierError::ProofExhausted))
                .map_err(|(m, l)| Finding::panic(&m, &l).in_context(&format!("replay_unchecked: sizes {sizes:?}")))
        };
        for _ in 0..src.range(1, last) {
            let i = src.below(last);
            let mut hi = if i == 0 { 64 } else { 1 << 40 };
            while sizes[i] + 1 < hi {
                let lo = sizes[i];
                sizes[i] = lo + (hi - lo) / 2;
                if !admitted(&sizes)? {
                    (sizes[i], hi) = (lo, sizes[i]);
                }
            }
        }
        ctx.note("dos: sizes grown to the door");
    } else {
        for _ in 0..src.range(1, sizes.len()) {
            let i = src.below(sizes.len());
            sizes[i] = match i {
                0 if src.chance(3, 4) => MAX_LOG_MEMORY as u64 - src.below(4) as u64,
                0 => big(src, 6),
                _ if i == last => src.below(6) as u64,
                _ => big(src, MAX_TABLE_LOG),
            };
        }
    }
    let front = announce(&sizes);
    let max = 1usize << src.range(12, 24);
    let mut tail = vec![0u8; max];
    src.rng().fill(&mut tail);
    let proof_of = |len: usize| [&front[..], &tail[..len]].concat();
    let replay = |len: usize| {
        catch(|| verifier::replay_unchecked(bytecode, &honest.public_input, &proof_of(len)))
            .map_err(|(m, l)| Finding::panic(&m, &l).in_context(&format!("replay_unchecked: sizes {sizes:?}")))
    };
    let (walk, usage) = measure(|| replay(max));
    let walk = walk?;
    within(
        "replay_unchecked of a garbage proof",
        usage,
        budget_bytes(front.len() + max),
        budget_time(front.len() + max),
    )?;
    // Bisect to the length the walk reads entirely.
    let len = match walk {
        Err(VerifierError::ProofNotConsumed) => {
            let (mut short, mut long) = (0, max);
            loop {
                if long - short <= 1 {
                    break None;
                }
                let mid = short + (long - short) / 2;
                match replay(mid)? {
                    Ok(_) => break Some(mid),
                    Err(VerifierError::ProofExhausted) => short = mid,
                    Err(VerifierError::ProofNotConsumed) => long = mid,
                    Err(e) => {
                        ctx.note(format!("dos: bisection stopped by {e:?}"));
                        break None;
                    }
                }
            }
        }
        Ok(_) => Some(max),
        Err(e) => {
            ctx.note(format!(
                "dos: walk of 2^{} bytes stopped by {e:?}",
                max.trailing_zeros()
            ));
            if check_only(e) {
                return Err(Finding::high(
                    format!("replay: a replay failed a check: {e:?}"),
                    format!("sizes {sizes:?}"),
                ));
            }
            None
        }
    };
    let Some(len) = len else {
        return Ok(());
    };
    ctx.note(format!("dos: complete walk of 2^{} bytes", (front.len() + len).ilog2()));
    let proof = proof_of(len);
    let context = format!("sizes {sizes:?}, {} bytes", proof.len());
    let (verdict, usage) = measure(|| judge_forgery(bytecode, &honest.public_input, &proof, &context));
    within(
        "verify and replay of a garbage proof",
        usage,
        budget_bytes(proof.len()),
        2 * budget_time(proof.len()),
    )?;
    ctx.note(format!("dos: complete walk rejected {:?}", verdict?));
    Ok(())
}

fn budget_bytes(len: usize) -> usize {
    BASE_BYTES + BYTES_PER_BYTE * len
}

fn budget_time(len: usize) -> Duration {
    BASE_TIME + Duration::from_nanos(NANOS_PER_BYTE * len as u64)
}

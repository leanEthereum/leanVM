//! `diff-garbage`: garbage against a test program's statement or the guest's: random bytes, or an announcement on the
//! caps' edges followed by random bytes or by an honest proof's tail. Every verifier rejects, the port within time
//! near `crates/verifier`'s.

use super::{Placement, judge};
use crate::honest::fixtures;
use crate::{Ctx, Finding, Outcome, Source};
use aggregation::unified_guest;
use verifier::E;

pub fn run(src: &mut Source, ctx: &Ctx) -> Outcome {
    let all = fixtures(ctx);
    let (name, program, public_input, honest) = if all.is_empty() || src.chance(1, 4) {
        let mut public_input = [0u8; 32];
        public_input.copy_from_slice(&src.bytes(32));
        ("guest".to_string(), unified_guest(), public_input, None)
    } else {
        let fixture = src.pick(all);
        let public_input = lean_vm_core::cpu::public_input_bytes(&fixture.public_input);
        // Its proof at the lowest rate, if an earlier case cached it.
        let honest = src.chance(1, 3).then(|| fixture.proof(verifier::MIN_LOG_INV_RATE));
        (fixture.name.clone(), &fixture.program, public_input, honest)
    };
    let mut proof = Vec::new();
    if src.chance(3, 4) {
        // The memory's log size, the row counts, the rate.
        for _ in 0..2 + verifier::layout::N_TABLES {
            let x = match src.below(5) {
                0 => E::new(src.below(64) as u64, 0, 0),
                1 => E::new(1 << src.below(40), 0, 0),
                2 => E::new(src.edgy_u64(), 0, 0),
                3 => E::new(src.below(8) as u64, 0, 0),
                _ => src.scalar(),
            };
            proof.extend(x.to_bytes());
        }
    }
    let announced = 24 * (2 + verifier::layout::N_TABLES);
    match honest {
        Some(honest) if src.chance(2, 3) && honest.len() > announced => {
            let tail = if src.bool() {
                // The honest proof under another announcement.
                honest[proof.len().min(honest.len())..].to_vec()
            } else {
                // The honest announcement, then random bytes about as long as its proof.
                proof = honest[..announced].to_vec();
                let len = (honest.len() - announced + src.below(65)).saturating_sub(32);
                src.bulk(len)
            };
            proof.extend(tail);
            if proof == honest {
                return Ok(());
            }
            ctx.note("garbage after an honest announcement or before an honest tail");
        }
        _ => {
            let len = src.edgy_usize(1 << 18);
            proof.extend(src.bulk(len));
        }
    }
    let context = format!("{name}, garbage");
    let verdicts = judge(ctx, program, &public_input, &proof, Placement::draw(src), &context)?;
    if verdicts.accepted() {
        return Err(Finding::critical("soundness: garbage verifies", context));
    }
    Ok(())
}

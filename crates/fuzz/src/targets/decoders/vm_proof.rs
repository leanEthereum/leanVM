//! `decode-vm-proof`: garbage leanVM proofs against a test program's statement: random bytes, or an announcement on
//! the caps' edges followed by random bytes. No walk panics, none is accepted, and the two walks agree.

use crate::honest::fixtures;
use crate::mutate_proof::judge_forgery;
use crate::{Ctx, Outcome, Source};
use verifier::E;

pub fn run(src: &mut Source, ctx: &Ctx) -> Outcome {
    let all = fixtures(ctx);
    if all.is_empty() {
        return Ok(());
    }
    let fixture = src.pick(all);
    let public_input = lean_vm_core::cpu::public_input_bytes(&fixture.public_input);
    let mut proof = Vec::new();
    if src.chance(3, 4) {
        // The memory's log size, the row counts, the rate.
        for _ in 0..2 + verifier::layout::N_TABLES {
            let x = match src.below(4) {
                0 => E::new(src.below(64) as u64, 0, 0),
                1 => E::new(1 << src.below(40), 0, 0),
                2 => E::new(src.edgy_u64(), 0, 0),
                _ => src.scalar(),
            };
            proof.extend(x.to_bytes());
        }
    }
    let len = src.edgy_usize(1 << 16);
    proof.extend(src.bulk(len));
    let error = judge_forgery(
        fixture.program.bytecode(),
        &public_input,
        &proof,
        &format!("fixture {}", fixture.name),
    )?;
    ctx.note(format!("garbage rejected {error:?}"));
    Ok(())
}

//! `soundness-proof-mutate`: one to three edits of an honest proof, each aimed at a token its verifier reads. Every
//! byte is read and bound, so every changed proof must be rejected, and `replay_unchecked` must agree with
//! `verify_execution` on where the proof stops being walkable. A splice of two honest proofs of one statement at two
//! rates can give one of them back, which verifies rightly.

use super::draw;
use crate::mutate_proof::{judge_forgery, mutate};
use crate::{Ctx, Outcome, Severity, Source};

pub fn run(src: &mut Source, ctx: &Ctx) -> Outcome {
    let Some(honest) = draw(src, ctx)? else {
        return Ok(());
    };
    let other = if src.chance(1, 4) {
        draw(src, ctx)?.map(|o| o.proof)
    } else {
        None
    };
    let mut proof = honest.proof.to_vec();
    let mut edits = Vec::new();
    for _ in 0..src.range(1, 3) {
        // Tokens of the honest proof: after an edit that moves bytes they are approximate, which is still an edit.
        let (edited, what) = mutate(&proof, &honest.tokens, src, other);
        proof = edited;
        edits.push(what);
    }
    if proof == honest.proof {
        return Ok(());
    }
    ctx.note(format!("edit {}", edits[0]));
    let context = format!(
        "fixture {} at rate {}, edits {}",
        honest.fixture.name,
        honest.log_inv_rate,
        edits.join(", ")
    );
    let bytecode = honest.fixture.program.bytecode();
    match judge_forgery(bytecode, &honest.public_input, &proof, &context) {
        Ok(error) => ctx.note(format!("{} rejected {error:?}", edits[0])),
        Err(finding) if finding.severity == Severity::Critical && honest.is_honest(ctx, &proof)? => {
            ctx.note("edits give an honest proof back");
        }
        Err(finding) => return Err(finding),
    }
    Ok(())
}

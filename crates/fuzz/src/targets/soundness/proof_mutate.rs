//! `soundness-proof-mutate`: one to three edits of an honest proof, each aimed at a token its verifier reads. Every
//! byte is read and bound, so every changed proof must be rejected, and `replay_unchecked` must agree with
//! `verify_execution` on where the proof stops being walkable.

use super::draw;
use crate::mutate_proof::{judge_forgery, mutate};
use crate::{Ctx, Outcome, Source};

pub fn run(src: &mut Source, ctx: &Ctx) -> Outcome {
    let Some(honest) = draw(src, ctx)? else {
        return Ok(());
    };
    // A proof to splice from, of another statement: one of this statement is honest whatever its rate.
    let other = match src.chance(1, 4) {
        true => draw(src, ctx)?.filter(|o| !o.same_statement(honest)).map(|o| o.proof),
        false => None,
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
    let error = judge_forgery(
        honest.fixture.program.bytecode(),
        &honest.public_input,
        &proof,
        &context,
    )?;
    ctx.note(format!("{} rejected {error:?}", edits[0]));
    Ok(())
}

//! `diff-proof`: an honest proof of a test program or of the guest at a drawn rate, as it is, against another
//! statement, or with one to three edits at its tokens (`soundness-proof-mutate`'s), through the three verifiers.

use super::{Placement, judge};
use crate::honest::fixtures;
use crate::mutate_proof::{Part, mutate};
use crate::targets::soundness::draw;
use crate::{Ctx, Finding, Outcome, Source};

pub fn run(src: &mut Source, ctx: &Ctx) -> Outcome {
    let Some(honest) = draw(src, ctx)? else {
        return Ok(());
    };
    let placement = Placement::draw(src);
    let context = format!("{} at rate {}", honest.name, honest.log_inv_rate);
    match src.below(8) {
        0 => {
            ctx.note("honest");
            let verdicts = judge(
                ctx,
                honest.program,
                &honest.public_input,
                honest.proof,
                placement,
                &context,
            )?;
            if !verdicts.accepted() {
                return Err(Finding::high("diff: crates/verifier rejects an honest proof", context));
            }
        }
        1 => {
            // Another statement: a bit of the public input, or another program.
            let all = fixtures(ctx);
            let (program, mut public_input, what) = if all.is_empty() || src.bool() {
                (honest.program, honest.public_input, "public input")
            } else {
                let other = src.pick(all);
                (&other.program, honest.public_input, "program")
            };
            if what == "public input" || src.chance(1, 4) {
                let bit = src.below(256);
                public_input[bit / 8] ^= 1 << (bit % 8);
            }
            let same =
                public_input == honest.public_input && program.stacked_bytecode() == honest.program.stacked_bytecode();
            ctx.note(format!("another {what}"));
            let context = format!("{context}, another {what}");
            let verdicts = judge(ctx, program, &public_input, honest.proof, placement, &context)?;
            match (verdicts.accepted(), same) {
                (true, false) => {
                    return Err(Finding::critical(
                        "diff: a proof verifies against another statement",
                        context,
                    ));
                }
                (false, true) => return Err(Finding::high("diff: crates/verifier rejects an honest proof", context)),
                _ => {}
            }
        }
        _ => {
            let other = if src.chance(1, 4) {
                draw(src, ctx)?.map(|o| o.proof)
            } else {
                None
            };
            let mut proof = honest.proof.to_vec();
            let mut edits = Vec::new();
            if src.chance(1, 6) {
                // Bytes inserted or removed where the transcript ends and the openings, read from the back, begin: only
                // the check that the two cursors meet sees an insertion.
                let boundary = (honest.tokens.iter())
                    .filter(|t| !matches!(t.part, Part::Leaf | Part::Sibling))
                    .map(|t| t.at + t.len)
                    .max()
                    .unwrap_or(0);
                let n = if src.bool() {
                    24 * src.range(1, 2)
                } else {
                    src.range(1, 64)
                };
                if src.chance(3, 4) {
                    let extra = src.bulk(n);
                    proof.splice(boundary..boundary, extra);
                    edits.push("boundary insert".to_string());
                } else {
                    proof.drain(boundary.saturating_sub(n)..boundary);
                    edits.push("boundary delete".to_string());
                }
            } else {
                for _ in 0..src.range(1, 3) {
                    let (edited, what) = mutate(&proof, &honest.tokens, src, other);
                    proof = edited;
                    edits.push(what);
                }
            }
            if proof == honest.proof {
                return Ok(());
            }
            ctx.note(format!("edit {}", edits[0]));
            let context = format!("{context}, edits {}", edits.join(", "));
            let verdicts = judge(ctx, honest.program, &honest.public_input, &proof, placement, &context)?;
            if verdicts.accepted() && !honest.is_honest(ctx, &proof)? {
                return Err(Finding::critical("soundness: a forged leanVM proof verifies", context));
            }
        }
    }
    Ok(())
}

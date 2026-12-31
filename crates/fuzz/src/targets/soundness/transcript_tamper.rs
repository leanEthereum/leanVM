//! `soundness-transcript-tamper`: a prover that forges one to three of the scalars it sends and then goes on honestly
//! from the challenges the forgery gives (`fiat_shamir_prover::tamper`), so the proof is Fiat-Shamir consistent and
//! only the checks the forged messages feed can catch it. The hook is in the build's own prover, so these proofs are
//! made in the base tier. The prover may refuse or panic on its own forgery: a malicious prover owes nothing. A proof it
//! gives must be rejected, by `verify_execution` for a leanVM proof and by `lean_pcs::verify` for a leanPCS opening.

use super::draw;
use crate::mutate_proof::{Part, judge_forgery};
use crate::{Ctx, Finding, Outcome, Source, catch};
use dispatch::{__with_tier, Tier};
use fiat_shamir_prover::tamper;
use primitives::field::F192;
use std::cell::Cell;
use std::rc::Rc;

/// The forgeries: each sent scalar's index and what it is XORed with, and whether one fired with a change.
fn forgeries(src: &mut Source, sent: usize) -> (Vec<(usize, F192)>, Rc<Cell<bool>>) {
    let sent = sent.max(1);
    let forged = (0..src.range(1, 3))
        .map(|_| {
            let index = match src.below(4) {
                0 => src.below(sent.min(8)),
                1 => sent - 1 - src.below(sent.min(16)),
                _ => src.below(sent),
            };
            let delta = match src.below(3) {
                0 => {
                    let (bit, mut limbs) = (src.below(192), [0; 3]);
                    limbs[bit / 64] = 1 << (bit % 64);
                    F192::from_limbs(limbs)
                }
                1 => F192::ONE,
                _ => src.f192(),
            };
            (index, delta)
        })
        .collect();
    (forged, Rc::new(Cell::new(false)))
}

/// Arms the forgeries for the next prover this thread creates.
fn arm(forged: Vec<(usize, F192)>, fired: Rc<Cell<bool>>) {
    tamper::arm(Box::new(move |index, x| {
        let delta = (forged.iter().filter(|f| f.0 == index)).fold(F192::ZERO, |sum, f| sum + f.1);
        if delta != F192::ZERO {
            fired.set(true);
        }
        x + delta
    }));
}

pub fn run(src: &mut Source, ctx: &Ctx) -> Outcome {
    if src.chance(1, 3) {
        lean_pcs(src, ctx)
    } else {
        lean_vm(src, ctx)
    }
}

fn lean_vm(src: &mut Source, ctx: &Ctx) -> Outcome {
    let Some(honest) = draw(src, ctx)? else {
        return Ok(());
    };
    let sent = honest
        .tokens
        .iter()
        .filter(|t| matches!(t.part, Part::Announced | Part::Scalar))
        .count();
    let (forged, fired) = forgeries(src, sent);
    let context = format!(
        "fixture {} at rate {}, forged {forged:?}",
        honest.fixture.name, honest.log_inv_rate
    );
    let fixture = honest.fixture;
    arm(forged, fired.clone());
    let proved = catch(|| {
        __with_tier(Tier::base, || {
            crate::honest::prove(
                &fixture.program,
                &fixture.witness,
                fixture.public_input,
                honest.log_inv_rate,
            )
        })
    });
    tamper::disarm();
    let proof = match proved {
        Ok(Ok((proof, _))) => proof,
        Ok(Err(_)) => {
            ctx.note("forging prover refused");
            return Ok(());
        }
        Err(_) => {
            ctx.note("forging prover panicked");
            return Ok(());
        }
    };
    if !fired.get() {
        ctx.note("forgery not reached");
        return Ok(());
    }
    let error = judge_forgery(fixture.program.bytecode(), &honest.public_input, &proof, &context)?;
    ctx.note(format!("forged leanVM proof rejected {error:?}"));
    Ok(())
}

fn lean_pcs(src: &mut Source, ctx: &Ctx) -> Outcome {
    let n = lean_pcs::MIN_VARIABLES + src.below(3);
    let words = src.bulk_u64(1 << n);
    let point: Vec<verifier::E> = (0..n).map(|_| src.scalar()).collect();
    let sent = if src.bool() { 16 } else { 256 };
    let (forged, fired) = forgeries(src, sent);
    let context = format!("leanPCS opening of 2^{n} words, forged {forged:?}");
    arm(forged, fired.clone());
    let opened = catch(|| __with_tier(Tier::base, || lean_pcs::open(lean_pcs::commit(words), &point)));
    tamper::disarm();
    let Ok((claim, proof)) = opened else {
        ctx.note("forging leanPCS prover panicked");
        return Ok(());
    };
    if !fired.get() {
        ctx.note("leanPCS forgery not reached");
        return Ok(());
    }
    let accepted =
        catch(|| lean_pcs::verify(&claim, &proof)).map_err(|(m, l)| Finding::panic(&m, &l).in_context(&context))?;
    if accepted {
        return Err(Finding::critical(
            "soundness: a forged leanPCS opening verifies",
            context,
        ));
    }
    ctx.note(format!("forged leanPCS opening rejected, n {n}"));
    Ok(())
}

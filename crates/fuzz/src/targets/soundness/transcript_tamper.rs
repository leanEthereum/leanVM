//! `soundness-transcript-tamper`: a prover that forges one to three of the scalars it sends, grinding nonces included,
//! and then goes on honestly from the challenges the forgery gives (`fiat_shamir_prover::tamper`), so the proof is
//! Fiat-Shamir consistent and only the checks the forged messages feed can catch it. Or a prover that proves one
//! program's run, or one public input, under another statement's transcript, so only the checks that bind the statement
//! can. The hook is in the build's own prover, so these proofs are made in the base tier. The prover may refuse or panic
//! on its own forgery: a malicious prover owes nothing. A proof it gives must be rejected, by `verify_execution` for a
//! leanVM proof and by `lean_pcs::verify` for a leanPCS opening.

use super::draw;
use crate::honest::fixtures;
use crate::mutate_proof::{Part, judge_forgery};
use crate::{Ctx, Finding, Outcome, Source, catch};
use aggregation::OutputClaims;
use aggregation::signers_cache::get_lean_sphincs_signers;
use dispatch::{__with_tier, Tier};
use fiat_shamir_prover::tamper;
use primitives::field::F192;
use std::cell::Cell;
use std::collections::HashMap;
use std::rc::Rc;
use std::sync::{Mutex, OnceLock};

/// The forgeries: each sent scalar's index, drawn in one of `regions` (ranges of sent indices, so every stage's checks
/// get forged messages), and what it is XORed with; and whether one fired with a change.
fn forgeries(src: &mut Source, regions: &[std::ops::Range<usize>]) -> (Vec<(usize, F192)>, Rc<Cell<bool>>) {
    let forged = (0..src.range(1, 3))
        .map(|_| {
            let region = src.pick(regions).clone();
            let len = region.len().max(1);
            let index = region.start
                + match src.below(3) {
                    0 => src.below(len.min(4)),
                    1 => len - 1 - src.below(len.min(4)),
                    _ => src.below(len),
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

/// The stages of a leanVM proof as ranges of sent scalars: the announcement, the bus and table sumcheck, the Keccak
/// reduction, the ring switch and stacked opening. Sent scalars are the transcript's scalars but the roots.
fn regions(honest: &super::Honest) -> Vec<std::ops::Range<usize>> {
    let mut sent = 0;
    let mut sent_at_read = Vec::new();
    for token in &honest.tokens {
        match token.part {
            Part::Announced | Part::Scalar | Part::Nonce => {
                sent_at_read.push(sent);
                sent += 1;
            }
            Part::Digest => sent_at_read.extend([sent, sent]),
            Part::Leaf | Part::Sibling => {}
        }
    }
    let at = |i: usize| sent_at_read.get(i).copied().unwrap_or(sent);
    let announced = 2 + honest.summary.table_rows.len();
    let keccak = &honest.summary.keccak_scalars;
    vec![
        0..announced,
        announced..at(keccak.start),
        at(keccak.start)..at(keccak.end),
        at(keccak.end)..sent,
    ]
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
    match src.below(6) {
        0 | 1 => lean_pcs(src, ctx),
        2 => other_statement(src, ctx),
        _ => lean_vm(src, ctx),
    }
}

fn lean_vm(src: &mut Source, ctx: &Ctx) -> Outcome {
    let Some(honest) = draw(src, ctx)? else {
        return Ok(());
    };
    let (forged, fired) = forgeries(src, &regions(honest));
    let context = format!("{} at rate {}, forged {forged:?}", honest.name, honest.log_inv_rate);
    arm(forged, fired.clone());
    let proved = catch(|| {
        __with_tier(Tier::base, || match honest.fixture {
            Some(fixture) => crate::honest::prove(
                &fixture.program,
                &fixture.witness,
                fixture.public_input,
                honest.log_inv_rate,
            )
            .map(|(proof, _)| Proof::Vm(proof)),
            // The guest's proof of a fresh aggregate, the first prover the aggregation creates.
            None => {
                let signers = get_lean_sphincs_signers(1);
                aggregation::aggregate(
                    &[],
                    vec![],
                    signers,
                    vec![],
                    None,
                    OutputClaims::All,
                    honest.log_inv_rate,
                )
                .map(|(claims, proof, _)| Proof::Aggregate(claims, proof))
                .map_err(|e| e.to_string())
            }
        })
    });
    tamper::disarm();
    let proof = match proved {
        Ok(Ok(proof)) => proof,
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
    match proof {
        Proof::Vm(proof) => {
            let error = judge_forgery(honest.program.bytecode(), &honest.public_input, &proof, &context)?;
            ctx.note(format!("forged leanVM proof rejected {error:?}"));
        }
        Proof::Aggregate(claims, proof) => {
            if catch(|| proof.verify(&claims)).map_err(|(m, l)| Finding::panic(&m, &l).in_context(&context))? {
                return Err(Finding::critical("soundness: a forged guest proof verifies", context));
            }
            ctx.note("forged guest proof rejected");
        }
    }
    Ok(())
}

/// What a forging prover gave: a test program's proof, or an aggregate whose guest proof is forged.
enum Proof {
    Vm(Vec<u8>),
    Aggregate(aggregation::AggregateClaims, aggregation::AggregateProof),
}

fn lean_pcs(src: &mut Source, ctx: &Ctx) -> Outcome {
    let n = lean_pcs::MIN_VARIABLES + src.below(3);
    let words = src.bulk_u64(1 << n);
    let point: Vec<verifier::E> = (0..n).map(|_| src.scalar()).collect();
    let sent = lean_pcs_sent(n)?.len();
    let (forged, fired) = forgeries(src, std::slice::from_ref(&(0..sent)));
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

/// What an opening of `2^n` words sends, in order, from one honest opening: its shape fixes it.
fn lean_pcs_sent(n: usize) -> Result<&'static [Part], Finding> {
    static CACHE: OnceLock<Mutex<HashMap<usize, &'static [Part]>>> = OnceLock::new();
    let cache = CACHE.get_or_init(Default::default);
    if let Some(&sent) = cache.lock().unwrap().get(&n) {
        return Ok(sent);
    }
    let context = format!("honest leanPCS opening of 2^{n} words");
    let point: Vec<verifier::E> = (0..n).map(|i| verifier::E::new(i as u64 + 2, 1, 0)).collect();
    let (claim, proof) = catch(|| lean_pcs::open(lean_pcs::commit((0..1 << n).collect()), &point))
        .map_err(|(m, l)| Finding::panic(&m, &l).in_context(&context))?;
    let replay = lean_pcs::replay(&claim, &proof)
        .map_err(|e| Finding::high(format!("honest leanPCS opening rejected: {e:?}"), context))?;
    let sent: Vec<Part> = (replay.scalars.iter())
        .map(|s| {
            if s.c1 == 0 && s.c2 == 0 && s.c0 < 1 << 32 {
                Part::Nonce
            } else {
                Part::Scalar
            }
        })
        .collect();
    let sent: &'static [Part] = Box::leak(sent.into_boxed_slice());
    cache.lock().unwrap().insert(n, sent);
    Ok(sent)
}

/// A fixture's run proved under another statement's seed: another program's bytecode of the same length, another
/// public input, or both. Verified against the seed's statement, it must be rejected.
fn other_statement(src: &mut Source, ctx: &Ctx) -> Outcome {
    let Some(honest) = draw(src, ctx)? else {
        return Ok(());
    };
    let Some(fixture) = honest.fixture else {
        return Ok(());
    };
    let len = fixture.program.stacked_bytecode().len();
    let alike: Vec<_> = (fixtures(ctx).iter())
        .filter(|f| {
            f.program.stacked_bytecode().len() == len
                && f.program.stacked_bytecode() != fixture.program.stacked_bytecode()
        })
        .collect();
    let (program, what) = if alike.is_empty() || src.chance(1, 3) {
        (&fixture.program, "public input")
    } else {
        (&src.pick(&alike).program, "program")
    };
    let public_input = if what == "public input" || src.chance(1, 3) {
        lean_vm_core::cpu::public_input_bytes(&src.public_input())
    } else {
        honest.public_input
    };
    if program.stacked_bytecode() == fixture.program.stacked_bytecode() && public_input == honest.public_input {
        return Ok(());
    }
    let context = format!(
        "fixture {} at rate {} under another {what}",
        fixture.name, honest.log_inv_rate
    );
    let words = |bytes: [u8; 32]| verifier::Digest(bytes).words();
    tamper::arm_seed(words(program.bytecode().fiat_shamir_iv()), words(public_input));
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
    let Ok(Ok((proof, _))) = proved else {
        ctx.note("prover under another statement refused");
        return Ok(());
    };
    let error = judge_forgery(program.bytecode(), &public_input, &proof, &context)?;
    ctx.note(format!("proof under another {what} rejected {error:?}"));
    Ok(())
}

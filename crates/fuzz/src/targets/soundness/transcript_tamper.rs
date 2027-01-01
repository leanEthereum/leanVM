//! `soundness-transcript-tamper`: a prover that forges one to three of the scalars it sends, grinding nonces included,
//! and then goes on honestly from the challenges the forgery gives (`fiat_shamir_prover::tamper`), so the proof is
//! Fiat-Shamir consistent and only the checks the forged messages feed can catch it. Or a prover that proves one
//! program's run, or one public input, under another statement's transcript, so only the checks that bind the
//! statement can. The hook is in the build's own prover, so these proofs are made in the base tier. The prover may
//! refuse or panic on its own forgery: a malicious prover owes nothing. A proof it gives must be rejected, by
//! `verify_execution` for a leanVM proof and by `lean_pcs::verify` for a leanPCS opening, but when it forged nonces
//! only: another nonce that passes the grind, which one in `2^bits` does, gives a valid proof of the true statement.

use super::{draw, in_base, prove_in_base};
use crate::honest::fixtures;
use crate::mutate_proof::{Part, judge_forgery};
use crate::{Ctx, Finding, Outcome, Severity, Source, catch};
use aggregation::OutputClaims;
use aggregation::signers_cache::get_lean_sphincs_signers;
use fiat_shamir_prover::tamper;
use primitives::field::F192;
use std::cell::Cell;
use std::collections::HashMap;
use std::rc::Rc;
use std::sync::{Mutex, OnceLock};

/// A set of sent scalars forgeries aim at, and whether only a scalar's top limb changes: a leanPCS root's high half,
/// whose top limb the verifier must find zero.
struct Aim {
    indices: Vec<usize>,
    top_limb: bool,
}

impl Aim {
    fn all(indices: impl IntoIterator<Item = usize>) -> Self {
        Self {
            indices: indices.into_iter().collect(),
            top_limb: false,
        }
    }
}

/// The forgeries: one to three sent scalars, each drawn in one of `aims`, and what it is XORed with; and whether one
/// fired with a change.
fn forgeries(src: &mut Source, aims: &[Aim]) -> (Vec<(usize, F192)>, Rc<Cell<bool>>) {
    let aims: Vec<&Aim> = aims.iter().filter(|aim| !aim.indices.is_empty()).collect();
    let forged = (0..src.range(1, 3))
        .map(|_| {
            let aim = *src.pick(&aims);
            let len = aim.indices.len();
            let index = aim.indices[match src.below(3) {
                0 => src.below(len.min(4)),
                1 => len - 1 - src.below(len.min(4)),
                _ => src.below(len),
            }];
            let delta = match src.below(3) {
                _ if aim.top_limb => F192::new(0, 0, src.edgy_u64().max(1)),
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

/// The stages of a leanVM proof as sets of sent scalars: the announcement, the bus and table sumcheck, the Keccak
/// reduction, the ring switch and stacked opening; and the grinding nonces, too few for a uniform draw to hit. Sent
/// scalars are the transcript's scalars but the roots.
fn regions(honest: &super::Honest) -> Vec<Aim> {
    let mut sent = 0;
    let mut sent_at_read = Vec::new();
    let mut nonces = Vec::new();
    for token in &honest.tokens {
        match token.part {
            Part::Announced | Part::Scalar | Part::Nonce => {
                if token.part == Part::Nonce {
                    nonces.push(sent);
                }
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
        Aim::all(0..announced),
        Aim::all(announced..at(keccak.start)),
        Aim::all(at(keccak.start)..at(keccak.end)),
        Aim::all(at(keccak.end)..sent),
        Aim::all(nonces),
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
    match src.below(7) {
        0 | 1 => lean_pcs(src, ctx),
        2 => other_statement(src, ctx),
        3 => final_level(src, ctx),
        _ => lean_vm(src, ctx),
    }
}

fn lean_vm(src: &mut Source, ctx: &Ctx) -> Outcome {
    let Some(honest) = draw(src, ctx)? else {
        return Ok(());
    };
    let aims = regions(honest);
    let (forged, fired) = forgeries(src, &aims);
    // The last region is the nonces.
    let nonces_only = forged
        .iter()
        .all(|f| aims.last().is_some_and(|nonces| nonces.indices.contains(&f.0)));
    let context = format!("{} at rate {}, forged {forged:?}", honest.name, honest.log_inv_rate);
    arm(forged, fired.clone());
    let proved = match honest.fixture {
        Some(fixture) => prove_in_base(fixture, honest.log_inv_rate).map(|proved| proved.map(Proof::Vm)),
        // The guest's proof of a fresh aggregate, the first prover the aggregation creates.
        None => in_base(|| {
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
        }),
    };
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
        Proof::Vm(proof) => match judge_forgery(honest.program.bytecode(), &honest.public_input, &proof, &context) {
            Ok(error) => ctx.note(format!("forged leanVM proof rejected {error:?}")),
            Err(f) if nonces_only && f.severity == Severity::Critical => ctx.note("forged nonces pass the grind"),
            Err(f) => return Err(f),
        },
        Proof::Aggregate(claims, proof) => {
            if catch(|| proof.verify(&claims)).map_err(|f| f.in_context(&context))? {
                if nonces_only {
                    ctx.note("forged nonces pass the grind");
                    return Ok(());
                }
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

/// A drawn polynomial of `2^n` words, `n` among the three smallest sizes, and a point to open it at.
fn polynomial(src: &mut Source) -> (usize, Vec<u64>, Vec<verifier::E>) {
    let n = lean_pcs::MIN_VARIABLES + src.below(3);
    let words = src.bulk_u64(1 << n);
    let point = (0..n).map(|_| src.scalar()).collect();
    (n, words, point)
}

fn lean_pcs(src: &mut Source, ctx: &Ctx) -> Outcome {
    let (n, words, point) = polynomial(src);
    let sent = lean_pcs_sent(n)?;
    let of = |part: Part| (0..sent.len()).filter(move |&i| sent[i] == part);
    let aims = [
        Aim::all(0..sent.len()),
        Aim::all(of(Part::Nonce)),
        Aim {
            indices: of(Part::Digest).collect(),
            top_limb: true,
        },
    ];
    let (forged, fired) = forgeries(src, &aims);
    let nonces_only = forged.iter().all(|f| sent[f.0] == Part::Nonce);
    let context = format!("leanPCS opening of 2^{n} words, forged {forged:?}");
    arm(forged, fired.clone());
    let opened = in_base(|| lean_pcs::open(lean_pcs::commit(words), &point));
    tamper::disarm();
    let Ok((claim, proof)) = opened else {
        ctx.note("forging leanPCS prover panicked");
        return Ok(());
    };
    if !fired.get() {
        ctx.note("leanPCS forgery not reached");
        return Ok(());
    }
    if catch(|| lean_pcs::verify(&claim, &proof)).map_err(|f| f.in_context(&context))? {
        if nonces_only {
            ctx.note("forged nonces pass the grind");
            return Ok(());
        }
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
        .map_err(|f| f.in_context(&context))?;
    let replay = lean_pcs::replay(&claim, &proof)
        .map_err(|e| Finding::high(format!("honest leanPCS opening rejected: {e:?}"), context))?;
    let sent: Vec<Part> = (replay.scalars.iter())
        .map(|s| match (s.c1, s.c2) {
            (0, 0) if s.c0 < 1 << 32 => Part::Nonce,
            // A root's high half: its last two words and a zero.
            (c1, 0) if c1 != 0 => Part::Digest,
            _ => Part::Scalar,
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
    let proved = prove_in_base(fixture, honest.log_inv_rate);
    tamper::disarm();
    let Ok(Ok(proof)) = proved else {
        ctx.note("prover under another statement refused");
        return Ok(());
    };
    let error = judge_forgery(program.bytecode(), &public_input, &proof, &context)?;
    ctx.note(format!("proof under another {what} rejected {error:?}"));
    Ok(())
}

/// A prover committing its final WHIR level to another polynomial and honest otherwise
/// (`pcs::whir::__corrupt_final_level`): only the final level's queries can catch it, in a leanVM proof or a leanPCS
/// opening.
fn final_level(src: &mut Source, ctx: &Ctx) -> Outcome {
    let seed = src.u64();
    if src.bool() {
        let (n, words, point) = polynomial(src);
        pcs::whir::__corrupt_final_level(Some(seed));
        let opened = in_base(|| lean_pcs::open(lean_pcs::commit(words), &point));
        if pcs::whir::__corrupt_final_level(None).is_some() {
            ctx.note("leanPCS final level not reached");
            return Ok(());
        }
        let Ok((claim, proof)) = opened else {
            ctx.note("corrupting leanPCS prover panicked");
            return Ok(());
        };
        let context = format!("leanPCS opening of 2^{n} words, final level corrupted from {seed:#x}");
        let verdict = catch(|| lean_pcs::verify_with(&claim, &lean_pcs::config(n).unwrap(), &proof))
            .map_err(|f| f.in_context(&context))?;
        match verdict {
            Ok(()) => {
                return Err(Finding::critical(
                    "soundness: a leanPCS opening with a corrupted final level verifies",
                    context,
                ));
            }
            Err(e) => ctx.note(format!("corrupted leanPCS final level rejected {e:?}")),
        }
        return Ok(());
    }
    let Some(honest) = draw(src, ctx)? else {
        return Ok(());
    };
    let Some(fixture) = honest.fixture else {
        return Ok(());
    };
    pcs::whir::__corrupt_final_level(Some(seed));
    let proved = prove_in_base(fixture, honest.log_inv_rate);
    if pcs::whir::__corrupt_final_level(None).is_some() {
        ctx.note("final level not reached");
        return Ok(());
    }
    let Ok(Ok(proof)) = proved else {
        ctx.note("corrupting prover refused");
        return Ok(());
    };
    let context = format!(
        "{} at rate {}, final level corrupted from {seed:#x}",
        honest.name, honest.log_inv_rate
    );
    let error = judge_forgery(honest.program.bytecode(), &honest.public_input, &proof, &context)?;
    ctx.note(format!("corrupted final level rejected {error:?}"));
    Ok(())
}

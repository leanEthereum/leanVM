//! `diff-forge`: a malicious prover's proofs, each failing few checks, where a check the port left out would show: one
//! to three sent scalars forged with the prover staying Fiat-Shamir consistent after (`fiat_shamir_prover::tamper`),
//! a run proved under another statement's seed, the final WHIR level corrupted (`pcs::whir::__corrupt_final_level`),
//! or a word of the committed witness edited (`lean_vm_core::cpu::tamper`). The guest's are proved through an
//! aggregate and also judged as the bindings check an aggregate.

use super::{Placement, judge};
use crate::honest::fixtures;
use crate::mutate_proof::Part;
use crate::targets::soundness::{Honest, draw};
use crate::{Ctx, Finding, Outcome, Source, catch};
use aggregation::OutputClaims;
use aggregation::signers_cache::get_lean_sphincs_signers;
use dispatch::{__with_tier, Tier};
use isa::Program;
use primitives::field::{F64, F192};

/// The sent scalars, by region: the announcement, the bus and tables, the Keccak reduction, the opening, the nonces.
fn regions(honest: &Honest) -> Vec<Vec<usize>> {
    let (mut sent, mut at_read, mut nonces) = (0, Vec::new(), Vec::new());
    for token in &honest.tokens {
        match token.part {
            Part::Announced | Part::Scalar | Part::Nonce => {
                if token.part == Part::Nonce {
                    nonces.push(sent);
                }
                at_read.push(sent);
                sent += 1;
            }
            Part::Digest => at_read.extend([sent, sent]),
            Part::Leaf | Part::Sibling => {}
        }
    }
    let at = |i: usize| at_read.get(i).copied().unwrap_or(sent);
    let announced = 2 + honest.summary.table_rows.len();
    let keccak = &honest.summary.keccak_scalars;
    [
        (0..announced).collect(),
        (announced..at(keccak.start)).collect(),
        (at(keccak.start)..at(keccak.end)).collect(),
        (at(keccak.end)..sent).collect(),
        nonces,
    ]
    .into_iter()
    .filter(|r: &Vec<usize>| !r.is_empty())
    .collect()
}

/// What the forging prover is told to do.
enum Forgery {
    Scalars(Vec<(usize, F192)>),
    /// The IV's program, the seed's IV and public input.
    Seed(&'static Program, [u64; 4], [u64; 4]),
    FinalLevel(u64),
    Witness(u64),
}

impl Forgery {
    fn draw(src: &mut Source, ctx: &Ctx, honest: &Honest) -> Self {
        match src.below(8) {
            0..=3 => {
                let regions = regions(honest);
                Self::Scalars(
                    (0..src.range(1, 3))
                        .map(|_| {
                            let region = src.pick(&regions);
                            let len = region.len();
                            let index = region[match src.below(3) {
                                0 => src.below(len.min(4)),
                                1 => len - 1 - src.below(len.min(4)),
                                _ => src.below(len),
                            }];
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
                        .collect(),
                )
            }
            4 => {
                let all = fixtures(ctx);
                let program = if all.is_empty() || src.bool() {
                    honest.program
                } else {
                    &src.pick(all).program
                };
                let mut public_input = honest.public_input;
                if src.chance(3, 4) {
                    public_input = lean_vm_core::cpu::public_input_bytes(&src.public_input());
                }
                let words = |bytes: [u8; 32]| verifier::Digest(bytes).words();
                Self::Seed(program, words(program.bytecode().fiat_shamir_iv()), words(public_input))
            }
            5 => Self::FinalLevel(src.u64()),
            _ => Self::Witness(src.u64()),
        }
    }

    fn name(&self) -> &'static str {
        match self {
            Self::Scalars(_) => "scalars",
            Self::Seed(..) => "seed",
            Self::FinalLevel(_) => "final level",
            Self::Witness(_) => "witness",
        }
    }

    /// Arms the hook; the next prover on this thread takes it.
    fn arm(&self) {
        match self {
            Self::Scalars(forged) => {
                let forged = forged.clone();
                fiat_shamir_prover::tamper::arm(Box::new(move |index, x| {
                    x + (forged.iter().filter(|f| f.0 == index)).fold(F192::ZERO, |sum, f| sum + f.1)
                }));
            }
            Self::Seed(_, iv, public_input) => fiat_shamir_prover::tamper::arm_seed(*iv, *public_input),
            Self::FinalLevel(seed) => {
                pcs::whir::__corrupt_final_level(Some(*seed));
            }
            &Self::Witness(seed) => lean_vm_core::cpu::tamper::arm(Box::new(move |stack, windows, _| {
                let mut rng = crate::source::Rng::new(seed);
                let placed: Vec<(usize, usize)> = windows.iter().flatten().copied().collect();
                if placed.is_empty() {
                    return;
                }
                let (offset, log) = placed[rng.index(placed.len())];
                let row = offset + rng.index(1 << log);
                stack[row] = F64(match rng.below(3) {
                    0 => stack[row].0 ^ (1 << rng.below(64)),
                    1 => stack[row].0.wrapping_add(1),
                    _ => rng.next_u64(),
                });
            })),
        }
    }
}

fn disarm() {
    fiat_shamir_prover::tamper::disarm();
    lean_vm_core::cpu::tamper::disarm();
    pcs::whir::__corrupt_final_level(None);
}

pub fn run(src: &mut Source, ctx: &Ctx) -> Outcome {
    let Some(honest) = draw(src, ctx)? else {
        return Ok(());
    };
    let forgery = Forgery::draw(src, ctx, honest);
    let placement = Placement::draw(src);
    let context = format!(
        "{} at rate {}, forged {}",
        honest.name,
        honest.log_inv_rate,
        forgery.name()
    );
    forgery.arm();
    // The hooks are in the build's own tier.
    let proved = catch(|| {
        __with_tier(Tier::base, || match honest.fixture {
            Some(fixture) => crate::honest::prove(
                &fixture.program,
                &fixture.witness,
                fixture.public_input,
                honest.log_inv_rate,
            )
            .map(|(proof, _)| (None, proof)),
            None => {
                let signers = get_lean_sphincs_signers(1);
                let aggregated = aggregation::aggregate(
                    &[],
                    vec![],
                    signers,
                    vec![],
                    None,
                    OutputClaims::All,
                    honest.log_inv_rate,
                );
                let (claims, proof, _) = aggregated.map_err(|e| e.to_string())?;
                let mut inner = Vec::new();
                proof.__verify_with(&claims, |_, _, bytes| {
                    inner = bytes.to_vec();
                    true
                });
                Ok((Some((claims, proof)), inner))
            }
        })
    });
    disarm();
    let (aggregate, proof) = match proved {
        Ok(Ok(proved)) => proved,
        Ok(Err(_)) | Err(_) => {
            ctx.note(format!("forging prover refused, {}", forgery.name()));
            return Ok(());
        }
    };
    if proof == honest.proof {
        ctx.note(format!("forgery not reached, {}", forgery.name()));
        return Ok(());
    }
    // A test program's run proved under another seed is judged against the seed's statement; an aggregate against its
    // own.
    let (program, public_input) = match &forgery {
        Forgery::Seed(program, _, public_input) if honest.fixture.is_some() => {
            let mut bytes = [0u8; 32];
            for (k, word) in public_input.iter().enumerate() {
                bytes[8 * k..8 * k + 8].copy_from_slice(&word.to_le_bytes());
            }
            (*program, bytes)
        }
        _ => (honest.program, honest.public_input),
    };
    let verdicts = judge(ctx, program, &public_input, &proof, placement, &context)?;
    ctx.note(format!("forged {}", forgery.name()));
    if verdicts.accepted() && !matches!(forgery, Forgery::Witness(_)) {
        // Only a witness edit may be to a word a valid witness holds anything in.
        return Err(Finding::critical("soundness: a forged leanVM proof verifies", context));
    }
    if let Some((claims, aggregate)) = aggregate {
        super::aggregate::judge_aggregate(&claims, &aggregate, placement, &context)?;
    }
    Ok(())
}

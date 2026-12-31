//! The `soundness` group: a malicious prover against the native verifier. Each target starts from an honest proof of a
//! compiled test program ([`crate::honest::fixtures`]) or of the recursion guest, and changes one thing a verifier
//! must notice: the proof's bytes, a transcript message the prover then stays consistent with, or the statement.
//! Accepting any of them is Critical.

use crate::honest::{Fixture, fixtures};
use crate::mutate_proof::{Token, agree, queries, tokens, walk_both};
use crate::{Cost, Ctx, Finding, Source, Target, catch};
use aggregation::{AggregateClaims, AggregateProof, OutputClaims, unified_guest};
use dispatch::{__with_tier, Tier};
use isa::Program;
use std::collections::HashMap;
use std::sync::{Mutex, OnceLock};
use verifier::Summary;

pub mod dos;
pub mod keccak_batch;
pub mod proof_mutate;
pub mod transcript_tamper;
pub mod witness_tamper;
pub mod wrong_statement;

pub static TARGETS: &[&Target] = &[
    &Target {
        name: "soundness-proof-mutate",
        about: "edits of an honest proof at its parsed tokens (announced sizes, scalars, digests, nonces, leaves, siblings), truncations and splices: verify rejects, and replay_unchecked agrees with it",
        cost: Cost::Medium,
        run: proof_mutate::run,
    },
    &Target {
        name: "soundness-transcript-tamper",
        about: "a prover forging sent scalars and staying Fiat-Shamir consistent after, for leanVM proofs and leanPCS openings: the verifier rejects",
        cost: Cost::Medium,
        run: transcript_tamper::run,
    },
    &Target {
        name: "soundness-wrong-statement",
        about: "an honest proof against another public input, another program or an edited bytecode: verify rejects",
        cost: Cost::Medium,
        run: wrong_statement::run,
    },
    &Target {
        name: "soundness-verifier-dos",
        about: "garbage proofs announcing sizes up to the caps, grown to a complete walk: verify and replay_unchecked stay within time and memory linear in the proof, and never accept",
        cost: Cost::Medium,
        run: dos::run,
    },
    &Target {
        name: "soundness-witness-tamper",
        about: "a prover editing one or two words of its committed witness (a table row, memory, counts, Keccak states) and proving it as honest: the proof is rejected unless the word is free",
        cost: Cost::Medium,
        run: witness_tamper::run,
    },
    &Target {
        name: "soundness-keccak-batch",
        about: "a Keccak batch proved alone (verify_keccak_batch): the honest proof verifies, and an edited or cut proof, a forged scalar and another shape are rejected",
        cost: Cost::Medium,
        run: keccak_batch::run,
    },
];

/// An honest proof under attack: what it proves, its rate, bytes, summary and tokens, and the test program it proves
/// if it is one (else it is the recursion guest's proof of an aggregate).
pub struct Honest {
    pub name: String,
    pub program: &'static Program,
    pub public_input: [u8; 32],
    pub fixture: Option<&'static Fixture>,
    pub log_inv_rate: usize,
    pub proof: &'static [u8],
    pub summary: Summary,
    pub tokens: Vec<Token>,
}

impl Honest {
    /// Whether `proof` is an honest proof of this statement, the same bytecode and public input, at some rate. Every
    /// tier proves alike, so one honest proof per fixture and rate covers them.
    pub fn is_honest(&self, ctx: &Ctx, proof: &[u8]) -> Result<bool, Finding> {
        if self.fixture.is_none() {
            // A leaf aggregate's statement does not depend on the rate.
            for rate in verifier::MIN_LOG_INV_RATE..=verifier::MAX_LOG_INV_RATE {
                let guest = honest(ctx, GUEST, rate)?;
                if guest.public_input == self.public_input && guest.proof == proof {
                    return Ok(true);
                }
            }
            return Ok(false);
        }
        for fixture in fixtures(ctx) {
            if lean_vm_core::cpu::public_input_bytes(&fixture.public_input) != self.public_input
                || fixture.program.stacked_bytecode() != self.program.stacked_bytecode()
            {
                continue;
            }
            for rate in verifier::MIN_LOG_INV_RATE..=verifier::MAX_LOG_INV_RATE {
                let honest = catch(|| fixture.proof(rate))?;
                if honest == proof {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }
}

/// `f` in the base tier, which holds the provers' tamper hooks, a panic a finding.
fn in_base<T>(f: impl FnOnce() -> T) -> Result<T, Finding> {
    catch(|| __with_tier(Tier::base, f))
}

/// `fixture`'s run proved at `log_inv_rate` in the base tier.
fn prove_in_base(fixture: &Fixture, log_inv_rate: usize) -> Result<Result<Vec<u8>, String>, Finding> {
    in_base(|| {
        crate::honest::prove(&fixture.program, &fixture.witness, fixture.public_input, log_inv_rate)
            .map(|(proof, _)| proof)
    })
}

/// The key of the guest's proofs in the cache, beside the fixtures' indices.
const GUEST: usize = usize::MAX;

/// The proof of a drawn test program, or sometimes of the guest, at a drawn rate, its walks checked once: it
/// verifies, replays to the same summary, and tokenizes. `None` if there is no fixture.
pub fn draw(src: &mut Source, ctx: &Ctx) -> Result<Option<&'static Honest>, Finding> {
    let all = fixtures(ctx);
    let guest = all.is_empty() || src.chance(1, 6);
    let index = if guest { GUEST } else { src.below(all.len()) };
    let rate = if src.chance(1, 2) {
        verifier::MIN_LOG_INV_RATE
    } else {
        src.log_inv_rate()
    };
    honest(ctx, index, rate).map(Some)
}

/// The guest's proof of an aggregate of one leanSPHINCS claim at `log_inv_rate`, its program and public input, read
/// from the campaign directory if it still verifies, else aggregated and written there.
fn guest_proof(ctx: &Ctx, log_inv_rate: usize) -> ([u8; 32], Vec<u8>) {
    let path = |ext: &str| ctx.path(&format!("soundness/aggregate-rate{log_inv_rate}.{ext}"));
    let read = || {
        let claims = AggregateClaims::from_bytes(&std::fs::read(path("claims")).ok()?)?;
        let proof = AggregateProof::from_bytes(&std::fs::read(path("proof")).ok()?)?;
        proof.verify(&claims).then_some((claims, proof))
    };
    let (claims, proof) = read().unwrap_or_else(|| {
        let signers = aggregation::signers_cache::get_lean_sphincs_signers(1);
        let (claims, proof, _) =
            aggregation::aggregate(&[], vec![], signers, vec![], None, OutputClaims::All, log_inv_rate)
                .expect("an honest aggregate");
        crate::write_atomic(&path("claims"), claims.to_bytes());
        crate::write_atomic(&path("proof"), proof.to_bytes());
        (claims, proof)
    });
    let mut statement = None;
    proof.__verify_with(&claims, |_, public_input, bytes| {
        statement = Some((*public_input, bytes.to_vec()));
        true
    });
    statement.expect("sorted claims reach the VM proof")
}

pub fn honest(ctx: &Ctx, index: usize, log_inv_rate: usize) -> Result<&'static Honest, Finding> {
    static CACHE: OnceLock<Mutex<HashMap<(usize, usize), &'static Honest>>> = OnceLock::new();
    let cache = CACHE.get_or_init(Default::default);
    if let Some(&honest) = cache.lock().unwrap().get(&(index, log_inv_rate)) {
        return Ok(honest);
    }
    let (name, program, public_input, fixture, proof): (String, &'static Program, _, _, &'static [u8]) =
        if index == GUEST {
            let context = format!("the guest's aggregate at rate {log_inv_rate}");
            let (public_input, proof) = catch(|| guest_proof(ctx, log_inv_rate)).map_err(|f| f.in_context(&context))?;
            ("guest".into(), unified_guest(), public_input, None, proof.leak())
        } else {
            let fixture = &fixtures(ctx)[index];
            let context = format!("fixture {} at rate {log_inv_rate}", fixture.name);
            let proof = catch(|| fixture.proof(log_inv_rate)).map_err(|f| f.in_context(&context))?;
            let public_input = lean_vm_core::cpu::public_input_bytes(&fixture.public_input);
            (
                fixture.name.clone(),
                &fixture.program,
                public_input,
                Some(fixture),
                proof,
            )
        };
    let context = format!("{name} at rate {log_inv_rate}");
    let (verdict, replay) = walk_both(program.bytecode(), &public_input, proof, &context)?;
    agree(&verdict, &replay, &context)?;
    let summary = verdict.map_err(|e| Finding::high(format!("honest proof rejected: {e:?}"), context.clone()))?;
    let openings: Vec<_> = summary.read.openings.iter().map(|paths| queries(paths)).collect();
    let announced = 2 + summary.table_rows.len();
    let tokens = tokens(proof, &summary.read.scalars, announced, &openings, 32)
        .ok_or_else(|| Finding::low("fuzzer: an honest proof does not tokenize", context))?;
    let honest: &'static Honest = Box::leak(Box::new(Honest {
        name,
        program,
        public_input,
        fixture,
        log_inv_rate,
        proof,
        summary,
        tokens,
    }));
    cache.lock().unwrap().insert((index, log_inv_rate), honest);
    Ok(honest)
}

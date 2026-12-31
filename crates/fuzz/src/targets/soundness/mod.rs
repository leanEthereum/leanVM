//! The `soundness` group: a malicious prover against the native verifier. Each target starts from an honest proof of a
//! compiled test program ([`crate::honest::fixtures`]) and changes one thing a verifier must notice: the proof's bytes,
//! a transcript message the prover then stays consistent with, or the statement. Accepting any of them is Critical.

use crate::honest::{Fixture, fixtures};
use crate::mutate_proof::{Token, queries, tokens};
use crate::{Cost, Ctx, Finding, Source, Target, catch};
use std::collections::HashMap;
use std::sync::{Mutex, OnceLock};
use verifier::Summary;

pub mod dos;
pub mod proof_mutate;
pub mod transcript_tamper;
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
];

/// An honest proof under attack: its fixture, rate, bytes, public input bytes, summary and tokens.
pub struct Honest {
    pub fixture: &'static Fixture,
    pub log_inv_rate: usize,
    pub proof: &'static [u8],
    pub public_input: [u8; 32],
    pub summary: Summary,
    pub tokens: Vec<Token>,
}

impl Honest {
    /// Whether `proof` is an honest proof of this statement, the same bytecode and public input, at some rate. Every
    /// tier proves alike, so one honest proof per fixture and rate covers them.
    pub fn is_honest(&self, ctx: &Ctx, proof: &[u8]) -> Result<bool, Finding> {
        for fixture in fixtures(ctx) {
            if fixture.public_input != self.fixture.public_input
                || fixture.program.stacked_bytecode() != self.fixture.program.stacked_bytecode()
            {
                continue;
            }
            for rate in verifier::MIN_LOG_INV_RATE..=verifier::MAX_LOG_INV_RATE {
                let honest = catch(|| fixture.proof(rate)).map_err(|(m, l)| Finding::panic(&m, &l))?;
                if honest == proof {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }
}

/// The proof of a drawn fixture at a drawn rate, its walks checked once: it verifies, replays to the same summary,
/// and tokenizes. `None` if there is no fixture.
pub fn draw(src: &mut Source, ctx: &Ctx) -> Result<Option<&'static Honest>, Finding> {
    let all = fixtures(ctx);
    if all.is_empty() {
        return Ok(None);
    }
    let index = src.below(all.len());
    let rate = if src.chance(1, 2) {
        verifier::MIN_LOG_INV_RATE
    } else {
        src.log_inv_rate()
    };
    honest(ctx, index, rate).map(Some)
}

pub fn honest(ctx: &Ctx, index: usize, log_inv_rate: usize) -> Result<&'static Honest, Finding> {
    static CACHE: OnceLock<Mutex<HashMap<(usize, usize), &'static Honest>>> = OnceLock::new();
    if let Some(&honest) = CACHE
        .get_or_init(Default::default)
        .lock()
        .unwrap()
        .get(&(index, log_inv_rate))
    {
        return Ok(honest);
    }
    let fixture = &fixtures(ctx)[index];
    let context = format!("fixture {} at rate {log_inv_rate}", fixture.name);
    let proof = catch(|| fixture.proof(log_inv_rate)).map_err(|(m, l)| Finding::panic(&m, &l).in_context(&context))?;
    let public_input = lean_vm_core::cpu::public_input_bytes(&fixture.public_input);
    let bytecode = fixture.program.bytecode();
    let (verdict, replay) = crate::mutate_proof::walk_both(bytecode, &public_input, proof, &context)?;
    crate::mutate_proof::agree(&verdict, &replay, &context)?;
    let summary = verdict.map_err(|e| Finding::high(format!("honest proof rejected: {e:?}"), context.clone()))?;
    let openings: Vec<_> = summary.read.openings.iter().map(|paths| queries(paths)).collect();
    let announced = 2 + summary.table_rows.len();
    let tokens = tokens(proof, &summary.read.scalars, announced, &openings, 32)
        .ok_or_else(|| Finding::low("fuzzer: an honest proof does not tokenize", context))?;
    let honest: &'static Honest = Box::leak(Box::new(Honest {
        fixture,
        log_inv_rate,
        proof,
        public_input,
        summary,
        tokens,
    }));
    CACHE
        .get()
        .unwrap()
        .lock()
        .unwrap()
        .insert((index, log_inv_rate), honest);
    Ok(honest)
}

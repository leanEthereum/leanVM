//! `diff-aggregate`: the aggregation group's honest children (leaves and nodes of both schemes, leanPCS openings,
//! blobs, every rate), as they are, against other claims, with their VM proof edited at its tokens, or their bytes
//! edited: `AggregateProof::verify` and the bindings' check, `__verify_with` the port or the pinned assembly, agree.

use super::{Placement, asm, judge, port, prepared, tokenize};
use crate::mutate_proof::{Token, mutate};
use crate::targets::aggregation::{Inputs, Node, distinct, fixtures, openings};
use crate::{Ctx, Finding, Outcome, Source, catch};
use aggregation::{AggregateClaims, AggregateProof, unified_guest};
use std::collections::HashMap;
use std::sync::{Mutex, OnceLock};

/// A child's VM statement: its public input, its proof's bytes, their tokens.
struct Statement {
    public_input: [u8; 32],
    proof: Vec<u8>,
    tokens: Vec<Token>,
}

fn statement(index: usize, node: &Node) -> Result<&'static Statement, Finding> {
    static CACHE: OnceLock<Mutex<HashMap<usize, &'static Statement>>> = OnceLock::new();
    let cache = CACHE.get_or_init(Default::default);
    if let Some(&s) = cache.lock().unwrap().get(&index) {
        return Ok(s);
    }
    let mut seen = None;
    node.1.__verify_with(&node.0, |_, public_input, proof| {
        seen = Some((*public_input, proof.to_vec()));
        true
    });
    let context = format!("child {index}");
    let (public_input, proof) =
        seen.ok_or_else(|| Finding::low("fuzzer: a fixture's claims are not sorted", context.clone()))?;
    let tokens = tokenize(unified_guest(), &public_input, &proof, &context)?;
    let s: &'static Statement = Box::leak(Box::new(Statement {
        public_input,
        proof,
        tokens,
    }));
    cache.lock().unwrap().insert(index, s);
    Ok(s)
}

/// `proof` of `claims` by `AggregateProof::verify`, and by `__verify_with` the port and the assembly, as the bindings
/// check it: Critical if one accepts what `verify` rejects, High for the reverse.
pub fn judge_aggregate(
    claims: &AggregateClaims,
    proof: &AggregateProof,
    placement: Placement,
    context: &str,
) -> Result<bool, Finding> {
    let prepared = prepared(unified_guest())?;
    let reference = catch(|| proof.verify(claims)).map_err(|f| f.in_context("AggregateProof::verify"))?;
    let by_port = proof.__verify_with(claims, |_, public_input, bytes| {
        port(prepared, public_input, bytes, placement)
    });
    let by_asm = super::ASM.then(|| {
        proof.__verify_with(claims, |_, public_input, bytes| {
            asm(prepared, public_input, bytes, placement) == Some(true)
        })
    });
    for (who, verdict) in [("the port", Some(by_port)), ("the pinned assembly", by_asm)] {
        match (reference, verdict) {
            (false, Some(true)) => {
                return Err(Finding::critical(
                    format!("diff: an aggregate {who} accepts does not verify"),
                    context.to_string(),
                ));
            }
            (true, Some(false)) => {
                return Err(Finding::high(
                    format!("diff: an aggregate that verifies is refused by {who}"),
                    context.to_string(),
                ));
            }
            _ => {}
        }
    }
    Ok(reference)
}

/// A fresh node over the fixtures, of a drawn shape: its layout is one the fixtures may not reach.
fn fresh(src: &mut Source, ctx: &Ctx) -> Outcome {
    let f = fixtures(ctx)?;
    // Up to 8 children: past them a node's proof holds many GiB, which `aggregate-honest` covers.
    let n_children = if src.bool() { 0 } else { src.size(8) };
    let n_xmss = src.size(f.xmss.len());
    let n_sphincs = src.size(f.sphincs.len());
    let n_pcs = if src.chance(1, 4) { src.range(1, 4) } else { 0 };
    let n_blobs = if src.chance(1, 4) { src.range(1, 4) } else { 0 };
    let inputs = Inputs {
        children: (0..n_children)
            .map(|_| f.children[src.below(f.children.len())].clone())
            .collect(),
        xmss: distinct(src, &f.xmss, n_xmss),
        sphincs: distinct(src, &f.sphincs, n_sphincs),
        lean_pcs: openings(src, n_pcs),
        blobs: (0..n_blobs).map(|_| src.u64()).collect(),
        only: None,
        rate: src.range(aggregation::MIN_LOG_INV_RATE, aggregation::MAX_LOG_INV_RATE),
    };
    if !inputs.fits_memory() {
        ctx.note("past the memory limit");
        return Ok(());
    }
    let context = format!("fresh node: {}", inputs.describe());
    let Ok(Ok((claims, proof))) = catch(|| inputs.aggregate()) else {
        ctx.note("fresh node refused");
        return Ok(());
    };
    ctx.note(format!("fresh node at rate {}", inputs.rate));
    if !judge_aggregate(&claims, &proof, Placement::draw(src), &context)? {
        return Err(Finding::high("diff: an honest node does not verify", context));
    }
    Ok(())
}

pub fn run(src: &mut Source, ctx: &Ctx) -> Outcome {
    if src.chance(1, 10) {
        return fresh(src, ctx);
    }
    let f = fixtures(ctx)?;
    let index = src.below(f.children.len());
    let (claims, proof) = &f.children[index];
    let placement = Placement::draw(src);
    let context = format!("child {index}");
    match src.below(6) {
        0 => {
            ctx.note("honest");
            if !judge_aggregate(claims, proof, placement, &context)? {
                return Err(Finding::high("diff: an honest child does not verify", context));
            }
        }
        1 => {
            // Another child's claims, or one claim dropped.
            let mut edited = f.children[src.below(f.children.len())].0.clone();
            if src.bool() {
                edited = claims.clone();
                match src.below(4) {
                    0 if !edited.lean_xmss.is_empty() => {
                        edited.lean_xmss.remove(src.below(edited.lean_xmss.len()));
                    }
                    1 if !edited.lean_sphincs.is_empty() => {
                        edited.lean_sphincs.remove(src.below(edited.lean_sphincs.len()));
                    }
                    2 if !edited.lean_pcs.is_empty() => {
                        edited.lean_pcs.remove(src.below(edited.lean_pcs.len()));
                    }
                    _ => edited.da_commitment = None,
                }
            }
            ctx.note("other claims");
            let context = format!("{context}, other claims");
            if judge_aggregate(&edited, proof, placement, &context)? && edited != *claims {
                return Err(Finding::critical(
                    "soundness: an aggregate verifies other claims",
                    context,
                ));
            }
        }
        2 => {
            // Its bytes edited.
            let bytes = proof.to_bytes();
            let mut rng = src.rng();
            let edited = crate::source::mutate(&bytes, &mut rng, None);
            let Some(edited_proof) = AggregateProof::from_bytes(&edited) else {
                ctx.note("edited bytes do not decode");
                return Ok(());
            };
            ctx.note("edited bytes");
            let context = format!("{context}, edited bytes");
            if judge_aggregate(claims, &edited_proof, placement, &context)? && edited != bytes {
                return Err(Finding::critical("soundness: an edited aggregate verifies", context));
            }
        }
        _ => {
            // Its VM proof edited at its tokens, through both the VM verifiers and the aggregate's check.
            let s = statement(index, &f.children[index])?;
            let mut edited = s.proof.clone();
            let mut edits = Vec::new();
            for _ in 0..src.range(1, 3) {
                let (e, what) = mutate(&edited, &s.tokens, src, None);
                edited = e;
                edits.push(what);
            }
            if edited == s.proof {
                return Ok(());
            }
            ctx.note(format!("edit {}", edits[0]));
            let context = format!("{context}, edits {}", edits.join(", "));
            let verdicts = judge(ctx, unified_guest(), &s.public_input, &edited, placement, &context)?;
            if verdicts.accepted() {
                return Err(Finding::critical("soundness: a forged leanVM proof verifies", context));
            }
            let bytes = proof.to_bytes();
            let head = &bytes[..bytes.len() - s.proof.len()];
            let forged = AggregateProof::from_bytes(&[head, &edited].concat()).expect("the claim's bytes are kept");
            judge_aggregate(claims, &forged, placement, &context)?;
        }
    }
    Ok(())
}

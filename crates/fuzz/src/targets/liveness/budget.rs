//! `liveness-budget`: a node at or just below the size budget (`NODE_BUDGET`, 800000), of leanPCS openings, children,
//! blobs and leanXMSS signers. Its run must succeed, read no unwritten cell, and give a stack the prover accepts; at
//! depth 2 it is also proven and verified now and then.

use super::on_time;
use crate::{Ctx, Finding, Outcome, Source};
use aggregation::signers_cache::get_signers;
use aggregation::{AggregateClaims, AggregateProof, OutputClaims};
use lean_vm_core::cpu::layout_of;
use std::sync::OnceLock;
use std::time::Instant;

const BUDGET: usize = 800_000;
const CHILD: usize = 8200;
const BLOB: usize = 800;
const XMSS: usize = 16;
const OPENING: usize = 12500;
/// The leanXMSS signers a node may take.
const N_XMSS: usize = 1024;

pub fn run(src: &mut Source, ctx: &Ctx) -> Outcome {
    let n_children = if src.bool() {
        aggregation::MAX_RECURSIONS - src.below(2)
    } else {
        src.below(4)
    };
    let n_blobs = if src.bool() {
        lean_da::DA_MAX_ROWS - src.below(2)
    } else {
        src.below(3)
    };
    // A child is a leaf of two leanXMSS claims, each weighing one more.
    let used = n_children * (CHILD + 2) + n_blobs * BLOB;
    let n_openings = ((BUDGET - used) / OPENING).min(lean_pcs::MAX_CLAIMS_PER_STATEMENT) - src.below(2);
    let n_xmss = ((BUDGET - used - n_openings * OPENING) / XMSS)
        .min(N_XMSS)
        .saturating_sub(src.below(2));
    let weight = used + n_openings * OPENING + n_xmss * XMSS;
    let rate = src.range(aggregation::MIN_LOG_INV_RATE, aggregation::MAX_LOG_INV_RATE);
    let shape = format!(
        "{n_children} children, {n_blobs} blobs, {n_openings} openings, {n_xmss} leanXMSS, weight {weight}, rate {rate}"
    );
    ctx.note(format!("openings {n_openings}"));
    ctx.note(format!("children {n_children}"));
    let detail = |extra: &str| format!("{shape}, {}: {extra}", crate::pick::case_env());

    let signers = get_signers(N_XMSS);
    let child = leaf(&signers);
    let blobs: Vec<lean_da::Blob> = (0..n_blobs as u64)
        .map(|s| std::array::from_fn(|i| u128::from(s) << 64 | i as u128))
        .collect();
    let matrix = (!blobs.is_empty()).then(|| lean_da::BlobMatrix::build(&blobs).expect("1 to 32 blobs"));
    let aggregate = || {
        lean_vm::aggregate(
            &vec![child.clone(); n_children],
            signers[..n_xmss].to_vec(),
            Vec::new(),
            (0..n_openings as u64).map(super::recursion::opening).collect(),
            matrix.as_ref(),
            OutputClaims::All,
            rate,
        )
    };
    let prove = ctx.depth >= 2 && src.chance(1, 4);
    if prove {
        ctx.note("proven");
        lean_vm::set_low_memory(src.bool());
        let (claims, proof) = aggregate().map_err(|e| {
            Finding::high(
                "liveness: a node within the budget fails to prove",
                detail(&format!("{e:?}")),
            )
        })?;
        if !proof.verify(&claims) {
            return Err(Finding::high(
                "completeness: a node within the budget does not verify",
                detail(""),
            ));
        }
        return Ok(());
    }
    aggregation::fuzzing::execute_next();
    let start = Instant::now();
    let refused = aggregate();
    let elapsed = start.elapsed();
    let run = aggregation::fuzzing::take_run();
    let (stats, mem) = match (refused, run) {
        (Err(aggregation::AggregateError::ProvingFailed), Some(Ok(run))) => run,
        (Err(_), Some(Err(why))) => {
            return Err(Finding::high(
                "liveness: a node within the budget does not run",
                detail(&why),
            ));
        }
        (outcome, _) => {
            return Err(Finding::high(
                "liveness: a node within the budget is refused before its run",
                detail(&format!("{:?}", outcome.err())),
            ));
        }
    };
    let guest = aggregation::unified_guest();
    let layout = layout_of(
        guest.prog.len().trailing_zeros() as usize,
        mem.trailing_zeros() as usize,
        stats.table_heights,
    );
    let mu = layout.shape.mu;
    ctx.note(format!("stack 2^{mu}"));
    if mu > verifier::MAX_STACKED_LOG {
        return Err(Finding::high(
            "liveness: a node within the budget has a stack past the largest the prover accepts",
            detail(&format!("stack 2^{mu}, memory {mem}, {stats:?}")),
        ));
    }
    on_time(
        ctx,
        "the run of a node at the budget",
        &format!("{n_children} {n_blobs} {n_openings}"),
        elapsed,
    )
}

/// A leaf of two leanXMSS claims at the least rate, made once per process.
fn leaf(signers: &[aggregation::signers_cache::LeanXmssSigner]) -> (AggregateClaims, AggregateProof) {
    static LEAF: OnceLock<(AggregateClaims, AggregateProof)> = OnceLock::new();
    LEAF.get_or_init(|| {
        let node = lean_vm::aggregate(
            &[],
            signers[N_XMSS - 2..].to_vec(),
            Vec::new(),
            Vec::new(),
            None,
            OutputClaims::All,
            aggregation::MIN_LOG_INV_RATE,
        );
        node.expect("a leaf of two signatures")
    })
    .clone()
}

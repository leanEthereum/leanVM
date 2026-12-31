//! `aggregate-honest`: a random valid node must aggregate to the claims it covers, verify, and prove the same bytes in
//! every tier this CPU runs.

use super::{Inputs, distinct, fixtures, kind, openings, subset};
use crate::{Ctx, Finding, Outcome, Source};
use aggregation::{AggregateError, MAX_RECURSIONS};

/// The most a node weighs (`NODE_BUDGET`).
pub const BUDGET: usize = 800_000;

pub fn run(src: &mut Source, ctx: &Ctx) -> Outcome {
    let f = fixtures(ctx)?;
    let inputs = draw(src, f, ctx)?;
    check(src, ctx, &inputs, "honest")
}

/// A random node over the fixtures.
pub fn draw(src: &mut Source, f: &super::fixtures::Fixtures, ctx: &Ctx) -> Result<Inputs, Finding> {
    let n_children = if src.chance(1, 3) { 0 } else { src.size(MAX_RECURSIONS) };
    let children = (0..n_children)
        .map(|_| f.children[src.below(f.children.len())].clone())
        .collect();
    let n_xmss = src.size(f.xmss.len());
    let xmss = distinct(src, f.xmss.len(), n_xmss)
        .into_iter()
        .map(|i| f.xmss[i].clone())
        .collect();
    let n_sphincs = src.size(f.sphincs.len());
    let sphincs = distinct(src, f.sphincs.len(), n_sphincs)
        .into_iter()
        .map(|i| f.sphincs[i].clone())
        .collect();
    let n_pcs = if src.chance(1, 3) {
        // Past 16 opening proofs a node's proof holds tens of GiB: only at depth 2.
        let max = if ctx.depth >= 2 {
            lean_pcs::MAX_CLAIMS_PER_STATEMENT
        } else {
            16
        };
        1 + src.size(max - 1)
    } else {
        0
    };
    let n_blobs = if src.chance(1, 4) {
        src.range(1, lean_da::DA_MAX_ROWS)
    } else {
        0
    };
    let blobs = (0..n_blobs).map(|_| src.u64()).collect();
    let mut inputs = Inputs {
        children,
        xmss,
        sphincs,
        lean_pcs: openings(src, n_pcs),
        blobs,
        only: None,
        rate: src.range(aggregation::MIN_LOG_INV_RATE, aggregation::MAX_LOG_INV_RATE),
    };
    // Repeated signers: one claim, the first signature used.
    if !inputs.xmss.is_empty() && src.chance(1, 8) {
        let again = inputs.xmss[src.below(inputs.xmss.len())].clone();
        inputs.xmss.push(again);
        ctx.note("a repeated leanXMSS signer");
    }
    if src.chance(1, 4) {
        let all = inputs.all_claims();
        inputs.only = Some(subset(src, &all, &inputs));
    }
    ctx.note(format!("children {}", inputs.children.len().next_power_of_two()));
    ctx.note(format!("leanPCS claims {}", inputs.lean_pcs.len().next_power_of_two()));
    ctx.note(format!("blobs {}", inputs.blobs.len().next_power_of_two()));
    ctx.note(format!("rate {}", inputs.rate));
    Ok(inputs)
}

/// The node aggregates to the claims it covers (or `only`), verifies, and proves the same bytes in another tier. A node
/// past the budget must be refused for it.
pub fn check(src: &mut Source, ctx: &Ctx, inputs: &Inputs, context: &str) -> Outcome {
    let over = inputs.weight() > BUDGET;
    let empty = inputs.children.is_empty()
        && inputs.xmss.is_empty()
        && inputs.sphincs.is_empty()
        && inputs.lean_pcs.is_empty()
        && inputs.blobs.is_empty();
    let result = inputs.aggregate();
    let (claims, proof) = match result {
        Err(AggregateError::InvalidInput(why)) if over && why.contains("budget") => {
            ctx.note("over the budget, refused");
            return Ok(());
        }
        Err(e) => {
            ctx.note(format!("error {}", kind(&e)));
            if empty {
                return Ok(());
            }
            return Err(Finding::high(
                format!("{context}: an honest node fails with {}", kind(&e)),
                inputs.describe(),
            ));
        }
        Ok(node) => node,
    };
    if over {
        return Err(Finding::high(
            format!("{context}: a node past the budget aggregates"),
            inputs.describe(),
        ));
    }
    let want = inputs.only.clone().unwrap_or_else(|| inputs.all_claims());
    if claims != want {
        return Err(Finding::high(
            format!("{context}: an honest node publishes other claims"),
            format!("{}\ngot {claims:?}\nwant {want:?}", inputs.describe()),
        ));
    }
    if !proof.verify(&claims) {
        return Err(Finding::high(
            format!("{context}: an honest node does not verify"),
            inputs.describe(),
        ));
    }
    let tiers = dispatch::__tiers_here();
    if tiers.len() > 1 && src.chance(1, 3) {
        let here = dispatch::tier();
        let others: Vec<_> = tiers.into_iter().filter(|&t| t != here).collect();
        let other = *src.pick(&others);
        ctx.note(format!("tier {other:?}"));
        let again = dispatch::__with_tier(other, || inputs.aggregate());
        let same = again
            .as_ref()
            .is_ok_and(|(c, p)| *c == claims && p.to_bytes() == proof.to_bytes());
        if !same {
            return Err(Finding::high(
                format!("{context}: tiers {here:?} and {other:?} prove a node differently"),
                format!("{}\n{other:?}: {:?}", inputs.describe(), again.as_ref().err()),
            ));
        }
    }
    Ok(())
}

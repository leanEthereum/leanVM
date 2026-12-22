//! The entry point that proves one node of an aggregation tree. The witness streams it pushes, and their order, are
//! transcribed in Lean as `formal/Spec/Guest/Prover.lean`'s `honestPushes`, and its checks, their order and errors, and
//! the claims it publishes as `formal/Spec/Aggregate.lean`'s `assemble`: a change here lands there too.

use super::cells::{count, symbol};
use super::child::gen_verify;
use super::coverage::plan_coverage;
use super::deferred::{DeferredBytecodeClaim, aggregate_deferred_claims, bytecode_sums};
use super::error::AggregateError;
use super::guest::{fiat_shamir_iv_scalars, unified_guest};
#[cfg(test)]
use super::hints::{FORGE, REFUSAL};
use super::hints::{Hints, lean_pcs_hints, lean_sphincs_hints, lean_xmss_hints};
use super::proof::{AggregateProof, is_sorted};
use super::statement::{
    CLAIM_CELLS, PCS_CELLS, lean_pcs_cells, lean_sphincs_claim_cells, lean_xmss_claim_cells, list_split,
    statement_digest,
};
use super::{AggregateClaims, LeanPcsStatement, MAX_LOG_INV_RATE, MAX_RECURSIONS, MIN_LOG_INV_RATE, OutputClaims};
use dispatch::TieredProver;
use fiat_shamir_prover::merkle::hash_to_scalars;
use isa::Stats;
use lean_da::CELLS_PER_ROW;
use lean_pcs_verifier::{MAX_CLAIMS_PER_STATEMENT, PcsClaim};
use lean_sphincs::{LeanSphincsPublicKey, LeanSphincsSignature};
use lean_vm_core::cpu::{from_scalar, public_input_bytes, to_scalar};
use lean_xmss::{LeanXmssPublicKey, LeanXmssSignature};
use primitives::field::F192;
use std::sync::{Mutex, PoisonError};

/// The weight of a raw leanPCS opening in a node's size budget: a sixteenth of it, so that a statement of the most
/// claims fits one node. The test `print_pcs_opening_costs` prints what an opening of each size takes of the guest's
/// run.
pub const RAW_PCS_WEIGHT: usize = 12_500;
const _: () = assert!(RAW_PCS_WEIGHT * lean_pcs_verifier::MAX_CLAIMS_PER_STATEMENT <= NODE_BUDGET);

/// The most a node weighs.
pub(super) const NODE_BUDGET: usize = 200_000;

/// The most raw leanPCS openings of a node, which the budget admits and the guest checks (`PCS_MAX_OPENINGS`).
pub(super) const MAX_RAW_PCS_OPENINGS: usize = NODE_BUDGET / RAW_PCS_WEIGHT;

#[cfg(test)]
thread_local! {
    /// Whether the next node this thread aggregates skips the size budget, for a test of what the guest refuses.
    pub(super) static OVER_BUDGET: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Aggregate leanXMSS and leanSPHINCS signatures, leanPCS openings, blobs and the claims of child proofs, also
/// returning the prover's statistics (what the CLI's benchmarks report).
///
/// - `children`: at most [`MAX_RECURSIONS`], each with its claims.
/// - `raw_lean_xmss`, `raw_lean_sphincs`: `(public_key, message, signature)`, in any order.
/// - `raw_lean_pcs`: the statements this node adds, in any order, each an ordered list of 1 to
///   [`lean_pcs_verifier::MAX_CLAIMS_PER_STATEMENT`] `(claim, opening)` pairs, listed under its statement
///   ([`lean_pcs_verifier::statement`]). [`lean_pcs_verifier::verify`] must accept every opening. The guest does not
///   verify them yet, so a proof does not attest the statement.
/// - `blobs`: the encoded blobs, if any ([`lean_da::BlobMatrix`]).
/// - `output`: which covered claims the proof attests.
/// - `log_inv_rate`: the code rate's log, in [`MIN_LOG_INV_RATE`]..=[`MAX_LOG_INV_RATE`];
///   higher gives smaller proof size but slower proving time.
/// - The node weighs at most `200000`: `8200` a child, `800` a blob, `16` a raw leanXMSS claim, `100` a raw
///   leanSPHINCS claim, [`RAW_PCS_WEIGHT`] a raw leanPCS opening,
///   `1` a child's claim of any list.
///
/// Calls run one at a time: a second waits for the first. Of several signatures on one claim, or several lists of
/// openings under one statement, the first in the given order is the one used, valid or not.
///
/// # WARNING
/// - Children must be valid, checked with [`AggregateProof::verify`]: an invalid one can make proving fail.
/// - Call [`TieredProver::init`] once before the first.
pub fn aggregate(
    children: &[(AggregateClaims, AggregateProof)],
    mut raw_lean_xmss: Vec<(LeanXmssPublicKey, lean_xmss::Message, LeanXmssSignature)>,
    mut raw_lean_sphincs: Vec<(LeanSphincsPublicKey, lean_sphincs::Message, LeanSphincsSignature)>,
    raw_lean_pcs: Vec<Vec<(PcsClaim, Vec<u8>)>>,
    blobs: Option<&lean_da::BlobMatrix>,
    output: OutputClaims,
    log_inv_rate: usize,
) -> Result<(AggregateClaims, AggregateProof, Stats), AggregateError> {
    // Two proofs at once would share the pool and hold both proofs' memory.
    static PROVING: Mutex<()> = Mutex::new(());
    let _proving = PROVING.lock().unwrap_or_else(PoisonError::into_inner);
    let declare = match output {
        OutputClaims::All => None,
        OutputClaims::Only(claims) => Some(claims),
    };
    // Proving checks the rate too, but only after the witness is built.
    if !(MIN_LOG_INV_RATE..=MAX_LOG_INV_RATE).contains(&log_inv_rate) {
        return Err(AggregateError::InvalidInput("log_inv_rate out of range"));
    }
    if children.len() > MAX_RECURSIONS {
        return Err(AggregateError::InvalidInput("more than MAX_RECURSIONS children"));
    }
    // The published root and the guest's slot for it: a child's, or `children.len()` for the node's own, its blobs'
    // or none.
    let own = children.len();
    let (da_pick, da_root) = match (blobs, declare.map(|claims| claims.da_commitment)) {
        (Some(matrix), declared) => {
            let root = Some(matrix.commitment());
            if declared.is_some_and(|declared| declared != root) {
                return Err(AggregateError::InvalidInput("a node with blobs publishes their root"));
            }
            (own, root)
        }
        (None, None) => children
            .iter()
            .position(|(claims, _)| claims.da_commitment.is_some())
            .map_or((own, None), |i| (i, children[i].0.da_commitment)),
        (None, Some(None)) => (own, None),
        (None, Some(root)) => children
            .iter()
            .position(|(claims, _)| claims.da_commitment == root)
            .map(|i| (i, root))
            .ok_or(AggregateError::InvalidInput("the requested DA root is not a child's"))?,
    };
    // A root whose digest is zero is published from the node's own slot, which holds zeros without blobs, as
    // `formal/`'s `daPick` does.
    let da_pick = if verifier::da::digest(da_root) == [0; 32] {
        own
    } else {
        da_pick
    };

    // The request's checks, on the claim lists alone, come before any costly work. The size budget comes after the raw
    // statements are hashed: it counts the openings of each statement once.
    if !children.iter().all(|(claims, _)| is_sorted(claims)) {
        return Err(AggregateError::InvalidChild);
    }
    if declare.is_some_and(|claims| !is_sorted(claims)) {
        return Err(AggregateError::InvalidInput(
            "the requested claim lists are not strictly sorted",
        ));
    }
    let raw_lean_xmss_claims = sorted_claims(&mut raw_lean_xmss);
    let raw_lean_sphincs_claims = sorted_claims(&mut raw_lean_sphincs);
    // Every statement's size is checked before any is hashed.
    if !(raw_lean_pcs.iter()).all(|openings| (1..=MAX_CLAIMS_PER_STATEMENT).contains(&openings.len())) {
        return Err(AggregateError::InvalidInput("a leanPCS statement takes 1 to 16 claims"));
    }
    let mut raw_lean_pcs: Vec<_> = (raw_lean_pcs.into_iter())
        .map(|openings| {
            let statement = lean_pcs_verifier::statement(openings.iter().map(|(claim, _)| claim));
            (statement.expect("a size checked above"), openings)
        })
        .collect();
    raw_lean_pcs.sort_by_key(|(statement, _)| *statement);
    raw_lean_pcs.dedup_by_key(|(statement, _)| *statement);
    let raw_lean_pcs_statements: Vec<LeanPcsStatement> = raw_lean_pcs.iter().map(|(statement, _)| *statement).collect();
    let raw_openings: usize = raw_lean_pcs.iter().map(|(_, openings)| openings.len()).sum();
    // `formal/`'s `nodeWeight` and `nodeBudget`.
    let child_claims: usize = (children.iter())
        .map(|(claims, _)| claims.lean_xmss.len() + claims.lean_sphincs.len() + claims.lean_pcs.len())
        .sum();
    let weight = 8200 * children.len()
        + 800 * blobs.map_or(0, lean_da::BlobMatrix::n_blobs)
        + 16 * raw_lean_xmss.len()
        + 100 * raw_lean_sphincs.len()
        + RAW_PCS_WEIGHT * raw_openings
        + child_claims;
    #[cfg(test)]
    let weight = if OVER_BUDGET.with(|over| over.replace(false)) {
        0
    } else {
        weight
    };
    if weight > NODE_BUDGET {
        return Err(AggregateError::InvalidInput("the node exceeds the size budget"));
    }
    let cover = plan_coverage(
        &raw_lean_xmss_claims,
        &raw_lean_sphincs_claims,
        &raw_lean_pcs_statements,
        children,
        declare,
    )?;
    if cover.lean_xmss.signers.is_empty()
        && cover.lean_sphincs.signers.is_empty()
        && cover.lean_pcs.signers.is_empty()
        && da_root.is_none()
    {
        return Err(AggregateError::InvalidInput("nothing to publish"));
    }

    // Nothing here verifies a child (see `AGENTS.md`): the replay reads out of its proof the summary `gen_verify`
    // builds the guest's witness from, and fails only on a proof it cannot walk.
    let _span = tracing::info_span!("Replay children").entered();
    let carried_points: Vec<Vec<F192>> = children
        .iter()
        .map(|(_, proof)| proof.defer.bytecode_point.clone())
        .collect();
    let carried_sums = bytecode_sums(&carried_points);
    let carried: Vec<DeferredBytecodeClaim> = carried_points
        .into_iter()
        .zip(&carried_sums)
        .map(|(point, sums)| DeferredBytecodeClaim::from_sums(point, sums))
        .collect();
    // A child's carried value is recomputed from its point: a proof whose value bytes differ is invalid.
    if children
        .iter()
        .zip(&carried)
        .any(|((_, proof), defer)| proof.defer.bytecode_value != defer.bytecode_value)
    {
        return Err(AggregateError::InvalidChild);
    }
    let public_inputs: Vec<[F192; 2]> = children
        .iter()
        .zip(&carried)
        .map(|((claims, _), defer)| statement_digest(claims, defer))
        .collect();
    // One single-threaded replay per worker: nothing inside dispatches.
    let summaries = TieredProver::map_collect(children.len(), |i| {
        let pi = public_input_bytes(&public_inputs[i]);
        verifier::replay_unchecked(unified_guest().bytecode(), &pi, &children[i].1.proof)
    });
    let summaries: Vec<verifier::Summary> = summaries
        .into_iter()
        .collect::<Result<_, _>>()
        .map_err(|_| AggregateError::InvalidChild)?;
    drop(_span);

    let _span = tracing::info_span!("Build witness").entered();
    let mut hints = Hints::default();
    hints.push(
        "meta",
        vec![
            count(cover.lean_xmss.signers.len()),
            count(cover.lean_xmss.dups.len()),
            count(raw_lean_xmss.len()),
            count(cover.lean_sphincs.signers.len()),
            count(cover.lean_sphincs.dups.len()),
            count(raw_lean_sphincs.len()),
            count(cover.lean_pcs.signers.len()),
            count(cover.lean_pcs.dups.len()),
            count(raw_lean_pcs.len()),
            count(children.len()),
            count(usize::from(blobs.is_some())),
        ],
    );
    hints.push("fiat_shamir_iv", fiat_shamir_iv_scalars().to_vec());
    // The lists in the guest's order, leanXMSS, leanSPHINCS, leanPCS statements: each one's split, its declared
    // entries, then its duplicates.
    let signature_lists: [Vec<[F192; CLAIM_CELLS]>; 2] = [
        cover.lean_xmss.signers.iter().map(lean_xmss_claim_cells).collect(),
        cover
            .lean_sphincs
            .signers
            .iter()
            .map(lean_sphincs_claim_cells)
            .collect(),
    ];
    let pcs_list: Vec<[F192; PCS_CELLS]> = cover.lean_pcs.signers.iter().map(lean_pcs_cells).collect();
    let lists = (signature_lists
        .iter()
        .map(|list| list.iter().map(|cells| cells.to_vec()).collect()))
    .chain([pcs_list.iter().map(|cells| cells.to_vec()).collect()]);
    for cells in lists.collect::<Vec<Vec<Vec<F192>>>>() {
        if !cells.is_empty() {
            hints.push("signers_split", list_split(cells.len()));
        }
        for claim in cells {
            hints.push("claims", claim);
        }
    }
    let dups = cover
        .lean_xmss
        .dups
        .iter()
        .map(lean_xmss_claim_cells)
        .map(|cells| cells.to_vec());
    let dups = dups.chain(
        cover
            .lean_sphincs
            .dups
            .iter()
            .map(lean_sphincs_claim_cells)
            .map(|cells| cells.to_vec()),
    );
    let dups = dups.chain(
        cover
            .lean_pcs
            .dups
            .iter()
            .map(lean_pcs_cells)
            .map(|cells| cells.to_vec()),
    );
    for claim in dups {
        hints.push("dup_claims", claim);
    }
    // Each slot is hinted as an offset into its scheme's region, which is how one range check keeps a scheme's
    // writers off the other's claims.
    let raw = [
        (
            "raw_index",
            &cover.lean_xmss.raw,
            TieredProver::map_collect(raw_lean_xmss.len(), |i| {
                let (pk, message, sig) = &raw_lean_xmss[i];
                lean_xmss_hints(pk, sig, message)
            }),
        ),
        (
            "sp_raw_index",
            &cover.lean_sphincs.raw,
            TieredProver::map_collect(raw_lean_sphincs.len(), |i| {
                let (pk, message, sig) = &raw_lean_sphincs[i];
                lean_sphincs_hints(pk, sig, message)
            }),
        ),
    ];
    for (name, offsets, signatures) in raw {
        for (&offset, signature) in offsets.iter().zip(signatures) {
            hints.push(name, vec![count(offset)]);
            hints.extend(signature?);
        }
    }
    let statements = TieredProver::map_collect(raw_lean_pcs.len(), |i| {
        let (_, openings) = &raw_lean_pcs[i];
        lean_pcs_hints(openings)
    });
    for (&offset, statement) in cover.lean_pcs.raw.iter().zip(statements) {
        hints.push("pcs_raw_index", vec![count(offset)]);
        hints.extend(statement?);
    }

    // Each child's fresh claim, the one its verification raises.
    let fresh_points: Vec<Vec<F192>> = summaries
        .iter()
        .map(|summary| summary.bytecode_point.iter().copied().map(from_scalar).collect())
        .collect();
    let fresh_sums = bytecode_sums(&fresh_points);
    let kbc = unified_guest().prog.len().trailing_zeros() as usize;
    // Each child's witness is its own, one child per worker: nothing inside dispatches.
    let verified = TieredProver::map_collect(children.len(), |i| gen_verify(kbc, &summaries[i]));
    drop(summaries);
    for (i, ((claims, _), verified)) in children.iter().zip(verified).enumerate() {
        hints.push(
            "child_meta",
            vec![
                count(claims.lean_xmss.len()),
                count(claims.lean_sphincs.len()),
                count(claims.lean_pcs.len()),
            ],
        );
        for offsets in [
            &cover.lean_xmss.children[i],
            &cover.lean_sphincs.children[i],
            &cover.lean_pcs.children[i],
        ] {
            if offsets.is_empty() {
                continue;
            }
            hints.push("signers_split", list_split(offsets.len()));
            // Strictly increasing slots go as gaps (`child_claim_list_mono`).
            if offsets.is_sorted_by(|a, b| a < b) {
                hints.push("child_mono", vec![count(1)]);
                let mut next = 0;
                for &offset in offsets {
                    hints.push("child_claim_gap", vec![count(offset - next)]);
                    next = offset + 1;
                }
            } else {
                hints.push("child_mono", vec![count(0)]);
                for &offset in offsets {
                    hints.push("child_claim_index", vec![count(offset)]);
                }
            }
        }
        hints.push("child_defer", carried[i].to_words());
        let child_da = verifier::da::digest(claims.da_commitment);
        hints.push("child_da", hash_to_scalars(&child_da).to_vec());
        hints.extend(verified?);
    }
    drop(_span);

    let defer = if children.is_empty() {
        let leaf = DeferredBytecodeClaim::leaf();
        hints.push("leaf_defer", vec![leaf.bytecode_value]);
        leaf
    } else {
        let _span = tracing::info_span!("Batch deferred claims").entered();
        // Each child's fresh claim, then its carried one: the batch's order.
        let fresh = (fresh_points.into_iter().zip(&fresh_sums))
            .map(|(point, sums)| DeferredBytecodeClaim::from_sums(point, sums));
        let claims: Vec<_> = fresh
            .zip(carried)
            .flat_map(|(fresh, carried)| [fresh, carried])
            .collect();
        let sums = fresh_sums
            .into_iter()
            .zip(carried_sums)
            .flat_map(|(fresh, carried)| [fresh, carried]);
        let (batch_hints, reduced) = aggregate_deferred_claims(&public_inputs, &claims, sums.collect());
        hints.extend(batch_hints);
        reduced
    };

    if let Some(matrix) = blobs {
        let commitment = matrix.commitment();
        hints.push(
            "da_challenge",
            vec![from_scalar(verifier::da::membership_challenge(&commitment))],
        );
        hints.push("da_n_blobs", vec![count(matrix.n_blobs())]);
        // Padding rows are constants the guest bakes, so only the real rows' symbols ride the stream, blob by blob.
        for i in 0..matrix.n_blobs() {
            for j in 0..CELLS_PER_ROW {
                let cell = matrix.cell(i, j).expect("a cell of a blob below n_blobs");
                hints.push("da_symbols", cell.iter().copied().map(symbol).collect());
            }
        }
    }
    hints.push("da_pick", vec![count(da_pick)]);

    let claims = AggregateClaims {
        lean_xmss: cover.lean_xmss.signers,
        lean_sphincs: cover.lean_sphincs.signers,
        lean_pcs: cover.lean_pcs.signers,
        da_commitment: da_root,
    };
    #[cfg(test)]
    if let Some(forge) = FORGE.with(|forge| forge.borrow_mut().take()) {
        forge(&mut hints);
    }
    let public_input = statement_digest(&claims, &defer).map(|x| to_scalar(&x));
    let (proof, stats) =
        TieredProver::prove(unified_guest(), &hints.witness(), public_input, log_inv_rate).map_err(|error| {
            tracing::debug!(%error, "proving failed");
            #[cfg(test)]
            REFUSAL.with(|refusal| *refusal.borrow_mut() = Some(error));
            AggregateError::ProvingFailed
        })?;
    let proof = AggregateProof { defer, proof };
    Ok((claims, proof, stats))
}

/// Sort raw signatures on their claims and drop repeats: on the whole (pubkey, message) pair, so a signer may appear
/// once per message, and one claim needs one signature, whatever leaf index a leanXMSS one carries. Returns the claims.
fn sorted_claims<K: Ord + Copy, S, const M: usize>(raw: &mut Vec<(K, [u8; M], S)>) -> Vec<(K, [u8; M])> {
    raw.sort_by_key(|(pk, message, _)| (*pk, *message));
    raw.dedup_by_key(|(pk, message, _)| (*pk, *message));
    raw.iter().map(|(pk, message, _)| (*pk, *message)).collect()
}

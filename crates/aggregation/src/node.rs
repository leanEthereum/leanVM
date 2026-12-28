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
use super::hints::{Hints, lean_sphincs_hints, lean_xmss_hints};
use super::lean_pcs_opening_proofs::lean_pcs_hints;
use super::lean_pcs_statements::merge_hints;
use super::proof::{AggregateProof, is_sorted};
use super::statement::{
    SLOT_CELLS, lean_pcs_cells, lean_sphincs_claim_cells, lean_xmss_claim_cells, list_split, statement_digest,
};
use super::{
    AggregateClaims, LeanPcsStatement, MAX_LOG_INV_RATE, MAX_RAW_LEAN_PCS_CLAIMS, MAX_RECURSIONS, MIN_LOG_INV_RATE,
    OutputClaims,
};
use dispatch::TieredProver;
use fiat_shamir_prover::merkle::hash_to_scalars;
use isa::Stats;
use lean_da::CELLS_PER_ROW;
use lean_pcs::{ClaimHash, LeanPcsClaim};
use lean_sphincs::{LeanSphincsPublicKey, LeanSphincsSignature};
use lean_vm_core::cpu::{from_scalar, public_input_bytes, to_scalar};
use lean_xmss::{LeanXmssPublicKey, LeanXmssSignature};
use primitives::field::F192;
use std::sync::{Mutex, PoisonError};

/// The most a node weighs.
const NODE_BUDGET: usize = 200_000;

/// Aggregate leanXMSS and leanSPHINCS signatures, leanPCS opening proofs, blobs and the claims of child proofs, also
/// returning the prover's statistics (what the CLI's benchmarks report).
///
/// - `children`: at most [`MAX_RECURSIONS`], each with its claims.
/// - `raw_lean_xmss`, `raw_lean_sphincs`: `(public_key, message, signature)`, in any order.
/// - `raw_lean_pcs`: the `(claim, opening_proof)` pairs of the node's one raw leanPCS statement, in order, at most
///   [`MAX_RAW_LEAN_PCS_CLAIMS`]. If there are any, the node covers [`lean_pcs::statement`] of the claims. An opening
///   proof that [`lean_pcs::verify`] refuses gives [`AggregateError::InvalidOpeningProof`].
/// - `lean_pcs_merge`: the claim hashes ([`lean_pcs::claim_hash`]) of two statements in the children's lists, the
///   same one twice if wanted, at most [`lean_pcs::MAX_CLAIMS_PER_STATEMENT`] together. The node covers the statement
///   of all of them, the first's then the second's ([`lean_pcs::statement_of_hashes`]).
/// - `blobs`: the encoded blobs, if any ([`lean_da::BlobMatrix`]).
/// - `output`: which covered claims the proof attests.
/// - `log_inv_rate`: the code rate's log, in [`MIN_LOG_INV_RATE`]..=[`MAX_LOG_INV_RATE`];
///   higher gives smaller proof size but slower proving time.
/// - The node weighs at most `200000`: `8200` a child, `800` a blob, `16` a raw leanXMSS claim, `100` a raw
///   leanSPHINCS claim, `12500` a raw leanPCS opening proof, `750` a merge, `1` a child's claim of any list.
///
/// Calls run one at a time: a second waits for the first. Of several signatures on one claim, the first in the given
/// order is the one used, valid or not.
///
/// # WARNING
/// - Children must be valid, checked with [`AggregateProof::verify`]: an invalid one can make proving fail.
/// - Call [`TieredProver::init`] once before the first.
pub fn aggregate(
    children: &[(AggregateClaims, AggregateProof)],
    mut raw_lean_xmss: Vec<(LeanXmssPublicKey, lean_xmss::Message, LeanXmssSignature)>,
    mut raw_lean_sphincs: Vec<(LeanSphincsPublicKey, lean_sphincs::Message, LeanSphincsSignature)>,
    raw_lean_pcs: Vec<(LeanPcsClaim, Vec<u8>)>,
    lean_pcs_merge: Option<(&[ClaimHash], &[ClaimHash])>,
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

    // The request's checks, on the claim lists alone, come before any costly work.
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
    if raw_lean_pcs.len() > MAX_RAW_LEAN_PCS_CLAIMS {
        return Err(AggregateError::InvalidInput(
            "a raw leanPCS statement takes at most 16 claims",
        ));
    }
    // `None` without claims.
    let raw_lean_pcs_statement = lean_pcs::statement(raw_lean_pcs.iter().map(|(claim, _)| claim));
    // The merge's hashes, the two statements it merges and the merged one.
    let merge = lean_pcs_merge
        .map(|(first, second)| {
            let statements = [first, second, &[first, second].concat()].map(lean_pcs::statement_of_hashes);
            let [Some(first_statement), Some(second_statement), Some(merged)] = statements else {
                return Err(AggregateError::InvalidInput(
                    "a merge takes two leanPCS statements of at most 255 claims together",
                ));
            };
            let inputs = [first_statement, second_statement];
            if !inputs
                .iter()
                .all(|statement| (children.iter()).any(|(claims, _)| claims.lean_pcs.contains(statement)))
            {
                return Err(AggregateError::InvalidInput(
                    "a merged leanPCS statement is not a child's",
                ));
            }
            Ok(((first, second), inputs, merged))
        })
        .transpose()?;
    // `formal/`'s `nodeWeight` and `nodeBudget`.
    let child_claims: usize = (children.iter())
        .map(|(claims, _)| claims.lean_xmss.len() + claims.lean_sphincs.len() + claims.lean_pcs.len())
        .sum();
    let weight = 8200 * children.len()
        + 800 * blobs.map_or(0, lean_da::BlobMatrix::n_blobs)
        + 16 * raw_lean_xmss.len()
        + 100 * raw_lean_sphincs.len()
        + 12500 * raw_lean_pcs.len()
        + 750 * usize::from(merge.is_some())
        + child_claims;
    if weight > NODE_BUDGET {
        return Err(AggregateError::InvalidInput("the node exceeds the size budget"));
    }
    let cover = plan_coverage(
        &raw_lean_xmss_claims,
        &raw_lean_sphincs_claims,
        &[raw_lean_pcs_statement, merge.map(|(_, _, merged)| merged)]
            .into_iter()
            .flatten()
            .collect::<Vec<_>>(),
        children,
        declare,
    )?;
    if cover.lean_xmss.declared.is_empty()
        && cover.lean_sphincs.declared.is_empty()
        && cover.lean_pcs.declared.is_empty()
        && da_root.is_none()
    {
        return Err(AggregateError::InvalidInput("nothing to publish"));
    }

    // Nothing here verifies a child (see `AGENTS.md`): the replay reads out of its proof the summary `gen_verify`
    // builds the guest's witness from, and fails only on a proof it cannot walk, which is refused after the raw
    // signatures and opening proofs.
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
    let replayed = TieredProver::map_collect(children.len(), |i| {
        let pi = public_input_bytes(&public_inputs[i]);
        verifier::replay_unchecked(unified_guest().bytecode(), &pi, &children[i].1.proof)
    });
    drop(_span);

    let _span = tracing::info_span!("Build witness").entered();
    let mut hints = Hints::default();
    hints.push(
        "meta",
        vec![
            count(cover.lean_xmss.declared.len()),
            count(cover.lean_xmss.dups.len()),
            count(raw_lean_xmss.len()),
            count(cover.lean_sphincs.declared.len()),
            count(cover.lean_sphincs.dups.len()),
            count(raw_lean_sphincs.len()),
            count(cover.lean_pcs.declared.len()),
            count(cover.lean_pcs.dups.len()),
            count(usize::from(raw_lean_pcs_statement.is_some())),
            count(usize::from(merge.is_some())),
            count(children.len()),
            count(usize::from(blobs.is_some())),
        ],
    );
    hints.push("fiat_shamir_iv", fiat_shamir_iv_scalars().to_vec());
    // The lists in the guest's order, leanXMSS, leanSPHINCS, leanPCS statements: each one's split and declared
    // entries, then all their duplicates.
    let xmss_entry = |claim| lean_xmss_claim_cells(claim).to_vec();
    let sphincs_entry = |claim| lean_sphincs_claim_cells(claim).to_vec();
    let lean_pcs_entry = |statement| lean_pcs_cells(statement).to_vec();
    let lists: [Vec<Vec<F192>>; 3] = [
        cover.lean_xmss.declared.iter().map(xmss_entry).collect(),
        cover.lean_sphincs.declared.iter().map(sphincs_entry).collect(),
        cover.lean_pcs.declared.iter().map(lean_pcs_entry).collect(),
    ];
    for list in lists {
        if !list.is_empty() {
            hints.push("signers_split", list_split(list.len()));
        }
        for entry in list {
            hints.push("claims", entry);
        }
    }
    let dups = (cover.lean_xmss.dups.iter().map(xmss_entry))
        .chain(cover.lean_sphincs.dups.iter().map(sphincs_entry))
        .chain(cover.lean_pcs.dups.iter().map(lean_pcs_entry));
    for entry in dups {
        hints.push("dup_claims", entry);
    }
    // Each slot is hinted as an offset into its list's region, which is how one range check keeps a list's writers
    // off the other lists' entries.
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
            hints.push(name, vec![count(SLOT_CELLS * offset)]);
            hints.extend(signature?);
        }
    }
    // The node's own statements' slots: the raw statement's, then the merged one's.
    let mut own = cover.lean_pcs.raw.iter();
    if raw_lean_pcs_statement.is_some() {
        let offset = own.next().expect("the raw statement's slot");
        hints.push("lean_pcs_raw_index", vec![count(SLOT_CELLS * offset)]);
        hints.extend(lean_pcs_hints(&raw_lean_pcs)?);
    }
    if let Some((hashes, statements, _)) = merge {
        let offset = own.next().expect("the merged statement's slot");
        hints.push("lean_pcs_merge_index", vec![count(SLOT_CELLS * offset)]);
        // The marks count the raw entries and the merge, then each child's three lists in order.
        let first_mark =
            raw_lean_xmss.len() + raw_lean_sphincs.len() + usize::from(raw_lean_pcs_statement.is_some()) + 1;
        let inputs =
            statements.map(|statement| child_entry(children, &cover.lean_pcs.children, first_mark, &statement));
        hints.extend(merge_hints(hashes, inputs));
    }

    let summaries: Vec<verifier::Summary> = replayed
        .into_iter()
        .collect::<Result<_, _>>()
        .map_err(|_| AggregateError::ProvingFailed)?;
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
                    hints.push("child_claim_gap", vec![count(SLOT_CELLS * (offset - next))]);
                    next = offset + 1;
                }
            } else {
                hints.push("child_mono", vec![count(0)]);
                for &offset in offsets {
                    hints.push("child_claim_index", vec![count(SLOT_CELLS * offset)]);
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
        lean_xmss: cover.lean_xmss.declared,
        lean_sphincs: cover.lean_sphincs.declared,
        lean_pcs: cover.lean_pcs.declared,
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

/// The slot and the mark of the first child's entry that is `statement`, of the children's leanPCS slots `slots`, the
/// children's marks starting at `first_mark`: each child's lists counted in order, its leanXMSS, leanSPHINCS then
/// leanPCS entries.
///
/// # Panics
///
/// If no child has it.
fn child_entry(
    children: &[(AggregateClaims, AggregateProof)],
    slots: &[Vec<usize>],
    first_mark: usize,
    statement: &LeanPcsStatement,
) -> [usize; 2] {
    let mut mark = first_mark;
    for ((claims, _), slots) in children.iter().zip(slots) {
        let before = claims.lean_xmss.len() + claims.lean_sphincs.len();
        if let Some(j) = claims.lean_pcs.iter().position(|s| s == statement) {
            // A list of strictly increasing slots is gap-walked, each entry marked with the list's first mark.
            let walked = if slots.is_sorted_by(|a, b| a < b) { 0 } else { j };
            return [slots[j], mark + before + walked];
        }
        mark += before + claims.lean_pcs.len();
    }
    panic!("a child's statement")
}

/// Sort raw signatures on their claims and drop repeats: on the whole (pubkey, message) pair, so a signer may appear
/// once per message, and one claim needs one signature, whatever leaf index a leanXMSS one carries. Returns the claims.
fn sorted_claims<K: Ord + Copy, S, const M: usize>(raw: &mut Vec<(K, [u8; M], S)>) -> Vec<(K, [u8; M])> {
    raw.sort_by_key(|(pk, message, _)| (*pk, *message));
    raw.dedup_by_key(|(pk, message, _)| (*pk, *message));
    raw.iter().map(|(pk, message, _)| (*pk, *message)).collect()
}

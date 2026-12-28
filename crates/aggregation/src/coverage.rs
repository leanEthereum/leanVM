//! The coverage table: which slot each raw signature, own leanPCS statement and child claim writes.

use super::error::AggregateError;
use super::proof::AggregateProof;
use super::{AggregateClaims, LeanPcsStatement, LeanSphincsClaim, LeanXmssClaim};
use std::collections::BTreeSet;

/// The coverage slot each write in the guest's coverage walk targets, in walk
/// order: the raw signatures and the node's own leanPCS statements (verified, then merged) first, then each child's
/// claim lists.
///
/// The table is one contiguous region per list, each its declared claims followed
/// by its own duplicate slots:
///
/// | slots | holds |
/// | --- | --- |
/// | `[0, n_lean_xmss)` | the declared leanXMSS claims |
/// | `[n_lean_xmss, X)` | leanXMSS duplicate slots |
/// | `[X, X + n_lean_sphincs)` | the declared leanSPHINCS claims |
/// | `[X + n_lean_sphincs, Y)` | leanSPHINCS duplicate slots |
/// | `[Y, Y + n_lean_pcs)` | the declared leanPCS statements |
/// | `[Y + n_lean_pcs, n_total)` | leanPCS duplicate slots |
///
/// A claim the declared set holds takes its slot there, one it does not takes a
/// fresh duplicate slot in the same region, so the walk hits every one of the
/// `n_total` slots exactly once. That bijection, enforced in-circuit by write-once
/// memory plus the final count, is what makes every declared claim covered by a real
/// signature, verified opening proofs, or a verified child.
///
/// Keeping each region contiguous is what binds the list: the guest addresses
/// every writer as an offset into one region, bounded by that region's size, one
/// range check per write, so no writer can reach a claim of another list.
pub(super) struct Coverage {
    pub(super) lean_xmss: Region<LeanXmssClaim>,
    pub(super) lean_sphincs: Region<LeanSphincsClaim>,
    pub(super) lean_pcs: Region<LeanPcsStatement>,
}

/// One list's region of the coverage table.
pub(super) struct Region<K> {
    /// The declared claims, strictly sorted.
    pub(super) declared: Vec<K>,
    pub(super) dups: Vec<K>,
    /// The slot of each raw signature or own leanPCS statement, in the order given.
    pub(super) raw: Vec<usize>,
    /// Per child, the slot of each of its claims.
    pub(super) children: Vec<Vec<usize>>,
}

impl<K: Ord + Clone> Region<K> {
    /// Declares the union of the raw claims and the children's, or exactly
    /// `declare`, which they must cover.
    fn plan<'a>(
        raw: &[K],
        children: impl Iterator<Item = &'a [K]> + Clone,
        declare: Option<&[K]>,
    ) -> Result<Self, AggregateError>
    where
        K: 'a,
    {
        let mut declared = raw.to_vec();
        for child in children.clone() {
            declared.extend_from_slice(child);
        }
        declared.sort();
        declared.dedup();
        if let Some(declare) = declare {
            let mut wanted: BTreeSet<&K> = declare.iter().collect();
            declared.retain(|claim| wanted.remove(claim));
            if !wanted.is_empty() {
                return Err(AggregateError::InvalidInput(
                    "a requested claim is not covered by the inputs",
                ));
            }
        }
        let mut claimed = vec![false; declared.len()];
        let mut dups = Vec::new();
        let raw = raw
            .iter()
            .map(|claim| take_slot(&declared, &mut claimed, &mut dups, claim))
            .collect();
        let children = children
            .map(|child| {
                child
                    .iter()
                    .map(|claim| take_slot(&declared, &mut claimed, &mut dups, claim))
                    .collect()
            })
            .collect();
        Ok(Self {
            declared,
            dups,
            raw,
            children,
        })
    }
}

/// A claim takes its declared slot once; subsequent or omitted occurrences take
/// fresh slots outside the hashed prefix.
fn take_slot<K: Ord + Clone>(claims: &[K], claimed: &mut [bool], duplicates: &mut Vec<K>, claim: &K) -> usize {
    match claims.binary_search(claim) {
        Ok(pos) if !claimed[pos] => {
            claimed[pos] = true;
            pos
        }
        _ => {
            duplicates.push(claim.clone());
            claims.len() + duplicates.len() - 1
        }
    }
}

pub(super) fn plan_coverage(
    raw_lean_xmss: &[LeanXmssClaim],
    raw_lean_sphincs: &[LeanSphincsClaim],
    raw_lean_pcs: &[LeanPcsStatement],
    children: &[(AggregateClaims, AggregateProof)],
    declare: Option<&AggregateClaims>,
) -> Result<Coverage, AggregateError> {
    Ok(Coverage {
        lean_xmss: Region::plan(
            raw_lean_xmss,
            children.iter().map(|(claims, _)| claims.lean_xmss.as_slice()),
            declare.map(|claims| claims.lean_xmss.as_slice()),
        )?,
        lean_sphincs: Region::plan(
            raw_lean_sphincs,
            children.iter().map(|(claims, _)| claims.lean_sphincs.as_slice()),
            declare.map(|claims| claims.lean_sphincs.as_slice()),
        )?,
        lean_pcs: Region::plan(
            raw_lean_pcs,
            children.iter().map(|(claims, _)| claims.lean_pcs.as_slice()),
            declare.map(|claims| claims.lean_pcs.as_slice()),
        )?,
    })
}

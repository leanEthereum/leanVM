//! Drop-in circuit aggregation API mirroring `lean_vm` / `crates/aggregation`.
//!
//! Exposes the same claim types ([`AggregateClaims`], [`OutputClaims`]), error enum ([`AggregateError`]), proof type
//! ([`AggregateProof`] with `to_bytes`, `from_bytes`, `verify`), [`setup`], and [`aggregate`] entry point, backed by
//! leanCircuit's fixed-key leaf circuits and universal fixed-key recursion circuit `R` instead of the VM.

use std::collections::BTreeSet;
use std::fmt;
use std::sync::Mutex;

pub use claims::{AggregateClaims, LeanSphincsClaim, LeanXmssClaim, OutputClaims};
use lean_da::BlobMatrix;
use lean_sphincs::{LeanSphincsPublicKey, LeanSphincsSignature};
use lean_xmss::{LeanXmssPublicKey, LeanXmssSignature};
use verifier::{E, Proof};
pub use verifier::{MAX_LOG_INV_RATE, MIN_LOG_INV_RATE};

use crate::programs::common::{CLAIM_LANES, claim_lanes, empty_list_digest, lanes, list_digest};
use crate::prove_with_iv;
use crate::recursion::claim_pool::blocks_for_claims;
use crate::recursion::deferred::DeferredWiringClaim;
use crate::recursion::universal::{
    DaPick, LeafChildInput, RecChildInput, UniversalKey, UniversalNodeInput, default_universal_key,
};

/// Maximum number of child proofs accepted in one [`aggregate`] call (matching `aggregation::MAX_RECURSIONS`).
pub const MAX_RECURSIONS: usize = 16;

/// Protocol version for the circuit aggregation wire format.
pub const PROTOCOL_VERSION: u32 = 1;

/// Serializes proving calls so only one proof runs on the pool at a time.
static PROVING: Mutex<()> = Mutex::new(());

/// Why [`aggregate`] rejected its inputs or could not prove.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AggregateError {
    /// Invalid caller input (rate out of range, too many children, unsorted or uncovered `OutputClaims::Only`, or
    /// empty output).
    InvalidInput(&'static str),
    /// A raw leanXMSS or leanSPHINCS signature did not verify.
    InvalidSignature,
    /// A child's claims were unsorted or its proof was malformed / structurally incompatible.
    InvalidChild,
    /// Proving failed (including a cryptographically invalid child proof rejected in-circuit).
    ProvingFailed,
}

impl fmt::Display for AggregateError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidInput(msg) => write!(f, "invalid input: {msg}"),
            Self::InvalidSignature => write!(f, "invalid signature"),
            Self::InvalidChild => write!(f, "invalid child proof or claims"),
            Self::ProvingFailed => write!(f, "circuit proving failed"),
        }
    }
}

impl std::error::Error for AggregateError {}

/// A self-contained universal recursion proof over [`AggregateClaims`].
///
/// The proof carries only the deferred wiring evaluation point `w_point` (of length `key.reg_stack.vars`) and the
/// circuit's [`verifier::Proof`]; claims travel separately and are passed to [`Self::verify`].
#[derive(Clone, Debug)]
pub struct AggregateProof {
    w_point: Vec<E>,
    proof: Proof,
}

impl AggregateProof {
    /// Canonical byte encoding (`w_point.len()` as LE `u64`, each `E` as two LE `u64` limbs, then `Proof::to_bytes`).
    pub fn to_bytes(&self) -> Vec<u8> {
        let proof_bytes = self.proof.to_bytes();
        let mut out = Vec::with_capacity(8 + self.w_point.len() * 16 + proof_bytes.len());
        out.extend_from_slice(&(self.w_point.len() as u64).to_le_bytes());
        for &p in &self.w_point {
            out.extend_from_slice(&p.c0.to_le_bytes());
            out.extend_from_slice(&p.c1.to_le_bytes());
        }
        out.extend_from_slice(&proof_bytes);
        out
    }

    /// Decode a canonical [`AggregateProof`] produced by [`Self::to_bytes`].
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let key = default_universal_key();
        let expected_len = key.reg_stack.vars;
        let len_bytes: [u8; 8] = bytes.get(..8)?.try_into().ok()?;
        let n = usize::try_from(u64::from_le_bytes(len_bytes)).ok()?;
        if n != expected_len {
            return None;
        }
        let header_end = 8usize.checked_add(n.checked_mul(16)?)?;
        if bytes.len() < header_end {
            return None;
        }
        let mut w_point = Vec::with_capacity(n);
        for i in 0..n {
            let off = 8 + i * 16;
            let c0 = u64::from_le_bytes(bytes[off..off + 8].try_into().ok()?);
            let c1 = u64::from_le_bytes(bytes[off + 8..off + 16].try_into().ok()?);
            w_point.push(E::new(c0, c1));
        }
        let proof = Proof::from_bytes(&bytes[header_end..])?;
        Some(Self { w_point, proof })
    }

    /// Verify that this proof attests to `claims` under the fixed universal recursion circuit `R`.
    pub fn verify(&self, claims: &AggregateClaims) -> bool {
        if !is_sorted(claims) {
            return false;
        }
        if claims.lean_xmss.is_empty() && claims.lean_sphincs.is_empty() && claims.da_commitment.is_none() {
            return false;
        }
        let key = default_universal_key();
        let xmss_lanes = xmss_claims_to_lanes(&claims.lean_xmss);
        let sphincs_lanes = sphincs_claims_to_lanes(&claims.lean_sphincs);
        let xmss_digest = if xmss_lanes.is_empty() {
            empty_list_digest()
        } else {
            list_digest(&xmss_lanes)
        };
        let sphincs_digest = if sphincs_lanes.is_empty() {
            empty_list_digest()
        } else {
            list_digest(&sphincs_lanes)
        };
        let da_digest = da_digest_lanes(claims.da_commitment);
        key.verify_root(
            xmss_digest,
            sphincs_digest,
            da_digest,
            self.w_point.clone(),
            &self.proof,
        )
    }
}

/// Initialize the prover thread pool (`threads == 0` uses the default core count) and build the universal recursion
/// key up front.
pub fn setup(threads: usize) {
    if threads > 0 {
        parallel::set_num_threads(threads);
    }
    parallel::init();
    let _ = default_universal_key();
}

fn is_strictly_sorted<T: Ord>(items: &[T]) -> bool {
    items.windows(2).all(|w| w[0] < w[1])
}

fn is_sorted(claims: &AggregateClaims) -> bool {
    is_strictly_sorted(&claims.lean_xmss) && is_strictly_sorted(&claims.lean_sphincs)
}

fn xmss_claims_to_lanes(claims: &[LeanXmssClaim]) -> Vec<[u64; CLAIM_LANES]> {
    claims
        .iter()
        .map(|(pk, msg)| claim_lanes(&pk.to_bytes(), msg))
        .collect()
}

fn sphincs_claims_to_lanes(claims: &[LeanSphincsClaim]) -> Vec<[u64; CLAIM_LANES]> {
    claims
        .iter()
        .map(|(pk, msg)| claim_lanes(&pk.to_bytes(), msg))
        .collect()
}

fn da_digest_lanes(commitment: Option<[u8; 32]>) -> [u64; 4] {
    match commitment {
        None => [0; 4],
        Some(c) => lanes::<4>(&verifier::da::digest(Some(c))),
    }
}

fn child_rate_of(proof: &Proof) -> Option<usize> {
    let first = *proof.stream.first()?;
    if first.c1 != 0 {
        return None;
    }
    let rate = usize::try_from(first.c0).ok()?;
    (MIN_LOG_INV_RATE..=MAX_LOG_INV_RATE).contains(&rate).then_some(rate)
}

/// Owned representation of an internal recursive node during tree folding.
struct OwnedRecNode {
    claims: AggregateClaims,
    xmss_lanes: Vec<[u64; CLAIM_LANES]>,
    sphincs_lanes: Vec<[u64; CLAIM_LANES]>,
    da_digest: [u64; 4],
    proof: Proof,
    log_inv_rate: usize,
    defer: DeferredWiringClaim,
}

impl OwnedRecNode {
    fn as_input(&self) -> RecChildInput<'_> {
        RecChildInput {
            proof: &self.proof,
            log_inv_rate: self.log_inv_rate,
            xmss_claims: &self.xmss_lanes,
            sphincs_claims: &self.sphincs_lanes,
            da_digest: self.da_digest,
            carried_defer: self.defer.clone(),
        }
    }
}

fn node_claim_blocks(input: &UniversalNodeInput) -> usize {
    let r0_x = input.rec0.as_ref().map_or(0, |c| c.xmss_claims.len());
    let r0_s = input.rec0.as_ref().map_or(0, |c| c.sphincs_claims.len());
    let r1_x = input.rec1.as_ref().map_or(0, |c| c.xmss_claims.len());
    let r1_s = input.rec1.as_ref().map_or(0, |c| c.sphincs_claims.len());
    let lx = input.xmss_leaf.as_ref().map_or(0, |c| c.claims.len());
    let ls = input.sphincs_leaf.as_ref().map_or(0, |c| c.claims.len());
    let px = input.parent_xmss.len();
    let ps = input.parent_sphincs.len();
    [r0_x, r0_s, r1_x, r1_s, lx, ls, px, ps]
        .into_iter()
        .map(blocks_for_claims)
        .sum()
}

fn prove_universal_node(
    key: &UniversalKey,
    input: &UniversalNodeInput,
    out_claims: AggregateClaims,
    log_inv_rate: usize,
) -> Result<OwnedRecNode, AggregateError> {
    if node_claim_blocks(input) > key.profile.claim_cap_blocks {
        return Err(AggregateError::InvalidInput("claim stream exceeds ClaimBlock capacity"));
    }
    let built = key.build_witness(input);
    if !built.failures.is_empty() {
        if built.failures.iter().any(|f| f.contains("framing mismatch")) {
            return Err(AggregateError::InvalidChild);
        }
        return Err(AggregateError::ProvingFailed);
    }
    let (proof, _) = prove_with_iv(&key.circuit, key.iv, &built.witness, &built.public_input, log_inv_rate)
        .map_err(|_| AggregateError::ProvingFailed)?;
    let xmss_lanes = xmss_claims_to_lanes(&out_claims.lean_xmss);
    let sphincs_lanes = sphincs_claims_to_lanes(&out_claims.lean_sphincs);
    let da_digest = da_digest_lanes(out_claims.da_commitment);
    Ok(OwnedRecNode {
        claims: out_claims,
        xmss_lanes,
        sphincs_lanes,
        da_digest,
        proof,
        log_inv_rate,
        defer: built.deferred,
    })
}

fn prepare_rec_pair(
    key: &UniversalKey,
    a: OwnedRecNode,
    b: OwnedRecNode,
) -> Result<(OwnedRecNode, OwnedRecNode), AggregateError> {
    let rec1_rate = key.profile.rec1_rate;
    if b.log_inv_rate == rec1_rate {
        return Ok((a, b));
    }
    if a.log_inv_rate == rec1_rate {
        return Ok((b, a));
    }
    let da_pick = if b.claims.da_commitment.is_some() {
        DaPick::Rec0
    } else {
        DaPick::None
    };
    let wrapped_b = prove_universal_node(
        key,
        &UniversalNodeInput {
            rec0: Some(b.as_input()),
            rec1: None,
            xmss_leaf: None,
            sphincs_leaf: None,
            da_leaf: None,
            parent_xmss: &b.xmss_lanes,
            parent_sphincs: &b.sphincs_lanes,
            da_pick,
        },
        b.claims.clone(),
        rec1_rate,
    )?;
    Ok((a, wrapped_b))
}

fn merge_claims(a: &AggregateClaims, b: &AggregateClaims, da_commitment: Option<[u8; 32]>) -> AggregateClaims {
    let mut xmss: BTreeSet<LeanXmssClaim> = a.lean_xmss.iter().cloned().collect();
    xmss.extend(b.lean_xmss.iter().cloned());
    let mut sphincs: BTreeSet<LeanSphincsClaim> = a.lean_sphincs.iter().cloned().collect();
    sphincs.extend(b.lean_sphincs.iter().cloned());
    AggregateClaims {
        lean_xmss: xmss.into_iter().collect(),
        lean_sphincs: sphincs.into_iter().collect(),
        da_commitment,
    }
}

/// Aggregate any combination of child proofs, raw leanXMSS signatures, raw leanSPHINCS signatures, and a LeanDA
/// [`BlobMatrix`] into one universal fixed-key [`AggregateProof`].
///
/// Mirrors `lean_vm::aggregate` on the circuit backend: accepts arbitrary-order or duplicate raw signatures, merges
/// overlapping claims across children and raw inputs into strictly sorted canonical [`AggregateClaims`], supports both
/// [`OutputClaims::All`] and [`OutputClaims::Only`] (including dropping selected claims or DA), and accepts child
/// proofs produced at any PCS rate in `MIN_LOG_INV_RATE..=MAX_LOG_INV_RATE`.
pub fn aggregate(
    children: &[(AggregateClaims, AggregateProof)],
    raw_lean_xmss: Vec<(LeanXmssPublicKey, lean_xmss::Message, LeanXmssSignature)>,
    raw_lean_sphincs: Vec<(LeanSphincsPublicKey, lean_sphincs::Message, LeanSphincsSignature)>,
    blobs: Option<&BlobMatrix>,
    output: OutputClaims,
    log_inv_rate: usize,
) -> Result<(AggregateClaims, AggregateProof), AggregateError> {
    if !(MIN_LOG_INV_RATE..=MAX_LOG_INV_RATE).contains(&log_inv_rate) {
        return Err(AggregateError::InvalidInput("log_inv_rate out of range"));
    }
    if children.len() > MAX_RECURSIONS {
        return Err(AggregateError::InvalidInput("more than MAX_RECURSIONS children"));
    }

    let key = default_universal_key();
    let mut rec_nodes = Vec::with_capacity(children.len());
    for (c_claims, c_proof) in children {
        if !is_sorted(c_claims)
            || (c_claims.lean_xmss.is_empty() && c_claims.lean_sphincs.is_empty() && c_claims.da_commitment.is_none())
            || c_proof.w_point.len() != key.reg_stack.vars
        {
            return Err(AggregateError::InvalidChild);
        }
        let Some(rate) = child_rate_of(&c_proof.proof) else {
            return Err(AggregateError::InvalidChild);
        };
        let defer = key.recompute_defer(c_proof.w_point.clone());
        rec_nodes.push(OwnedRecNode {
            claims: c_claims.clone(),
            xmss_lanes: xmss_claims_to_lanes(&c_claims.lean_xmss),
            sphincs_lanes: sphincs_claims_to_lanes(&c_claims.lean_sphincs),
            da_digest: da_digest_lanes(c_claims.da_commitment),
            proof: c_proof.proof.clone(),
            log_inv_rate: rate,
            defer,
        });
    }

    // Verify and deduplicate raw signatures before proving.
    let mut unique_xmss: Vec<(LeanXmssPublicKey, lean_xmss::Message, LeanXmssSignature)> = Vec::new();
    let mut seen_xmss: BTreeSet<LeanXmssClaim> = BTreeSet::new();
    for (pk, msg, sig) in raw_lean_xmss {
        if !lean_xmss::verify(&pk, &msg, &sig) {
            return Err(AggregateError::InvalidSignature);
        }
        if seen_xmss.insert((pk, msg)) {
            unique_xmss.push((pk, msg, sig));
        }
    }
    let mut unique_sphincs: Vec<(LeanSphincsPublicKey, lean_sphincs::Message, LeanSphincsSignature)> = Vec::new();
    let mut seen_sphincs: BTreeSet<LeanSphincsClaim> = BTreeSet::new();
    for (pk, msg, sig) in raw_lean_sphincs {
        if !lean_sphincs::verify(&pk, &msg, &sig) {
            return Err(AggregateError::InvalidSignature);
        }
        if seen_sphincs.insert((pk, msg)) {
            unique_sphincs.push((pk, msg, sig));
        }
    }

    // Compute covered claim sets.
    let mut covered_xmss: BTreeSet<LeanXmssClaim> = seen_xmss;
    let mut covered_sphincs: BTreeSet<LeanSphincsClaim> = seen_sphincs;
    for node in &rec_nodes {
        covered_xmss.extend(node.claims.lean_xmss.iter().cloned());
        covered_sphincs.extend(node.claims.lean_sphincs.iter().cloned());
    }

    let blobs_root = blobs.map(BlobMatrix::commitment);
    let out_claims = match output {
        OutputClaims::All => {
            let da_commitment = blobs_root.or_else(|| rec_nodes.iter().find_map(|n| n.claims.da_commitment));
            AggregateClaims {
                lean_xmss: covered_xmss.into_iter().collect(),
                lean_sphincs: covered_sphincs.into_iter().collect(),
                da_commitment,
            }
        }
        OutputClaims::Only(declare) => {
            if !is_sorted(declare) {
                return Err(AggregateError::InvalidInput(
                    "the requested claim lists are not strictly sorted",
                ));
            }
            if declare.lean_xmss.iter().any(|c| !covered_xmss.contains(c))
                || declare.lean_sphincs.iter().any(|c| !covered_sphincs.contains(c))
            {
                return Err(AggregateError::InvalidInput(
                    "a requested claim is not covered by the inputs",
                ));
            }
            if let Some(root) = blobs_root {
                if declare.da_commitment != Some(root) {
                    return Err(AggregateError::InvalidInput("a node with blobs publishes their root"));
                }
            } else if let Some(root) = declare.da_commitment
                && !rec_nodes.iter().any(|n| n.claims.da_commitment == Some(root))
            {
                return Err(AggregateError::InvalidInput("the requested DA root is not a child's"));
            }
            declare.clone()
        }
    };

    if out_claims.lean_xmss.is_empty() && out_claims.lean_sphincs.is_empty() && out_claims.da_commitment.is_none() {
        return Err(AggregateError::InvalidInput("nothing to publish"));
    }

    let _guard = PROVING.lock().unwrap_or_else(|e| e.into_inner());
    let leaf_rate = key.profile.leaf_rate;
    let rec1_rate = key.profile.rec1_rate;

    // 1] Prove fixed-key XMSS leaf chunks.
    let mut xmss_leaves: Vec<(Vec<LeanXmssClaim>, Vec<[u64; CLAIM_LANES]>, Proof)> = Vec::new();
    for chunk in unique_xmss.chunks(key.profile.xmss_cap) {
        let mut padded = chunk.to_vec();
        while padded.len() < key.profile.xmss_cap {
            padded.push(chunk[0].clone());
        }
        let claims_set: Vec<LeanXmssClaim> = {
            let mut s: Vec<_> = chunk.iter().map(|(pk, msg, _)| (*pk, *msg)).collect();
            s.sort();
            s.dedup();
            s
        };
        let leaf_lanes: Vec<[u64; CLAIM_LANES]> = padded
            .iter()
            .map(|(pk, msg, _)| claim_lanes(&pk.to_bytes(), msg))
            .collect();
        let (w, pi) = key.leaves.xmss.witness(&padded);
        let (proof, _) = prove_with_iv(&key.leaves.xmss.circuit, key.leaves.xmss_iv, &w, &pi, leaf_rate)
            .map_err(|_| AggregateError::ProvingFailed)?;
        xmss_leaves.push((claims_set, leaf_lanes, proof));
    }

    // 2] Prove fixed-key SPHINCS leaf chunks.
    let mut sphincs_leaves: Vec<(Vec<LeanSphincsClaim>, Vec<[u64; CLAIM_LANES]>, Proof)> = Vec::new();
    for chunk in unique_sphincs.chunks(key.profile.sphincs_cap) {
        let mut padded = chunk.to_vec();
        while padded.len() < key.profile.sphincs_cap {
            padded.push(chunk[0].clone());
        }
        let claims_set: Vec<LeanSphincsClaim> = {
            let mut s: Vec<_> = chunk.iter().map(|(pk, msg, _)| (*pk, *msg)).collect();
            s.sort();
            s.dedup();
            s
        };
        let leaf_lanes: Vec<[u64; CLAIM_LANES]> = padded
            .iter()
            .map(|(pk, msg, _)| claim_lanes(&pk.to_bytes(), msg))
            .collect();
        let (w, pi) = key.leaves.sphincs.witness(&padded);
        let (proof, _) = prove_with_iv(&key.leaves.sphincs.circuit, key.leaves.sphincs_iv, &w, &pi, leaf_rate)
            .map_err(|_| AggregateError::ProvingFailed)?;
        sphincs_leaves.push((claims_set, leaf_lanes, proof));
    }

    // 3] Prove fixed-key DA leaf if blobs were supplied.
    let da_leaf: Option<([u8; 32], [u64; 4], Proof)> = if let Some(matrix) = blobs {
        let commitment = matrix.commitment();
        let digest = da_digest_lanes(Some(commitment));
        let (w, pi) = key.leaves.da.witness(matrix);
        let (proof, _) = prove_with_iv(&key.leaves.da.circuit, key.leaves.da_iv, &w, &pi, leaf_rate)
            .map_err(|_| AggregateError::ProvingFailed)?;
        Some((commitment, digest, proof))
    } else {
        None
    };

    // 4] Wrap any extra leaf chunks (beyond the first of each scheme) into intermediate `R` nodes.
    let root_xmss_leaf = if !xmss_leaves.is_empty() {
        Some(xmss_leaves.remove(0))
    } else {
        None
    };
    for (claims_set, leaf_lanes, proof) in xmss_leaves {
        let parent_lanes = xmss_claims_to_lanes(&claims_set);
        let node = prove_universal_node(
            key,
            &UniversalNodeInput {
                rec0: None,
                rec1: None,
                xmss_leaf: Some(LeafChildInput {
                    proof: &proof,
                    claims: &leaf_lanes,
                    da_digest: [0; 4],
                }),
                sphincs_leaf: None,
                da_leaf: None,
                parent_xmss: &parent_lanes,
                parent_sphincs: &[],
                da_pick: DaPick::None,
            },
            AggregateClaims {
                lean_xmss: claims_set,
                lean_sphincs: Vec::new(),
                da_commitment: None,
            },
            rec1_rate,
        )?;
        rec_nodes.push(node);
    }

    let root_sphincs_leaf = if !sphincs_leaves.is_empty() {
        Some(sphincs_leaves.remove(0))
    } else {
        None
    };
    for (claims_set, leaf_lanes, proof) in sphincs_leaves {
        let parent_lanes = sphincs_claims_to_lanes(&claims_set);
        let node = prove_universal_node(
            key,
            &UniversalNodeInput {
                rec0: None,
                rec1: None,
                xmss_leaf: None,
                sphincs_leaf: Some(LeafChildInput {
                    proof: &proof,
                    claims: &leaf_lanes,
                    da_digest: [0; 4],
                }),
                da_leaf: None,
                parent_xmss: &[],
                parent_sphincs: &parent_lanes,
                da_pick: DaPick::None,
            },
            AggregateClaims {
                lean_xmss: Vec::new(),
                lean_sphincs: claims_set,
                da_commitment: None,
            },
            rec1_rate,
        )?;
        rec_nodes.push(node);
    }

    // 5] Fold `rec_nodes` in pairs until at most two remain, preserving any child DA commitment needed by `out_claims`
    //    and pruning claims dropped by `OutputClaims::Only` so intermediate nodes stay within `ClaimBlock` capacity.
    let wanted_da = if da_leaf.is_some() {
        None
    } else {
        out_claims.da_commitment
    };
    let wanted_xmss: Option<BTreeSet<LeanXmssClaim>> = match output {
        OutputClaims::All => None,
        OutputClaims::Only(d) => Some(d.lean_xmss.iter().cloned().collect()),
    };
    let wanted_sphincs: Option<BTreeSet<LeanSphincsClaim>> = match output {
        OutputClaims::All => None,
        OutputClaims::Only(d) => Some(d.lean_sphincs.iter().cloned().collect()),
    };
    while rec_nodes.len() > 2 {
        // Pair non-`rec1_rate` children with `rec1_rate` children when possible to avoid extra re-wraps.
        let (mut at_rec1, mut other): (Vec<_>, Vec<_>) =
            rec_nodes.into_iter().partition(|n| n.log_inv_rate == rec1_rate);
        let mut pairs = Vec::with_capacity((at_rec1.len() + other.len()).div_ceil(2));
        while !other.is_empty() && !at_rec1.is_empty() {
            pairs.push((other.pop().unwrap(), Some(at_rec1.pop().unwrap())));
        }
        let mut rem = at_rec1;
        rem.extend(other);
        let mut rem_iter = rem.into_iter();
        while let Some(a) = rem_iter.next() {
            pairs.push((a, rem_iter.next()));
        }

        let mut next_round = Vec::with_capacity(pairs.len());
        for (a, b_opt) in pairs {
            if let Some(b_node) = b_opt {
                let (a, b_node) = prepare_rec_pair(key, a, b_node)?;
                let (da_pick, da_comm) = if wanted_da.is_some() && a.claims.da_commitment == wanted_da {
                    (DaPick::Rec0, a.claims.da_commitment)
                } else if wanted_da.is_some() && b_node.claims.da_commitment == wanted_da {
                    (DaPick::Rec1, b_node.claims.da_commitment)
                } else if a.claims.da_commitment.is_some() {
                    (DaPick::Rec0, a.claims.da_commitment)
                } else if b_node.claims.da_commitment.is_some() {
                    (DaPick::Rec1, b_node.claims.da_commitment)
                } else {
                    (DaPick::None, None)
                };
                let mut merged = merge_claims(&a.claims, &b_node.claims, da_comm);
                if let Some(ref keep) = wanted_xmss {
                    merged.lean_xmss.retain(|c| keep.contains(c));
                }
                if let Some(ref keep) = wanted_sphincs {
                    merged.lean_sphincs.retain(|c| keep.contains(c));
                }
                let mx = xmss_claims_to_lanes(&merged.lean_xmss);
                let ms = sphincs_claims_to_lanes(&merged.lean_sphincs);
                let folded = prove_universal_node(
                    key,
                    &UniversalNodeInput {
                        rec0: Some(a.as_input()),
                        rec1: Some(b_node.as_input()),
                        xmss_leaf: None,
                        sphincs_leaf: None,
                        da_leaf: None,
                        parent_xmss: &mx,
                        parent_sphincs: &ms,
                        da_pick,
                    },
                    merged,
                    rec1_rate,
                )?;
                next_round.push(folded);
            } else {
                next_round.push(a);
            }
        }
        rec_nodes = next_round;
    }

    // 6] Prove the root `R` node at the caller's requested `log_inv_rate`.
    if rec_nodes.len() == 2 {
        let b_node = rec_nodes.pop().unwrap();
        let a_node = rec_nodes.pop().unwrap();
        let (a_node, b_node) = prepare_rec_pair(key, a_node, b_node)?;
        rec_nodes.push(a_node);
        rec_nodes.push(b_node);
    }
    let rec0 = rec_nodes.first().map(OwnedRecNode::as_input);
    let rec1 = rec_nodes.get(1).map(OwnedRecNode::as_input);
    let da_pick = match out_claims.da_commitment {
        None => DaPick::None,
        Some(target) => {
            if da_leaf.as_ref().is_some_and(|(c, _, _)| *c == target) {
                DaPick::DaLeaf
            } else if rec_nodes
                .first()
                .is_some_and(|n| n.claims.da_commitment == Some(target))
            {
                DaPick::Rec0
            } else if rec_nodes.get(1).is_some_and(|n| n.claims.da_commitment == Some(target)) {
                DaPick::Rec1
            } else {
                return Err(AggregateError::InvalidInput("the requested DA root is not a child's"));
            }
        }
    };

    let parent_xmss = xmss_claims_to_lanes(&out_claims.lean_xmss);
    let parent_sphincs = sphincs_claims_to_lanes(&out_claims.lean_sphincs);
    let root = prove_universal_node(
        key,
        &UniversalNodeInput {
            rec0,
            rec1,
            xmss_leaf: root_xmss_leaf.as_ref().map(|(_, lanes, proof)| LeafChildInput {
                proof,
                claims: lanes,
                da_digest: [0; 4],
            }),
            sphincs_leaf: root_sphincs_leaf.as_ref().map(|(_, lanes, proof)| LeafChildInput {
                proof,
                claims: lanes,
                da_digest: [0; 4],
            }),
            da_leaf: da_leaf.as_ref().map(|(_, digest, proof)| LeafChildInput {
                proof,
                claims: &[],
                da_digest: *digest,
            }),
            parent_xmss: &parent_xmss,
            parent_sphincs: &parent_sphincs,
            da_pick,
        },
        out_claims,
        log_inv_rate,
    )?;

    Ok((
        root.claims,
        AggregateProof {
            w_point: root.defer.point,
            proof: root.proof,
        },
    ))
}

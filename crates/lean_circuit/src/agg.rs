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
    DaPick, InlineLeaf, LeafChildInput, RecChildInput, UniversalKey, UniversalNodeInput, uniform_key,
};

/// The recursion key the API proves and verifies with: the uniform step.
pub fn key() -> &'static UniversalKey {
    uniform_key()
}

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
        let key = key();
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
        let key = key();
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
    let _ = key();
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

    let key = key();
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
    let rate = key.profile.rec1_rate;
    if rec_nodes.iter().any(|n| n.log_inv_rate != rate) {
        // The uniform step verifies its recursive children at one rate.
        return Err(AggregateError::InvalidChild);
    }

    // 1] The work items: a chunk of up to `xmss_cap` leanXMSS and `sphincs_cap` leanSPHINCS signatures, computed
    //    inside one node each.
    let xmss_chunks: Vec<_> = unique_xmss.chunks(key.profile.xmss_cap).collect();
    let sphincs_chunks: Vec<_> = unique_sphincs.chunks(key.profile.sphincs_cap).collect();
    let n_items = xmss_chunks.len().max(sphincs_chunks.len());
    let mut items: std::collections::VecDeque<usize> = (0..n_items).collect();
    let da_leaf: Option<([u8; 32], [u64; 4], Proof)> = if let Some(matrix) = blobs {
        let commitment = matrix.commitment();
        let digest = da_digest_lanes(Some(commitment));
        let (w, pi) = key.leaves.da.witness(matrix);
        let (proof, _) = prove_with_iv(&key.leaves.da.circuit, key.leaves.da_iv, &w, &pi, key.profile.leaf_rate)
            .map_err(|_| AggregateError::ProvingFailed)?;
        Some((commitment, digest, proof))
    } else {
        None
    };
    let wanted_xmss: Option<BTreeSet<LeanXmssClaim>> = match output {
        OutputClaims::All => None,
        OutputClaims::Only(d) => Some(d.lean_xmss.iter().cloned().collect()),
    };
    let wanted_sphincs: Option<BTreeSet<LeanSphincsClaim>> = match output {
        OutputClaims::All => None,
        OutputClaims::Only(d) => Some(d.lean_sphincs.iter().cloned().collect()),
    };

    // 2] Nodes: each takes the next item, if any, and up to two earlier results; the last one is the root, which also
    //    takes the DA leaf and publishes exactly `out_claims`.
    let mut queue: std::collections::VecDeque<OwnedRecNode> = rec_nodes.into();
    loop {
        let is_root = items.len() <= 1 && queue.len() <= 2;
        let item = items.pop_front();
        let n_rec = if is_root { queue.len() } else { queue.len().min(2) };
        if item.is_none() && n_rec < 2 && !is_root {
            unreachable!("a node without an item merges two results");
        }
        let recs: Vec<OwnedRecNode> = queue.drain(..n_rec).collect();
        let xs: Vec<_> = item
            .and_then(|i| xmss_chunks.get(i))
            .map(|c| c.to_vec())
            .unwrap_or_default();
        let ss: Vec<_> = item
            .and_then(|i| sphincs_chunks.get(i))
            .map(|c| c.to_vec())
            .unwrap_or_default();
        let xmss_inline = (!xs.is_empty()).then(|| {
            let mut padded = xs.clone();
            padded.resize(key.profile.xmss_cap, xs[0].clone());
            InlineLeaf {
                witness: key.leaves.xmss.witness(&padded).0,
                claims: padded.iter().map(|(pk, m, _)| claim_lanes(&pk.to_bytes(), m)).collect(),
            }
        });
        let sphincs_inline = (!ss.is_empty()).then(|| {
            let mut padded = ss.clone();
            padded.resize(key.profile.sphincs_cap, ss[0].clone());
            InlineLeaf {
                witness: key.leaves.sphincs.witness(&padded).0,
                claims: padded.iter().map(|(pk, m, _)| claim_lanes(&pk.to_bytes(), m)).collect(),
            }
        });
        let mut xmss: BTreeSet<LeanXmssClaim> = xs.iter().map(|(pk, m, _)| (*pk, *m)).collect();
        let mut sphincs: BTreeSet<LeanSphincsClaim> = ss.iter().map(|(pk, m, _)| (*pk, *m)).collect();
        for r in &recs {
            xmss.extend(r.claims.lean_xmss.iter().cloned());
            sphincs.extend(r.claims.lean_sphincs.iter().cloned());
        }
        let (node_claims, da_pick, node_rate) = if is_root {
            let da_pick = match out_claims.da_commitment {
                None => DaPick::None,
                Some(target) => {
                    if da_leaf.as_ref().is_some_and(|(c, _, _)| *c == target) {
                        DaPick::DaLeaf
                    } else if recs.first().is_some_and(|n| n.claims.da_commitment == Some(target)) {
                        DaPick::Rec0
                    } else if recs.get(1).is_some_and(|n| n.claims.da_commitment == Some(target)) {
                        DaPick::Rec1
                    } else {
                        return Err(AggregateError::InvalidInput("the requested DA root is not a child's"));
                    }
                }
            };
            (out_claims.clone(), da_pick, log_inv_rate)
        } else {
            if let Some(keep) = &wanted_xmss {
                xmss.retain(|c| keep.contains(c));
            }
            if let Some(keep) = &wanted_sphincs {
                sphincs.retain(|c| keep.contains(c));
            }
            let wanted_da = out_claims.da_commitment;
            let (da_pick, da) =
                if wanted_da.is_some() && recs.first().is_some_and(|n| n.claims.da_commitment == wanted_da) {
                    (DaPick::Rec0, wanted_da)
                } else if wanted_da.is_some() && recs.get(1).is_some_and(|n| n.claims.da_commitment == wanted_da) {
                    (DaPick::Rec1, wanted_da)
                } else {
                    (DaPick::None, None)
                };
            let claims = AggregateClaims {
                lean_xmss: xmss.into_iter().collect(),
                lean_sphincs: sphincs.into_iter().collect(),
                da_commitment: da,
            };
            (claims, da_pick, rate)
        };
        let parent_xmss = xmss_claims_to_lanes(&node_claims.lean_xmss);
        let parent_sphincs = sphincs_claims_to_lanes(&node_claims.lean_sphincs);
        let input = UniversalNodeInput {
            rec0: recs.first().map(OwnedRecNode::as_input),
            rec1: recs.get(1).map(OwnedRecNode::as_input),
            xmss_leaf: None,
            sphincs_leaf: None,
            da_leaf: if is_root {
                da_leaf.as_ref().map(|(_, digest, proof)| LeafChildInput {
                    proof,
                    claims: &[],
                    da_digest: *digest,
                })
            } else {
                None
            },
            parent_xmss: &parent_xmss,
            parent_sphincs: &parent_sphincs,
            da_pick,
            xmss_inline: xmss_inline.as_ref(),
            sphincs_inline: sphincs_inline.as_ref(),
        };
        let node = prove_universal_node(key, &input, node_claims, node_rate)?;
        if is_root {
            return Ok((
                node.claims,
                AggregateProof {
                    w_point: node.defer.point,
                    proof: node.proof,
                },
            ));
        }
        queue.push_back(node);
    }
}

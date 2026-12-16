//! The child store: aggregates proved by `leanvm-fuzz-seed store`, one file each in the leaf cache's format
//! (`u64 LE claims length ‖ claims ‖ proof`), with a manifest that pins the protocol and the guest.

use crate::proofmap::ProofMap;
use aggregation::AggregateProof;
use claims::AggregateClaims;
use serde::{Deserialize, Serialize};
use std::path::{Path, PathBuf};

#[derive(Serialize, Deserialize, Clone, Debug)]
pub struct Manifest {
    pub protocol_version: u32,
    pub guest_iv: String,
    pub entries: Vec<ManifestEntry>,
}

#[derive(Serialize, Deserialize, Clone, Debug)]
pub struct ManifestEntry {
    pub index: usize,
    pub depth: usize,
    pub rate: usize,
    pub description: String,
}

pub struct StoreEntry {
    pub claims: AggregateClaims,
    pub proof: AggregateProof,
    /// `proof.to_bytes()`.
    pub bytes: Vec<u8>,
    pub map: ProofMap,
    pub depth: usize,
}

/// `LEANVM_FUZZ_STORE`, else `fuzz/out/store`.
pub fn dir() -> PathBuf {
    std::env::var_os("LEANVM_FUZZ_STORE")
        .filter(|dir| !dir.is_empty())
        .map_or_else(
            || concat!(env!("CARGO_MANIFEST_DIR"), "/../out/store").into(),
            PathBuf::from,
        )
}

pub fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// The current guest's Fiat-Shamir IV, in hex.
pub fn guest_iv() -> String {
    hex(&aggregation::unified_guest().bytecode().fiat_shamir_iv())
}

pub fn entry_path(dir: &Path, index: usize) -> PathBuf {
    dir.join(format!("{index}.bin"))
}

pub fn encode_entry(claims: &AggregateClaims, proof: &AggregateProof) -> Vec<u8> {
    let claims = claims.to_bytes();
    let mut out = (claims.len() as u64).to_le_bytes().to_vec();
    out.extend(claims);
    out.extend(proof.to_bytes());
    out
}

pub fn decode_entry(bytes: &[u8]) -> Option<(AggregateClaims, AggregateProof)> {
    let (len, rest) = bytes.split_first_chunk()?;
    let (claims, proof) = rest.split_at_checked(usize::try_from(u64::from_le_bytes(*len)).ok()?)?;
    Some((AggregateClaims::from_bytes(claims)?, AggregateProof::from_bytes(proof)?))
}

/// The manifest of `dir`, if it is there and matches this build's protocol and guest.
pub fn fresh_manifest(dir: &Path) -> Option<Manifest> {
    let manifest: Manifest = serde_json::from_slice(&std::fs::read(dir.join("manifest.json")).ok()?).ok()?;
    (manifest.protocol_version == aggregation::PROTOCOL_VERSION && manifest.guest_iv == guest_iv()).then_some(manifest)
}

/// Every entry of the store at `dir`. Exits with code 2 if the store is missing or stale.
pub fn load(dir: &Path) -> Vec<StoreEntry> {
    fn stale() -> ! {
        crate::fail_setup("store is stale: run leanvm-fuzz-seed store")
    }
    let manifest = fresh_manifest(dir).unwrap_or_else(|| stale());
    manifest
        .entries
        .iter()
        .map(|entry| {
            let bytes = std::fs::read(entry_path(dir, entry.index)).unwrap_or_else(|_| stale());
            let (claims, proof) = decode_entry(&bytes).unwrap_or_else(|| stale());
            let map = ProofMap::new(&claims, &proof);
            StoreEntry {
                bytes: proof.to_bytes(),
                claims,
                proof,
                map,
                depth: entry.depth,
            }
        })
        .collect()
}

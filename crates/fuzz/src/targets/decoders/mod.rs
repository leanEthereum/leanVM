//! The `decoders` group: every byte string a peer can send, from honest encodings edited and from garbage: leanVM
//! proofs, aggregate proofs and their claims, leanPCS claims and opening proofs, leanXMSS and leanSPHINCS keys and
//! signatures, LeanDA cells. Decoding never panics and is canonical, and an edited honest input is refused.

use crate::{Cost, Finding, Target, catch};

mod aggregate;
mod lean_da;
mod lean_pcs;
mod signatures;
mod vm_proof;

pub static TARGETS: &[&Target] = &[
    &Target {
        name: "decode-vm-proof",
        about: "garbage leanVM proofs, from random bytes and announcements on the caps' edges: no panic, never accepted, replay_unchecked agrees with verify",
        cost: Cost::Medium,
        run: vm_proof::run,
    },
    &Target {
        name: "decode-aggregate",
        about: "aggregate proofs and claims from bytes: decoding is canonical, garbage never verifies, and an honest aggregate with edited claims, deferred claim or proof is refused",
        cost: Cost::Heavy,
        run: aggregate::run,
    },
    &Target {
        name: "decode-lean-pcs",
        about: "leanPCS claims and opening proofs: decoding is canonical, and an honest opening with an edited token or claim is refused",
        cost: Cost::Medium,
        run: lean_pcs::run,
    },
    &Target {
        name: "decode-signatures",
        about: "leanXMSS and leanSPHINCS keys and signatures from bytes: bijective decoding, garbage refused without a panic, and an edited signature, key or message refused",
        cost: Cost::Medium,
        run: signatures::run,
    },
    &Target {
        name: "decode-lean-da",
        about: "LeanDA cells and paths: an honest cell verifies, an edited cell, path, index, count or root does not, distinct blob lists commit apart, and bad counts are errors",
        cost: Cost::Medium,
        run: lean_da::run,
    },
];

/// `decode(bytes)`, which must not panic and must encode back to exactly `bytes` when it decodes: Medium `key` if not.
fn canonical<T>(
    bytes: &[u8],
    decode: impl FnOnce(&[u8]) -> Option<T>,
    encode: impl FnOnce(&T) -> Vec<u8>,
    key: &str,
) -> Result<Option<T>, Finding> {
    let value = catch(|| decode(bytes))?;
    if value.as_ref().is_some_and(|v| encode(v) != bytes) {
        return Err(Finding::medium(key, format!("{} bytes", bytes.len())));
    }
    Ok(value)
}

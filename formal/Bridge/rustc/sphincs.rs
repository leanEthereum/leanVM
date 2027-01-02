//! The deployed leanSPHINCS verifier in one LTO module, with its Keccak and memory routines:
//! `sphincs_verify(pk, msg, sig)`, the deployed `lean_sphincs::verify` on raw leanSPHINCS wire byte arrays, returns 1
//! when the signature verifies, else 0.

#![no_std]
#![no_builtins]

mod mem;
mod runtime;

use lean_sphincs::{LeanSphincsPublicKey, LeanSphincsSignature, MESSAGE_LEN, PUB_KEY_SIZE, SIG_SIZE, verify};

/// Verifies a leanSPHINCS signature on raw wire bytes: returns 1 when `sig` is a valid signature of `msg` under `pk`,
/// else 0.
///
/// # Safety
/// `pk`, `msg`, and `sig` are non-null and readable over `PUB_KEY_SIZE` (40), `MESSAGE_LEN` (40),
/// and `SIG_SIZE` (6772) bytes respectively (any alignment), remain unchanged throughout the call,
/// do not wrap the address space, and are disjoint from the callee's stack.
/// The caller provides a valid ABI stack with at least 20,032 writable bytes below entry `RSP` on
/// x86-64 (plus the 8-byte return address at `RSP`) or 19,888 writable bytes below 16-byte-aligned
/// entry `SP` on AArch64.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sphincs_verify(
    pk: *const [u8; PUB_KEY_SIZE],
    msg: *const [u8; MESSAGE_LEN],
    sig: *const [u8; SIG_SIZE],
) -> u64 {
    // SAFETY: the caller supplies `pk` non-null and readable over `PUB_KEY_SIZE` bytes, unchanged during the call.
    let pk = LeanSphincsPublicKey::from_bytes(unsafe { &*pk });
    // SAFETY: the caller supplies `msg` non-null and readable over `MESSAGE_LEN` bytes, unchanged during the call.
    let msg = unsafe { &*msg };
    // SAFETY: the caller supplies `sig` non-null and readable over `SIG_SIZE` bytes, unchanged during the call.
    let sig = LeanSphincsSignature::from_bytes(unsafe { &*sig });
    u64::from(verify(&pk, msg, &sig))
}

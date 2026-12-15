//! `xmss_verify(pk, msg, sig)`: the deployed `lean_xmss::verify` on raw leanXMSS wire byte arrays;
//! returns 1 when the signature verifies, else 0.

use lean_xmss::{LeanXmssPublicKey, LeanXmssSignature, MESSAGE_LEN, PUB_KEY_SIZE, SIG_SIZE, verify};

/// Verifies a leanXMSS signature on raw wire bytes: returns 1 when `sig` is a valid signature of `msg` under `pk`,
/// else 0.
///
/// # Safety
/// `pk`, `msg` and `sig` are non-null and readable over `PUB_KEY_SIZE` (36), `MESSAGE_LEN` (36) and `SIG_SIZE` (1894)
/// bytes (any alignment), remain unchanged throughout the call, do not wrap the address space, and are disjoint from
/// the callee's stack: 5,872 writable bytes below entry `RSP` on x86-64, 5,776 below 16-byte-aligned `SP` on AArch64.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn xmss_verify(
    pk: *const [u8; PUB_KEY_SIZE],
    msg: *const [u8; MESSAGE_LEN],
    sig: *const [u8; SIG_SIZE],
) -> u64 {
    // SAFETY: the caller supplies `pk` non-null and readable over `PUB_KEY_SIZE` bytes, unchanged during the call.
    let pk = LeanXmssPublicKey::from_bytes(unsafe { &*pk });
    // SAFETY: the caller supplies `msg` non-null and readable over `MESSAGE_LEN` bytes, unchanged during the call.
    let msg = unsafe { &*msg };
    // SAFETY: the caller supplies `sig` non-null and readable over `SIG_SIZE` bytes, unchanged during the call.
    let sig = LeanXmssSignature::from_bytes(unsafe { &*sig });
    u64::from(verify(&pk, msg, &sig))
}

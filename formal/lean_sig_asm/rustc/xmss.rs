//! `xmss_verify(ctx)`: the deployed `lean_xmss::verify` on the input words from byte 1024 of the context at `ctx`, each
//! word's bytes little-endian: the public key (words 0 to 3), the message (words 4 to 7), the leaf index (the low 32
//! bits of word 8), then the signature's other bytes; returns 1 when the signature verifies, else 0.

use lean_xmss::{LeanXmssPublicKey, LeanXmssSignature, MESSAGE_LEN, PUB_KEY_SIZE, SIG_SIZE, verify};

/// The input's first word in the context.
const INPUT: usize = 1024 / 8;

/// The input's words: the public key (4), the message (4), the leaf index (1), then the signature's other bytes.
const WORDS: usize = 9 + (SIG_SIZE - 4) / 8;
const _: () = assert!(PUB_KEY_SIZE == 4 * 8 && MESSAGE_LEN == 4 * 8 && (SIG_SIZE - 4) % 8 == 0);

/// Verifies a leanXMSS signature read from the input words of the context at `ctx`: returns 1 when it verifies, else 0.
///
/// # Safety
/// `ctx` is non-null and 8-byte aligned. Pointer arithmetic from `ctx` through
/// `ctx.add(128 + WORDS)` (`WORDS` is 203) stays within one allocation, allowing its one-past end,
/// and does not wrap.
/// The `WORDS` `u64` words starting 1024 bytes after `ctx` are initialized, readable,
/// and remain unchanged throughout the call. No other context bytes are read.
/// Their contents are unrestricted; the leaf index uses only its low 32 bits.
/// The input region is disjoint from the callee's stack.
/// The input does not overlap the verifier's own static data or GOT entries;
/// inputs from the caller's allocations or statics always satisfy this.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn xmss_verify(ctx: *const u64) -> u64 {
    // SAFETY: the caller supplies `WORDS` initialized, readable words from byte 1024 after `ctx`, 8-byte aligned,
    // unchanged during the call, in one allocation that `ctx.add(INPUT + WORDS)` does not leave.
    let words = unsafe { core::slice::from_raw_parts(ctx.add(INPUT), WORDS) };
    let mut pk = [0; PUB_KEY_SIZE];
    let mut message = [0; MESSAGE_LEN];
    let mut sig = [0; SIG_SIZE];
    for (bytes, word) in pk.as_chunks_mut().0.iter_mut().zip(&words[..4]) {
        *bytes = word.to_le_bytes();
    }
    for (bytes, word) in message.as_chunks_mut().0.iter_mut().zip(&words[4..8]) {
        *bytes = word.to_le_bytes();
    }
    sig[..4].copy_from_slice(&(words[8] as u32).to_le_bytes());
    for (bytes, word) in sig[4..].as_chunks_mut().0.iter_mut().zip(&words[9..]) {
        *bytes = word.to_le_bytes();
    }
    let pk = LeanXmssPublicKey::from_bytes(&pk);
    u64::from(verify(&pk, &message, &LeanXmssSignature::from_bytes(&sig)))
}

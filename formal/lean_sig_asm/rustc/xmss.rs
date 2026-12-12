//! `xmss_verify(ctx)`: the deployed `lean_xmss::verify` on the input words from byte 1024 of the context at `ctx`, each
//! word's bytes little-endian: the public key's 36 bytes (words 0 to 4), the message's 36 bytes (words 5 to 9), the
//! leaf index (the low 32 bits of word 10), then the signature's other bytes; the bytes of a value's last word past its
//! end are ignored. Returns 1 when the signature verifies, else 0.

use lean_xmss::{LeanXmssPublicKey, LeanXmssSignature, MESSAGE_LEN, PUB_KEY_SIZE, SIG_SIZE, verify};

/// The input's first word in the context.
const INPUT: usize = 1024 / 8;

/// The public key's words.
const PUB_KEY_WORDS: usize = PUB_KEY_SIZE.div_ceil(8);
/// The message's words.
const MESSAGE_WORDS: usize = MESSAGE_LEN.div_ceil(8);
/// The input's words: the public key, the message, the leaf index (1), then the signature's other bytes.
const WORDS: usize = PUB_KEY_WORDS + MESSAGE_WORDS + 1 + (SIG_SIZE - 4).div_ceil(8);

/// Writes `words`' little-endian bytes over `bytes`, in order, dropping the last word's bytes past the end.
fn fill(bytes: &mut [u8], words: &[u64]) {
    for (chunk, word) in bytes.chunks_mut(8).zip(words) {
        chunk.copy_from_slice(&word.to_le_bytes()[..chunk.len()]);
    }
}

/// Verifies a leanXMSS signature read from the input words of the context at `ctx`: returns 1 when it verifies, else 0.
///
/// # Safety
/// `ctx` is non-null and 8-byte aligned. Pointer arithmetic from `ctx` through
/// `ctx.add(128 + WORDS)` (`WORDS` is 248) stays within one allocation, allowing its one-past end,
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
    let (pk_words, rest) = words.split_at(PUB_KEY_WORDS);
    let mut pk = [0; PUB_KEY_SIZE];
    let mut message = [0; MESSAGE_LEN];
    let mut sig = [0; SIG_SIZE];
    fill(&mut pk, pk_words);
    let (message_words, rest) = rest.split_at(MESSAGE_WORDS);
    fill(&mut message, message_words);
    sig[..4].copy_from_slice(&(rest[0] as u32).to_le_bytes());
    fill(&mut sig[4..], &rest[1..]);
    let pk = LeanXmssPublicKey::from_bytes(&pk);
    u64::from(verify(&pk, &message, &LeanXmssSignature::from_bytes(&sig)))
}

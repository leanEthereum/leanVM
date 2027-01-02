//! The one-time signature, WOTS+C: `v` hash chains of `w - 1` steps, and a
//! target-sum code in place of the Winternitz checksum.
//!
//! The message digest of key `e` is `H(R | P | root | FRAME | M | BE32(e))`, its first `n` bytes read as `v` digits of
//! `log2 w` bits, most significant first within a byte. It is a codeword when they sum to `T`: the signer
//! (`eth-xmss-vrf`) grinds the randomizer `R` until it is.

use keccak256::RATE;

use crate::*;

/// The signed context: `leanXMSS:160-v1`, then 3 zero bytes, as long as leanSPHINCS's.
pub const CONTEXT: [u8; 18] = *b"leanXMSS:160-v1\0\0\0";
/// FIPS 205's pure framing, `0 | len(CONTEXT) | CONTEXT`.
pub const FRAME: [u8; CONTEXT.len() + 2] = keccak256::frame(&CONTEXT);
/// Bytes of the message digest's input `R | P | root | FRAME | M | BE32(e)`: one block.
pub const DIGEST_INPUT_LEN: usize = RANDOMIZER_LEN + PUBLIC_PARAM_LEN + N + FRAME.len() + MESSAGE_LEN + LEAF_INDEX_SIZE;
const _: () = assert!(DIGEST_INPUT_LEN == 124 && DIGEST_INPUT_LEN < RATE);

/// One step of chain `i` of key `e`, from position `j` to `j + 1`: `Th(P, ADRSc(CHAIN, e, i, j), value)`.
pub fn chain_step(pp: &PublicParam, e: LeafIndex, i: usize, j: usize, value: &Digest) -> Digest {
    th(pp, &chain_adrs(e, i, j), value)
}

/// `steps` steps of chain `i` of key `e` from position `start`.
pub fn chain(pp: &PublicParam, e: LeafIndex, i: usize, start: usize, steps: usize, value: Digest) -> Digest {
    debug_assert!(start + steps < CHAIN_LEN);
    (start..start + steps).fold(value, |current, j| chain_step(pp, e, i, j, &current))
}

/// The address of the step of chain `i` of key `e` from position `j`.
pub fn chain_adrs(e: LeafIndex, i: usize, j: usize) -> Adrs {
    adrs(ADRS_CHAIN, e, i as u32, j as u32)
}

/// The address of key `e`'s one-time public key.
pub fn wots_pk_adrs(e: LeafIndex) -> Adrs {
    adrs(ADRS_WOTS_PK, e, 0, 0)
}

/// The Merkle leaf of key `e`, its one-time public key: `Th` over its `v` chain ends.
pub fn wots_pk(pp: &PublicParam, e: LeafIndex, ends: &[Digest; V]) -> Digest {
    th_digests(pp, &wots_pk_adrs(e), ends)
}

/// The digest's input of key `e`, `R | P | root | FRAME | M | BE32(e)`. The leaf index makes a randomizer search
/// target one key's codeword, not any of the keys'.
pub fn digest_input(
    randomizer: &Randomizer,
    pp: &PublicParam,
    root: &Digest,
    e: LeafIndex,
    message: &Message,
) -> [u8; DIGEST_INPUT_LEN] {
    let mut out = [0; DIGEST_INPUT_LEN];
    let parts: [&[u8]; 6] = [randomizer, pp, root, &FRAME, message, &e.to_be_bytes()];
    let mut at = 0;
    for part in parts {
        out[at..at + part.len()].copy_from_slice(part);
        at += part.len();
    }
    out
}

/// The message digest of key `e`, `Keccak-256(R | P | root | FRAME | M | BE32(e))`, all 32 bytes.
pub fn message_digest(
    randomizer: &Randomizer,
    pp: &PublicParam,
    root: &Digest,
    e: LeafIndex,
    message: &Message,
) -> keccak256::Hash {
    keccak256::hash(&digest_input(randomizer, pp, root, e, message))
}

/// The digest's `v` digits, if it is a codeword: they sum to `T`.
pub fn codeword(digest: &keccak256::Hash) -> Option<[u8; V]> {
    let x = digits(digest);
    (x.iter().map(|&d| usize::from(d)).sum::<usize>() == TARGET_SUM).then_some(x)
}

/// The `v` digits of the digest's first `n` bytes, codeword or not: digit `4 b + k` is `(byte_b >> (6 - 2 k)) & 3`.
pub fn digits(digest: &keccak256::Hash) -> [u8; V] {
    const _: () = assert!(W == 2);
    core::array::from_fn(|i| (digest[i / 4] >> (6 - 2 * (i % 4))) & 3)
}

/// `Ots.leaf`: the leaf a claimed signature recovers, or `None` if the digest is not a codeword.
pub fn wots_leaf(
    pp: &PublicParam,
    root: &Digest,
    e: LeafIndex,
    message: &Message,
    randomizer: &Randomizer,
    values: &[Digest; V],
) -> Option<Digest> {
    let x = codeword(&message_digest(randomizer, pp, root, e, message))?;
    Some(wots_pk(pp, e, &chain_ends(pp, e, &x, values)))
}

/// Each chain's end, from the value at its digit's position.
#[cfg(not(feature = "std"))]
pub(crate) fn chain_ends(pp: &PublicParam, e: LeafIndex, x: &[u8; V], values: &[Digest; V]) -> [Digest; V] {
    core::array::from_fn(|i| {
        let start = x[i] as usize;
        chain(pp, e, i, start, CHAIN_LEN - 1 - start, values[i])
    })
}

/// Each chain's end, from the value at its digit's position: as [`chain`] computes it, each step one batch over the
/// chains still running.
#[cfg(feature = "std")]
pub fn chain_ends(pp: &PublicParam, e: LeafIndex, x: &[u8; V], values: &[Digest; V]) -> [Digest; V] {
    let mut ends = *values;
    for from in 0..CHAIN_LEN - 1 {
        let running: Vec<usize> = (0..V).filter(|&i| usize::from(x[i]) <= from).collect();
        let steps = running.iter().map(|&i| (chain_adrs(e, i, from), ends[i]));
        for (&i, end) in running.iter().zip(th_many(pp, steps)) {
            ends[i] = end;
        }
    }
    ends
}

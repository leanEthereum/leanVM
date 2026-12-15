//! The address and the hash functions, on Keccak-256.
//!
//! `F`, `H` and `T_l` are one function, [`th`]: `Th(P, A, x) = Trunc_n(Keccak-256(P | A | x))`, `P` = `PK.seed`, `A`
//! FIPS 205's 22-byte compressed address ([`adrs`]) and `x` the `n`-byte values concatenated, no padding: value `k`
//! starts at byte `42 + n k`.
//!
//! The secrets are SHAKE256, a function other than Keccak-256, of `P | A | SK.seed`, one call per one-time key, per
//! FORS tree and for a key's surrogates, `A` of type `WOTS_PRF`, `FORS_PRF` or `SURROGATE`; the key derivation's call
//! has type `KEYS`, `KEYS_PREFIX` for `P`. Distinct Keccak-256 calls of one key differ: in the address after `P`, or,
//! a key's encoding attempts sharing one, in the counter. The encoding's input has a type of its own. `PRF_msg`'s input
//! (`SK.prf | P | FRAME | M`, 112 bytes) and the message digest's (`R | P | root | FRAME | M`, 120 bytes) have lengths
//! no `Th` input has.

use keccak256::Hasher;
pub use keccak256::{ADRS_CHAIN, ADRS_LEN, ADRS_TREE, ADRS_WOTS_PK, ADRS_WOTS_PRF, Adrs, adrs, th, th_digests, wipe};

use crate::*;

pub type PkSeed = [u8; N];

/// Bytes of `P | A`, where the values start.
pub const PREFIX_LEN: usize = N + ADRS_LEN;

// leanSPHINCS's own address types, FIPS 205's numbering, then the encoding's.
pub const ADRS_FORS_TREE: u8 = 3;
pub const ADRS_FORS_ROOTS: u8 = 4;
pub const ADRS_FORS_PRF: u8 = 6;
pub const ADRS_ENCODING: u8 = 7;
/// The nodes of the top tree above the subtree a key keeps.
pub const ADRS_SURROGATE: u8 = 8;
/// `PK.seed` and `SK.prf` from `SK.seed`.
pub use keccak256::ADRS_KEYS;

/// The key derivation's first `n` bytes, where `P` sits in [`th`]: the scheme's name, zeros, then [`KEPT_HEIGHT`].
pub(crate) const KEYS_PREFIX: [u8; N] = {
    let mut out = [0; N];
    let mut k = 0;
    while k < SEED_TAG.len() {
        out[k] = SEED_TAG[k];
        k += 1;
    }
    out[N - 1] = KEPT_HEIGHT as u8;
    out
};

/// One SHAKE256 call on `P | A | SK.seed`, read to `out`.
pub(crate) fn secrets(pk_seed: &PkSeed, sk_seed: &SecretKey, a: &Adrs, out: &mut [Digest]) {
    keccak256::shake256(&[pk_seed, a, sk_seed], out.as_flattened_mut());
}

/// The signed context: the parameter set.
pub const CONTEXT: [u8; 18] = *b"leanSPHINCS:160-v1";
/// FIPS 205's pure framing, `0 | len(CONTEXT) | CONTEXT`.
pub const FRAME: [u8; CONTEXT.len() + 2] = keccak256::frame(&CONTEXT);

/// `PRF_msg(SK.prf, opt_rand, M) = Trunc_n(Keccak-256(SK.prf | opt_rand | FRAME | M))`, 112 bytes.
pub(crate) fn prf_msg(sk_prf: &[u8; 32], opt_rand: &[u8; N], m: &Message) -> Digest {
    keccak256::truncate(
        Hasher::new()
            .update(sk_prf)
            .update(opt_rand)
            .update(&FRAME)
            .update(m)
            .finalize(),
    )
}

/// Bytes of the message digest's input `X = R | P | root | FRAME | M`.
pub const DIGEST_INPUT_LEN: usize = 3 * N + FRAME.len() + MESSAGE_LEN;
const _: () = assert!(DIGEST_INPUT_LEN == 120 && DIGEST_INPUT_LEN < keccak256::RATE);
const _: () = assert!(SEED_TAG.len() < N - 1 && 32 + N + FRAME.len() + MESSAGE_LEN == 112);

/// The message digest's input `X = R | P | root | FRAME | M`.
pub fn digest_input(r: &Digest, pk_seed: &PkSeed, root: &Digest, m: &Message) -> [u8; DIGEST_INPUT_LEN] {
    let mut out = [0; DIGEST_INPUT_LEN];
    let parts: [&[u8]; 5] = [r, pk_seed, root, &FRAME, m];
    let mut at = 0;
    for part in parts {
        out[at..at + part.len()].copy_from_slice(part);
        at += part.len();
    }
    out
}

/// `H_msg`: `Keccak-256(X)`, all 32 bytes, of which [`digest_fields`] reads the first 27.
pub fn message_digest(r: &Digest, pk_seed: &PkSeed, root: &Digest, m: &Message) -> keccak256::Hash {
    keccak256::hash(&digest_input(r, pk_seed, root, m))
}

/// The inputs `P | A | x` of [`th_many`], one after the other, and the Keccak-256 of each.
#[cfg(feature = "std")]
fn th_wide<'a>(
    pk_seed: &PkSeed,
    len: usize,
    inputs: impl ExactSizeIterator<Item = (Adrs, &'a [u8])>,
) -> (Vec<u8>, Vec<keccak256::Hash>) {
    let size = PREFIX_LEN + len;
    let mut data = Vec::with_capacity(inputs.len() * size);
    for (a, values) in inputs {
        debug_assert_eq!(values.len(), len);
        data.extend_from_slice(pk_seed);
        data.extend_from_slice(&a);
        data.extend_from_slice(values);
    }
    let mut wide = vec![[0; keccak256::OUT_LEN]; data.len() / size];
    keccak256::hash_many(&data, size, wide.as_flattened_mut());
    (data, wide)
}

/// [`th`] of many inputs at once, through the batched hash: each an address and `len` bytes of values, in order.
#[cfg(feature = "std")]
pub(crate) fn th_many<'a>(
    pk_seed: &PkSeed,
    len: usize,
    inputs: impl ExactSizeIterator<Item = (Adrs, &'a [u8])>,
) -> Vec<Digest> {
    th_wide(pk_seed, len, inputs)
        .1
        .into_iter()
        .map(keccak256::truncate)
        .collect()
}

/// [`th_many`] of inputs that hold secrets: the inputs and the full digests are wiped, and the digests are collected
/// into a buffer of exactly their length, which the caller wipes.
#[cfg(feature = "std")]
pub(crate) fn th_many_secret<'a>(
    pk_seed: &PkSeed,
    len: usize,
    inputs: impl ExactSizeIterator<Item = (Adrs, &'a [u8])>,
) -> Vec<Digest> {
    let (mut data, mut wide) = th_wide(pk_seed, len, inputs);
    let mut out = Vec::with_capacity(wide.len());
    out.extend(wide.iter().map(|&digest| keccak256::truncate(digest)));
    wipe(&mut data);
    wipe(wide.as_flattened_mut());
    out
}

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::*;

    /// `th_many_secret` gives `th_many`'s digests in a buffer of exactly their length, with no spare capacity to
    /// leave a copy of what the buffer held before.
    #[test]
    fn th_many_secret_is_th_many() {
        let pk_seed = [3; N];
        let values: Vec<[u8; 2 * N]> = (0..70u8).map(|i| [i; 2 * N]).collect();
        let inputs = || {
            values
                .iter()
                .enumerate()
                .map(|(i, v)| (adrs(0, 0, ADRS_TREE, 0, 0, i as u32), &v[..]))
        };
        let secret = th_many_secret(&pk_seed, 2 * N, inputs());
        assert_eq!(secret, th_many(&pk_seed, 2 * N, inputs()));
        assert_eq!(secret.capacity(), secret.len());
    }
}

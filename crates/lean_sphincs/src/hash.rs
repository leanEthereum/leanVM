//! The address and the hash functions, on Keccak-256.
//!
//! `F`, `H` and `T_l` are one function, [`th`]: `Th(P, A, x) = Trunc_n(Keccak-256(P | A | x))`, `P` = `PK.seed`, `A`
//! FIPS 205's 22-byte compressed address ([`adrs`]) and `x` the `n`-byte values concatenated, no padding: value `k`
//! starts at byte `40 + n k`. `PRF` is [`th`] of `SK.seed`.
//!
//! Distinct hash calls of one key have distinct addresses, and with `P` first, distinct inputs. The encoding's input
//! has a type of its own, the message digest's (`R | P | root | FRAME | M`) a length no other input has.

use keccak256::Hasher;
pub use keccak256::{ADRS_CHAIN, ADRS_LEN, ADRS_TREE, ADRS_WOTS_PK, ADRS_WOTS_PRF, Adrs, adrs, th, th_digests};

use crate::*;

pub type PkSeed = [u8; N];

/// Bytes of `P | A`, where the values start.
pub const PREFIX_LEN: usize = N + ADRS_LEN;

// leanSPHINCS's own address types, FIPS 205's numbering, then the encoding's.
pub const ADRS_FORS_TREE: u8 = 3;
pub const ADRS_FORS_ROOTS: u8 = 4;
pub const ADRS_FORS_PRF: u8 = 6;
pub const ADRS_ENCODING: u8 = 7;
/// `PK.seed` (`word2 = 0`) and `SK.prf` (`word2 = 1`) from `SK.seed`.
pub use keccak256::ADRS_KEYS;

/// `PRF(PK.seed, SK.seed, ADRS)`.
pub(crate) fn prf(pk_seed: &PkSeed, sk_seed: &SecretKey, a: &Adrs) -> Digest {
    th(pk_seed, a, sk_seed)
}

/// The signed context.
pub const CONTEXT: [u8; 40] = *b"leanSPHINCS:n18:h8.8.10:k28a10:w4v72T142";
/// FIPS 205's pure framing, `0 | len(CONTEXT) | CONTEXT`.
pub const FRAME: [u8; CONTEXT.len() + 2] = keccak256::frame(&CONTEXT);

/// `PRF_msg(SK.prf, opt_rand, M) = Trunc_n(Keccak-256(SK.prf | opt_rand | FRAME | M))`.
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
const _: () = assert!(DIGEST_INPUT_LEN == 132 && DIGEST_INPUT_LEN < keccak256::RATE);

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

/// `H_msg`: the first [`DIGEST_BYTES`] of `Keccak-256(X) | Keccak-256(X | 0x01)`.
pub fn message_digest(r: &Digest, pk_seed: &PkSeed, root: &Digest, m: &Message) -> [u8; DIGEST_BYTES] {
    const _: () = assert!(DIGEST_BYTES <= 64);
    let x = digest_input(r, pk_seed, root, m);
    let mut hasher = Hasher::new();
    hasher.update(&x);
    let (first, second) = (hasher.finalize(), hasher.update(&[1]).finalize());
    let mut out = [0; DIGEST_BYTES];
    out[..32].copy_from_slice(&first);
    out[32..].copy_from_slice(&second[..DIGEST_BYTES - 32]);
    out
}

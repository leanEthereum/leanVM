//! The address and the hash functions, on Keccak-256.
//!
//! `F`, `H` and `T_l` are one function, [`th`]: `Th(P, A, x) = Trunc_n(Keccak-256(P | A | x))`, `P` = `PK.seed`, `A`
//! FIPS 205's 22-byte compressed address ([`adrs`]) and `x` the `n`-byte values concatenated, no padding: value `k`
//! starts at byte `40 + n k`. `PRF` is [`th`] of `SK.seed`.
//!
//! Distinct hash calls of one key have distinct addresses, and with `P` first, distinct inputs. The encoding's input
//! has a type of its own, the message digest's (`R | P | root | FRAME | M`) a length no other input has.

use keccak256::Hasher;

use crate::*;

pub type PkSeed = [u8; N];

/// Bytes of a compressed address `ADRSc`.
pub const ADRS_LEN: usize = 22;
pub type Adrs = [u8; ADRS_LEN];
/// Bytes of `P | A`, where the values start.
pub const PREFIX_LEN: usize = N + ADRS_LEN;

// Address types, FIPS 205's numbering, then the encoding's and the key derivation's.
pub const ADRS_CHAIN: u8 = 0;
pub const ADRS_WOTS_PK: u8 = 1;
pub const ADRS_TREE: u8 = 2;
pub const ADRS_FORS_TREE: u8 = 3;
pub const ADRS_FORS_ROOTS: u8 = 4;
pub const ADRS_WOTS_PRF: u8 = 5;
pub const ADRS_FORS_PRF: u8 = 6;
pub const ADRS_ENCODING: u8 = 7;
/// `PK.seed` (`word2 = 0`) and `SK.prf` (`word2 = 1`) from `SK.seed`.
pub const ADRS_KEYS: u8 = 9;

/// `ADRSc = layer (1) | tree (8) | type (1) | keypair (4) | word2 (4) | word3 (4)`, big endian.
pub fn adrs(layer: usize, tree: u64, typ: u8, keypair: u32, word2: u32, word3: u32) -> Adrs {
    let mut out = [0; ADRS_LEN];
    out[0] = layer as u8;
    out[1..9].copy_from_slice(&tree.to_be_bytes());
    out[9] = typ;
    out[10..14].copy_from_slice(&keypair.to_be_bytes());
    out[14..18].copy_from_slice(&word2.to_be_bytes());
    out[18..22].copy_from_slice(&word3.to_be_bytes());
    out
}

/// A hasher that has absorbed `P | A`.
pub fn hasher(pk_seed: &PkSeed, a: &Adrs) -> Hasher {
    keccak256::prefixed_hasher(pk_seed, a)
}

/// `Th(P, A, x)` over a byte payload.
pub fn th(pk_seed: &PkSeed, a: &Adrs, x: &[u8]) -> Digest {
    keccak256::truncate(hasher(pk_seed, a).update(x).finalize())
}

/// [`th`] over `K` values, concatenated.
pub fn th_digests<const K: usize>(pk_seed: &PkSeed, a: &Adrs, values: &[Digest; K]) -> Digest {
    th(pk_seed, a, values.as_flattened())
}

/// `PRF(PK.seed, SK.seed, ADRS)`.
pub(crate) fn prf(pk_seed: &PkSeed, sk_seed: &SecretKey, a: &Adrs) -> Digest {
    th(pk_seed, a, sk_seed)
}

/// The signed context.
pub const CONTEXT: [u8; 40] = *b"leanSPHINCS:n18:h8.8.10:k28a10:w4v72T142";
/// FIPS 205's pure framing, `0 | len(CONTEXT) | CONTEXT`.
pub const FRAME: [u8; 42] = {
    let mut out = [0; 42];
    out[1] = CONTEXT.len() as u8;
    let mut k = 0;
    while k < CONTEXT.len() {
        out[2 + k] = CONTEXT[k];
        k += 1;
    }
    out
};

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

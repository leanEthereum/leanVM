//! The tweakable hash [`th`], `Th(P, A, x) = Truncate_n(H(P | A | x))`, `H` Keccak-256 ([`keccak256::hash`]), `A`
//! FIPS 205's 22-byte compressed address at layer 0 and tree 0 ([`adrs`]) and `x` the values concatenated, no padding:
//! value `k` of `x` starts at byte `42 + n k`.
//!
//! Distinct Keccak-256 calls of one key have distinct addresses, and with `P` first, distinct inputs; the message
//! digest's input (124 bytes) has a length no `Th` input has (62, 82 or 1642 bytes). Key generation and signing are
//! `eth-xmss-vrf`'s.

pub use keccak256::{ADRS_CHAIN, ADRS_LEN, ADRS_TREE, ADRS_WOTS_PK, Adrs, th, th_digests};

/// `n`: hash value and Merkle node length, in bytes.
pub const N: usize = 20;
pub type Digest = [u8; N];

pub const PUBLIC_PARAM_LEN: usize = N;
pub type PublicParam = [u8; PUBLIC_PARAM_LEN];

/// Bytes of `P | A`, where the values start.
pub const PREFIX_LEN: usize = PUBLIC_PARAM_LEN + ADRS_LEN;

/// [`keccak256::adrs`] at layer 0 and tree 0.
pub fn adrs(typ: u8, keypair: u32, word2: u32, word3: u32) -> Adrs {
    keccak256::adrs(0, 0, typ, keypair, word2, word3)
}

/// Permutations Keccak-256 spends on `Th` of a `payload`-byte `x`.
pub const fn blocks(payload: usize) -> usize {
    keccak256::permutations(PREFIX_LEN + payload)
}

/// [`th`] of many one-value inputs at once, through the batched hash, in order.
#[cfg(feature = "std")]
pub(crate) fn th_many(pp: &PublicParam, inputs: impl ExactSizeIterator<Item = (Adrs, Digest)>) -> Vec<Digest> {
    const LEN: usize = PREFIX_LEN + N;
    let mut data = Vec::with_capacity(inputs.len() * LEN);
    for (a, value) in inputs {
        data.extend_from_slice(pp);
        data.extend_from_slice(&a);
        data.extend_from_slice(&value);
    }
    let mut wide = vec![[0; keccak256::OUT_LEN]; data.len() / LEN];
    keccak256::hash_many(&data, LEN, wide.as_flattened_mut());
    wide.into_iter().map(keccak256::truncate).collect()
}

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::*;

    /// `th_many` gives `th` of each input.
    #[test]
    fn th_many_is_th() {
        let pp = [3; PUBLIC_PARAM_LEN];
        let inputs = (0..70u8).map(|i| (adrs(ADRS_CHAIN, i.into(), 0, 0), [i; N]));
        assert_eq!(
            th_many(&pp, inputs.clone()),
            Vec::from_iter(inputs.map(|(a, value)| th_digests(&pp, &a, &[value])))
        );
    }
}

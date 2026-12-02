//! The tweakable hash `Th(P, ADRS, M) = Truncate_n(H(P | ADRS | M))`, `H` the leanVM hash
//! ([`keccak256::hash`], Keccak-256), laid out as FIPS 205's SHAKE instances and leanSPHINCS
//! lay out `F`, `H`, `T_l` and `PRF`: `P` the 16-byte public parameter (`PK.seed`), `ADRS`
//! FIPS 205's 32-byte address.
//!
//! A layer's key pair `e` is its tree `e >> LAYER_HEIGHT` and its key pair `e mod 2^LAYER_HEIGHT`
//! there: the leaf index's high half and low half at the bottom, tree 0 and the high half at the top.

use keccak256::Hasher;

use crate::*;

/// `n`: hash value and Merkle node length, in bytes.
pub const N: usize = 16;
pub type Digest = [u8; N];

pub const PUBLIC_PARAM_LEN: usize = 16;
pub type PublicParam = [u8; PUBLIC_PARAM_LEN];

/// FIPS 205's address: 32 bytes, eight big-endian words.
pub const ADRS_LEN: usize = 32;

// Address types (FIPS 205 §4.2), WOTS+C's encoding, and leanXMSS's own two derivations.
pub const WOTS_HASH: u32 = 0;
pub const WOTS_PK: u32 = 1;
pub const TREE: u32 = 2;
pub const WOTS_PRF: u32 = 5;
pub const WOTS_ENC: u32 = 7;
pub(crate) const PARAMETER: u32 = 8;
pub(crate) const RANDOMIZER: u32 = 9;

/// `ADRS`: the layer address (bytes 0..4), the tree address (4..16), the type
/// (16..20), then three words whose meaning the type gives: the key pair
/// address, the chain address or tree height, and the hash address or tree
/// index.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Adrs([u8; ADRS_LEN]);

impl Adrs {
    /// The address of tree `tree` of layer `layer`, type `WOTS_HASH`.
    pub fn new(layer: u32, tree: u64) -> Self {
        let mut out = [0; ADRS_LEN];
        out[..4].copy_from_slice(&layer.to_be_bytes());
        out[8..16].copy_from_slice(&tree.to_be_bytes());
        Self(out)
    }

    fn word(mut self, at: usize, value: u32) -> Self {
        self.0[at..at + 4].copy_from_slice(&value.to_be_bytes());
        self
    }

    /// `setTypeAndClear`: type `t`, the last three words zero.
    pub fn with_type(mut self, t: u32) -> Self {
        self.0[20..].fill(0);
        self.word(16, t)
    }

    pub fn with_key_pair(self, i: u32) -> Self {
        self.word(20, i)
    }

    pub fn with_chain(self, i: u32) -> Self {
        self.word(24, i)
    }

    pub fn with_tree_height(self, z: u32) -> Self {
        self.word(24, z)
    }

    pub fn with_hash(self, j: u32) -> Self {
        self.word(28, j)
    }

    pub fn with_tree_index(self, j: u32) -> Self {
        self.word(28, j)
    }

    pub fn as_bytes(&self) -> &[u8; ADRS_LEN] {
        &self.0
    }
}

/// The address of key pair `e` of `layer`, type `t`.
pub fn key_adrs(layer: usize, e: u32, t: u32) -> Adrs {
    Adrs::new(layer as u32, u64::from(e >> LAYER_HEIGHT))
        .with_type(t)
        .with_key_pair(e & ((1 << LAYER_HEIGHT) - 1))
}

/// The address of the node at `level` of `layer` whose index on the layer is `j`: its tree
/// `j >> (LAYER_HEIGHT - level)`, its height `level` and its index in that tree.
pub fn node_adrs(layer: usize, level: usize, j: u32) -> Adrs {
    let width = LAYER_HEIGHT - level;
    Adrs::new(layer as u32, u64::from(j >> width))
        .with_type(TREE)
        .with_tree_height(level as u32)
        .with_tree_index(j & ((1 << width) - 1))
}

/// Permutations the leanVM hash spends on a hash input whose payload is
/// `payload` bytes: one per 136-byte block, the last holding the padding.
pub const fn blocks(payload: usize) -> usize {
    keccak256::permutations(PUBLIC_PARAM_LEN + ADRS_LEN + payload)
}

/// A hasher that has absorbed `P | ADRS`.
pub fn hasher(pp: &PublicParam, adrs: &Adrs) -> Hasher {
    keccak256::prefixed_hasher(pp, adrs.as_bytes())
}

/// `Th` over a byte payload.
pub fn th(pp: &PublicParam, adrs: &Adrs, payload: &[u8]) -> Digest {
    keccak256::truncate(hasher(pp, adrs).update(payload).finalize())
}

/// `Th` over a concatenation of digests: a Merkle node, a chain step or a leaf.
pub(crate) fn th_digests(pp: &PublicParam, adrs: &Adrs, values: &[Digest]) -> Digest {
    th(pp, adrs, values.as_flattened())
}

/// [`th_digests`] of many inputs at once, through the batched hash, truncated, in order.
#[cfg(feature = "std")]
pub(crate) fn th_digests_many<const K: usize>(
    pp: &PublicParam,
    inputs: impl ExactSizeIterator<Item = (Adrs, [Digest; K])>,
) -> Vec<Digest> {
    let len = PUBLIC_PARAM_LEN + ADRS_LEN + K * N;
    let mut data = Vec::with_capacity(inputs.len() * len);
    for (adrs, payload) in inputs {
        data.extend_from_slice(pp);
        data.extend_from_slice(adrs.as_bytes());
        data.extend_from_slice(payload.as_flattened());
    }
    let mut out = vec![[0; keccak256::OUT_LEN]; data.len() / len];
    keccak256::hash_many(&data, len, out.as_flattened_mut());
    out.iter().map(|h| keccak256::truncate(*h)).collect()
}

/// The seed the scheme derives every secret from, [`scheme_seed`] of a key's seed:
/// its own type, so that a key's seed cannot stand in for it.
#[derive(Clone, Copy)]
pub struct SchemeSeed(pub(crate) [u8; 32]);

impl SchemeSeed {
    pub fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

/// The seed the scheme derives from: the hash of `SEED_TAG` then the key's seed,
/// so no other scheme derives from the same bytes.
pub fn scheme_seed(seed: &SecretKey) -> SchemeSeed {
    SchemeSeed(Hasher::new().update(SEED_TAG).update(seed).finalize())
}

/// The public parameter, derived from the scheme's seed under `P = 0`.
pub fn public_param(seed: &SchemeSeed) -> PublicParam {
    th(
        &[0; PUBLIC_PARAM_LEN],
        &Adrs::new(0, 0).with_type(PARAMETER),
        seed.as_bytes(),
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn layer_addresses() {
        let key = key_adrs(0, 0x0102_0304, WOTS_PK);
        assert_eq!(key, Adrs::new(0, 0x0102).with_type(WOTS_PK).with_key_pair(0x0304));
        assert_eq!(
            key_adrs(1, 0x0102, WOTS_PK),
            Adrs::new(1, 0).with_type(WOTS_PK).with_key_pair(0x0102)
        );
        let node = node_adrs(0, 3, 0x0102_0304 >> 3);
        assert_eq!(
            node,
            Adrs::new(0, 0x0102)
                .with_type(TREE)
                .with_tree_height(3)
                .with_tree_index(0x0304 >> 3)
        );
    }
}

//! leanVRF, a Merkle tree of depth 32 over SHAKE256 with one leaf per slot.
//!
//! [`Key::new`] builds the full tree, every one of its `2^32` slots: its root is fixed by the seed
//! alone. [`Key::pruned`] builds it over a range of slots only, for testnets: each subtree with no
//! slot of the range is a surrogate, so the root depends on the range too and is not the full
//! tree's.
//!
//! Every value is 36 bytes, and `SHAKE256_36` is the first 36 bytes of SHAKE256 (`i`, `b` and `j` as
//! 8 little-endian bytes, `h` as 1 byte):
//!
//! ```text
//!     secret batch b   SHAKE256("VRF_SECRET" | seed | b) read to 1024 * 36 bytes
//!     secret i         the 36 bytes at 36 (i mod 1024) of secret batch floor(i / 1024)
//!     leaf i           SHAKE256_36("VRF_LEAF" | secret i | i)
//!     node             SHAKE256_36(left | right)
//!     surrogate        SHAKE256_36("VRF_SURROGATE" | seed | j | h), for a subtree at height h,
//!                      index j, with no slot of the range; nobody can open it
//! ```

use std::ops::RangeInclusive;

use lean_vrf::{verify_vrf_proof, VrfKey, VrfProof, VRF_TREE_DEPTH, VRF_VALUE_LEN};

use crate::Error;

/// Byte length of a seed, the whole secret of a key.
pub const SEED_LEN: usize = 32;

/// Depth of the tree: `2^TREE_DEPTH` slots, every [`Slot`].
pub const TREE_DEPTH: usize = 32;

/// Byte length of a [`Value`].
pub const VALUE_LEN: usize = 36;

/// Byte length of a [`Proof`].
pub const PROOF_LEN: usize = VALUE_LEN * (TREE_DEPTH + 1);

/// A slot, the index of a leaf.
pub type Slot = u32;

/// The seed a tree is derived from.
pub type Seed = [u8; SEED_LEN];

/// A secret, a leaf, a node or a surrogate of the tree.
pub type Value = [u8; VALUE_LEN];

/// A tree's root.
pub type Root = Value;

/// A slot's secret, then its leaf's 32 siblings.
pub type Proof = [Value; TREE_DEPTH + 1];

// The sizes and types above are `lean_vrf`'s.
const _: () = assert!(TREE_DEPTH == VRF_TREE_DEPTH && VALUE_LEN == VRF_VALUE_LEN);
const _: fn(VrfProof) -> Proof = |proof| proof;

/// A seed, its range of slots (every slot unless [`pruned`](Self::pruned)), and one cached layer of its
/// tree, about `sqrt(R)` nodes for `R` slots. Memory is not zeroized on drop.
#[derive(Clone, Debug)]
pub struct Key(VrfKey);

impl Key {
    /// The key over the full tree. Building it hashes all `2^32` slots, which is slow: keep its
    /// cache ([`Self::cache_to_bytes`]) to rebuild it with [`Self::from_cache_bytes`].
    #[must_use]
    pub fn new(seed: Seed) -> Self {
        Self(VrfKey::new(seed))
    }

    /// A key over `slots` only, both ends included, for testnets: its root is not the full tree's,
    /// so keep the range with the seed. Building it hashes every slot of the range once.
    ///
    /// # Errors
    ///
    /// Fails if the range is empty.
    pub fn pruned(seed: Seed, slots: RangeInclusive<Slot>) -> Result<Self, Error> {
        let (first, last) = (*slots.start(), *slots.end());
        VrfKey::pruned(seed, slots)
            .map(Self)
            .ok_or(Error::InvalidVrfRange { first, last })
    }

    /// Rebuilds a key from its seed, its root and a cache from [`Self::cache_to_bytes`], without
    /// hashing the range.
    ///
    /// # Errors
    ///
    /// Fails if the cache is malformed or does not lead to `root`.
    pub fn from_cache_bytes(seed: Seed, root: &Root, cache: &[u8]) -> Result<Self, Error> {
        VrfKey::from_cache_bytes(seed, root, cache)
            .map(Self)
            .ok_or(Error::InvalidVrfCache)
    }

    /// Encodes the cache: the range, then the cached layer, about `36 sqrt(R)` bytes. It holds no
    /// secret.
    #[must_use]
    pub fn cache_to_bytes(&self) -> Vec<u8> {
        self.0.cache_to_bytes()
    }

    /// The root of the key's tree.
    #[must_use]
    pub fn root(&self) -> Root {
        self.0.root()
    }

    /// The proof of `slot`, in about `3 sqrt(R)` permutations plus at most 272 for each secret batch
    /// it rebuilds.
    ///
    /// # Errors
    ///
    /// Fails if the slot is outside the range.
    pub fn proof(&self, slot: Slot) -> Result<Proof, Error> {
        self.0.proof(slot).ok_or(Error::VrfSlot { slot })
    }
}

/// Checks that `proof` opens `slot` under `root`.
///
/// # Errors
///
/// Fails if the proof does not open.
pub fn verify(root: &Root, slot: u64, proof: &Proof) -> Result<(), Error> {
    if verify_vrf_proof(root, slot, proof) {
        Ok(())
    } else {
        Err(Error::VrfVerify { slot })
    }
}

//! leanVRF, a Merkle tree of depth 32 over SHAKE256 with one leaf per slot.
//!
//! [`Key::new`] builds the full tree, every one of its `2^32` slots: its root is fixed by the seed
//! alone. [`Key::pruned`] builds it over a range of slots only, for testnets: each subtree with no
//! slot of the range is a surrogate, so the root depends on the range too and is not the full
//! tree's.
//!
//! Every value is 40 bytes, and `SHAKE256_40` is the first 40 bytes of SHAKE256 (`i`, `b` and `j` as
//! 8 little-endian bytes, `h` as 1 byte):
//!
//! ```text
//!     secret batch b   SHAKE256("VRF_SECRET" | seed | b) read to 1024 * 40 bytes
//!     secret i         the 40 bytes at 40 (i mod 1024) of secret batch floor(i / 1024)
//!     leaf i           SHAKE256_40("VRF_LEAF" | secret i | i)
//!     node             SHAKE256_40(left | right)
//!     surrogate        SHAKE256_40("VRF_SURROGATE" | seed | j | h), for a subtree at height h,
//!                      index j, with no slot of the range; nobody can open it
//! ```

use std::num::NonZeroUsize;
use std::ops::RangeInclusive;

use eth_xmss_vrf::vrf::{PublicKey, SecretKey};
pub use eth_xmss_vrf::vrf::{TREE_DEPTH, VALUE_LEN};
use eth_xmss_vrf::KeygenOptions;

use crate::Error;

/// Byte length of a seed, the whole secret of a key.
pub const SEED_LEN: usize = 32;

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

// `eth-xmss-vrf`'s proof is the same bytes.
const _: () =
    assert!(PROOF_LEN == eth_xmss_vrf::vrf::PROOF_LEN && SEED_LEN == eth_xmss_vrf::SEED_LEN);

/// A seed, its range of slots (every slot unless [`pruned`](Self::pruned)), and its tree from one
/// cached layer, about `sqrt(R)` nodes for `R` slots, up to the root: `eth-xmss-vrf`'s key. Dropping
/// it wipes its seed, best effort.
#[derive(Clone, Debug)]
pub struct Key(SecretKey);

impl Key {
    /// The key over the full tree. Building it hashes all `2^32` slots on the calling thread, which
    /// is slow: keep its cache ([`Self::cache_to_bytes`]) to rebuild it with
    /// [`Self::from_cache_bytes`].
    #[must_use]
    #[expect(clippy::missing_panics_doc, reason = "the whole tree is a range")]
    pub fn new(seed: Seed) -> Self {
        Self::pruned(seed, 0..=Slot::MAX).expect("the whole tree is a range")
    }

    /// A key over `slots` only, both ends included, for testnets: its root is not the full tree's,
    /// so keep the range with the seed. Building it hashes every slot of the range once, on the
    /// calling thread.
    ///
    /// # Errors
    ///
    /// Fails if the range is empty.
    pub fn pruned(seed: Seed, slots: RangeInclusive<Slot>) -> Result<Self, Error> {
        let (first, last) = (*slots.start(), *slots.end());
        let one_thread = KeygenOptions::new().with_threads(NonZeroUsize::MIN);
        SecretKey::from_seed_with_options(&seed, slots, one_thread)
            .map(Self)
            .map_err(|_| Error::InvalidVrfRange { first, last })
    }

    /// Rebuilds a key from its seed, its root and a cache from [`Self::cache_to_bytes`], without
    /// hashing the range. The key's range is the cache's: a caller that knows the range compares
    /// it with the cache's first 8 bytes first.
    ///
    /// # Errors
    ///
    /// Fails if the cache is malformed or does not lead to `root`.
    pub fn from_cache_bytes(seed: Seed, root: &Root, cache: &[u8]) -> Result<Self, Error> {
        SecretKey::from_cache_bytes(&seed, &PublicKey::from(*root), cache)
            .map(Self)
            .map_err(|_| Error::InvalidVrfCache)
    }

    /// Encodes the cache: the range's first and last slot (4 little-endian bytes each), then the
    /// cached layer, about `40 sqrt(R)` bytes. It holds no secret.
    #[must_use]
    pub fn cache_to_bytes(&self) -> Vec<u8> {
        self.0.cache_to_bytes()
    }

    /// The root of the key's tree.
    #[must_use]
    pub fn root(&self) -> Root {
        self.0.public_key().to_bytes()
    }

    /// The proof of `slot`, in about `2 sqrt(R)` permutations, rebuilding the slot's cached
    /// subtree, plus at most 302 for each secret batch of that subtree.
    ///
    /// # Errors
    ///
    /// Fails if the slot is outside the range, or if the key was loaded from a cache that does
    /// not match its seed.
    pub fn proof(&self, slot: Slot) -> Result<Proof, Error> {
        if !self.0.slots().contains(&slot) {
            return Err(Error::VrfSlot { slot });
        }
        let proof = self.0.prove(slot).map_err(|_| Error::InvalidVrfCache)?;
        let mut values = [[0; VALUE_LEN]; TREE_DEPTH + 1];
        values.as_flattened_mut().copy_from_slice(&proof.to_bytes());
        Ok(values)
    }
}

/// Checks that `proof` opens `slot` under `root`.
///
/// # Errors
///
/// Fails if the proof does not open.
pub fn verify(root: &Root, slot: u64, proof: &Proof) -> Result<(), Error> {
    eth_xmss_vrf::vrf::Proof::from_bytes(proof.as_flattened())
        .and_then(|proof| PublicKey::from(*root).verify(slot, &proof))
        .map(|_| ())
        .map_err(|_| Error::VrfVerify { slot })
}

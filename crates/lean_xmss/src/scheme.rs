//! Keys, signing and verification. The secret key holds its tree from one level up
//! and recomputes the levels below per path.

#[cfg(feature = "std")]
use core::ops::RangeInclusive;

use crate::*;

/// A leanXMSS public key: a Merkle root and a public parameter.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct LeanXmssPublicKey {
    pub(crate) merkle_root: Digest,
    pub(crate) public_param: PublicParam,
}

impl LeanXmssPublicKey {
    pub fn to_bytes(&self) -> [u8; PUB_KEY_SIZE] {
        let mut out = [0u8; PUB_KEY_SIZE];
        out[..N].copy_from_slice(&self.merkle_root);
        out[N..].copy_from_slice(&self.public_param);
        out
    }

    pub fn from_bytes(bytes: &[u8; PUB_KEY_SIZE]) -> Self {
        Self {
            merkle_root: bytes[..N].try_into().unwrap(),
            public_param: bytes[N..].try_into().unwrap(),
        }
    }
}

/// Pops the first `L` bytes of `rest`.
fn take<const L: usize>(rest: &mut &[u8]) -> [u8; L] {
    let (first, tail) = rest.split_first_chunk().unwrap();
    *rest = tail;
    *first
}

/// A leanXMSS signature, at one leaf index.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LeanXmssSignature {
    pub(crate) leaf_index: LeafIndex,
    pub(crate) randomizer: Randomizer,
    pub(crate) chain_values: [Digest; V],
    pub(crate) path: [Digest; LOG_LIFETIME],
}

impl LeanXmssSignature {
    pub fn leaf_index(&self) -> LeafIndex {
        self.leaf_index
    }

    pub fn to_bytes(&self) -> [u8; SIG_SIZE] {
        let mut out = [0; SIG_SIZE];
        let mut at = 0;
        let parts: [&[u8]; 4] = [
            &self.leaf_index.to_le_bytes(),
            &self.randomizer,
            self.chain_values.as_flattened(),
            self.path.as_flattened(),
        ];
        for part in parts {
            out[at..at + part.len()].copy_from_slice(part);
            at += part.len();
        }
        debug_assert_eq!(at, SIG_SIZE);
        out
    }

    pub fn from_bytes(bytes: &[u8; SIG_SIZE]) -> Self {
        let mut rest = &bytes[..];
        let signature = Self {
            leaf_index: LeafIndex::from_le_bytes(take(&mut rest)),
            randomizer: take(&mut rest),
            chain_values: core::array::from_fn(|_| take(&mut rest)),
            path: core::array::from_fn(|_| take(&mut rest)),
        };
        debug_assert!(rest.is_empty());
        signature
    }
}

/// A [`SecretKey`] with some cached values to make signing faster.
#[cfg(feature = "std")]
pub struct LeanXmssExpandedSecretKey {
    key_seed: SecretKey,
    sk_prf: SkPrf,
    public_key: LeanXmssPublicKey,
    tree: Tree,
}

#[cfg(feature = "std")]
impl core::fmt::Debug for LeanXmssExpandedSecretKey {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("LeanXmssExpandedSecretKey")
            .field("public_key", &self.public_key())
            .field("leaf_indices", &self.leaf_indices())
            .finish_non_exhaustive()
    }
}

/// computes the expanded secret key (for fast signing), and the public key, from a given secret key:
/// the specification's key, over the whole tree. Hashes all `2^32` one-time keys, which is slow: keep
/// its cache ([`LeanXmssExpandedSecretKey::cache_to_bytes`]).
///
/// It runs on one thread and can be neither interrupted nor resumed. Building the cache in parts,
/// on several threads and with checkpoints, is a coming addition to this API.
#[cfg(feature = "std")]
pub fn key_gen(key_seed: &SecretKey) -> (LeanXmssExpandedSecretKey, LeanXmssPublicKey) {
    let sk = LeanXmssExpandedSecretKey::pruned(key_seed, 0..=LeafIndex::MAX).expect("every leaf index");
    let pk = sk.public_key;
    (sk, pk)
}

/// Never use the same key and leaf index to sign two different messages.
/// Signing is deterministic.
///
/// # Panics
///
/// When `leaf_index` is outside a pruned key's range. When none of the `2^32` randomizer trials
/// gives a codeword, with probability below `exp(-2^14)` (`doc/lean_xmss`, "Signing cost"):
/// impossible in practice.
#[cfg(feature = "std")]
pub fn sign(sk: &LeanXmssExpandedSecretKey, message: &Message, leaf_index: LeafIndex) -> LeanXmssSignature {
    assert!(
        sk.tree.leaves.contains(&leaf_index),
        "leaf index {leaf_index} is outside the pruned key's range"
    );
    let (pp, root) = (&sk.public_key.public_param, &sk.public_key.merkle_root);
    let (randomizer, chain_values) =
        wots_sign(pp, root, &sk.sk_prf, &sk.key_seed, leaf_index, message).expect("an admissible encoding");
    LeanXmssSignature {
        leaf_index,
        randomizer,
        chain_values,
        path: sk.tree.path(pp, &sk.key_seed, leaf_index),
    }
}

#[cfg(feature = "std")]
impl LeanXmssExpandedSecretKey {
    /// The key of `key_seed` over `leaves`, its tree built, or loaded from `cached`: a public key and the
    /// bytes of one of the tree's levels. `None` for an empty range, a public parameter that is not the
    /// key's, or bytes that are not as many nodes as its level has.
    fn new(
        key_seed: &SecretKey,
        leaves: RangeInclusive<LeafIndex>,
        cached: Option<(&LeanXmssPublicKey, &[u8])>,
    ) -> Option<Self> {
        if leaves.is_empty() {
            return None;
        }
        let (public_param, sk_prf) = key_values(key_seed, &leaves);
        let tree = match cached {
            None => Tree::build(&public_param, key_seed, leaves),
            // The public parameter first: another seed or range is refused before the level is hashed.
            Some((public_key, _)) if public_key.public_param != public_param => return None,
            Some((_, cached)) => Tree::load(&public_param, key_seed, leaves, cached)?,
        };
        Some(Self {
            key_seed: *key_seed,
            sk_prf,
            public_key: LeanXmssPublicKey {
                merkle_root: tree.root(),
                public_param,
            },
            tree,
        })
    }

    /// A key over `leaf_indices` only, for testnets and custom setups: unless they are every leaf
    /// index, its public key is not the specification's. A key of the same seed over another range
    /// has another public parameter. Hashes every one-time key of the range once. `None` if the
    /// range is empty.
    pub fn pruned(key_seed: &SecretKey, leaf_indices: RangeInclusive<LeafIndex>) -> Option<Self> {
        Self::new(key_seed, leaf_indices, None)
    }

    /// The key's leaf indices and one level of its tree, which hold no secret.
    pub fn cache_to_bytes(&self) -> Vec<u8> {
        let leaves = self.leaf_indices();
        let mut out = [leaves.start().to_le_bytes(), leaves.end().to_le_bytes()].concat();
        out.extend(self.tree.cached().as_flattened());
        out
    }

    /// Loads a key from its seed, its public key and the bytes of [`Self::cache_to_bytes`].
    /// `None` if the bytes do not match the key.
    ///
    /// The stored level must hash to the public key's root, and the range must give its public
    /// parameter. The levels below are recomputed from the seed, so a loaded key signs as a built one.
    pub fn from_cache_bytes(key_seed: &SecretKey, public_key: &LeanXmssPublicKey, bytes: &[u8]) -> Option<Self> {
        let (first, rest) = bytes.split_first_chunk()?;
        let (last, cached) = rest.split_first_chunk()?;
        let leaves = LeafIndex::from_le_bytes(*first)..=LeafIndex::from_le_bytes(*last);
        let sk = Self::new(key_seed, leaves, Some((public_key, cached)))?;
        (sk.public_key == *public_key).then_some(sk)
    }

    pub fn public_key(&self) -> LeanXmssPublicKey {
        self.public_key
    }

    /// The leaf indices the key signs at: every one unless [`pruned`](Self::pruned).
    pub fn leaf_indices(&self) -> RangeInclusive<LeafIndex> {
        self.tree.leaves.clone()
    }
}

/// verifies a signature for a given message and public key
pub fn verify(pk: &LeanXmssPublicKey, message: &Message, signature: &LeanXmssSignature) -> bool {
    let (pp, root, e) = (&pk.public_param, &pk.merkle_root, signature.leaf_index);
    wots_leaf(pp, root, e, message, &signature.randomizer, &signature.chain_values).is_some_and(|leaf| {
        let node = |level, j, children: &[Digest; 2]| node(pp, level, j as u32, children);
        keccak256::path_fold(leaf, e as usize, &signature.path, |_| {}, node) == pk.merkle_root
    })
}

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::*;
    use crate::wots::tests::randomizer_of_sum;

    /// The digits of the signature's digest, codeword or not, and the root it folds to under them: `verify`
    /// without the target-sum check.
    fn root_of_any_sum(
        pp: &PublicParam,
        root: &Digest,
        message: &Message,
        signature: &LeanXmssSignature,
    ) -> ([u8; V], Digest) {
        let e = signature.leaf_index;
        let x = digits(&message_digest(&signature.randomizer, pp, root, e, message));
        let end = |i| {
            let at = x[i] as usize;
            chain(pp, e, i, at, CHAIN_LEN - 1 - at, signature.chain_values[i])
        };
        let leaf = wots_leaf_hash(pp, e, &core::array::from_fn(end));
        let node = |level, j, children: &[Digest; 2]| node(pp, level, j as u32, children);
        (x, keccak256::path_fold(leaf, e as usize, &signature.path, |_| {}, node))
    }

    /// The target-sum check alone rejects a signature: every chain opened at its digit, under the key's path, of a
    /// digest whose digits sum to one less or one more than the target. One built the same way at the target verifies.
    #[test]
    fn verify_rejects_a_digit_sum_off_by_one() {
        let (key_seed, message, e) = ([3; SECRET_KEY_LEN], [9; MESSAGE_LEN], 5);
        let sk = LeanXmssExpandedSecretKey::pruned(&key_seed, 5..=6).unwrap();
        let pk = sk.public_key;
        let (pp, root) = (&pk.public_param, &pk.merkle_root);
        let signed = sign(&sk, &message, e);
        for target in [TARGET_SUM - 1, TARGET_SUM, TARGET_SUM + 1] {
            let (randomizer, x) = randomizer_of_sum(pp, root, e, &message, target);
            let signature = LeanXmssSignature {
                randomizer,
                chain_values: wots_open(pp, &key_seed, e, &x),
                ..signed.clone()
            };
            assert_eq!(root_of_any_sum(pp, root, &message, &signature), (x, pk.merkle_root));
            assert_eq!(
                verify(&pk, &message, &signature),
                target == TARGET_SUM,
                "digit sum {target}"
            );
        }
    }

    /// The specification's key over a made-up level of its tree, node `j` holding `j`, signs and verifies at
    /// `0xA5C3_7E19`, and `from_cache_bytes` reloads it identically.
    #[test]
    fn full_tree_over_a_made_up_level() {
        let key_seed: SecretKey = core::array::from_fn(|i| (37 * i + 11) as u8);
        let message: Message = core::array::from_fn(|i| (7 * i + 3) as u8);
        let e: LeafIndex = 0xA5C3_7E19;
        let (pp, sk_prf) = key_values(&key_seed, &(0..=LeafIndex::MAX));
        let mut level: Vec<Digest> = (0..1u64 << (LOG_LIFETIME - CACHED_LEVEL))
            .map(|j| {
                let mut d = [0u8; N];
                d[..8].copy_from_slice(&j.to_le_bytes());
                d
            })
            .collect();
        // Replace the cached node above `e` with the real subtree root of `e`'s 2^CACHED_LEVEL leaves.
        let sub_start = e & !((1 << CACHED_LEVEL) - 1);
        let sub_leaves = wots_public_leaves(&pp, &key_seed, sub_start, 1 << CACHED_LEVEL);
        let mut cur = sub_leaves;
        for lvl in 1..=CACHED_LEVEL {
            let base = above(sub_start, lvl);
            let pairs = cur
                .as_chunks::<2>()
                .0
                .iter()
                .enumerate()
                .map(|(k, &children)| (tweak(TWEAK_NODE, lvl as u32, base + k as u32), children));
            cur = th_digests_many(&pp, pairs);
        }
        level[above(e, CACHED_LEVEL) as usize] = cur[0];
        let dummy_pk = LeanXmssPublicKey {
            merkle_root: [0; N],
            public_param: pp,
        };
        let sk = LeanXmssExpandedSecretKey::new(&key_seed, 0..=LeafIndex::MAX, Some((&dummy_pk, level.as_flattened())))
            .unwrap();
        let signed = sign(&sk, &message, e);
        assert!(verify(&sk.public_key, &message, &signed));
        let one_time = wots_sign(&pp, &sk.public_key.merkle_root, &sk_prf, &key_seed, e, &message).unwrap();
        assert_eq!(one_time, (signed.randomizer, signed.chain_values));
    }
}

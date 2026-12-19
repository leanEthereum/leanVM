//! Keys, signing and verification. The secret key holds its tree from [`CACHED_LEVEL`] up and computes the levels
//! below for a path. A key loaded from its cache in a file holds its tree from [`FILE_RESIDENT_LEVEL`] up, and reads
//! [`CACHED_LEVEL`] from the file for a path. Either keeps the levels it computed for its last paths, which the next
//! paths at nearby leaves reuse, and [`LeanXmssExpandedSecretKey::prepare`] computes them ahead.

#[cfg(feature = "std")]
use core::ops::RangeInclusive;

use crate::*;

/// A leanXMSS public key: a public parameter and a Merkle root, ordered as its bytes.
// The fields keep this order, not the bytes', so that the pinned verifier's layout stays the one the machine-code
// proofs (`formal/Proofs/lean_sig_asm`) model: hence `Ord` by hand.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct LeanXmssPublicKey {
    pub(crate) merkle_root: Digest,
    pub(crate) public_param: PublicParam,
}

impl Ord for LeanXmssPublicKey {
    fn cmp(&self, other: &Self) -> core::cmp::Ordering {
        (self.public_param, self.merkle_root).cmp(&(other.public_param, other.merkle_root))
    }
}

impl PartialOrd for LeanXmssPublicKey {
    fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl LeanXmssPublicKey {
    pub fn to_bytes(&self) -> [u8; PUB_KEY_SIZE] {
        let mut out = [0u8; PUB_KEY_SIZE];
        out[..N].copy_from_slice(&self.public_param);
        out[N..].copy_from_slice(&self.merkle_root);
        out
    }

    pub fn from_bytes(bytes: &[u8; PUB_KEY_SIZE]) -> Self {
        Self {
            public_param: bytes[..N].try_into().unwrap(),
            merkle_root: bytes[N..].try_into().unwrap(),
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

    /// The [`SIG_SIZE`] bytes of the signature: its 4-byte big-endian leaf index, the randomizer, the chain values,
    /// then the path.
    pub fn to_bytes(&self) -> [u8; SIG_SIZE] {
        let mut out = [0; SIG_SIZE];
        let mut at = 0;
        let parts: [&[u8]; 4] = [
            &self.leaf_index.to_be_bytes(),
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

    /// The signature whose bytes are `bytes` ([`Self::to_bytes`]).
    pub fn from_bytes(bytes: &[u8; SIG_SIZE]) -> Self {
        let mut rest = &bytes[..];
        let signature = Self {
            leaf_index: LeafIndex::from_be_bytes(take(&mut rest)),
            randomizer: take(&mut rest),
            chain_values: core::array::from_fn(|_| take(&mut rest)),
            path: core::array::from_fn(|_| take(&mut rest)),
        };
        debug_assert!(rest.is_empty());
        signature
    }
}

/// A key that signs: its seed, `SK.prf`, its public key and its tree from level 10 up. Dropping it wipes the seed and
/// `SK.prf` (best effort).
#[cfg(feature = "std")]
pub struct LeanXmssExpandedSecretKey {
    key_seed: SecretKey,
    sk_prf: SkPrf,
    public_key: LeanXmssPublicKey,
    tree: Tree,
}

#[cfg(feature = "std")]
impl Drop for LeanXmssExpandedSecretKey {
    fn drop(&mut self) {
        wipe(&mut self.key_seed);
        wipe(&mut self.sk_prf);
    }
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

/// The specification's key of `key_seed`, over every leaf index, and its public key. Hashes all `2^32` one-time keys
/// on one thread, which is slow and can be neither interrupted nor resumed: keep the key's cache
/// ([`LeanXmssExpandedSecretKey::cache_to_bytes`]).
#[cfg(feature = "std")]
pub fn key_gen(key_seed: &SecretKey) -> (LeanXmssExpandedSecretKey, LeanXmssPublicKey) {
    let sk = LeanXmssExpandedSecretKey::pruned(key_seed, 0..=LeafIndex::MAX).expect("every leaf index");
    let pk = sk.public_key;
    (sk, pk)
}

/// Signs `message` at `leaf_index`, deterministically. A leaf index is a one-time key: never sign two different
/// messages at one leaf index of a key.
///
/// # Panics
///
/// When `leaf_index` is outside a pruned key's range. When none of the `2^32` randomizer trials gives a codeword, with
/// probability below `exp(-2^15)`: impossible in practice. When the key reads its tree cache file
/// ([`LeanXmssExpandedSecretKey::from_cache_file`]) and cannot: [`try_sign`] returns that error instead.
#[cfg(feature = "std")]
pub fn sign(sk: &LeanXmssExpandedSecretKey, message: &Message, leaf_index: LeafIndex) -> LeanXmssSignature {
    try_sign(sk, message, leaf_index).expect("the key reads its tree cache file")
}

/// [`sign`], for a key that reads its tree cache file at each signature
/// ([`LeanXmssExpandedSecretKey::from_cache_file`]): it fails when the file cannot be read, and with
/// [`std::io::ErrorKind::InvalidData`] when the file changed since the key was loaded. Any other key never fails.
///
/// # Panics
///
/// As [`sign`], when `leaf_index` is outside a pruned key's range, or no randomizer trial gives a codeword.
#[cfg(feature = "std")]
pub fn try_sign(
    sk: &LeanXmssExpandedSecretKey,
    message: &Message,
    leaf_index: LeafIndex,
) -> std::io::Result<LeanXmssSignature> {
    assert!(
        sk.tree.leaves.contains(&leaf_index),
        "leaf index {leaf_index} is outside the pruned key's range"
    );
    let (pp, root, seed) = (&sk.public_key.public_param, &sk.public_key.merkle_root, &sk.key_seed);
    // The path first: a file that cannot be read fails before the randomizer search.
    let path = sk.tree.path(pp, seed, leaf_index)?;
    let (randomizer, chain_values) =
        wots_sign(pp, root, seed, &sk.sk_prf, leaf_index, message).expect("an admissible encoding");
    Ok(LeanXmssSignature {
        leaf_index,
        randomizer,
        chain_values,
        path,
    })
}

#[cfg(feature = "std")]
impl LeanXmssExpandedSecretKey {
    /// The key of `key_seed` over `leaves`, its tree made by `tree` from the key's public parameter. With `public_key`,
    /// the key must have it. `None` for an empty range, a public key that is not the key's, or no tree.
    fn new(
        key_seed: &SecretKey,
        leaves: RangeInclusive<LeafIndex>,
        public_key: Option<&LeanXmssPublicKey>,
        tree: impl FnOnce(&PublicParam, RangeInclusive<LeafIndex>) -> std::io::Result<Option<Tree>>,
    ) -> std::io::Result<Option<Self>> {
        if leaves.is_empty() {
            return Ok(None);
        }
        let (public_param, mut sk_prf) = key_values(key_seed, &leaves);
        // The public parameter first: another seed or range is refused before the tree is hashed.
        let tree = match public_key {
            Some(public_key) if public_key.public_param != public_param => Ok(None),
            _ => tree(&public_param, leaves),
        };
        let key = tree.map(|tree| {
            tree.map(|tree| Self {
                key_seed: *key_seed,
                sk_prf,
                public_key: LeanXmssPublicKey {
                    merkle_root: tree.root(),
                    public_param,
                },
                tree,
            })
            .filter(|sk| public_key.is_none_or(|public_key| sk.public_key == *public_key))
        });
        // Only the key, if any, keeps `SK.prf`.
        wipe(&mut sk_prf);
        key
    }

    /// A key over `leaf_indices` only, for testnets and custom setups: unless they are every leaf index, its public key
    /// is not the specification's. A key of the same seed over another range has another public parameter. Hashes every
    /// one-time key of the range once. `None` if the range is empty.
    pub fn pruned(key_seed: &SecretKey, leaf_indices: RangeInclusive<LeafIndex>) -> Option<Self> {
        Self::new(key_seed, leaf_indices, None, |pp, leaves| {
            Ok(Some(Tree::build(pp, key_seed, leaves)))
        })
        .expect("building a tree reads no file")
    }

    /// The key's leaf indices and one level of its tree, which hold no secret.
    ///
    /// # Panics
    ///
    /// When the key reads its tree cache file ([`Self::from_cache_file`]) and cannot read it.
    pub fn cache_to_bytes(&self) -> Vec<u8> {
        let leaves = self.leaf_indices();
        let mut out = [leaves.start().to_le_bytes(), leaves.end().to_le_bytes()].concat();
        out.extend(
            self.tree
                .cached()
                .expect("the key reads its tree cache file")
                .as_flattened(),
        );
        out
    }

    /// Loads a key from its seed, its public key and the bytes of [`Self::cache_to_bytes`]: `None` on a mismatch.
    ///
    /// The stored level must hash to the public key's root and the range must give its public parameter; the levels
    /// below are recomputed from the seed. `public_key` must be authentic, never a copy beside the cache: nothing
    /// ties its root to the seed, and a forged root and cache make the key sign again at a one-time key it used.
    pub fn from_cache_bytes(key_seed: &SecretKey, public_key: &LeanXmssPublicKey, bytes: &[u8]) -> Option<Self> {
        let (first, rest) = bytes.split_first_chunk()?;
        let (last, cached) = rest.split_first_chunk()?;
        let leaves = LeafIndex::from_le_bytes(*first)..=LeafIndex::from_le_bytes(*last);
        Self::new(key_seed, leaves, Some(public_key), |pp, leaves| {
            Ok(Tree::load(pp, key_seed, leaves, cached))
        })
        .expect("loading a tree from bytes reads no file")
    }

    /// Loads a key as [`Self::from_cache_bytes`] does, from `file`, which holds the bytes of [`Self::cache_to_bytes`]
    /// from `offset` on. Bytes after them are ignored.
    ///
    /// The key keeps the file. It keeps in memory only the levels of its tree from level 20 up, about `2^13` nodes for
    /// the specification's key, and a signature under a node of level 20 the key's last signatures were not under
    /// reads the `2^10` nodes of the file under it again. Sign with [`try_sign`], which reports a file that can no
    /// longer be read, or that changed. The file's nodes hold no secret, and a changed file gives no signature: it
    /// cannot make the key sign again at a one-time key it used.
    ///
    /// With `next_leaf`, the key is loaded [prepared](Self::prepare) for it, from the bytes it reads to load: the
    /// first signature there reads no file and computes no level of the tree.
    ///
    /// # Errors
    ///
    /// When the file cannot be read, with [`std::io::ErrorKind::InvalidData`] when its bytes are not this key's tree
    /// cache, and with [`std::io::ErrorKind::InvalidInput`] when `next_leaf` is outside the key's range.
    pub fn from_cache_file(
        key_seed: &SecretKey,
        public_key: &LeanXmssPublicKey,
        file: std::fs::File,
        offset: u64,
        next_leaf: Option<LeafIndex>,
    ) -> std::io::Result<Self> {
        let not_this_key =
            || std::io::Error::new(std::io::ErrorKind::InvalidData, "not this leanXMSS key's tree cache");
        // A file too short for the cache is not this key's cache, as bytes too short are not.
        let short = |e: std::io::Error| match e.kind() {
            std::io::ErrorKind::UnexpectedEof => not_this_key(),
            _ => e,
        };
        let mut range = [0; 2 * LEAF_INDEX_SIZE];
        read_at(&file, &mut range, offset).map_err(short)?;
        let (first, last) = range.split_at(LEAF_INDEX_SIZE);
        let leaves =
            LeafIndex::from_le_bytes(first.try_into().unwrap())..=LeafIndex::from_le_bytes(last.try_into().unwrap());
        let nodes = offset.checked_add(range.len() as u64).ok_or_else(not_this_key)?;
        if next_leaf.is_some_and(|next| !leaves.contains(&next)) {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidInput,
                "the next leaf index is outside the key's range",
            ));
        }
        Self::new(key_seed, leaves, Some(public_key), |pp, leaves| {
            Tree::from_file(pp, key_seed, leaves, file, nodes, next_leaf).map(Some)
        })
        .map_err(short)?
        .ok_or_else(not_this_key)
    }

    /// Computes and keeps the levels of the tree a signature at `leaf_index` needs, so that [`try_sign`] there computes
    /// none and reads no file: call it for the next leaf index after signing, out of the way of the next signature.
    /// The signature is the same with or without it. The key keeps the levels of its last two signatures or
    /// preparations, at most `2^12` nodes.
    ///
    /// # Errors
    ///
    /// As [`try_sign`], for a key that reads its tree cache file.
    ///
    /// # Panics
    ///
    /// When `leaf_index` is outside a pruned key's range.
    pub fn prepare(&self, leaf_index: LeafIndex) -> std::io::Result<()> {
        assert!(
            self.tree.leaves.contains(&leaf_index),
            "leaf index {leaf_index} is outside the pruned key's range"
        );
        self.tree
            .prepare(&self.public_key.public_param, &self.key_seed, leaf_index)
    }

    pub fn public_key(&self) -> LeanXmssPublicKey {
        self.public_key
    }

    /// The leaf indices the key signs at: every one unless [`pruned`](Self::pruned).
    pub fn leaf_indices(&self) -> RangeInclusive<LeafIndex> {
        self.tree.leaves.clone()
    }
}

/// Whether `signature` signs `message` under `pk`, at the signature's leaf index.
pub fn verify(pk: &LeanXmssPublicKey, message: &Message, signature: &LeanXmssSignature) -> bool {
    let (pp, root, e) = (&pk.public_param, &pk.merkle_root, signature.leaf_index);
    wots_leaf(pp, root, e, message, &signature.randomizer, &signature.chain_values)
        .is_some_and(|leaf| tree_fold(pp, e, leaf, &signature.path) == *root)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[cfg(feature = "std")]
    use crate::wots::tests::randomizer_of_sum;

    /// A made-up level of the tree at [`CACHED_LEVEL`], node `j` holding `j`.
    #[cfg(feature = "std")]
    fn made_up_level() -> Vec<Digest> {
        (0..1u32 << (LOG_LIFETIME - CACHED_LEVEL))
            .map(|j| core::array::from_fn(|k| j.to_le_bytes().get(k).copied().unwrap_or(0)))
            .collect()
    }

    fn unhex(hex: &str) -> Vec<u8> {
        let byte = |i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap();
        (0..hex.len()).step_by(2).map(byte).collect()
    }

    /// The known answer's leaf index.
    const KNOWN_LEAF_INDEX: LeafIndex = 0xA5C3_7E19;

    /// The known answer's seed, `S[i] = 37 i + 11`, and message, `m[i] = 7 i + 3`.
    fn known_seed_and_message() -> (SecretKey, Message) {
        (
            core::array::from_fn(|i| (37 * i + 11) as u8),
            core::array::from_fn(|i| (7 * i + 3) as u8),
        )
    }

    /// The known answer: its seed and message, then the fixture, the public key of the specification's key of that
    /// seed and its signature of that message at [`KNOWN_LEAF_INDEX`].
    fn known_answer() -> (SecretKey, Message, LeanXmssPublicKey, LeanXmssSignature) {
        let mut lines = include_str!("../tests/lean_xmss/known_answer.hex").lines().map(unhex);
        let pk = LeanXmssPublicKey::from_bytes(&lines.next().unwrap().try_into().unwrap());
        let signature = LeanXmssSignature::from_bytes(&lines.next().unwrap().try_into().unwrap());
        assert_eq!(signature.leaf_index, KNOWN_LEAF_INDEX);
        let (seed, message) = known_seed_and_message();
        (seed, message, pk, signature)
    }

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
        let leaf = wots_pk(pp, e, &chain_ends(pp, e, &x, &signature.chain_values));
        (x, tree_fold(pp, e, leaf, &signature.path))
    }

    /// The digest binds the leaf index: a signature moved to the key's other leaf index, with the same randomizer and
    /// message and that index's chains opened at the same codeword, does not verify, though its chains and its path
    /// reach the root under that codeword.
    #[cfg(feature = "std")]
    #[test]
    fn verify_binds_the_leaf_index() {
        let (seed, message) = ([3; SECRET_KEY_LEN], [9; MESSAGE_LEN]);
        let sk = LeanXmssExpandedSecretKey::pruned(&seed, 5..=6).unwrap();
        let pk = sk.public_key;
        let (pp, root) = (&pk.public_param, &pk.merkle_root);
        let signed = sign(&sk, &message, 5);
        let x = codeword(&message_digest(&signed.randomizer, pp, root, 5, &message)).unwrap();
        let moved = LeanXmssSignature {
            leaf_index: 6,
            randomizer: signed.randomizer,
            chain_values: wots_open(pp, &seed, 6, &x),
            path: sk.tree.path(pp, &seed, 6).unwrap(),
        };
        let leaf = wots_pk(pp, 6, &chain_ends(pp, 6, &x, &moved.chain_values));
        assert_eq!(tree_fold(pp, 6, leaf, &moved.path), *root);
        assert!(verify(&pk, &message, &signed));
        assert!(!verify(&pk, &message, &moved));
    }

    /// A known answer of the specification's key, byte for byte: the signature verifies, and the public parameter
    /// and the one-time signature are the seed's.
    ///
    /// The fixture's root is over a made-up level of the tree at [`CACHED_LEVEL`] ([`write_known_answers`]), so
    /// no test hashes all `2^32` one-time keys; below that level it is the seed's.
    #[cfg(feature = "std")]
    #[test]
    fn known_answer_verifies() {
        let (seed, message, pk, signature) = known_answer();
        assert!(verify(&pk, &message, &signature));
        let (pp, sk_prf) = key_values(&seed, &(0..=LeafIndex::MAX));
        assert_eq!(pk.public_param, pp);
        let one_time = wots_sign(&pp, &pk.merkle_root, &seed, &sk_prf, signature.leaf_index, &message).unwrap();
        assert_eq!(one_time, (signature.randomizer, signature.chain_values));
    }

    /// The specification's key over a made-up level of its tree, node `j` holding `j`, but for the node the known
    /// answer's path reaches there. At the known answer's leaf index its signature is the known answer's below
    /// that level, where the path's nodes are the seed's, and verifies under the root of the made-up level.
    #[cfg(feature = "std")]
    #[test]
    fn full_tree_over_a_made_up_level() {
        let (key_seed, message, pk, signature) = known_answer();
        let (pp, e) = (&pk.public_param, signature.leaf_index);
        let mut level = made_up_level();
        let leaf = wots_leaf(
            pp,
            &pk.merkle_root,
            e,
            &message,
            &signature.randomizer,
            &signature.chain_values,
        )
        .unwrap();
        level[above(e, CACHED_LEVEL) as usize] = tree_fold(pp, e, leaf, &signature.path[..CACHED_LEVEL]);
        // No public key to match: the made-up level leads to another root.
        let load = |pp: &PublicParam, leaves| Ok(Tree::load(pp, &key_seed, leaves, level.as_flattened()));
        let sk = LeanXmssExpandedSecretKey::new(&key_seed, 0..=LeafIndex::MAX, None, load)
            .unwrap()
            .unwrap();
        let signed = sign(&sk, &message, e);
        assert!(verify(&sk.public_key, &message, &signed));
        let below = SIG_SIZE - (LOG_LIFETIME - CACHED_LEVEL) * N;
        assert_eq!(signed.to_bytes()[..below], signature.to_bytes()[..below]);
    }

    /// `verify` rejects every case of `known_answer_rejects.hex`, each line a name, then a public key, a message and
    /// a signature in hex. A case is the known answer with one byte changed: in each part of the signature, the leaf
    /// index included, in the public key's public parameter and root, and in the message. The two `digit_sum` cases
    /// are the known answer's key and path with every chain opened at the digit of a digest whose digits sum to one
    /// less or one more than the target, so the target-sum check alone rejects them.
    ///
    /// The file was generated from the known answer by this crate's code ([`write_known_answers`]).
    #[test]
    fn known_answer_rejects() {
        let (_, message, pk, signature) = known_answer();
        let known = [&pk.to_bytes()[..], &message, &signature.to_bytes()].concat();
        let mut off_sums: Vec<usize> = Vec::new();
        let cases = include_str!("../tests/lean_xmss/known_answer_rejects.hex");
        assert_eq!(cases.lines().count(), 11);
        for line in cases.lines() {
            let (name, hex) = line.split_once(' ').unwrap();
            let case = unhex(&hex.replace(' ', ""));
            let (case_pk, rest) = case.split_first_chunk().unwrap();
            let (case_message, case_signature) = rest.split_first_chunk().unwrap();
            let case_pk = LeanXmssPublicKey::from_bytes(case_pk);
            let case_signature = LeanXmssSignature::from_bytes(case_signature.try_into().unwrap());
            assert!(!verify(&case_pk, case_message, &case_signature), "{name}");
            if name.starts_with("digit_sum") {
                let (x, root) = root_of_any_sum(&pk.public_param, &pk.merkle_root, &message, &case_signature);
                assert_eq!((case_pk, *case_message, root), (pk, message, pk.merkle_root), "{name}");
                off_sums.push(x.iter().map(|&digit| usize::from(digit)).sum());
            } else {
                assert_eq!(case.iter().zip(&known).filter(|(a, b)| a != b).count(), 1, "{name}");
            }
        }
        assert_eq!(off_sums, [TARGET_SUM - 1, TARGET_SUM + 1]);
    }

    /// Writes the known-answer files: the specification's key of the known answer's seed, over a made-up level of
    /// its tree at [`CACHED_LEVEL`] (node `j` holding `j`, but for the node above the known answer's leaf index,
    /// the seed's), its signature at [`KNOWN_LEAF_INDEX`], and the reject cases. Run once with `--ignored`.
    #[cfg(feature = "std")]
    #[test]
    #[ignore]
    fn write_known_answers() {
        use std::fmt::Write;
        let (seed, message) = known_seed_and_message();
        let e = KNOWN_LEAF_INDEX;
        let (pp, sk_prf) = key_values(&seed, &(0..=LeafIndex::MAX));
        let mut level = made_up_level();
        let under = subtree_leaves(&(0..=LeafIndex::MAX), e);
        level[above(e, CACHED_LEVEL) as usize] = subtree(&pp, &seed, &under)[CACHED_LEVEL][0];
        let tree = Tree::load(&pp, &seed, 0..=LeafIndex::MAX, level.as_flattened()).unwrap();
        let pk = LeanXmssPublicKey {
            merkle_root: tree.root(),
            public_param: pp,
        };
        let sk = LeanXmssExpandedSecretKey {
            key_seed: seed,
            sk_prf,
            public_key: pk,
            tree,
        };
        let signature = sign(&sk, &message, e);
        assert!(verify(&pk, &message, &signature));
        let hex = |bytes: &[u8]| {
            bytes.iter().fold(String::new(), |mut s, b| {
                write!(s, "{b:02x}").unwrap();
                s
            })
        };
        let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/lean_xmss/");
        let (pkb, sigb) = (pk.to_bytes(), signature.to_bytes());
        std::fs::write(
            format!("{dir}known_answer.hex"),
            format!("{}\n{}\n", hex(&pkb), hex(&sigb)),
        )
        .unwrap();
        let mut lines = String::new();
        let mut case = |name: &str, pk: &[u8], message: &[u8], sig: &[u8]| {
            writeln!(lines, "{name} {} {} {}", hex(pk), hex(message), hex(sig)).unwrap();
        };
        let flip = |bytes: &[u8], at: usize| {
            let mut out = bytes.to_vec();
            out[at] ^= 1;
            out
        };
        let chains = LEAF_INDEX_SIZE + RANDOMIZER_LEN;
        let path = SIG_SIZE - LOG_LIFETIME * N;
        for (name, at) in [
            ("leaf_index", 0),
            ("randomizer", LEAF_INDEX_SIZE),
            ("first_chain_value", chains),
            ("last_chain_value", path - 1),
            ("first_path_node", path),
            ("last_path_node", SIG_SIZE - 1),
        ] {
            case(name, &pkb, &message, &flip(&sigb, at));
        }
        case("public_param", &flip(&pkb, 0), &message, &sigb);
        case("root", &flip(&pkb, N), &message, &sigb);
        case("message", &pkb, &flip(&message, 0), &sigb);
        for target in [TARGET_SUM - 1, TARGET_SUM + 1] {
            let (randomizer, x) = randomizer_of_sum(&pp, &pk.merkle_root, e, &message, target);
            let forged = LeanXmssSignature {
                randomizer,
                chain_values: wots_open(&pp, &seed, e, &x),
                ..signature.clone()
            };
            case(&format!("digit_sum_{target}"), &pkb, &message, &forged.to_bytes());
        }
        std::fs::write(format!("{dir}known_answer_rejects.hex"), lines).unwrap();
    }
}

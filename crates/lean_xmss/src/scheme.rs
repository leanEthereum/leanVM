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

/// A leanXMSS signature, at one leaf index. Its bytes ([`Self::to_bytes`]) are the randomizer, the chain values and
/// the path: the leaf index is not among them, and is given beside them ([`Self::from_bytes`]).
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

    /// The randomizer, the chain values, then the path: [`SIG_SIZE`] bytes, without the leaf index.
    pub fn to_bytes(&self) -> [u8; SIG_SIZE] {
        let mut out = [0; SIG_SIZE];
        let mut at = 0;
        let parts: [&[u8]; 3] = [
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

    /// The signature at `leaf_index` whose bytes are `bytes` ([`Self::to_bytes`]).
    pub fn from_bytes(leaf_index: LeafIndex, bytes: &[u8; SIG_SIZE]) -> Self {
        let mut rest = &bytes[..];
        let signature = Self {
            leaf_index,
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
/// gives a codeword, with probability below `exp(-2^15)` (`doc/lean_xmss`, "Signing cost"):
/// impossible in practice.
#[cfg(feature = "std")]
pub fn sign(sk: &LeanXmssExpandedSecretKey, message: &Message, leaf_index: LeafIndex) -> LeanXmssSignature {
    assert!(
        sk.tree.leaves.contains(&leaf_index),
        "leaf index {leaf_index} is outside the pruned key's range"
    );
    let (pp, root, seed) = (&sk.public_key.public_param, &sk.public_key.merkle_root, &sk.key_seed);
    let (randomizer, chain_values) =
        wots_sign(pp, root, seed, &sk.sk_prf, leaf_index, message).expect("an admissible encoding");
    LeanXmssSignature {
        leaf_index,
        randomizer,
        chain_values,
        path: sk.tree.path(pp, seed, leaf_index),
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

    /// Loads a key from its seed, its public key and the bytes of [`Self::cache_to_bytes`]: `None` on a mismatch.
    ///
    /// The stored level must hash to the public key's root and the range must give its public parameter; the levels
    /// below are recomputed from the seed. `public_key` must be authentic, never a copy beside the cache: nothing
    /// ties its root to the seed, and a forged root and cache make the key sign again at a one-time key it used.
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

/// verifies a signature for a given message and public key, at the signature's leaf index
pub fn verify(pk: &LeanXmssPublicKey, message: &Message, signature: &LeanXmssSignature) -> bool {
    let (pp, root, e) = (&pk.public_param, &pk.merkle_root, signature.leaf_index);
    wots_leaf(pp, root, e, message, &signature.randomizer, &signature.chain_values)
        .is_some_and(|leaf| tree_fold(pp, e, leaf, &signature.path) == *root)
}

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::*;
    use crate::wots::tests::randomizer_of_sum;

    /// A made-up level of the tree at [`CACHED_LEVEL`], node `j` holding `j`.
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

    /// The known answer: the seed `S[i] = 37 i + 11`, the message `m[i] = 7 i + 3`, then the fixture, the public
    /// key of the specification's key of that seed and its signature of that message at [`KNOWN_LEAF_INDEX`].
    fn known_answer() -> (SecretKey, Message, LeanXmssPublicKey, LeanXmssSignature) {
        let mut lines = include_str!("../tests/lean_xmss/known_answer.hex").lines().map(unhex);
        let pk = LeanXmssPublicKey::from_bytes(&lines.next().unwrap().try_into().unwrap());
        let signature = LeanXmssSignature::from_bytes(KNOWN_LEAF_INDEX, &lines.next().unwrap().try_into().unwrap());
        let seed = core::array::from_fn(|i| (37 * i + 11) as u8);
        (seed, core::array::from_fn(|i| (7 * i + 3) as u8), pk, signature)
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

    /// The target-sum check alone rejects a signature: every chain opened at its digit, under the key's path, of a
    /// digest whose digits sum to one less or one more than the target. One built the same way at the target verifies.
    #[test]
    fn verify_rejects_a_digit_sum_off_by_one() {
        let (seed, message, e) = ([3; SECRET_KEY_LEN], [9; MESSAGE_LEN], 5);
        let sk = LeanXmssExpandedSecretKey::pruned(&seed, 5..=6).unwrap();
        let pk = sk.public_key;
        let pp = &pk.public_param;
        let signed = sign(&sk, &message, e);
        for target in [TARGET_SUM - 1, TARGET_SUM, TARGET_SUM + 1] {
            let (randomizer, x) = randomizer_of_sum(pp, &pk.merkle_root, e, &message, target);
            let signature = LeanXmssSignature {
                randomizer,
                chain_values: wots_open(pp, &seed, e, &x),
                ..signed.clone()
            };
            assert_eq!(
                root_of_any_sum(pp, &pk.merkle_root, &message, &signature),
                (x, pk.merkle_root)
            );
            assert_eq!(
                verify(&pk, &message, &signature),
                target == TARGET_SUM,
                "digit sum {target}"
            );
        }
    }

    /// The digest binds the leaf index: a signature moved to the key's other leaf index, with the same randomizer and
    /// message and that index's chains opened at the same codeword, does not verify, though its chains and its path
    /// reach the root under that codeword.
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
            path: sk.tree.path(pp, &seed, 6),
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
        let cached = Some((&pk, level.as_flattened()));
        let sk = LeanXmssExpandedSecretKey::new(&key_seed, 0..=LeafIndex::MAX, cached).unwrap();
        let signed = sign(&sk, &message, e);
        assert!(verify(&sk.public_key, &message, &signed));
        let below = SIG_SIZE - (LOG_LIFETIME - CACHED_LEVEL) * N;
        assert_eq!(signed.to_bytes()[..below], signature.to_bytes()[..below]);
    }

    /// `verify` rejects every case of `known_answer_rejects.hex`, each line a name, a leaf index in decimal, then a
    /// public key, a message and a signature in hex. A case is the known answer with one byte changed, in each part of
    /// the signature, in the public key's root and public parameter, and in the message, or at the next leaf index. The two `digit_sum` cases are the known answer's
    /// key and path with every chain opened at the digit of a digest whose digits sum to one less or one more than
    /// the target, so the target-sum check alone rejects them.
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
            let (name, rest) = line.split_once(' ').unwrap();
            let (e, hex) = rest.split_once(' ').unwrap();
            let e: LeafIndex = e.parse().unwrap();
            let case = unhex(&hex.replace(' ', ""));
            let (case_pk, rest) = case.split_first_chunk().unwrap();
            let (case_message, case_signature) = rest.split_first_chunk().unwrap();
            let case_pk = LeanXmssPublicKey::from_bytes(case_pk);
            let case_signature = LeanXmssSignature::from_bytes(e, case_signature.try_into().unwrap());
            assert!(!verify(&case_pk, case_message, &case_signature), "{name}");
            if name.starts_with("digit_sum") {
                let (x, root) = root_of_any_sum(&pk.public_param, &pk.merkle_root, &message, &case_signature);
                assert_eq!((case_pk, *case_message, root), (pk, message, pk.merkle_root), "{name}");
                off_sums.push(x.iter().map(|&digit| usize::from(digit)).sum());
            } else {
                let changed = case.iter().zip(&known).filter(|(a, b)| a != b).count();
                let moved = e != KNOWN_LEAF_INDEX;
                assert_eq!(
                    (changed, moved),
                    if name == "leaf_index" { (0, true) } else { (1, false) },
                    "{name}"
                );
            }
        }
        assert_eq!(off_sums, [TARGET_SUM - 1, TARGET_SUM + 1]);
    }

    /// Writes the known-answer files: the specification's key of the known answer's seed, over a made-up level of
    /// its tree at [`CACHED_LEVEL`] (node `j` holding `j`, but for the node above the known answer's leaf index,
    /// the seed's), its signature at `0xA5C37E19`, and the reject cases. Run once with `--ignored`.
    #[test]
    #[ignore]
    fn write_known_answers() {
        use std::fmt::Write;
        let seed: SecretKey = core::array::from_fn(|i| (37 * i + 11) as u8);
        let message: Message = core::array::from_fn(|i| (7 * i + 3) as u8);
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
        let mut case = |name: &str, e: LeafIndex, pk: &[u8], message: &[u8], sig: &[u8]| {
            writeln!(lines, "{name} {e} {} {} {}", hex(pk), hex(message), hex(sig)).unwrap();
        };
        let flip = |bytes: &[u8], at: usize| {
            let mut out = bytes.to_vec();
            out[at] ^= 1;
            out
        };
        let chains = RANDOMIZER_LEN;
        let path = SIG_SIZE - LOG_LIFETIME * N;
        case("leaf_index", e + 1, &pkb, &message, &sigb);
        for (name, at) in [
            ("randomizer", 0),
            ("first_chain_value", chains),
            ("last_chain_value", path - 1),
            ("first_path_node", path),
            ("last_path_node", SIG_SIZE - 1),
        ] {
            case(name, e, &pkb, &message, &flip(&sigb, at));
        }
        case("root", e, &flip(&pkb, 0), &message, &sigb);
        case("public_param", e, &flip(&pkb, N), &message, &sigb);
        case("message", e, &pkb, &flip(&message, 0), &sigb);
        for target in [TARGET_SUM - 1, TARGET_SUM + 1] {
            let (randomizer, x) = randomizer_of_sum(&pp, &pk.merkle_root, e, &message, target);
            let forged = LeanXmssSignature {
                randomizer,
                chain_values: wots_open(&pp, &seed, e, &x),
                ..signature.clone()
            };
            case(&format!("digit_sum_{target}"), e, &pkb, &message, &forged.to_bytes());
        }
        std::fs::write(format!("{dir}known_answer_rejects.hex"), lines).unwrap();
    }
}

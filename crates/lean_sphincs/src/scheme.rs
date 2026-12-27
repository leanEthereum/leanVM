//! The hypertree, the message digest, and the three algorithms.
//!
//! The message digest picks a bottom leaf `idx`, and so a FORS instance and the one-time key on every layer above it.
//! Nothing is reserved and nothing is spent, which is what makes the scheme stateless. The bottom key signs the FORS
//! public key, the middle key the bottom tree's root, the top key the middle tree's root, and the top tree's root is
//! `PK.root`.
//!
//! A key keeps the first `2^b` leaves of the top tree, `b` = [`KEPT_HEIGHT`]. The top tree's nodes above that subtree
//! are replaced by surrogates: surrogate `j` is the sibling of the subtree's ancestor at height `b + j`, a value
//! derived from the seed and published by every signature, in its top path. The signer only signs at indices whose top
//! leaf is kept, and searches the randomizer for one.

use crate::*;

/// A leanSPHINCS public key: `PK.seed` and `PK.root`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct LeanSphincsPublicKey {
    pub(crate) pk_seed: PkSeed,
    pub(crate) root: Digest,
}

impl LeanSphincsPublicKey {
    /// `PK.seed | PK.root`.
    pub fn to_bytes(&self) -> [u8; PUB_KEY_SIZE] {
        let mut out = [0; PUB_KEY_SIZE];
        out[..N].copy_from_slice(&self.pk_seed);
        out[N..].copy_from_slice(&self.root);
        out
    }

    pub fn from_bytes(bytes: &[u8; PUB_KEY_SIZE]) -> Self {
        Self {
            pk_seed: bytes[..N].try_into().unwrap(),
            root: bytes[N..].try_into().unwrap(),
        }
    }
}

/// A [`SecretKey`] with what the key derivation gives: `PK.seed | SK.prf = SHAKE256(KEYS_PREFIX | ADRSc(KEYS) |
/// SK.seed)`, read to `n + 32` bytes, the address otherwise zero.
pub struct ExpandedKey {
    pub(crate) sk_seed: SecretKey,
    pub(crate) sk_prf: [u8; 32],
    pub(crate) pk_seed: PkSeed,
}

impl ExpandedKey {
    pub(crate) fn new(sk_seed: &SecretKey) -> Self {
        let mut out = [0; N + 32];
        keccak256::shake256(&[&KEYS_PREFIX, &adrs(0, 0, ADRS_KEYS, 0, 0, 0), sk_seed], &mut out);
        let (pk_seed, sk_prf) = out.split_first_chunk().unwrap();
        let key = Self {
            sk_seed: *sk_seed,
            sk_prf: sk_prf.try_into().unwrap(),
            pk_seed: *pk_seed,
        };
        wipe(&mut out);
        key
    }
}

// Not in the verifier's build: the pinned assembly holds no `ExpandedKey`, but rustc hashes every non-generic item
// of a crate into its `.Lanon.<hash>` labels, so a drop in the build moves them.
#[cfg(feature = "std")]
impl Drop for ExpandedKey {
    fn drop(&mut self) {
        wipe(&mut self.sk_seed);
        wipe(&mut self.sk_prf);
    }
}

/// What a signature carries for one layer: the one-time signature of what the
/// layer below gives. Its key's path is [`sig_path`](crate::internals::sig_path).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LayerSignature {
    pub(crate) counter: u32,
    pub(crate) wots: [Digest; V],
}

impl LayerSignature {
    pub fn counter(&self) -> u32 {
        self.counter
    }

    pub fn wots(&self) -> &[Digest; V] {
        &self.wots
    }
}

/// A leanSPHINCS signature: a randomizer, a FORS opening and one signature per layer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LeanSphincsSignature {
    pub(crate) randomizer: Digest,
    pub(crate) fors: ForsOpening,
    /// Bottom first.
    pub(crate) layers: [LayerSignature; LAYERS],
    /// The layers' paths one after the other, bottom first ([`Self::path`]).
    pub(crate) paths: [Digest; H],
}

/// Where layer `layer`'s path sits among a signature's path nodes: after every layer below it.
fn path_range(layer: usize) -> core::ops::Range<usize> {
    let start = LAYER_HEIGHTS[..layer].iter().sum();
    start..start + LAYER_HEIGHTS[layer]
}

impl LeanSphincsSignature {
    /// Layer `layer`'s path in its tree, from the leaf up.
    pub(crate) fn path(&self, layer: usize) -> &[Digest] {
        &self.paths[path_range(layer)]
    }

    /// The specification's serialization, exactly [`SIG_SIZE`] bytes: the randomizer, the FORS openings, then each
    /// layer from the bottom up, its counter (big endian), chain values and path.
    pub fn to_bytes(&self) -> [u8; SIG_SIZE] {
        let mut out = [0; SIG_SIZE];
        let mut at = 0;
        let mut put = |bytes: &[u8]| {
            out[at..at + bytes.len()].copy_from_slice(bytes);
            at += bytes.len();
        };
        put(&self.randomizer);
        for tree in &self.fors {
            put(&tree.secret);
            put(tree.path.as_flattened());
        }
        for (layer, signed) in self.layers.iter().enumerate() {
            put(&signed.counter.to_be_bytes());
            put(signed.wots.as_flattened());
            put(self.path(layer).as_flattened());
        }
        debug_assert_eq!(at, SIG_SIZE);
        out
    }

    pub fn from_bytes(bytes: &[u8; SIG_SIZE]) -> Self {
        let mut at = 0;
        let mut take = |len: usize| {
            at += len;
            &bytes[at - len..at]
        };
        let randomizer = take(N).try_into().unwrap();
        let fors = core::array::from_fn(|_| ForsTreeOpening {
            secret: take(N).try_into().unwrap(),
            path: core::array::from_fn(|_| take(N).try_into().unwrap()),
        });
        let mut paths = [[0; N]; H];
        let layers = core::array::from_fn(|layer| {
            let signed = LayerSignature {
                counter: u32::from_be_bytes(take(COUNTER_LEN).try_into().unwrap()),
                wots: core::array::from_fn(|_| take(N).try_into().unwrap()),
            };
            for node in &mut paths[path_range(layer)] {
                *node = take(N).try_into().unwrap();
            }
            signed
        });
        debug_assert_eq!(at, SIG_SIZE);
        Self {
            randomizer,
            fors,
            layers,
            paths,
        }
    }
}

/// The index and the FORS leaves a digest spells (FIPS 205 Algorithm 19): its first [`MD_BYTES`] give each tree's leaf,
/// `a` bits a tree most significant first (`base_2b`), the bits past the last tree's unread; its next four bytes, a
/// big-endian integer cut to its low `h - h_0` bits, the bottom layer's tree, and the low `h_0` bits of the byte after
/// them its leaf, `h_0` the bottom layer's height. The index is the tree then the leaf.
pub fn digest_fields(digest: &keccak256::Hash) -> (u64, [usize; FORS_TREES]) {
    const _: () = assert!(MD_BYTES == 22 && H - LAYER_HEIGHTS[0] <= 32 && LAYER_HEIGHTS[0] <= 8);
    let bit = |p: usize| usize::from(digest[p / 8] >> (7 - p % 8) & 1);
    let leaves = core::array::from_fn(|c| (0..FORS_HEIGHT).fold(0, |v, j| v << 1 | bit(FORS_HEIGHT * c + j)));
    let tree_bytes = digest[MD_BYTES..MD_BYTES + 4].try_into().unwrap();
    let tree = u64::from(u32::from_be_bytes(tree_bytes)) & ((1 << (H - LAYER_HEIGHTS[0])) - 1);
    let leaf = u64::from(digest[MD_BYTES + 4]) & ((1 << LAYER_HEIGHTS[0]) - 1);
    (tree << LAYER_HEIGHTS[0] | leaf, leaves)
}

/// The message digest read as the index and the FORS leaves.
fn index_and_leaves(pk_seed: &PkSeed, root: &Digest, r: &Digest, m: &Message) -> (u64, [usize; FORS_TREES]) {
    digest_fields(&message_digest(r, pk_seed, root, m))
}

/// The levels of a tree `height` levels over `leaves`, the leaves first, node `j` on `level` hashed under the address
/// `adrs(level, j)`. The nodes of a level are hashed together, through the batched hash: they do not depend on each
/// other.
#[cfg(feature = "std")]
pub(crate) fn merkle_levels(
    pk_seed: &PkSeed,
    leaves: Vec<Digest>,
    height: usize,
    adrs: impl Fn(usize, u32) -> Adrs,
) -> Vec<Vec<Digest>> {
    let mut levels = vec![leaves];
    for level in 1..=height {
        let (pairs, _) = levels[level - 1].as_chunks::<2>();
        let nodes = pairs.iter().enumerate();
        let up = th_many(
            pk_seed,
            2 * N,
            nodes.map(|(j, pair)| (adrs(level, j as u32), pair.as_flattened())),
        );
        levels.push(up);
    }
    levels
}

/// The address of node `i` at height `z` of the tree holding `key`: `ADRSc(layer, tree, TREE, 0, z, i)`.
fn tree_adrs(key: &OtsKey, z: usize, i: u32) -> Adrs {
    adrs(key.layer, key.tree, ADRS_TREE, 0, z as u32, i)
}

/// Node `i` at height `z` of the tree holding `key`, from its two children: `Th(P, ADRSc(layer, tree, TREE, 0, z, i),
/// left | right)`, `i` its index in its tree.
pub fn tree_node(pk_seed: &PkSeed, key: &OtsKey, z: usize, i: u32, children: &[Digest; 2]) -> Digest {
    th_digests(pk_seed, &tree_adrs(key, z, i), children)
}

/// The levels of the subtree of `height` over the first `2^height` leaves of the tree holding `key`, its leaves first
/// and its root last: every leaf's one-time key, in order, then the levels.
#[cfg(feature = "std")]
fn subtree_levels(sk: &ExpandedKey, key: &OtsKey, height: usize) -> Vec<Vec<Digest>> {
    /// One-time keys built at once, which bounds the memory the batched chains take.
    const KEYS_AT_ONCE: u32 = 1 << 10;
    let n = 1u32 << height;
    let leaves = (0..n)
        .step_by(KEYS_AT_ONCE as usize)
        .flat_map(|first| wots_public_leaves(sk, key, first..n.min(first + KEYS_AT_ONCE)))
        .collect();
    merkle_levels(&sk.pk_seed, leaves, height, |z, i| tree_adrs(key, z, i))
}

/// The levels of the tree holding `key`, its leaves first and its root last.
#[cfg(feature = "std")]
pub fn tree_levels(sk: &ExpandedKey, key: &OtsKey) -> Vec<Vec<Digest>> {
    subtree_levels(sk, key, LAYER_HEIGHTS[key.layer])
}

/// The top tree as a key keeps it: the levels of its first `2^b` leaves' subtree, the surrogates above them and the
/// root they reach, `PK.root`.
#[cfg(feature = "std")]
pub struct TopTree {
    /// The kept subtree's levels, its `2^b` leaves first.
    kept: Vec<Vec<Digest>>,
    /// The surrogates from height `b` up.
    surrogates: [Digest; LAYER_HEIGHTS[LAYERS - 1] - KEPT_HEIGHT],
    root: Digest,
}

#[cfg(feature = "std")]
impl TopTree {
    /// `keygen`'s calls after the key derivation, in order: each kept leaf's one-time key (its secrets, its chains, its
    /// public key), the kept subtree's levels, then the surrogates' SHAKE256 and the nodes that fold them into
    /// `PK.root`. The one-time keys' chains are walked in lockstep, and the nodes of a level hashed together: they do
    /// not depend on each other.
    pub fn build(sk: &ExpandedKey) -> Self {
        let top = OtsKey::of_index(LAYERS - 1, 0);
        let kept = subtree_levels(sk, &top, KEPT_HEIGHT);
        let mut surrogates = [[0; N]; LAYER_HEIGHTS[LAYERS - 1] - KEPT_HEIGHT];
        secrets(
            &sk.pk_seed,
            &sk.sk_seed,
            &top.adrs(ADRS_SURROGATE, 0, 0),
            &mut surrogates,
        );
        let root = (KEPT_HEIGHT + 1..)
            .zip(&surrogates)
            .fold(kept[KEPT_HEIGHT][0], |root, (z, surrogate)| {
                tree_node(&sk.pk_seed, &top, z, 0, &[root, *surrogate])
            });
        Self { kept, surrogates, root }
    }

    /// `PK.root`.
    pub fn root(&self) -> &Digest {
        &self.root
    }

    /// The path from kept leaf `leaf` up: the kept levels' siblings, then the surrogates.
    ///
    /// # Panics
    ///
    /// If `leaf` is not kept, `2^b` or more.
    pub fn path(&self, leaf: u32) -> [Digest; LAYER_HEIGHTS[LAYERS - 1]] {
        assert!(leaf >> KEPT_HEIGHT == 0, "a kept top leaf");
        let mut path = [[0; N]; LAYER_HEIGHTS[LAYERS - 1]];
        let (kept, surrogates) = path.split_at_mut(KEPT_HEIGHT);
        for (z, node) in kept.iter_mut().enumerate() {
            *node = self.kept[z][(leaf as usize >> z) ^ 1];
        }
        surrogates.copy_from_slice(&self.surrogates);
        path
    }
}

/// `R + 1` modulo `2^(8n)`, `R` read big endian.
#[cfg(feature = "std")]
fn next_randomizer(mut r: Digest) -> Digest {
    for byte in r.iter_mut().rev() {
        let (sum, carry) = byte.overflowing_add(1);
        *byte = sum;
        if !carry {
            break;
        }
    }
    r
}

/// A key that signs: what the key derivation gives, and the kept part of the top tree, which every signature reads.
/// Dropping it wipes the seed and `SK.prf` (best effort).
#[cfg(feature = "std")]
pub struct LeanSphincsExpandedSecretKey {
    /// Boxed: moving the key copies the pointer, and leaves no copy of its secrets behind.
    key: Box<ExpandedKey>,
    top: TopTree,
}

#[cfg(feature = "std")]
impl LeanSphincsExpandedSecretKey {
    /// `keygen`, keeping what it builds. It hashes the `2^10` one-time keys the top tree keeps, about 629 thousand
    /// permutations, on one thread: the key derivation's SHAKE256, then [`TopTree::build`]'s calls.
    pub fn new(secret_key: &SecretKey) -> Self {
        wiping_stack(|| {
            let key = Box::new(ExpandedKey::new(secret_key));
            let top = TopTree::build(&key);
            Self { key, top }
        })
    }

    /// `SK.seed`, which [`Self::new`] takes.
    pub fn secret_key(&self) -> &SecretKey {
        &self.key.sk_seed
    }

    /// `PK.seed` and `PK.root`.
    pub fn public_key(&self) -> LeanSphincsPublicKey {
        LeanSphincsPublicKey {
            pk_seed: self.key.pk_seed,
            root: self.top.root,
        }
    }

    /// `sign`. Deterministic and stateless. A key takes at most [`SIGNATURE_LIMIT`] signing requests.
    ///
    /// The calls, in order: `PRF_msg`; the randomizer search, one `H_msg` per attempt from `PRF_msg`'s output on,
    /// until the index's top leaf is kept; each FORS tree in turn, its secrets' SHAKE256, its leaves and its levels,
    /// then the FORS key; then per layer, bottom first, the encoding counter search, the chain starts' SHAKE256 and
    /// each chain to its digit, then for the two lower layers the whole tree again (each one-time key's secrets,
    /// chains and public key, then the levels). The top layer's path reads the kept levels and the surrogates. The
    /// FORS leaves, the nodes of a level, and the one-time keys' chains of a rebuilt tree are hashed together: they
    /// do not depend on each other.
    ///
    /// # Panics
    ///
    /// Where the specification's `sign` fails: when none of `2^32` randomizers gives an index whose top leaf is kept,
    /// or none of `2^32` encoding counters of a layer gives a codeword, each with probability below `2^-1000`:
    /// impossible in practice.
    pub fn sign(&self, message: &Message) -> LeanSphincsSignature {
        wiping_stack(|| self.signature(message))
    }

    /// [`Self::sign`], which wipes the stack after it.
    fn signature(&self, message: &Message) -> LeanSphincsSignature {
        let key = &self.key;
        let mut r = prf_msg(&key.sk_prf, &key.pk_seed, message);
        let mut attempts = 1;
        let (idx, leaves) = loop {
            let (idx, leaves) = index_and_leaves(&key.pk_seed, &self.top.root, &r, message);
            if OtsKey::of_index(LAYERS - 1, idx).leaf >> KEPT_HEIGHT == 0 {
                break (idx, leaves);
            }
            assert!(
                attempts < MAX_ATTEMPTS,
                "a kept top leaf within 2^32 randomizers (see `sign`)"
            );
            attempts += 1;
            r = next_randomizer(r);
        };
        let (mut signed, fors) = fors_open(key, &OtsKey::of_index(0, idx), &leaves);
        let mut paths = [[0; N]; H];
        let layers = core::array::from_fn(|layer| {
            let ots = OtsKey::of_index(layer, idx);
            let (counter, wots) = wots_sign(key, &ots, &signed).expect("a codeword within 2^32 counters (see `sign`)");
            let path = &mut paths[path_range(layer)];
            if layer + 1 < LAYERS {
                let levels = tree_levels(key, &ots);
                for (z, node) in path.iter_mut().enumerate() {
                    *node = levels[z][(ots.leaf as usize >> z) ^ 1];
                }
                signed = levels[LAYER_HEIGHTS[layer]][0];
            } else {
                path.copy_from_slice(&self.top.path(ots.leaf));
            }
            LayerSignature { counter, wots }
        });
        LeanSphincsSignature {
            randomizer: r,
            fors,
            layers,
            paths,
        }
    }
}

/// `keygen`: the public key of `secret_key`, by [`LeanSphincsExpandedSecretKey::new`].
#[cfg(feature = "std")]
pub fn key_gen(secret_key: &SecretKey) -> LeanSphincsPublicKey {
    LeanSphincsExpandedSecretKey::new(secret_key).public_key()
}

/// `sign` from the seed. Each call builds the key again, as [`key_gen`] does, before the signature's own calls: a
/// [`LeanSphincsExpandedSecretKey`] builds it once.
///
/// # Panics
///
/// As [`LeanSphincsExpandedSecretKey::sign`].
#[cfg(feature = "std")]
pub fn sign(secret_key: &SecretKey, message: &Message) -> LeanSphincsSignature {
    LeanSphincsExpandedSecretKey::new(secret_key).sign(message)
}

/// `Tree.fold`: the root a key's leaf and its path reach.
pub fn tree_fold(pk_seed: &PkSeed, key: &OtsKey, leaf: Digest, path: &[Digest]) -> Digest {
    keccak256::path_fold(leaf, key.leaf as usize, path, |z, i, pair| {
        tree_node(pk_seed, key, z, i as u32, pair)
    })
}

/// Whether `signature` signs `message` under `pk`.
pub fn verify(pk: &LeanSphincsPublicKey, message: &Message, signature: &LeanSphincsSignature) -> bool {
    let pk_seed = &pk.pk_seed;
    let (idx, leaves) = index_and_leaves(pk_seed, &pk.root, &signature.randomizer, message);
    let mut signed = fors_recover(pk_seed, &OtsKey::of_index(0, idx), &leaves, &signature.fors);
    for (layer, layer_sig) in signature.layers.iter().enumerate() {
        let key = OtsKey::of_index(layer, idx);
        let Some((_, leaf)) = wots_leaf(pk_seed, &key, &signed, layer_sig.counter, &layer_sig.wots) else {
            return false;
        };
        signed = tree_fold(pk_seed, &key, leaf, signature.path(layer));
    }
    signed == pk.root
}

#[cfg(test)]
mod tests {
    use super::*;

    fn unhex(hex: &str) -> Vec<u8> {
        let byte = |i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap();
        (0..hex.len()).step_by(2).map(byte).collect()
    }

    #[cfg(feature = "std")]
    fn known_seed() -> SecretKey {
        core::array::from_fn(|i| (37 * i + 11) as u8)
    }

    fn known_message() -> Message {
        core::array::from_fn(|i| (7 * i + 3) as u8)
    }

    /// The known answer (`tests/lean_sphincs/known_answer.hex`): the message `m[i] = 7 i + 3`, then the public key of
    /// the seed `S[i] = 37 i + 11` and its signature of that message.
    fn known_answer() -> (Message, LeanSphincsPublicKey, LeanSphincsSignature) {
        let mut lines = include_str!("../tests/lean_sphincs/known_answer.hex")
            .lines()
            .map(unhex);
        let pk = LeanSphincsPublicKey::from_bytes(&lines.next().unwrap().try_into().unwrap());
        let signature = LeanSphincsSignature::from_bytes(&lines.next().unwrap().try_into().unwrap());
        (known_message(), pk, signature)
    }

    /// `verify` without the target-sum check: what each layer signs (the FORS public key, then the lower layers'
    /// roots) and its digit sum, then the root the signature reaches.
    fn root_of_any_sum(
        pk: &LeanSphincsPublicKey,
        message: &Message,
        signature: &LeanSphincsSignature,
    ) -> ([(Digest, usize); LAYERS], Digest) {
        let pk_seed = &pk.pk_seed;
        let (idx, leaves) = index_and_leaves(pk_seed, &pk.root, &signature.randomizer, message);
        let mut signed = fors_recover(pk_seed, &OtsKey::of_index(0, idx), &leaves, &signature.fors);
        let layers = core::array::from_fn(|layer| {
            let (key, layer_sig) = (OtsKey::of_index(layer, idx), &signature.layers[layer]);
            let x = digits(&encoding(pk_seed, &key, &signed, layer_sig.counter));
            let leaf = wots_pk(pk_seed, &key, &wots::chain_ends(pk_seed, &key, &x, &layer_sig.wots));
            let this = (signed, x.iter().map(|&digit| usize::from(digit)).sum());
            signed = tree_fold(pk_seed, &key, leaf, signature.path(layer));
            this
        });
        (layers, signed)
    }

    /// Where each part of a signature starts: the FORS openings, then each layer's counter, chain values and path.
    fn layer_start(layer: usize) -> usize {
        N + FORS_TREES * FORS_OPENING_SIZE + LAYER_HEIGHTS[..layer].iter().map(|&h| layer_sig_size(h)).sum::<usize>()
    }

    /// `verify` rejects every case of `known_answer_rejects.hex`, each line a name, then a public key, a message and
    /// a signature in hex. A case is the known answer with one bit flipped: in the public key's two values, the
    /// message, the randomizer, a FORS secret and a FORS path node, and each layer's counter, a chain value and a path
    /// node. The `digit_sum` cases are the known answer with one layer's counter the first whose digits sum to one
    /// less or one more than the target, every chain opened at its digit, so the target-sum check alone rejects them.
    ///
    /// The file was generated from the known answer by this crate's code ([`write_known_answers`]).
    #[test]
    fn known_answer_rejects() {
        let (message, pk, signature) = known_answer();
        assert!(verify(&pk, &message, &signature));
        let known = [&pk.to_bytes()[..], &message, &signature.to_bytes()].concat();
        let mut off_sums = Vec::new();
        let cases = include_str!("../tests/lean_sphincs/known_answer_rejects.hex");
        assert_eq!(cases.lines().count(), 21);
        for line in cases.lines() {
            let (name, hex) = line.split_once(' ').unwrap();
            let case = unhex(&hex.replace(' ', ""));
            let (case_pk, rest) = case.split_first_chunk().unwrap();
            let (case_message, case_signature) = rest.split_first_chunk().unwrap();
            let case_pk = LeanSphincsPublicKey::from_bytes(case_pk);
            let case_signature = LeanSphincsSignature::from_bytes(case_signature.try_into().unwrap());
            assert!(!verify(&case_pk, case_message, &case_signature), "{name}");
            if name.starts_with("digit_sum") {
                let (layers, root) = root_of_any_sum(&pk, &message, &case_signature);
                assert_eq!((case_pk, *case_message, root), (pk, message, pk.root), "{name}");
                off_sums.push(layers.map(|(_, sum)| sum));
            } else {
                let diff: Vec<u8> = case
                    .iter()
                    .zip(&known)
                    .map(|(a, b)| a ^ b)
                    .filter(|&d| d != 0)
                    .collect();
                assert_eq!(diff, [1], "{name}");
            }
        }
        let (t, low, high) = (TARGET_SUM, TARGET_SUM - 1, TARGET_SUM + 1);
        let want = [
            [low, t, t],
            [high, t, t],
            [t, low, t],
            [t, high, t],
            [t, t, low],
            [t, t, high],
        ];
        assert_eq!(off_sums, want);
    }

    /// `R + 1` carries across bytes and wraps at `2^160`.
    #[cfg(feature = "std")]
    #[test]
    fn next_randomizer_carries() {
        let with_head = |head: [u8; 3], tail: u8| -> Digest {
            let mut r = [tail; N];
            r[..3].copy_from_slice(&head);
            r
        };
        assert_eq!(next_randomizer(with_head([1, 2, 3], 0xff)), with_head([1, 2, 4], 0));
        assert_eq!(next_randomizer(with_head([1, 2, 0xff], 0xff)), with_head([1, 3, 0], 0));
        assert_eq!(next_randomizer([0xff; N]), [0; N]);
        assert_eq!(next_randomizer([0; N]), core::array::from_fn(|k| u8::from(k == N - 1)));
    }

    /// Writes the known-answer files from the known seed and message. Run once with `--ignored`.
    #[cfg(feature = "std")]
    #[test]
    #[ignore]
    fn write_known_answers() {
        use std::fmt::Write;
        let (seed, message) = (known_seed(), known_message());
        let pk = key_gen(&seed);
        let signature = sign(&seed, &message);
        assert!(verify(&pk, &message, &signature));
        let hex = |bytes: &[u8]| {
            bytes.iter().fold(String::new(), |mut s, b| {
                write!(s, "{b:02x}").unwrap();
                s
            })
        };
        let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/lean_sphincs/");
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
        case("pk_seed", &flip(&pkb, 0), &message, &sigb);
        case("pk_root", &flip(&pkb, N), &message, &sigb);
        case("message", &pkb, &flip(&message, 0), &sigb);
        case("randomizer", &pkb, &message, &flip(&sigb, 0));
        case("first_fors_secret", &pkb, &message, &flip(&sigb, N));
        case("last_fors_path_node", &pkb, &message, &flip(&sigb, layer_start(0) - 1));
        for layer in 0..LAYERS {
            let (start, end) = (
                layer_start(layer),
                layer_start(layer) + layer_sig_size(LAYER_HEIGHTS[layer]),
            );
            case(
                &format!("counter_{layer}"),
                &pkb,
                &message,
                &flip(&sigb, start + COUNTER_LEN - 1),
            );
            let chains_end = start + COUNTER_LEN + V * N;
            case(
                &format!("last_chain_value_{layer}"),
                &pkb,
                &message,
                &flip(&sigb, chains_end - 1),
            );
            case(
                &format!("last_path_node_{layer}"),
                &pkb,
                &message,
                &flip(&sigb, end - 1),
            );
        }
        let sk = ExpandedKey::new(&seed);
        let (layers, _) = root_of_any_sum(&pk, &message, &signature);
        let (idx, _) = index_and_leaves(&pk.pk_seed, &pk.root, &signature.randomizer, &message);
        for (layer, (signed, _)) in layers.iter().enumerate() {
            let key = OtsKey::of_index(layer, idx);
            for target in [TARGET_SUM - 1, TARGET_SUM + 1] {
                let (counter, x) = (0..)
                    .map(|c| (c, digits(&encoding(&pk.pk_seed, &key, signed, c))))
                    .find(|(_, x)| x.iter().map(|&d| usize::from(d)).sum::<usize>() == target)
                    .unwrap();
                let mut forged = signature.clone();
                forged.layers[layer] = LayerSignature {
                    counter,
                    wots: wots_open(&sk, &key, &x),
                };
                case(
                    &format!("digit_sum_{target}_{layer}"),
                    &pkb,
                    &message,
                    &forged.to_bytes(),
                );
            }
        }
        std::fs::write(format!("{dir}known_answer_rejects.hex"), lines).unwrap();
    }
}

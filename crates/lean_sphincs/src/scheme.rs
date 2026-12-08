//! The hypertree, the message digest, and the three algorithms.
//!
//! The message digest picks a bottom leaf `idx`, and so a FORS instance and the
//! one-time key on every layer above it. Nothing is reserved and nothing is
//! spent, which is what makes the scheme stateless. The bottom key signs the
//! FORS public key, the middle key the bottom tree's root, the top key the middle
//! tree's root, and the top tree's root is `PK.root`.

use crate::*;
use keccak256::Hasher;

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

/// A [`SecretKey`] with what `slh_keygen_internal` derives from it, re-derived by each call:
/// `PK.seed = Trunc_n(H(tag | SK.seed | 0))` and `SK.prf = H(tag | SK.seed | 1)`, 32 bytes.
pub(crate) struct ExpandedKey {
    pub(crate) sk_seed: SecretKey,
    pub(crate) sk_prf: [u8; 32],
    pub(crate) pk_seed: PkSeed,
}

impl ExpandedKey {
    pub(crate) fn new(sk_seed: &SecretKey) -> Self {
        let derive = |domain: u8| {
            Hasher::new()
                .update(SEED_TAG)
                .update(sk_seed)
                .update(&[domain])
                .finalize()
        };
        Self {
            sk_seed: *sk_seed,
            sk_prf: derive(1),
            pk_seed: keccak256::truncate(derive(0)),
        }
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
    /// The layers' paths one after the other, bottom first ([`Self::__path`]).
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

    /// The specification's serialization, exactly [`SIG_SIZE`] bytes: the
    /// randomizer, the FORS openings, then each layer from the bottom up, its
    /// counter (big endian), chain values and path.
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

/// The index and the FORS leaves a digest spells (FIPS 205 Algorithm 19): the
/// first [`MD_BYTES`] give each tree's leaf, `a` bits a tree most significant
/// first (`base_2b`), the next [`TREE_INDEX_BYTES`] the tree, and the last
/// [`LEAF_INDEX_BYTES`] its leaf, each a big-endian integer cut to its bits.
/// The index is the tree then the leaf.
pub fn digest_fields(digest: &[u8; 32 * DIGEST_CALLS]) -> (u64, [usize; FORS_TREES]) {
    let bit = |p: usize| usize::from(digest[p / 8] >> (7 - p % 8) & 1);
    let leaves = core::array::from_fn(|c| (0..FORS_HEIGHT).fold(0, |v, j| v << 1 | bit(FORS_HEIGHT * c + j)));
    let int = |bytes: &[u8], bits: usize| bytes.iter().fold(0u64, |v, &b| v << 8 | u64::from(b)) & ((1 << bits) - 1);
    let tree = int(&digest[MD_BYTES..MD_BYTES + TREE_INDEX_BYTES], H - LAYER_HEIGHTS[0]);
    let leaf = int(&digest[MD_BYTES + TREE_INDEX_BYTES..DIGEST_BYTES], LAYER_HEIGHTS[0]);
    (tree << LAYER_HEIGHTS[0] | leaf, leaves)
}

/// The message digest read as the index and the FORS leaves.
fn message_digest(pk: &LeanSphincsPublicKey, r: &Digest, m: &Message) -> (u64, [usize; FORS_TREES]) {
    digest_fields(&h_msg(r, &pk.pk_seed, &pk.root, m))
}

/// The levels of a tree `height` levels over `leaves`, the leaves first,
/// `node(level, j, children)` hashing node `j` on `level`.
#[cfg(feature = "std")]
pub(crate) fn merkle_levels(
    leaves: Vec<Digest>,
    height: usize,
    node: impl Fn(usize, usize, &[Digest; 2]) -> Digest,
) -> Vec<Vec<Digest>> {
    let mut levels = vec![leaves];
    for level in 1..=height {
        let (pairs, _) = levels[level - 1].as_chunks::<2>();
        let up = pairs.iter().enumerate().map(|(j, pair)| node(level, j, pair)).collect();
        levels.push(up);
    }
    levels
}

/// Node `j` at height `z` of the tree holding `key`, from its two children: on its layer, the trees before it count.
fn node(pk_seed: &PkSeed, key: &OtsKey, z: usize, j: usize, children: &[Digest; 2]) -> Digest {
    let j = (key.tree << (LAYER_HEIGHTS[key.layer] - z)) as u32 | j as u32;
    th_digests(pk_seed, &Adrs::tree_node(key.layer, z, j), children)
}

/// The levels of the tree holding `key`, its leaves first and its root last.
#[cfg(feature = "std")]
fn tree_levels(sk: &ExpandedKey, key: &OtsKey) -> Vec<Vec<Digest>> {
    let height = LAYER_HEIGHTS[key.layer];
    let leaves = (0..1 << height)
        .map(|leaf| wots_public_leaf(sk, &OtsKey { leaf, ..*key }))
        .collect();
    merkle_levels(leaves, height, |z, j, pair| node(&sk.pk_seed, key, z, j, pair))
}

/// Compute the public key, given the secret key.
#[cfg(feature = "std")]
pub fn key_gen(secret_key: &SecretKey) -> LeanSphincsPublicKey {
    keygen(&ExpandedKey::new(secret_key)).0
}

/// `slh_keygen_internal`: the public key, `PK.seed` and the top tree's root, with
/// the top tree's levels, which signing reuses.
#[cfg(feature = "std")]
fn keygen(sk: &ExpandedKey) -> (LeanSphincsPublicKey, Vec<Vec<Digest>>) {
    let top = tree_levels(sk, &OtsKey::of_index(LAYERS - 1, 0));
    let pk = LeanSphincsPublicKey {
        pk_seed: sk.pk_seed,
        root: top[LAYER_HEIGHTS[LAYERS - 1]][0],
    };
    (pk, top)
}

/// `Sign`. Deterministic and stateless. A key signs at most `2^LOG_LIFETIME` messages.
///
/// # Panics
///
/// Where the specification's `Sign` fails: when all `C_max` encoding counters of a layer miss a
/// codeword, which happens with probability below `2^-378193`: impossible in practice.
///
/// `slh_sign_internal`, deterministic (`opt_rand = PK.seed`): it builds the top tree for `PK.root`
/// and the top path, then the FORS instance and the two trees below.
#[cfg(feature = "std")]
pub fn sign(secret_key: &SecretKey, message: &Message) -> LeanSphincsSignature {
    let sk = &ExpandedKey::new(secret_key);
    let (pk, mut top) = keygen(sk);
    let r = prf_msg(&sk.sk_prf, &sk.pk_seed, message);
    let (idx, leaves) = message_digest(&pk, &r, message);
    let (mut signed, fors) = fors_open(sk, idx, &leaves);
    let mut layers = [LayerSignature {
        counter: 0,
        wots: [[0; N]; V],
    }; LAYERS];
    let mut paths = [[0; N]; H];
    for (layer, signature) in layers.iter_mut().enumerate() {
        let key = OtsKey::of_index(layer, idx);
        let (counter, wots) = wots_sign(sk, &key, &signed).expect("a codeword within C_max counters (see `sign`)");
        *signature = LayerSignature { counter, wots };
        let levels = if layer == LAYERS - 1 {
            core::mem::take(&mut top)
        } else {
            tree_levels(sk, &key)
        };
        for (z, node) in paths[path_range(layer)].iter_mut().enumerate() {
            *node = levels[z][(key.leaf as usize >> z) ^ 1];
        }
        signed = levels[LAYER_HEIGHTS[layer]][0];
    }
    LeanSphincsSignature {
        randomizer: r,
        fors,
        layers,
        paths,
    }
}

/// `Tree.fold`: the root a key's leaf and its path reach.
pub fn tree_fold(pk_seed: &PkSeed, key: &OtsKey, leaf: Digest, path: &[Digest]) -> Digest {
    keccak256::path_fold(
        leaf,
        key.leaf as usize,
        path,
        |_| {},
        |z, j, pair| node(pk_seed, key, z, j, pair),
    )
}

/// verifies a signature for a given message and public key
pub fn verify(pk: &LeanSphincsPublicKey, message: &Message, signature: &LeanSphincsSignature) -> bool {
    let pk_seed = &pk.pk_seed;
    let (idx, leaves) = message_digest(pk, &signature.randomizer, message);
    let mut signed = fors_recover(pk_seed, idx, &leaves, &signature.fors);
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

    /// The known answer (`tests/lean_sphincs/known_answer.hex`): the message `m[i] = 7 i + 3`, then the public key of
    /// the seed `S[i] = 37 i + 11` and its signature of that message.
    fn known_answer() -> (Message, LeanSphincsPublicKey, LeanSphincsSignature) {
        let mut lines = include_str!("../tests/lean_sphincs/known_answer.hex")
            .lines()
            .map(unhex);
        let pk = LeanSphincsPublicKey::from_bytes(&lines.next().unwrap().try_into().unwrap());
        let signature = LeanSphincsSignature::from_bytes(&lines.next().unwrap().try_into().unwrap());
        (core::array::from_fn(|i| (7 * i + 3) as u8), pk, signature)
    }

    /// `verify` without the target-sum check: the root a signature reaches, and each layer's digit sum.
    fn root_of_any_sum(
        pk: &LeanSphincsPublicKey,
        message: &Message,
        signature: &LeanSphincsSignature,
    ) -> (Digest, Vec<usize>) {
        let pk_seed = &pk.pk_seed;
        let (idx, leaves) = message_digest(pk, &signature.randomizer, message);
        let mut signed = fors_recover(pk_seed, idx, &leaves, &signature.fors);
        let mut sums = Vec::new();
        for (layer, layer_sig) in signature.layers.iter().enumerate() {
            let key = OtsKey::of_index(layer, idx);
            let encoding = encoder(pk_seed, &key, &signed)
                .update(&layer_sig.counter.to_be_bytes())
                .finalize();
            let x = digits(&keccak256::truncate(encoding));
            sums.push(x.iter().map(|&digit| usize::from(digit)).sum());
            let end = |i: usize| {
                chain(
                    pk_seed,
                    &key,
                    i,
                    x[i].into(),
                    CHAIN_LEN - 1 - usize::from(x[i]),
                    layer_sig.wots[i],
                )
            };
            let leaf = wots_leaf_hash(pk_seed, &key, &core::array::from_fn(end));
            signed = tree_fold(pk_seed, &key, leaf, signature.path(layer));
        }
        (signed, sums)
    }

    /// `verify` rejects every case of `known_answer_rejects.hex`, each line a name, then a public key, a message and
    /// a signature in hex. A case is the known answer with one byte changed: in the public key's two values, the
    /// message, the randomizer, a FORS secret and a FORS path node, and each layer's counter, a chain value and a path
    /// node. The `digit_sum` cases are the known answer with one layer's counter the first whose digits sum to one
    /// less or one more than the target, every chain opened at its digit, so the target-sum check alone rejects them.
    ///
    /// The file was generated once from the known answer by this crate's code. `formal/`'s tests read it too.
    #[test]
    fn known_answer_rejects() {
        let (message, pk, signature) = known_answer();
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
                let (root, sums) = root_of_any_sum(&pk, &message, &case_signature);
                assert_eq!((case_pk, *case_message, root), (pk, message, pk.root), "{name}");
                off_sums.push(sums);
            } else {
                assert_eq!(case.iter().zip(&known).filter(|(a, b)| a != b).count(), 1, "{name}");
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
        assert_eq!(off_sums, want.map(Vec::from));
    }
}

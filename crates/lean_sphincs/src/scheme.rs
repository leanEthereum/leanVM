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

/// A [`SecretKey`] with its derived public seed and the key for `PRF_msg`.
/// `PK.seed = Trunc_n(H(tag | SK.seed | 0))` and `SK.prf = H(tag | SK.seed | 1)`.
/// See the leanSPHINCS specification, `sec:parameters`.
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

/// The address of node `j` at height `z` of the tree holding `key`.
fn node_adrs(key: &OtsKey, z: usize, j: usize) -> Adrs {
    key.tree_adrs()
        .with_type(TREE)
        .with_tree_height(z as u32)
        .with_tree_index(j as u32)
}

/// The levels of the tree holding `key`, its leaves first and its root last.
#[cfg(feature = "std")]
fn tree_levels(sk: &ExpandedKey, key: &OtsKey) -> Vec<Vec<Digest>> {
    let height = LAYER_HEIGHTS[key.layer];
    let mut levels = Vec::with_capacity(height + 1);
    levels.push(wots_public_leaves(sk, &OtsKey { leaf: 0, ..*key }, 1 << height));
    for z in 1..=height {
        let pairs = levels[z - 1].as_chunks::<2>().0;
        let base = node_adrs(key, z, 0);
        let inputs = pairs
            .iter()
            .enumerate()
            .map(|(j, &pair)| (base.with_tree_index(j as u32), pair));
        let mut level = vec![[0; N]; pairs.len()];
        th_short_many(&sk.pk_seed, base, inputs, &mut level);
        levels.push(level);
    }
    levels
}

/// Compute the public key, given the secret key.
#[cfg(feature = "std")]
pub fn key_gen(secret_key: &SecretKey) -> LeanSphincsPublicKey {
    LeanSphincsSigningKey::from_seed(secret_key).public_key()
}

/// A leanSPHINCS signing key that retains its top Merkle tree for repeated signing.
///
/// The key's serialized form is the original 32-byte seed.
#[cfg(feature = "std")]
pub struct LeanSphincsSigningKey {
    sk: ExpandedKey,
    pk: LeanSphincsPublicKey,
    top: Vec<Vec<Digest>>,
}

#[cfg(feature = "std")]
impl LeanSphincsSigningKey {
    /// Derive the public key and prepare its top tree from a 32-byte seed.
    pub fn from_seed(seed: &SecretKey) -> Self {
        let sk = ExpandedKey::new(seed);
        let top = tree_levels(&sk, &OtsKey::of_index(LAYERS - 1, 0));
        let pk = LeanSphincsPublicKey {
            pk_seed: sk.pk_seed,
            root: top[LAYER_HEIGHTS[LAYERS - 1]][0],
        };
        Self { sk, pk, top }
    }

    /// Return the 32-byte seed that [`Self::from_seed`] uses to reconstruct this key.
    pub fn to_bytes(&self) -> SecretKey {
        self.sk.sk_seed
    }

    /// The public key corresponding to this signing key.
    pub fn public_key(&self) -> LeanSphincsPublicKey {
        self.pk
    }

    /// Sign deterministically using the prepared top tree.
    ///
    /// Use a key for at most `2^LOG_LIFETIME` distinct messages.
    ///
    /// # Panics
    ///
    /// Panics if a layer exhausts its encoding counters. The probability per layer is below `2^-378193`.
    pub fn sign(&self, message: &Message) -> LeanSphincsSignature {
        let sk = &self.sk;
        let r = prf_msg(&sk.sk_prf, &sk.pk_seed, message);
        let (idx, leaves) = message_digest(&self.pk, &r, message);
        let (mut signed, fors) = fors_open(sk, idx, &leaves);
        let mut layers = [LayerSignature {
            counter: 0,
            wots: [[0; N]; V],
        }; LAYERS];
        let mut paths = [[0; N]; H];
        for (layer, signature) in layers.iter_mut().enumerate() {
            let key = OtsKey::of_index(layer, idx);
            let (counter, wots) = wots_sign(sk, &key, &signed).expect("a codeword within C_max counters");
            *signature = LayerSignature { counter, wots };
            let lower;
            let levels = if layer == LAYERS - 1 {
                &self.top
            } else {
                lower = tree_levels(sk, &key);
                &lower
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
}

/// Sign once from a seed, building the top tree for this signature.
///
/// The deterministic `slh_sign_internal` uses `opt_rand = PK.seed`.
/// See [`LeanSphincsSigningKey::sign`] for the lifetime and failure bounds.
#[cfg(feature = "std")]
pub fn sign(secret_key: &SecretKey, message: &Message) -> LeanSphincsSignature {
    LeanSphincsSigningKey::from_seed(secret_key).sign(message)
}

/// `Tree.fold`: the root a key's leaf and its path reach, showing `visit` the two
/// children of every node on the way up.
pub fn tree_fold(
    pk_seed: &PkSeed,
    key: &OtsKey,
    leaf: Digest,
    path: &[Digest],
    visit: impl FnMut(&[Digest; 2]),
) -> Digest {
    keccak256::path_fold(leaf, key.leaf as usize, path, visit, |z, j, pair| {
        th_digests(pk_seed, &node_adrs(key, z, j), pair)
    })
}

/// verifies a signature for a given message and public key
pub fn verify(pk: &LeanSphincsPublicKey, message: &Message, signature: &LeanSphincsSignature) -> bool {
    let pk_seed = &pk.pk_seed;
    let (idx, leaves) = message_digest(pk, &signature.randomizer, message);
    let mut signed = fors_recover(pk_seed, idx, &leaves, &signature.fors, |_| ());
    for (layer, layer_sig) in signature.layers.iter().enumerate() {
        let key = OtsKey::of_index(layer, idx);
        let Some((_, leaf)) = wots_leaf(pk_seed, &key, &signed, layer_sig.counter, &layer_sig.wots) else {
            return false;
        };
        signed = tree_fold(pk_seed, &key, leaf, signature.path(layer), |_| ());
    }
    signed == pk.root
}

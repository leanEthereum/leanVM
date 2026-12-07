//! The few-time signature: FORS (FIPS 205 §8).
//!
//! The instance of bottom leaf `idx` has `FORS_TREES` trees of height
//! `FORS_HEIGHT`, whose leaves hash secrets derived from `SK.seed`. The message
//! digest picks a leaf in every tree, and the signature reveals its secret and
//! its path. The FORS public key is `T_k` over the trees' roots, which the bottom
//! one-time key signs.

use crate::*;

/// One FORS tree's opening: the picked leaf's secret, and its path from the
/// leaf up.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ForsTreeOpening {
    pub(crate) secret: Digest,
    pub(crate) path: [Digest; FORS_HEIGHT],
}

impl ForsTreeOpening {
    pub fn secret(&self) -> &Digest {
        &self.secret
    }
}

pub(crate) type ForsOpening = [ForsTreeOpening; FORS_TREES];

/// Instance `idx`'s address of type `t`: the bottom key's tree, and its leaf as
/// the key pair.
fn fors_adrs(idx: u64, t: u32) -> Adrs {
    OtsKey::of_index(0, idx).adrs(t)
}

/// Node `j` at height `z` of tree `c`: its tree index counts across the trees.
fn fors_node_adrs(idx: u64, c: usize, z: usize, j: usize) -> Adrs {
    fors_adrs(idx, FORS_TREE)
        .with_tree_height(z as u32)
        .with_tree_index(((c << (FORS_HEIGHT - z)) + j) as u32)
}

/// `fors_skGen`: the `2^a` leaf secrets of tree `c`, SHAKE256 of
/// `PK.seed | ADRSc(0, tree, FORS_PRF, leaf, 0, c 2^a) | SK.seed`, read to `2^a n` bytes.
#[cfg(feature = "std")]
fn fors_secrets(sk: &ExpandedKey, idx: u64, c: usize) -> Vec<Digest> {
    let key = OtsKey::of_index(0, idx);
    let mut out = vec![[0; N]; 1 << FORS_HEIGHT];
    secrets(
        &sk.pk_seed,
        &sk.sk_seed,
        &keccak256::adrs(0, key.tree, ADRS_FORS_PRF, key.leaf, 0, (c as u32) << FORS_HEIGHT),
        &mut out,
    );
    out
}

/// Leaf `s` of tree `c`: `F` of its secret.
fn fors_leaf(pk_seed: &PkSeed, idx: u64, c: usize, s: usize, secret: &Digest) -> Digest {
    th_digest(pk_seed, &fors_node_adrs(idx, c, 0, s), secret)
}

/// Node `j` at height `z` of tree `c`, from its two children.
fn fors_node(pk_seed: &PkSeed, idx: u64, c: usize, z: usize, j: usize, children: &[Digest; 2]) -> Digest {
    th_digests(pk_seed, &fors_node_adrs(idx, c, z, j), children)
}

/// `T_k` over the roots: the FORS public key.
fn fors_key(pk_seed: &PkSeed, idx: u64, roots: &[Digest; FORS_TREES]) -> Digest {
    th_digests(pk_seed, &fors_adrs(idx, FORS_ROOTS), roots)
}

/// `fors_sign` and the public key it opens, each tree being built once: the key
/// of instance `idx`, and its opening at `leaves`.
#[cfg(feature = "std")]
pub(crate) fn fors_open(sk: &ExpandedKey, idx: u64, leaves: &[usize; FORS_TREES]) -> (Digest, ForsOpening) {
    let pk_seed = &sk.pk_seed;
    let trees: Vec<_> = (0..FORS_TREES)
        .map(|c| {
            let secrets = fors_secrets(sk, idx, c);
            let leaf_hashes = secrets
                .iter()
                .enumerate()
                .map(|(s, secret)| fors_leaf(pk_seed, idx, c, s, secret))
                .collect();
            let levels = merkle_levels(leaf_hashes, FORS_HEIGHT, |z, j, pair| {
                fors_node(pk_seed, idx, c, z, j, pair)
            });
            let s = leaves[c];
            let opening = ForsTreeOpening {
                secret: secrets[s],
                path: core::array::from_fn(|z| levels[z][(s >> z) ^ 1]),
            };
            (levels[FORS_HEIGHT][0], opening)
        })
        .collect();
    let roots = core::array::from_fn(|c| trees[c].0);
    (fors_key(pk_seed, idx, &roots), core::array::from_fn(|c| trees[c].1))
}

/// `fors_pkFromSig`: the FORS public key an opening reaches at `leaves`, showing
/// `visit` the two children of every node on the way up.
pub fn fors_recover(
    pk_seed: &PkSeed,
    idx: u64,
    leaves: &[usize; FORS_TREES],
    opening: &ForsOpening,
    mut visit: impl FnMut(&[Digest; 2]),
) -> Digest {
    let roots = core::array::from_fn(|c| {
        let (s, tree) = (leaves[c], &opening[c]);
        let leaf = fors_leaf(pk_seed, idx, c, s, &tree.secret);
        keccak256::path_fold(leaf, s, &tree.path, &mut visit, |z, j, pair| {
            fors_node(pk_seed, idx, c, z, j, pair)
        })
    });
    fors_key(pk_seed, idx, &roots)
}

//! The few-time signature: FORS (FIPS 205 §8).
//!
//! The instance under bottom key `K` (layer 0, its tree and leaf) has `FORS_TREES` trees of height `FORS_HEIGHT`,
//! whose leaves hash secrets derived from `SK.seed`. The message digest picks a leaf in every tree, and the signature
//! reveals its secret and its path. The FORS public key is `T_k` over the trees' roots, which `K` signs.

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

    /// The authentication path, from the leaf up.
    pub fn path(&self) -> &[Digest; FORS_HEIGHT] {
        &self.path
    }
}

pub(crate) type ForsOpening = [ForsTreeOpening; FORS_TREES];

/// The address of node `i` at height `z` of tree `c`, height 0 the leaves:
/// `ADRSc(0, tree, FORS_TREE, leaf, z, c 2^(a - z) + i)`.
pub fn fors_adrs(key: &OtsKey, c: usize, z: usize, i: u32) -> Adrs {
    debug_assert!(key.layer == 0 && z <= FORS_HEIGHT && i < 1 << (FORS_HEIGHT - z));
    key.adrs(ADRS_FORS_TREE, z as u32, ((c as u32) << (FORS_HEIGHT - z)) | i)
}

/// `fors_skGen`: the `2^a` leaf secrets of tree `c`, SHAKE256 of `P | ADRSc(0, tree, FORS_PRF, leaf, 0, c 2^a) |
/// SK.seed`, read to `2^a n` bytes.
#[cfg(feature = "std")]
fn fors_secrets(sk: &ExpandedKey, key: &OtsKey, c: usize) -> Vec<Digest> {
    let mut out = vec![[0; N]; 1 << FORS_HEIGHT];
    secrets(
        &sk.pk_seed,
        &sk.sk_seed,
        &key.adrs(ADRS_FORS_PRF, 0, (c as u32) << FORS_HEIGHT),
        &mut out,
    );
    out
}

/// Leaf `i` of tree `c`: `Th` of its secret.
pub fn fors_leaf(pk_seed: &PkSeed, key: &OtsKey, c: usize, i: u32, secret: &Digest) -> Digest {
    th(pk_seed, &fors_adrs(key, c, 0, i), secret)
}

/// Node `i` at height `z` of tree `c`, from its two children.
pub fn fors_node(pk_seed: &PkSeed, key: &OtsKey, c: usize, z: usize, i: u32, children: &[Digest; 2]) -> Digest {
    th_digests(pk_seed, &fors_adrs(key, c, z, i), children)
}

/// The FORS public key: `Th(P, ADRSc(0, tree, FORS_ROOTS, leaf), r_0 | ... | r_{k-1})`.
pub fn fors_pk(pk_seed: &PkSeed, key: &OtsKey, roots: &[Digest; FORS_TREES]) -> Digest {
    th_digests(pk_seed, &key.adrs(ADRS_FORS_ROOTS, 0, 0), roots)
}

/// `fors_sign` and the public key it opens, each tree being built once: the key of the instance under `key`, and its
/// opening at `leaves`. Each tree in turn: its secrets, its leaves, its levels; then the FORS key.
#[cfg(feature = "std")]
pub fn fors_open(sk: &ExpandedKey, key: &OtsKey, leaves: &[usize; FORS_TREES]) -> (Digest, ForsOpening) {
    let pk_seed = &sk.pk_seed;
    let trees: Vec<_> = (0..FORS_TREES)
        .map(|c| {
            let secrets = fors_secrets(sk, key, c);
            let at = secrets.iter().enumerate();
            let leaf_hashes = th_many(
                pk_seed,
                N,
                at.map(|(i, secret)| (fors_adrs(key, c, 0, i as u32), &secret[..])),
            );
            let levels = merkle_levels(pk_seed, leaf_hashes, FORS_HEIGHT, |z, i| fors_adrs(key, c, z, i));
            let s = leaves[c];
            let opening = ForsTreeOpening {
                secret: secrets[s],
                path: core::array::from_fn(|z| levels[z][(s >> z) ^ 1]),
            };
            (levels[FORS_HEIGHT][0], opening)
        })
        .collect();
    let roots = core::array::from_fn(|c| trees[c].0);
    (fors_pk(pk_seed, key, &roots), core::array::from_fn(|c| trees[c].1))
}

/// `fors_pkFromSig`: the FORS public key an opening reaches at `leaves`.
pub fn fors_recover(pk_seed: &PkSeed, key: &OtsKey, leaves: &[usize; FORS_TREES], opening: &ForsOpening) -> Digest {
    let roots = core::array::from_fn(|c| {
        let (s, tree) = (leaves[c], &opening[c]);
        let leaf = fors_leaf(pk_seed, key, c, s as u32, &tree.secret);
        keccak256::path_fold(leaf, s, &tree.path, |z, i, pair| {
            fors_node(pk_seed, key, c, z, i as u32, pair)
        })
    });
    fors_pk(pk_seed, key, &roots)
}

/// The roots of the trees an opening reaches at `leaves`, which [`fors_recover`] hashes to the FORS public key.
#[cfg(feature = "std")]
pub fn fors_roots(
    pk_seed: &PkSeed,
    key: &OtsKey,
    leaves: &[usize; FORS_TREES],
    opening: &ForsOpening,
) -> [Digest; FORS_TREES] {
    core::array::from_fn(|c| {
        let (s, tree) = (leaves[c], &opening[c]);
        let leaf = fors_leaf(pk_seed, key, c, s as u32, &tree.secret);
        keccak256::path_fold(leaf, s, &tree.path, |z, i, pair| {
            fors_node(pk_seed, key, c, z, i as u32, pair)
        })
    })
}

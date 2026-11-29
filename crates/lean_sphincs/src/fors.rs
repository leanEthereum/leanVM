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

/// Node `j` at height `z`, numbered across all the trees.
fn fors_node_adrs(idx: u64, z: usize, j: usize) -> Adrs {
    fors_adrs(idx, FORS_TREE)
        .with_tree_height(z as u32)
        .with_tree_index(j as u32)
}

/// Leaf `s` of tree `c`: `F` of its secret.
fn fors_leaf(pk_seed: &PkSeed, idx: u64, c: usize, s: usize, secret: &Digest) -> Digest {
    th(pk_seed, &fors_node_adrs(idx, 0, (c << FORS_HEIGHT) + s), secret)
}

/// Node `j` at height `z` of tree `c`, from its two children.
fn fors_node(pk_seed: &PkSeed, idx: u64, c: usize, z: usize, j: usize, children: &[Digest; 2]) -> Digest {
    th_digests(pk_seed, &fors_node_adrs(idx, z, (c << (FORS_HEIGHT - z)) + j), children)
}

/// `T_k` over the roots: the FORS public key.
fn fors_key(pk_seed: &PkSeed, idx: u64, roots: &[Digest; FORS_TREES]) -> Digest {
    th_digests(pk_seed, &fors_adrs(idx, FORS_ROOTS), roots)
}

/// Build the FORS public key and its opening at `leaves` (leanSPHINCS specification, `sec:fts`).
///
/// Build all trees one level at a time to fill batches even near the roots.
#[cfg(feature = "std")]
pub(crate) fn fors_open(sk: &ExpandedKey, idx: u64, leaves: &[usize; FORS_TREES]) -> (Digest, ForsOpening) {
    const WIDTH: usize = 1 << FORS_HEIGHT;
    let pk_seed = &sk.pk_seed;
    let mut secrets = vec![[0; N]; FORS_TREES * WIDTH];
    let seed: [Digest; 2] = *sk.sk_seed.as_chunks::<N>().0.as_array().unwrap();
    let base = fors_adrs(idx, FORS_PRF);
    let inputs = (0..secrets.len()).map(|j| (base.with_tree_index(j as u32), seed));
    th_short_many(pk_seed, base, inputs, &mut secrets);
    let mut opening: ForsOpening = core::array::from_fn(|c| ForsTreeOpening {
        secret: secrets[c * WIDTH + leaves[c]],
        path: [[0; N]; FORS_HEIGHT],
    });

    let mut level = vec![[0; N]; secrets.len()];
    let base = fors_node_adrs(idx, 0, 0);
    let inputs = secrets
        .iter()
        .enumerate()
        .map(|(j, &secret)| (base.with_tree_index(j as u32), [secret]));
    th_short_many(pk_seed, base, inputs, &mut level);
    drop(secrets);

    let mut parents = vec![[0; N]; level.len() / 2];
    for z in 0..FORS_HEIGHT {
        // At height z, tree c occupies the run starting at c * width.
        let width = WIDTH >> z;
        for (c, tree) in opening.iter_mut().enumerate() {
            tree.path[z] = level[c * width + ((leaves[c] >> z) ^ 1)];
        }
        let base = fors_node_adrs(idx, z + 1, 0);
        let pairs = level.as_chunks::<2>().0.iter().enumerate();
        let inputs = pairs.map(|(j, &pair)| (base.with_tree_index(j as u32), pair));
        parents.truncate(level.len() / 2);
        th_short_many(pk_seed, base, inputs, &mut parents);
        core::mem::swap(&mut level, &mut parents);
    }
    (fors_key(pk_seed, idx, level.as_slice().try_into().unwrap()), opening)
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

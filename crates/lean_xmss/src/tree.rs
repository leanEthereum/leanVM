//! The Merkle tree over the `2^32` one-time keys. A pruned key has a range of its leaves:
//! node `j` of a level is real when a leaf of the range is under it, the hash of its two
//! children, and otherwise a random surrogate node, derived from the seed in place of its subtree.

#[cfg(feature = "std")]
use core::ops::RangeInclusive;

use crate::*;

/// The lowest level a [`Tree`] stores, whose nodes each have `2^10` leaves under them.
pub(crate) const CACHED_LEVEL: usize = 10;

/// The Merkle node at height `level` and index `j`: `Th(P, ADRSc(TREE, 0, level, j), left | right)`.
pub fn node(pp: &PublicParam, level: usize, j: u32, children: &[Digest; 2]) -> Digest {
    th_digests(pp, &node_adrs(level, j), children)
}

/// The address of node `j` at `level`.
pub fn node_adrs(level: usize, j: u32) -> Adrs {
    adrs(ADRS_TREE, 0, level as u32, j)
}

/// The root that `leaf`, at leaf index `e`, and its `path` reach.
pub(crate) fn tree_fold(pp: &PublicParam, e: LeafIndex, leaf: Digest, path: &[Digest]) -> Digest {
    keccak256::path_fold(leaf, e as usize, path, |level, j, children| {
        node(pp, level, j as u32, children)
    })
}
// `e as usize` keeps every bit of a leaf index.
const _: () = assert!(usize::BITS >= LeafIndex::BITS);

/// The index of the node of `level` above `leaf`.
pub(crate) fn above(leaf: LeafIndex, level: usize) -> u32 {
    (u64::from(leaf) >> level) as u32
}

/// Node `j` of `level`: of `nodes`, the level's real nodes, the first above leaf `first`, or a surrogate.
#[cfg(feature = "std")]
fn node_or_surrogate(
    pp: &PublicParam,
    seed: &SecretKey,
    nodes: &[Digest],
    first: LeafIndex,
    level: usize,
    j: u32,
) -> Digest {
    let real = j.checked_sub(above(first, level)).and_then(|k| nodes.get(k as usize));
    real.copied().unwrap_or_else(|| surrogate(pp, seed, level, j))
}

/// The surrogate node `j` of `level`: the first `n` bytes of SHAKE256 of `P | ADRSc(SURROGATE, 0, level, j) | S`.
#[cfg(feature = "std")]
fn surrogate(pp: &PublicParam, seed: &SecretKey, level: usize, j: u32) -> Digest {
    let mut out = [[0; N]];
    secrets(pp, seed, &adrs(ADRS_SURROGATE, 0, level as u32, j), &mut out);
    out[0]
}

/// The real nodes of levels `from..=to` above `leaves`, over `base`, those of level `from`.
#[cfg(feature = "std")]
fn levels(
    pp: &PublicParam,
    seed: &SecretKey,
    leaves: &RangeInclusive<LeafIndex>,
    from: usize,
    to: usize,
    base: Vec<Digest>,
) -> Vec<Vec<Digest>> {
    let (first, last) = (*leaves.start(), *leaves.end());
    let mut levels = vec![base];
    for level in from + 1..=to {
        let below = levels.last().unwrap();
        let child = |c| node_or_surrogate(pp, seed, below, first, level - 1, c);
        // As `node` computes them, one batch per level.
        let nodes =
            (above(first, level)..=above(last, level)).map(|j| (node_adrs(level, j), [child(2 * j), child(2 * j + 1)]));
        levels.push(th_many(pp, Vec::from_iter(nodes).into_iter()));
    }
    levels
}

/// The leaves of `leaves` under the node of [`CACHED_LEVEL`] above `leaf`.
#[cfg(feature = "std")]
pub(crate) fn subtree_leaves(leaves: &RangeInclusive<LeafIndex>, leaf: LeafIndex) -> RangeInclusive<LeafIndex> {
    let mask = (1 << CACHED_LEVEL) - 1;
    (leaf & !mask).max(*leaves.start())..=(leaf | mask).min(*leaves.end())
}

/// Levels `0..=CACHED_LEVEL` above `leaves`, which are under one node of [`CACHED_LEVEL`].
#[cfg(feature = "std")]
pub(crate) fn subtree(pp: &PublicParam, seed: &SecretKey, leaves: &RangeInclusive<LeafIndex>) -> Vec<Vec<Digest>> {
    let base = wots_public_leaves(pp, seed, *leaves.start(), leaves.clone().count());
    levels(pp, seed, leaves, 0, CACHED_LEVEL, base)
}

/// A key's tree over `leaves`, every leaf unless the key is pruned: its real nodes from
/// [`CACHED_LEVEL`] up, level `CACHED_LEVEL + k` at `upper[k]`.
#[cfg(feature = "std")]
pub(crate) struct Tree {
    pub(crate) leaves: RangeInclusive<LeafIndex>,
    upper: Vec<Vec<Digest>>,
}

#[cfg(feature = "std")]
impl Tree {
    pub(crate) fn build(pp: &PublicParam, seed: &SecretKey, leaves: RangeInclusive<LeafIndex>) -> Self {
        let cached = (above(*leaves.start(), CACHED_LEVEL)..=above(*leaves.end(), CACHED_LEVEL))
            .map(|j| subtree(pp, seed, &subtree_leaves(&leaves, j << CACHED_LEVEL))[CACHED_LEVEL][0])
            .collect();
        Self::over(pp, seed, leaves, cached)
    }

    /// The tree over `cached`, its nodes at [`CACHED_LEVEL`].
    fn over(pp: &PublicParam, seed: &SecretKey, leaves: RangeInclusive<LeafIndex>, cached: Vec<Digest>) -> Self {
        let upper = levels(pp, seed, &leaves, CACHED_LEVEL, LOG_LIFETIME, cached);
        Self { leaves, upper }
    }

    /// The tree over the bytes of [`Self::cached`], if they are as many nodes as `leaves`, not empty, has.
    pub(crate) fn load(
        pp: &PublicParam,
        seed: &SecretKey,
        leaves: RangeInclusive<LeafIndex>,
        cached: &[u8],
    ) -> Option<Self> {
        let (cached, []) = cached.as_chunks::<N>() else {
            return None;
        };
        let nodes = (above(*leaves.end(), CACHED_LEVEL) - above(*leaves.start(), CACHED_LEVEL)) as usize + 1;
        (cached.len() == nodes).then(|| Self::over(pp, seed, leaves, cached.to_vec()))
    }

    /// The nodes at [`CACHED_LEVEL`].
    pub(crate) fn cached(&self) -> &[Digest] {
        &self.upper[0]
    }

    pub(crate) fn root(&self) -> Digest {
        self.upper[LOG_LIFETIME - CACHED_LEVEL][0]
    }

    /// The path of `leaf`, a leaf of the tree.
    pub(crate) fn path(&self, pp: &PublicParam, seed: &SecretKey, leaf: LeafIndex) -> [Digest; LOG_LIFETIME] {
        let under = subtree_leaves(&self.leaves, leaf);
        let lower = subtree(pp, seed, &under);
        core::array::from_fn(|level| {
            let (nodes, first) = match level.checked_sub(CACHED_LEVEL) {
                None => (&lower[level], *under.start()),
                Some(k) => (&self.upper[k], *self.leaves.start()),
            };
            node_or_surrogate(pp, seed, nodes, first, level, above(leaf, level) ^ 1)
        })
    }
}

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::*;

    /// Node `j` of `level` by the rule alone: real when a leaf of `leaves` is under it.
    fn by_the_rule(
        pp: &PublicParam,
        seed: &SecretKey,
        leaves: &RangeInclusive<LeafIndex>,
        level: usize,
        j: u32,
    ) -> Digest {
        if !(above(*leaves.start(), level)..=above(*leaves.end(), level)).contains(&j) {
            node_or_surrogate(pp, seed, &[], 0, level, j)
        } else if level == 0 {
            crate::wots::tests::one_key_leaf(pp, seed, j)
        } else {
            let child = |c| by_the_rule(pp, seed, leaves, level - 1, c);
            node(pp, level, j, &[child(2 * j), child(2 * j + 1)])
        }
    }

    /// A pruned key's root is the rule's: for one leaf, for ranges that end inside subtrees and span one, two or
    /// three of them, and at both ends of the tree.
    #[test]
    fn root_follows_the_rule() {
        let seed = [5; 32];
        for leaves in [
            7..=7,
            0..=2,
            1020..=1030,
            0x1_03f0..=0x1_0810,
            u32::MAX - 300..=u32::MAX,
        ] {
            let (pp, _) = key_values(&seed, &leaves);
            let root = Tree::build(&pp, &seed, leaves.clone()).root();
            assert_eq!(root, by_the_rule(&pp, &seed, &leaves, LOG_LIFETIME, 0), "{leaves:?}");
        }
    }
}

//! Merkle hashing, and a query's whole path.

use crate::field::K;
use crate::hash::{Digest, keccak_hash};

pub fn hash_pair(left: &[u8], right: &[u8]) -> Digest {
    let mut pair = [0u8; 64];
    pair[..32].copy_from_slice(left);
    pair[32..].copy_from_slice(right);
    keccak_hash(&pair)
}

pub(crate) fn hash_leaf(image: &[K]) -> Digest {
    keccak_hash(&image.iter().flat_map(|word| word.to_bytes()).collect::<Vec<u8>>())
}

/// One query's whole path, as a walk of an opening rebuilds it ([`crate::Read`]), in a tree of digests `D`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MerklePath<D = [u8; 32]> {
    pub leaf_index: u64,
    /// The whole leaf image, its zero prefix included.
    pub leaf: Vec<K>,
    /// Bottom level first.
    pub siblings: Vec<D>,
}

/// The nodes of one level of a tree, by index, ascending.
pub(crate) type Nodes<T> = Vec<(u64, T)>;

/// What [`crate::Transcript::open_merkle`] read of an opening and checked.
#[derive(Debug)]
pub struct Opening<D> {
    /// The distinct positions, ascending, and their leaves.
    pub(crate) leaves: Nodes<Vec<K>>,
    /// Bottom level first, every node the paths climb through and its sibling.
    pub(crate) levels: Vec<Nodes<D>>,
}

fn find<T>(nodes: &[(u64, T)], index: u64) -> &T {
    &nodes[nodes.binary_search_by_key(&index, |node| node.0).unwrap()].1
}

impl<D: Copy> Opening<D> {
    /// The leaf of each query, each of which must be one of those the opening was read at.
    pub fn rows(&self, queries: &[u64]) -> Vec<Vec<K>> {
        queries.iter().map(|&query| find(&self.leaves, query).clone()).collect()
    }

    /// The path of each query, each of which must be one of those the opening was read at.
    pub fn paths(&self, queries: &[u64]) -> Vec<MerklePath<D>> {
        let path = |&query: &u64| MerklePath {
            leaf_index: query,
            leaf: find(&self.leaves, query).clone(),
            siblings: (self.levels.iter().enumerate())
                .map(|(level, nodes)| *find(nodes, query >> level ^ 1))
                .collect(),
        };
        queries.iter().map(path).collect()
    }
}

// CREDIT: https://github.com/succinctlabs/flock (flock-core), MIT OR Apache-2.0.
//! Binary Merkle tree, with Keccak-256 unless another hash is given: the committer's half. What a proof carries lives
//! in [`fiat_shamir::merkle`].

use fiat_shamir::merkle::Hash;
use primitives::field::F64;
use primitives::hash::{OUT_LEN, RATE, STATE_LANES, hash_many, hash_many_from_state, zero_prefix_state};

/// Nodes a task hashes at a time.
const CHUNK: usize = 1 << 10;

/// Hashes rows into leaf digests, a leaf being `zeros(leaf_words - row_words) ‖ row`.
///
/// The leaves' whole blocks of leading zeros are one sponge state, absorbed once for every leaf.
pub(crate) struct LeafHasher {
    state: [u64; STATE_LANES],
    row_bytes: usize,
    /// The bytes each leaf hashes past the shared prefix: its row, behind the zeros left over.
    image: usize,
}

impl LeafHasher {
    pub(crate) fn new(row_words: usize, leaf_words: usize) -> Self {
        assert!(0 < row_words && row_words <= leaf_words, "a leaf holds its row");
        let (row_bytes, leaf_bytes) = (8 * row_words, 8 * leaf_words);
        let zero_blocks = (leaf_bytes - row_bytes) / RATE;
        Self {
            state: zero_prefix_state(zero_blocks),
            row_bytes,
            image: leaf_bytes - zero_blocks * RATE,
        }
    }

    /// The leaf digests of `rows`, one per row, into `out`.
    pub(crate) fn hash(&self, rows: &[F64], out: &mut [Hash]) {
        let (row_bytes, image) = (self.row_bytes, self.image);
        let rows: &[u8] = primitives::cast_slice(rows);
        assert_eq!(rows.len(), out.len() * row_bytes);
        let mut images = vec![0u8; out.len() * image];
        for (slot, row) in images.chunks_exact_mut(image).zip(rows.chunks_exact(row_bytes)) {
            slot[image - row_bytes..].copy_from_slice(row);
        }
        hash_many_from_state(&images, image, &self.state, out.as_flattened_mut());
    }
}

/// A Merkle tree with every level kept, the leaf digests first and the root last. Its nodes are `N` bytes.
pub struct MerkleTree<const N: usize = OUT_LEN> {
    levels: Vec<Vec<[u8; N]>>,
}

impl MerkleTree {
    /// The tree of Keccak-256 over its leaf digests.
    pub fn from_leaves(leaves: Vec<Hash>) -> Self {
        Self::from_leaves_with(leaves, hash_many)
    }
}

impl<const N: usize> MerkleTree<N> {
    /// The tree over its leaf digests, a node the hash of its two children: `hash_many(data, len, out)` writes to `out`
    /// the `N`-byte hash of each `len`-byte input of `data`.
    pub fn from_leaves_with(leaves: Vec<[u8; N]>, hash_many: impl Fn(&[u8], usize, &mut [u8]) + Sync) -> Self {
        assert!(leaves.len().is_power_of_two());
        let mut levels = vec![leaves];
        while let Some(children) = levels.last().filter(|level| level.len() > 1) {
            let mut parents = vec![[0u8; N]; children.len() / 2];
            parallel::chunks_mut(&mut parents, CHUNK, |i, out| {
                let children = &children[2 * i * CHUNK..][..2 * out.len()];
                hash_many(children.as_flattened(), 2 * N, out.as_flattened_mut());
            });
            levels.push(parents);
        }
        Self { levels }
    }

    pub fn root(&self) -> [u8; N] {
        self.levels[self.levels.len() - 1][0]
    }

    /// The opening of `positions`, with `row(q)` the row at `q`.
    pub fn open<'a>(&self, positions: &[usize], row: impl Fn(usize) -> &'a [F64]) -> Vec<u8> {
        let node = |level: usize, i: usize| self.levels[level][i];
        let row = |q| row(q).iter().map(|word| word.0);
        fiat_shamir::merkle::open(self.levels[0].len(), positions, node, row)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use primitives::hash::{hash, hash_pair};

    /// Every level agrees with the tree hashed one leaf and one pair at a time, whether the leaf's
    /// zeros fill whole blocks, a block and a part, or less than a block.
    #[test]
    fn tree_matches_the_sequential_reference() {
        for (num_leaves, row_words, leaf_words) in [
            (1usize, 4usize, 4usize),
            (8, 64, 64),
            (2048, 37, 64),
            (256, 30, 64),
            (64, 1, 64),
            (32, 5, 8),
            (16, 3, 5),
            (1 << 12, 6, 6),
        ] {
            let rows: Vec<F64> = (0..row_words * num_leaves)
                .map(|i| F64(i.wrapping_mul(0x9E37_79B9_7F4A_7C15) as u64 | 1))
                .collect();
            let row = |q: usize| &rows[q * row_words..][..row_words];
            let mut level: Vec<Hash> = (0..num_leaves)
                .map(|q| {
                    let mut image = vec![0u8; 8 * (leaf_words - row_words)];
                    image.extend_from_slice(primitives::cast_slice(row(q)));
                    hash(&image)
                })
                .collect();
            let mut leaves = vec![[0u8; OUT_LEN]; num_leaves];
            LeafHasher::new(row_words, leaf_words).hash(&rows, &mut leaves);
            let tree = MerkleTree::from_leaves(leaves);
            let context = format!("num_leaves={num_leaves} row_words={row_words} leaf_words={leaf_words}");
            assert_eq!(tree.levels.len(), num_leaves.ilog2() as usize + 1, "{context}");
            for got in &tree.levels {
                assert_eq!(*got, level, "{context}");
                level = level.as_chunks::<2>().0.iter().map(|[a, b]| hash_pair(a, b)).collect();
            }
        }
    }
}

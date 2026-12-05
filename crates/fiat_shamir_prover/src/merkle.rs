// CREDIT: https://github.com/succinctlabs/flock (flock-core), MIT OR Apache-2.0.
//! Digest encoding and the Merkle openings a proof carries, prover side.

use crate::Scalar;
pub use keccak256::Hash;
use verifier::Digest;

/// A digest as the two scalars it travels in, its halves ([`Digest::halves`]) in the prover's field.
pub fn hash_to_scalars<F: Scalar>(hash: &Hash) -> [F; 2] {
    let (low, high) = Digest(*hash).halves();
    [low, high].map(|half| F::from_limbs([half.c0, half.c1]))
}

/// Hash one leaf given as its words, little-endian on any host.
pub fn hash_words(words: impl IntoIterator<Item = u64>) -> Hash {
    keccak256::hash(&words.into_iter().flat_map(u64::to_le_bytes).collect::<Vec<u8>>())
}

pub use keccak256::hash_pair;

/// The opening of `positions` in a tree of `num_leaves` leaves, as `verifier`'s transcript reads it. `node(level, i)` is
/// node `i` of `level`, leaves at level 0.
pub fn open<R: IntoIterator<Item = u64>>(
    num_leaves: usize,
    positions: &[usize],
    node: impl Fn(usize, usize) -> Hash,
    row: impl Fn(usize) -> R,
) -> Vec<u8> {
    assert!(num_leaves.is_power_of_two());
    let height = num_leaves.trailing_zeros() as usize;
    let mut nodes = positions.to_vec();
    nodes.sort_unstable();
    nodes.dedup();
    let mut opening: Vec<u8> = nodes.iter().flat_map(|&q| row(q)).flat_map(u64::to_le_bytes).collect();
    for level in 0..height {
        for &i in &nodes {
            if nodes.binary_search(&(i ^ 1)).is_err() {
                opening.extend(node(level, i ^ 1));
            }
        }
        nodes.dedup_by_key(|i| *i >> 1);
        nodes.iter_mut().for_each(|i| *i >>= 1);
    }
    opening
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;

    /// Every query set of a tree of up to 16 leaves, out of order and with a duplicate, opens to the rows of its
    /// distinct positions, then level by level the siblings of the known nodes that are not known themselves.
    #[test]
    fn open_gives_the_rows_then_the_unknown_siblings() {
        let node = |level: usize, i: usize| [(16 * level + i) as u8; 32];
        let row = |q: usize| [q as u64, 3 * q as u64 + 1];
        for height in 0..=4 {
            let num_leaves = 1usize << height;
            for set in 1u32..1 << num_leaves {
                let mut known: BTreeSet<usize> = (0..num_leaves).filter(|q| set >> q & 1 == 1).collect();
                let mut positions: Vec<usize> = known.iter().rev().copied().collect();
                positions.push(positions[0]);
                let mut want: Vec<u8> = known.iter().flat_map(|&q| row(q)).flat_map(u64::to_le_bytes).collect();
                for level in 0..height {
                    for &i in known.iter().filter(|&&i| !known.contains(&(i ^ 1))) {
                        want.extend(node(level, i ^ 1));
                    }
                    known = known.iter().map(|i| i >> 1).collect();
                }
                assert_eq!(
                    open(num_leaves, &positions, node, row),
                    want,
                    "{positions:?} of {num_leaves}"
                );
            }
        }
    }
}

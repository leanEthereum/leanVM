use keccak256::shake256_320_hash_many;

use crate::encode::encode_rows;
use crate::{Blob, CELL_SYMBOLS, CELLS_PER_ROW, CODEWORD_SYMBOLS, Codeword, DA_MAX_ROWS, DIGEST_BYTES, Digest, Symbol};

/// Nodes in one blob's flat Merkle tree.
const BLOB_MERKLE_NODES: usize = 2 * CELLS_PER_ROW - 1;

/// Length of a Merkle path to authenticate a cell.
pub const MERKLE_PATH_LEN: usize = (CELLS_PER_ROW.ilog2() + DA_MAX_ROWS.ilog2()) as usize;

/// The encoded blobs and their Merkle trees: what a builder keeps to answer samples and to
/// aggregate the blobs with leanVM.
pub struct BlobMatrix {
    /// One codeword per blob, end to end; the zero padding rows are not stored.
    codewords: Vec<Symbol>,
    /// Each blob's flat Merkle tree: its cell digests, then each level, its root last.
    blob_merkle_nodes: Vec<Digest>,
    /// The flat Merkle tree over the blob roots, padded to [`DA_MAX_ROWS`], its root last.
    root_merkle_nodes: Vec<Digest>,
}

impl BlobMatrix {
    /// Encode the blobs and commit to them.
    ///
    /// # Errors
    ///
    /// If there are not 1 to [`DA_MAX_ROWS`] blobs.
    pub fn build(blobs: &[Blob]) -> Result<Self, BlobCountError> {
        let _span = tracing::info_span!("Commit").entered();
        if !(1..=DA_MAX_ROWS).contains(&blobs.len()) {
            return Err(BlobCountError { blobs: blobs.len() });
        }
        let codewords = tracing::info_span!("Encoding").in_scope(|| encode_rows(blobs));
        let blob_merkle_nodes = blob_merkle_nodes(codewords.as_chunks().0);
        let mut blob_roots: Vec<Digest> = blob_merkle_nodes
            .as_chunks::<BLOB_MERKLE_NODES>()
            .0
            .iter()
            .map(|tree| tree[BLOB_MERKLE_NODES - 1])
            .collect();
        blob_roots.resize(DA_MAX_ROWS, root_of_padding_blob());
        let root_merkle_nodes = merkle_nodes_from_leaves(blob_roots);
        Ok(Self {
            codewords,
            blob_merkle_nodes,
            root_merkle_nodes,
        })
    }

    /// The number of blobs, without padding.
    pub fn n_blobs(&self) -> usize {
        self.codewords.len() / CODEWORD_SYMBOLS
    }

    /// Blob `blob_idx`, encoded (`None` out of range). The encoding is systematic: the first
    /// `BLOB_SYMBOLS` symbols are the blob, and any `BLOB_SYMBOLS` of them recover it.
    pub fn row(&self, blob_idx: usize) -> Option<&Codeword> {
        self.codewords.as_chunks().0.get(blob_idx)
    }

    /// Cell `col_idx` of every blob (`None` out of range).
    pub fn column(&self, col_idx: usize) -> Option<impl Iterator<Item = &[Symbol; CELL_SYMBOLS]>> {
        (col_idx < CELLS_PER_ROW).then(|| (0..self.n_blobs()).filter_map(move |blob_idx| self.cell(blob_idx, col_idx)))
    }

    /// Cell `col_idx` of blob `blob_idx` (`None` out of range).
    pub fn cell(&self, blob_idx: usize, col_idx: usize) -> Option<&[Symbol; CELL_SYMBOLS]> {
        self.row(blob_idx)?.as_chunks().0.get(col_idx)
    }

    /// The commitment: the root of the tree over the blob roots, hashed with the blob count.
    pub fn commitment(&self) -> Digest {
        mix_in_count(&self.root_merkle_nodes[2 * DA_MAX_ROWS - 2], self.n_blobs())
    }

    /// The Merkle path of cell `col_idx` of blob `blob_idx`, which [`verify_cell`] checks (`None` out
    /// of range).
    pub fn merkle_path_for_cell(&self, blob_idx: usize, col_idx: usize) -> Option<[Digest; MERKLE_PATH_LEN]> {
        (blob_idx < self.n_blobs() && col_idx < CELLS_PER_ROW).then(|| {
            let blob_nodes = &self.blob_merkle_nodes.as_chunks::<BLOB_MERKLE_NODES>().0[blob_idx];
            let mut path = siblings(blob_nodes, col_idx).chain(siblings(&self.root_merkle_nodes, blob_idx));
            std::array::from_fn(|_| path.next().expect("a path has MERKLE_PATH_LEN siblings"))
        })
    }
}

/// The siblings of `leaf` in a flat tree, from the leaves up.
fn siblings(tree: &[Digest], mut leaf: usize) -> impl Iterator<Item = Digest> {
    let (mut base, mut width) = (0, tree.len().div_ceil(2));
    std::iter::from_fn(move || {
        (width > 1).then(|| {
            let sibling = tree[base + (leaf ^ 1)];
            (base, width, leaf) = (base + width, width / 2, leaf / 2);
            sibling
        })
    })
}

/// Whether `path` proves `cell` is cell `col_idx` of blob `blob_idx` under the commitment `root` to `n_blobs` blobs.
pub fn verify_cell(
    root: &Digest,
    n_blobs: usize,
    blob_idx: usize,
    col_idx: usize,
    cell: &[Symbol; CELL_SYMBOLS],
    path: &[Digest; MERKLE_PATH_LEN],
) -> bool {
    if n_blobs > DA_MAX_ROWS || blob_idx >= n_blobs || col_idx >= CELLS_PER_ROW {
        return false;
    }
    let mut position = CELLS_PER_ROW * blob_idx + col_idx;
    let mut node = hash(&[&as_bytes(cell)]);
    for sibling in path {
        node = if position.is_multiple_of(2) {
            hash_pair(&node, sibling)
        } else {
            hash_pair(sibling, &node)
        };
        position /= 2;
    }
    mix_in_count(&node, n_blobs) == *root
}

/// `H(tree_root ‖ n_blobs)`, the count a 32-byte little-endian word.
fn mix_in_count(tree_root: &Digest, n_blobs: usize) -> Digest {
    let mut count = [0; 32];
    count[0] = n_blobs as u8;
    hash(&[tree_root, &count[..]])
}

/// SHAKE256-320 of `parts` concatenated.
fn hash(parts: &[&[u8]]) -> Digest {
    let data = parts.concat();
    let mut digest = [[0; DIGEST_BYTES]];
    hash_many(&data, data.len(), &mut digest);
    digest[0]
}

/// A tree's node over its children: `H(left ‖ right)`.
fn hash_pair(left: &Digest, right: &Digest) -> Digest {
    hash(&[left, right])
}

/// [`hash`] of each `len`-byte input of `data`, into `out`.
fn hash_many(data: &[u8], len: usize, out: &mut [Digest]) {
    shake256_320_hash_many(data, len, out.as_flattened_mut());
}

/// The number of blobs is not 1 to [`DA_MAX_ROWS`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BlobCountError {
    /// The number of blobs given.
    pub blobs: usize,
}

impl std::fmt::Display for BlobCountError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{} blobs: expected 1 to {DA_MAX_ROWS}", self.blobs)
    }
}

impl std::error::Error for BlobCountError {}

/// The root of a padding blob, the zero codeword.
pub fn root_of_padding_blob() -> Digest {
    blob_merkle_nodes(&[[0; CODEWORD_SYMBOLS]])[BLOB_MERKLE_NODES - 1]
}

/// Each blob's flat Merkle tree, its leaves the cell digests.
fn blob_merkle_nodes(codewords: &[Codeword]) -> Vec<Digest> {
    let _span = tracing::info_span!("Hashing blobs").entered();
    let mut trees = vec![[0; DIGEST_BYTES]; codewords.len() * BLOB_MERKLE_NODES];
    for (codeword, tree) in codewords.iter().zip(trees.chunks_mut(BLOB_MERKLE_NODES)) {
        hash_many(
            &as_bytes(codeword),
            CELL_SYMBOLS * size_of::<Symbol>(),
            &mut tree[..CELLS_PER_ROW],
        );
        fill_levels(tree);
    }
    trees
}

/// The flat Merkle tree over `leaves`.
fn merkle_nodes_from_leaves(mut leaves: Vec<Digest>) -> Vec<Digest> {
    let n = leaves.len();
    assert!(n.is_power_of_two(), "leaf count must be a power of two");
    leaves.resize(2 * n - 1, [0; DIGEST_BYTES]);
    fill_levels(&mut leaves);
    leaves
}

/// Fills each level of a flat tree from its leaves, the first half, up to its root, last. Unlike a commitment's tree,
/// the leaves are digests already and are not hashed again.
fn fill_levels(tree: &mut [Digest]) {
    let (mut base, mut width) = (0, tree.len().div_ceil(2));
    while width > 1 {
        let (read, write) = tree.split_at_mut(base + width);
        hash_many(read[base..].as_flattened(), 2 * DIGEST_BYTES, &mut write[..width / 2]);
        base += width;
        width /= 2;
    }
}

/// Symbols as the bytes a digest takes: each little-endian.
fn as_bytes(data: &[Symbol]) -> Vec<u8> {
    data.iter().flat_map(|symbol| symbol.to_le_bytes()).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::BLOB_SYMBOLS;
    use rand::{Rng, SeedableRng, rngs::StdRng};

    fn build(blobs: &[Symbol]) -> BlobMatrix {
        BlobMatrix::build(blobs.as_chunks().0).unwrap()
    }

    fn payload(n_rows: usize, seed: u64) -> Vec<Symbol> {
        let mut rng = StdRng::seed_from_u64(seed);
        (0..n_rows * BLOB_SYMBOLS).map(|_| rng.random()).collect()
    }

    fn hex(digest: Digest) -> String {
        digest.iter().map(|b| format!("{b:02x}")).collect()
    }

    /// The commitment to fixed blobs, against a value computed once: every other test checks the encoder against
    /// itself, and the guest's tables come from the same NTT.
    #[test]
    fn known_answer() {
        let blobs: Vec<Symbol> = (0..3 * BLOB_SYMBOLS as u128)
            .map(|i| 0x9E37_79B9_7F4A_7C15_F39C_C060_5CED_C835u128.wrapping_mul(i + 1))
            .collect();
        assert_eq!(
            hex(build(&blobs).commitment()),
            "82c58334353c7e54034dd26c4ffb46d6828e9f00cabf70d75e89b3b86cb48e435374820d8483df36"
        );
    }

    /// The trees and the count's hash, against an independent SHAKE256 (Python's `hashlib.shake_256`): the padding
    /// blob's root, and the commitment to one zero blob, whose codeword is zero.
    #[test]
    fn hashes_match_the_reference() {
        assert_eq!(
            hex(root_of_padding_blob()),
            "9dffd46e4995e5ec17ab24c0e2c84b1071d78292e4d04a97e3968b8389fe9b09e2d1d54560258df7"
        );
        assert_eq!(
            hex(build(&[0; BLOB_SYMBOLS]).commitment()),
            "3a72bbb7ff81c62334251d4a78d1b4f06dc74b0903f0cea20640acbb0d5f3530e7e2eec812b911b1"
        );
    }

    /// An opening of distinct digests, against the same reference: a cell, siblings whose byte `j` at height `k` is
    /// `7k + j`, at blob 1, column 77, of 3 blobs, so a child swapped for its sibling or a misread symbol fails.
    #[test]
    fn opening_matches_the_reference() {
        let cell: [Symbol; CELL_SYMBOLS] =
            std::array::from_fn(|i| 0x9E37_79B9_7F4A_7C15_F39C_C060_5CED_C835u128.wrapping_mul(i as u128 + 1));
        let path: [Digest; MERKLE_PATH_LEN] = std::array::from_fn(|k| std::array::from_fn(|j| (7 * k + j) as u8));
        let root = "45c660a39fd6ee1929b40959536afe6cb4429a1a279a01fea66f3194ad3c3c545396c1b225ea1f65";
        let root: Digest = std::array::from_fn(|i| u8::from_str_radix(&root[2 * i..2 * i + 2], 16).unwrap());
        assert!(verify_cell(&root, 3, 1, 77, &cell, &path));
    }

    /// Each blob root is the root over its cells, and the commitment the root over the blob roots,
    /// padded to `DA_MAX_ROWS` with the zero codeword's, then hashed with the blob count.
    #[test]
    fn commitment_is_the_tree_of_blob_trees() {
        fn root(mut level: Vec<Digest>) -> Digest {
            while level.len() > 1 {
                level = level.chunks(2).map(|pair| hash_pair(&pair[0], &pair[1])).collect();
            }
            level[0]
        }
        let n_rows = 5usize;
        let blobs = payload(n_rows, 1);
        let matrix = build(&blobs);
        let codewords: Vec<Codeword> = (0..n_rows).map(|i| *matrix.row(i).unwrap()).collect();
        let trees = blob_merkle_nodes(&codewords);
        let zero = vec![0; CODEWORD_SYMBOLS];

        let mut blob_roots = Vec::new();
        for i in 0..DA_MAX_ROWS {
            let blob = codewords.get(i).map_or(&zero[..], |codeword| &codeword[..]);
            let cells: Vec<Digest> = blob.chunks(CELL_SYMBOLS).map(|cell| hash(&[&as_bytes(cell)])).collect();
            blob_roots.push(root(cells.clone()));
            if let Some(tree) = trees.as_chunks::<BLOB_MERKLE_NODES>().0.get(i) {
                assert_eq!(tree[..CELLS_PER_ROW], cells, "blob {i}'s leaves");
                assert_eq!(tree[BLOB_MERKLE_NODES - 1], blob_roots[i], "blob {i}'s root");
            }
        }
        for (i, row) in codewords.iter().enumerate() {
            assert_eq!(
                &row[..BLOB_SYMBOLS],
                &blobs[i * BLOB_SYMBOLS..][..BLOB_SYMBOLS],
                "the encoding is systematic"
            );
        }
        assert!(matrix.row(n_rows).is_none());
        for j in [0, CELLS_PER_ROW - 1] {
            let column: Vec<&[Symbol]> = matrix.column(j).unwrap().map(|cell| &cell[..]).collect();
            let cells: Vec<&[Symbol]> = codewords
                .iter()
                .map(|row| &row[j * CELL_SYMBOLS..(j + 1) * CELL_SYMBOLS])
                .collect();
            assert_eq!(column, cells);
        }
        assert!(matrix.column(CELLS_PER_ROW).is_none());
        assert_eq!(matrix.commitment(), mix_in_count(&root(blob_roots), n_rows));
    }

    /// Encoding commutes with XOR of payloads.
    #[test]
    fn encoding_is_linear() {
        let (a, b) = (payload(2, 1), payload(2, 7));
        let sum: Vec<Symbol> = a.iter().zip(&b).map(|(&x, &y)| x ^ y).collect();
        let row = |blobs: &[Symbol], i| *build(blobs).row(i).unwrap();
        for i in 0..2 {
            let (ra, rb, rs) = (row(&a, i), row(&b, i), row(&sum, i));
            assert!(ra.iter().zip(&rb).zip(&rs).all(|((&x, &y), &z)| x ^ y == z));
        }
    }

    /// A trailing zero blob changes the commitment.
    #[test]
    fn commitment_binds_the_blob_count() {
        let rows = payload(3, 3);
        let mut extended = rows.clone();
        extended.extend(std::iter::repeat_n(0, BLOB_SYMBOLS));
        assert_ne!(build(&rows).commitment(), build(&extended).commitment());
    }

    /// A path proves its cell, and not another cell, position or blob count.
    #[test]
    fn openings_verify() {
        let matrix = build(&payload(3, 5));
        let root = matrix.commitment();
        for (i, j) in [(0, 0), (1, 77), (2, CELLS_PER_ROW - 1)] {
            let cell = *matrix.cell(i, j).unwrap();
            let path = matrix.merkle_path_for_cell(i, j).unwrap();
            assert!(verify_cell(&root, 3, i, j, &cell, &path));
            let mut other = cell;
            other[0] ^= 1;
            assert!(!verify_cell(&root, 3, i, j, &other, &path));
            assert!(!verify_cell(&root, 3, i, (j + 1) % CELLS_PER_ROW, &cell, &path));
            assert!(!verify_cell(&root, 4, i, j, &cell, &path));
            let mut tampered = path;
            tampered[MERKLE_PATH_LEN - 1][0] ^= 1;
            assert!(!verify_cell(&root, 3, i, j, &cell, &tampered));
            let mut other_root = root;
            other_root[DIGEST_BYTES - 1] ^= 1;
            assert!(!verify_cell(&other_root, 3, i, j, &cell, &path));
        }
        assert!(matrix.merkle_path_for_cell(3, 0).is_none());
    }
}

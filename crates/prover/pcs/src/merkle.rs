// CREDIT: https://github.com/succinctlabs/flock (flock-core), MIT OR Apache-2.0.
//! Binary Merkle tree over a [`TreeHash`], built in cache-resident subtree blocks.
//!
//! The committer's half. What a proof carries lives in [`fiat_shamir_prover::merkle`].
//!
//! Layout for `n = 2^k` leaves, level `j` counted from the leaves:
//!
//! ```text
//!     tree[0 .. n]                  level 0, the leaf digests
//!     tree[n .. 3n/2]               level 1
//!     ...
//!     tree[2n - 2]                  the root
//! ```
//!
//! A node depends only on the aligned run of leaves below it.
//!
//! So one task hashes a block of leaves and climbs its subtree while the digests are in L1.
//!
//! The encode hands blocks over as it finishes them, so leaves are hashed while the rows are in L2.
//!
//! Above the blocks, the last block to finish a unit of nodes climbs it, so no pass waits on a barrier.

use std::marker::PhantomData;
use std::mem::MaybeUninit;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

use fiat_shamir_prover::ProverState;
use parallel::SendPtr;
use primitives::cast_slice;
use primitives::field::{F64, F192};
use primitives::hash::{
    OUT_LEN, RATE, STATE_LANES, hash_many_from_state_uninit, hash_many_uninit, lanes,
    shake256_320_hash_many_from_state_uninit, shake256_320_hash_many_uninit, zero_prefix_state,
};

/// The hash of a tree of `N`-byte digests, of Keccak-f\[1600\] sponges with the rate of Keccak-256, and how a root is
/// sent.
///
/// # Safety
///
/// [`TreeHash::hash_many`] and [`TreeHash::hash_many_from_state`] write every byte of `out` or panic: the tree reads
/// the digests it was given to write.
pub unsafe trait TreeHash<const N: usize>: 'static {
    /// The digest of each `len`-byte input of `data`, `N` bytes each into `out`.
    fn hash_many(data: &[u8], len: usize, out: &mut [MaybeUninit<u8>]);

    /// [`TreeHash::hash_many`] with every sponge starting from `state`, which has absorbed whole blocks
    /// ([`zero_prefix_state`]).
    fn hash_many_from_state(data: &[u8], len: usize, state: &[u64; STATE_LANES], out: &mut [MaybeUninit<u8>]);

    /// Sends a root, which binds it.
    fn add_root(ps: &mut ProverState, root: &[u8; N]);
}

/// leanVM's trees, of Keccak-256.
pub struct Keccak256;

// SAFETY: `hash_many_uninit` and `hash_many_from_state_uninit` write every byte of `out`, or panic on inputs of the
// wrong length.
unsafe impl TreeHash<OUT_LEN> for Keccak256 {
    fn hash_many(data: &[u8], len: usize, out: &mut [MaybeUninit<u8>]) {
        hash_many_uninit(data, len, out);
    }

    fn hash_many_from_state(data: &[u8], len: usize, state: &[u64; STATE_LANES], out: &mut [MaybeUninit<u8>]) {
        hash_many_from_state_uninit(data, len, state, out);
    }

    fn add_root(ps: &mut ProverState, root: &[u8; OUT_LEN]) {
        ps.add_root(root);
    }
}

/// Trees of SHAKE256-320, of 40-byte digests.
pub struct Shake256_320;

// SAFETY: `shake256_320_hash_many_uninit` and `shake256_320_hash_many_from_state_uninit` write every byte of `out`, or
// panic on inputs of the wrong length.
unsafe impl TreeHash<40> for Shake256_320 {
    fn hash_many(data: &[u8], len: usize, out: &mut [MaybeUninit<u8>]) {
        shake256_320_hash_many_uninit(data, len, out);
    }

    fn hash_many_from_state(data: &[u8], len: usize, state: &[u64; STATE_LANES], out: &mut [MaybeUninit<u8>]) {
        shake256_320_hash_many_from_state_uninit(data, len, state, out);
    }

    /// A root travels as two scalars: its first three words, then its last two and a zero word.
    fn add_root(ps: &mut ProverState, root: &[u8; 40]) {
        let [w0, w1, w2, w3, w4] = std::array::from_fn(|i| u64::from_le_bytes(root.as_chunks().0[i]));
        ps.add_scalars(&[F192::new(w0, w1, w2), F192::new(w3, w4, 0)]);
    }
}

/// Nodes one climb takes at most, few enough that their digests stay in L1.
const UNIT: usize = 1 << 10;

/// Words of the tile that leaves shorter than their rows are copied into, back to back: few enough to stay in L1.
const TILE_WORDS: usize = 2 << 10;

/// A Merkle tree filled one aligned block of leaves at a time, from any thread.
///
/// Leaf `i` is the first `leaf_words` words of row `i`.
///
/// Blocks must all have the same power-of-two size, and together cover every leaf once.
pub(crate) struct MerkleBuilder<const N: usize, H> {
    nodes: Nodes<N>,
    /// Levels below it are never stored: see [`CutTree`].
    cut: usize,
    leaves: LeafHasher,
    progress: Progress,
    hash: PhantomData<fn() -> H>,
}

impl<const N: usize, H: TreeHash<N>> MerkleBuilder<N, H> {
    /// An empty tree of `num_leaves` leaves, each the first `leaf_words` words of a row of `row_words`.
    ///
    /// A tree of `CUT_FROM` leaves or more is cut, so its blocks must hold whole leaf groups.
    pub fn new(num_leaves: usize, row_words: usize, leaf_words: usize) -> Self {
        let cut = if num_leaves >= CUT_FROM { CUT } else { 0 };
        Self::with_cut(num_leaves, row_words, leaf_words, cut)
    }

    /// [`Self::new`] of leaves of `leaf_words` that are `row_offset` zero words, then a row of `row_words` whose
    /// first `row_zeros` words are zero, cut or followed by zeros. The whole sponge blocks of zeros every leaf starts
    /// with are absorbed once for all leaves.
    pub fn with_zeros(
        num_leaves: usize,
        row_words: usize,
        row_offset: usize,
        row_zeros: usize,
        leaf_words: usize,
    ) -> Self {
        let leaves = LeafHasher::with_zeros(row_words, row_offset, row_zeros, leaf_words);
        Self {
            leaves,
            ..Self::new(num_leaves, row_words, row_words)
        }
    }

    /// [`Self::new`], cut at level `cut`.
    fn with_cut(num_leaves: usize, row_words: usize, leaf_words: usize, cut: usize) -> Self {
        assert!(num_leaves.is_power_of_two(), "num_leaves must be power of 2");
        Self {
            nodes: Nodes::new(num_leaves, cut),
            cut,
            leaves: LeafHasher::new(row_words, leaf_words),
            progress: Progress::new(num_leaves),
            hash: PhantomData,
        }
    }

    /// Hash the leaves `first_leaf ..` of the rows in `rows`, and climb their subtree.
    ///
    /// # Panics
    ///
    /// Panics unless the block is aligned, sized like every other, and new.
    pub fn absorb(&self, first_leaf: usize, rows: &[F64]) {
        let row_words = self.leaves.row_words;
        let n = rows.len() / row_words;
        assert_eq!(rows.len(), n * row_words, "whole rows");
        // Every shape check comes before the claim, so a claimed block is always written.
        let chunk = n.min(SCRATCH_LEAVES);
        if self.cut > 0 {
            assert!(n >= 1 << self.cut, "a block holds whole leaf groups");
            assert!(n.is_multiple_of(chunk), "a block holds whole chunks");
        }
        self.progress.claim(first_leaf, n);
        // SAFETY: the claim makes these leaves, and their subtree up to the unit, ours alone.
        unsafe {
            if self.cut == 0 {
                self.leaves.hash::<N, H>(rows, self.nodes.level_mut(0, first_leaf, n));
                return self.complete(0, first_leaf, n);
            }
            // The groups climb to the cut in a stack scratch, a chunk of leaves at a time, and only their tops are kept.
            let tops = n >> self.cut;
            let mut scratch = [MaybeUninit::<[u8; N]>::uninit(); 2 * SCRATCH_LEAVES];
            for (k, rows) in rows.chunks_exact(chunk * row_words).enumerate() {
                let (a, b) = scratch.split_at_mut(SCRATCH_LEAVES);
                self.leaves.hash::<N, H>(rows, &mut a[..chunk]);
                let (mut src, mut dst, mut m) = (a, b, chunk);
                for _ in 0..self.cut {
                    // The leaves, then each level the loop wrote last, are written.
                    let children = written_bytes(&src[..m]);
                    H::hash_many(children, 2 * N, digest_bytes(&mut dst[..m / 2]));
                    (src, dst, m) = (dst, src, m / 2);
                }
                self.nodes
                    .level_mut(self.cut, (first_leaf >> self.cut) + k * m, m)
                    .copy_from_slice(&src[..m]);
            }
            self.complete(self.cut, first_leaf >> self.cut, tops);
        }
    }

    /// Climb `n` finished nodes of `level` from node `first`, then hand them to their unit.
    ///
    /// The unit's last arrival climbs the unit in turn, up to the root.
    ///
    /// # Safety
    ///
    /// The nodes are initialized, and no other caller holds them.
    unsafe fn complete(&self, level: usize, first: usize, n: usize) {
        if n == self.nodes.width(level) {
            // SAFETY: forwarded, and the whole level climbs to the root.
            return unsafe { self.nodes.climb::<H>(level, 0, n, n.ilog2() as usize) };
        }
        // Climb while every level still fills whole batches.
        let height = (n / lanes()).max(1).ilog2() as usize;
        // SAFETY: forwarded.
        unsafe { self.nodes.climb::<H>(level, first, n, height) };
        let (level, first, n) = (level + height, first >> height, n >> height);

        let unit = UNIT.min(self.nodes.width(level));
        if self.progress.arrive(level, first / unit, n, unit) {
            // SAFETY: every node of the unit is written, and only its last arrival gets here.
            unsafe { self.complete(level, first - first % unit, unit) };
        }
    }

    /// Absorb all rows, in parallel blocks.
    #[cfg(test)]
    fn absorb_all(&self, data: &[F64]) {
        let num_leaves = self.nodes.width(0);
        assert_eq!(data.len(), num_leaves * self.leaves.row_words, "one row per leaf");
        // Enough blocks for every worker, each at most one unit.
        let log_tasks = (4 * parallel::num_threads()).next_power_of_two().ilog2();
        let log_block = num_leaves
            .ilog2()
            .saturating_sub(log_tasks)
            .min(UNIT.ilog2())
            .max(self.cut as u32);
        let block_words = self.leaves.row_words << log_block;
        parallel::for_each(num_leaves >> log_block, |b| {
            self.absorb(b << log_block, &data[b * block_words..][..block_words]);
        });
    }

    /// The finished tree, cut at the builder's level.
    ///
    /// # Panics
    ///
    /// Panics unless every leaf was absorbed.
    pub fn finish(self) -> CutTree<N> {
        assert!(self.progress.all_claimed(), "every leaf absorbed");
        let (cut, leaves, num_leaves) = (self.cut, self.leaves, self.nodes.num_leaves);
        // SAFETY: every block was absorbed once, and the last arrivals climbed every level above.
        let nodes = unsafe { self.nodes.assume_init() };
        CutTree {
            nodes,
            cut,
            leaves,
            num_leaves,
        }
    }
}

/// The flat tree from level `cut` up, written at disjoint nodes by concurrent climbs.
struct Nodes<const N: usize> {
    tree: Vec<MaybeUninit<[u8; N]>>,
    base: SendPtr<MaybeUninit<[u8; N]>>,
    num_leaves: usize,
    cut: usize,
}

impl<const N: usize> Nodes<N> {
    fn new(num_leaves: usize, cut: usize) -> Self {
        let mut tree = Box::new_uninit_slice(((2 * num_leaves) >> cut) - 1).into_vec();
        let base = SendPtr(tree.as_mut_ptr());
        Self {
            tree,
            base,
            num_leaves,
            cut,
        }
    }

    /// Nodes on `level`.
    fn width(&self, level: usize) -> usize {
        self.num_leaves >> level
    }

    /// Index of `level`'s first node.
    fn start(&self, level: usize) -> usize {
        CutTree::<N>::start(self.num_leaves, level) - CutTree::<N>::start(self.num_leaves, self.cut)
    }

    /// Nodes `first .. first + n` of `level`.
    ///
    /// # Safety
    ///
    /// No other live slice overlaps them.
    #[allow(clippy::mut_from_ref)]
    unsafe fn level_mut(&self, level: usize, first: usize, n: usize) -> &mut [MaybeUninit<[u8; N]>] {
        debug_assert!(self.cut <= level && first + n <= self.width(level));
        // SAFETY: in bounds, and exclusive by the caller.
        unsafe { self.base.slice(self.start(level) + first, n) }
    }

    /// Hash `n` nodes of `level`, from node `first`, `height` levels up.
    ///
    /// # Safety
    ///
    /// The nodes are initialized, and nothing else touches their subtree.
    unsafe fn climb<H: TreeHash<N>>(&self, level: usize, first: usize, n: usize, height: usize) {
        let (mut first, mut n) = (first, n);
        for j in level..level + height {
            // SAFETY: level `j` of the subtree is initialized, and level `j + 1` is ours to write.
            let (children, parents) = unsafe { (self.level_mut(j, first, n), self.level_mut(j + 1, first / 2, n / 2)) };
            // SAFETY: level `j` is initialized, as above.
            let children = unsafe { written_bytes(children) };
            H::hash_many(children, 2 * N, digest_bytes(parents));
            (first, n) = (first / 2, n / 2);
        }
    }

    /// # Safety
    ///
    /// Every node is written.
    unsafe fn assume_init(self) -> Vec<[u8; N]> {
        // SAFETY: forwarded.
        unsafe { self.tree.into_boxed_slice().assume_init() }.into_vec()
    }
}

/// Which blocks arrived, and how many nodes of each unit above them are finished.
struct Progress {
    /// One flag per block, sized by the first block to arrive.
    blocks: OnceLock<Box<[AtomicBool]>>,
    /// Per level, one counter per unit.
    units: Box<[Box<[AtomicUsize]>]>,
    num_leaves: usize,
}

impl Progress {
    fn new(num_leaves: usize) -> Self {
        let counters = |width: usize| (0..width.div_ceil(UNIT)).map(|_| AtomicUsize::new(0)).collect();
        Self {
            blocks: OnceLock::new(),
            units: (0..=num_leaves.ilog2()).map(|j| counters(num_leaves >> j)).collect(),
            num_leaves,
        }
    }

    /// Claim the block of `n` leaves at `first`.
    ///
    /// # Panics
    ///
    /// Panics unless the block is aligned, sized like every other, and new.
    fn claim(&self, first: usize, n: usize) {
        assert!(
            n.is_power_of_two() && first.is_multiple_of(n),
            "an aligned power-of-two block"
        );
        assert!(first + n <= self.num_leaves, "the block is inside the tree");
        let count = self.num_leaves / n;
        let blocks = self
            .blocks
            .get_or_init(|| (0..count).map(|_| AtomicBool::new(false)).collect());
        assert_eq!(blocks.len(), count, "blocks of one size");
        assert!(
            !blocks[first / n].swap(true, Ordering::AcqRel),
            "a block absorbed twice"
        );
    }

    /// Count `n` more finished nodes of unit `u` on `level`, true for the unit's last arrival.
    ///
    /// AcqRel: the last arrival sees every node the others wrote.
    fn arrive(&self, level: usize, u: usize, n: usize, unit: usize) -> bool {
        self.units[level][u].fetch_add(n, Ordering::AcqRel) + n == unit
    }

    fn all_claimed(&self) -> bool {
        self.blocks
            .get()
            .is_some_and(|b| b.iter().all(|f| f.load(Ordering::Acquire)))
    }
}

/// Leaves a block hashes and climbs to the cut at a time, in a stack scratch that stays in L1.
const SCRATCH_LEAVES: usize = 256;

/// Levels below which a large tree keeps nothing: groups of `2^CUT` leaves are rehashed from their rows when opened.
const CUT: usize = 4;

/// Trees of this many leaves or more are cut, so every block they are built from holds a leaf group.
const CUT_FROM: usize = 1 << 12;

/// A finished tree that keeps only the levels from `cut` up, in the flat layout of the full tree.
///
/// Opening a leaf group takes its rows again: the levels below `cut` are recomputed from them.
pub(crate) struct CutTree<const N: usize> {
    nodes: Vec<[u8; N]>,
    cut: usize,
    leaves: LeafHasher,
    num_leaves: usize,
}

impl<const N: usize> CutTree<N> {
    /// Index of `level`'s first node in the flat tree of `num_leaves` leaves.
    fn start(num_leaves: usize, level: usize) -> usize {
        2 * num_leaves - ((2 * num_leaves) >> level)
    }

    pub fn root(&self) -> [u8; N] {
        self.nodes[self.nodes.len() - 1]
    }

    /// The zero words a leaf has before its row ([`MerkleBuilder::with_zeros`]).
    pub(crate) fn row_offset(&self) -> usize {
        self.leaves.row_offset
    }

    /// Every leaf of the groups `positions` fall in, ascending: the rows [`Self::open`] takes.
    pub(crate) fn group_positions(&self, positions: &[usize]) -> Vec<usize> {
        let mut groups: Vec<usize> = positions.iter().map(|&q| q >> self.cut).collect();
        groups.sort_unstable();
        groups.dedup();
        groups
            .iter()
            .flat_map(|&g| g << self.cut..(g + 1) << self.cut)
            .collect()
    }

    /// The words of the leaf at `q` that its row holds, from word `row_offset` of the leaf on
    /// ([`MerkleBuilder::with_zeros`]): `q` is one of the positions `group` ([`Self::group_positions`]), whose rows are
    /// `group_rows`, back to back.
    pub fn leaf<'a>(&self, group: &[usize], group_rows: &'a [F64], q: usize) -> &'a [F64] {
        let LeafHasher {
            row_words,
            leaf_words,
            row_offset,
            ..
        } = self.leaves;
        let k = group.binary_search(&q).expect("a fetched row");
        &group_rows[k * row_words..][..row_words.min(leaf_words - row_offset)]
    }

    /// The opening of `positions` ([`fiat_shamir_prover::merkle::open`]).
    ///
    /// `group_rows` are the rows at `group`, the [`Self::group_positions`] of `positions`, back to back.
    pub fn open<H: TreeHash<N>>(&self, positions: &[usize], group: &[usize], group_rows: &[F64]) -> Vec<u8> {
        let n = group.len();
        assert!(n.is_multiple_of(1 << self.cut), "whole leaf groups");
        assert_eq!(group_rows.len(), n * self.leaves.row_words, "the rows of every group");
        // All groups' leaves as one flat tree up to the cut: a group is aligned, so no climb mixes two.
        // An uncut tree stores every node, so it needs none of them.
        let local = if self.cut == 0 || n == 0 {
            Vec::new()
        } else {
            let mut nodes = Nodes::new(n, 0);
            // SAFETY: the nodes are ours alone, the climb writes every level it reads, and the levels kept are written.
            unsafe {
                self.leaves.hash::<N, H>(group_rows, nodes.level_mut(0, 0, n));
                nodes.climb::<H>(0, 0, n, self.cut);
                nodes.tree.truncate(Self::start(n, self.cut));
                nodes.assume_init()
            }
        };
        let node = |level: usize, i: usize| {
            if level >= self.cut {
                return self.nodes[Self::start(self.num_leaves, level) - Self::start(self.num_leaves, self.cut) + i];
            }
            // The place in `group` of the node's first leaf.
            let first = group
                .binary_search(&(i << level))
                .expect("a sibling is in an opened group");
            local[Self::start(n, level) + (first >> level)]
        };
        let LeafHasher {
            leaf_words, row_offset, ..
        } = self.leaves;
        let leaf = |q| {
            let held = self.leaf(group, group_rows, q);
            let zeros = |n| std::iter::repeat_n(0, n);
            let after = leaf_words - row_offset - held.len();
            zeros(row_offset)
                .chain(held.iter().map(|word| word.0))
                .chain(zeros(after))
        };
        fiat_shamir_prover::merkle::open(self.num_leaves, positions, node, leaf)
    }
}

/// Hashes the first `leaf_words` words of each row of `row_words`, or with [`Self::with_zeros`] the leaf of
/// `leaf_words` that is `row_offset` zeros, then the row, cut or followed by zeros.
#[derive(Clone, Copy)]
struct LeafHasher {
    row_words: usize,
    leaf_words: usize,
    row_offset: usize,
    /// The words of the whole sponge blocks of zeros every leaf starts with, which `state` has absorbed.
    skip: usize,
    state: [u64; STATE_LANES],
}

impl LeafHasher {
    fn new(row_words: usize, leaf_words: usize) -> Self {
        assert!(0 < leaf_words && leaf_words <= row_words, "a row holds its leaf");
        assert!(
            leaf_words == row_words || leaf_words * lanes() <= TILE_WORDS,
            "the tile holds a batch of leaves"
        );
        Self::with_zeros(row_words, 0, 0, leaf_words)
    }

    /// Rows of `row_words` whose first `row_zeros` words are zero, as leaves of `leaf_words` that are `row_offset` zero
    /// words, then the row, cut or followed by zeros.
    fn with_zeros(row_words: usize, row_offset: usize, row_zeros: usize, leaf_words: usize) -> Self {
        assert!(row_zeros <= row_words && row_offset < leaf_words, "a leaf of a row");
        // The last block of a leaf is hashed with its padding, so it is never part of the shared prefix.
        let blocks = ((row_offset + row_zeros) / (RATE / 8)).min((leaf_words - 1) / (RATE / 8));
        let skip = blocks * (RATE / 8);
        assert!(
            (row_offset, skip, leaf_words) == (0, 0, row_words) || (leaf_words - skip) * lanes() <= TILE_WORDS,
            "the tile holds a batch of leaves"
        );
        Self {
            row_words,
            leaf_words,
            row_offset,
            skip,
            state: zero_prefix_state(blocks),
        }
    }

    /// Hash one leaf per row into `out`.
    fn hash<const N: usize, H: TreeHash<N>>(&self, rows: &[F64], out: &mut [MaybeUninit<[u8; N]>]) {
        let Self {
            row_words, leaf_words, ..
        } = *self;
        assert_eq!(rows.len(), out.len() * row_words, "one digest per row");
        if self.row_offset > 0 || self.skip > 0 || leaf_words > row_words {
            return self.hash_staged::<N, H>(rows, out);
        }
        if leaf_words == row_words {
            return H::hash_many(cast_slice(rows), 8 * leaf_words, digest_bytes(out));
        }
        // Whole batches per tile.
        let per_tile = TILE_WORDS / leaf_words / lanes() * lanes();
        let mut tile = [F64::ZERO; TILE_WORDS];
        for (out, rows) in out.chunks_mut(per_tile).zip(rows.chunks(per_tile * row_words)) {
            let leaves = &mut tile[..out.len() * leaf_words];
            for (leaf, row) in leaves.chunks_exact_mut(leaf_words).zip(rows.chunks_exact(row_words)) {
                leaf.copy_from_slice(&row[..leaf_words]);
            }
            H::hash_many(cast_slice(leaves), 8 * leaf_words, digest_bytes(out));
        }
    }

    /// [`Self::hash`] of the leaves of [`Self::with_zeros`]: each is staged in a tile from its word `skip` on and
    /// hashed from `state`.
    fn hash_staged<const N: usize, H: TreeHash<N>>(&self, rows: &[F64], out: &mut [MaybeUninit<[u8; N]>]) {
        let Self {
            row_words,
            leaf_words,
            row_offset,
            skip,
            ref state,
        } = *self;
        // A staged leaf holds the row's words `from..to` at its word `at`, and zeros around them.
        let image = leaf_words - skip;
        let (from, to) = (skip.saturating_sub(row_offset), row_words.min(leaf_words - row_offset));
        let at = row_offset.saturating_sub(skip);
        // Whole batches per tile.
        let per_tile = TILE_WORDS / image / lanes() * lanes();
        let mut tile = [F64::ZERO; TILE_WORDS];
        for (out, rows) in out.chunks_mut(per_tile).zip(rows.chunks(per_tile * row_words)) {
            let leaves = &mut tile[..out.len() * image];
            for (leaf, row) in leaves.chunks_exact_mut(image).zip(rows.chunks_exact(row_words)) {
                leaf[at..][..to - from].copy_from_slice(&row[from..to]);
            }
            H::hash_many_from_state(cast_slice(leaves), 8 * image, state, digest_bytes(out));
        }
    }
}

/// The bytes of digests to be written.
fn digest_bytes<const N: usize>(out: &mut [MaybeUninit<[u8; N]>]) -> &mut [MaybeUninit<u8>] {
    // SAFETY: a digest is `N` bytes with no padding, and the bytes stay unwritten until the hasher writes them.
    unsafe { std::slice::from_raw_parts_mut(out.as_mut_ptr().cast(), out.len() * N) }
}

/// The bytes of digests already written.
///
/// # Safety
///
/// Every digest of `digests` is written.
unsafe fn written_bytes<const N: usize>(digests: &[MaybeUninit<[u8; N]>]) -> &[u8] {
    // SAFETY: forwarded to the caller.
    unsafe { digests.assume_init_ref() }.as_flattened()
}

#[cfg(test)]
mod tests {
    use super::*;
    use primitives::hash::{hash, hash_pair};

    type Hash = [u8; OUT_LEN];
    type Builder = MerkleBuilder<OUT_LEN, Keccak256>;

    /// Nonzero words.
    fn test_words(len: usize) -> Vec<F64> {
        (0..len)
            .map(|i| F64((i as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1))
            .collect()
    }

    /// The reference: the full tree over the rows of `data`, one hash at a time, a leaf being the first `leaf_words`
    /// words of its row.
    fn reference_tree(data: &[F64], row_words: usize, leaf_words: usize) -> Vec<Hash> {
        let leaves = data.chunks(row_words).map(|row| hash(cast_slice(&row[..leaf_words])));
        let mut tree: Vec<Hash> = leaves.collect();
        let (mut start, mut len) = (0, tree.len());
        while len > 1 {
            for i in 0..len / 2 {
                tree.push(hash_pair(&tree[start + 2 * i], &tree[start + 2 * i + 1]));
            }
            (start, len) = (start + len, len / 2);
        }
        tree
    }

    #[test]
    fn a_leaf_is_the_first_words_of_its_row() {
        // Leaf counts cross the batch, the unit, and the parallel top.
        for (num_leaves, row_words, leaf_words) in [
            // Whole rows, on both sides of a sponge block, whole blocks or not.
            (1usize, 4usize, 4usize),
            (2, 6, 6),
            (32, 8, 8),
            (64, 16, 16),
            (64, 17, 17),
            (64, 34, 34),
            (4096, 48, 48),
            (4096, 64, 64),
            (64, 128, 128),
            (8192, 2, 2),
            (1 << 17, 8, 8),
            // Padded rows, their leaves less than a block, whole blocks or neither.
            (16, 8, 3),
            (64, 8, 1),
            (256, 16, 13),
            (256, 24, 17),
            (256, 32, 27),
            (2048, 40, 37),
            (1 << 14, 48, 47),
        ] {
            let data = test_words(row_words * num_leaves);
            let builder = Builder::with_cut(num_leaves, row_words, leaf_words, 0);
            builder.absorb_all(&data);
            assert_eq!(
                &builder.finish().nodes[..],
                &reference_tree(&data, row_words, leaf_words)[..],
                "num_leaves={num_leaves} row_words={row_words} leaf_words={leaf_words}"
            );
        }
    }

    /// Every leaf around its row hashes, and opens from a cut tree, as its words do: rows of 1 to 70 words whose first
    /// words are zero or not, after zero words or not, cut or followed by zeros, so that whole sponge blocks of zeros
    /// head the leaves or not. One block of rows crosses a tile and a batch.
    #[test]
    fn leaves_with_zeros_hash_and_open_as_their_words() {
        let num_leaves = 256;
        let widths = [1usize, 7, 8, 16, 17, 18, 34, 35, 48, 51, 63, 64, 65, 70];
        for (row_words, leaf_words) in widths.iter().flat_map(|&r| widths.map(|l| (r, l))) {
            for row_offset in [0usize, 1, 17, 20, 34, 51, 63].into_iter().filter(|&o| o < leaf_words) {
                for row_zeros in [0usize, 1, 17, 34, row_words].into_iter().filter(|&z| z <= row_words) {
                    let mut data = test_words(row_words * num_leaves);
                    data.chunks_mut(row_words)
                        .for_each(|row| row[..row_zeros].fill(F64::ZERO));
                    // Each leaf written out.
                    let leaves: Vec<F64> = data
                        .chunks(row_words)
                        .flat_map(|row| {
                            let held = &row[..row_words.min(leaf_words - row_offset)];
                            let after = leaf_words - row_offset - held.len();
                            let zeros = |n| std::iter::repeat_n(F64::ZERO, n);
                            zeros(row_offset).chain(held.iter().copied()).chain(zeros(after))
                        })
                        .collect();
                    let want = reference_tree(&leaves, leaf_words, leaf_words);
                    let context = format!("row_words={row_words} row_offset={row_offset} row_zeros={row_zeros}");
                    for cut in [0, CUT] {
                        let builder = Builder {
                            leaves: LeafHasher::with_zeros(row_words, row_offset, row_zeros, leaf_words),
                            ..Builder::with_cut(num_leaves, row_words, row_words, cut)
                        };
                        builder.absorb(0, &data);
                        let tree = builder.finish();
                        let start = CutTree::<OUT_LEN>::start(num_leaves, cut);
                        assert_eq!(tree.nodes, want[start..], "{context} leaf_words={leaf_words} cut={cut}");
                        let positions = [3usize, 3, 17, 100, 255];
                        let group = tree.group_positions(&positions);
                        let rows: Vec<F64> = group
                            .iter()
                            .flat_map(|&q| &data[q * row_words..][..row_words])
                            .copied()
                            .collect();
                        let node = |level, i| want[CutTree::<OUT_LEN>::start(num_leaves, level) + i];
                        let leaf = |q: usize| leaves[q * leaf_words..][..leaf_words].iter().map(|word| word.0);
                        assert_eq!(
                            tree.open::<Keccak256>(&positions, &group, &rows),
                            fiat_shamir_prover::merkle::open(num_leaves, &positions, node, leaf),
                            "{context} leaf_words={leaf_words} cut={cut}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn cut_tree_opens_like_the_full_tree() {
        // Invariant: opening through the cut tree gives the opening of the full tree.
        for (num_leaves, row_words, leaf_words) in [(256usize, 16usize, 13usize), (1 << 10, 24, 24), (32, 8, 8)] {
            let data = test_words(row_words * num_leaves);
            let full = reference_tree(&data, row_words, leaf_words);
            let row = |q: usize| &data[q * row_words..][..row_words];
            let builder = Builder::with_cut(num_leaves, row_words, leaf_words, CUT);
            builder.absorb_all(&data);
            let cut = builder.finish();
            assert_eq!(cut.root(), *full.last().unwrap());
            for positions in [
                vec![0usize],
                vec![5, 5, 6, 200 % num_leaves, num_leaves - 1],
                vec![4, 5, 15, 16, 16],
                (0..num_leaves).step_by(7).collect(),
            ] {
                let group = cut.group_positions(&positions);
                let rows: Vec<F64> = group.iter().flat_map(|&q| row(q)).copied().collect();
                let got = cut.open::<Keccak256>(&positions, &group, &rows);
                let level_start = |level: usize| 2 * num_leaves - ((2 * num_leaves) >> level);
                let node = |level: usize, i: usize| full[level_start(level) + i];
                let leaf = |q| row(q)[..leaf_words].iter().map(|word| word.0);
                assert_eq!(
                    got,
                    fiat_shamir_prover::merkle::open(num_leaves, &positions, node, leaf)
                );
            }
        }
    }

    #[test]
    fn blocks_of_any_size_build_one_tree() {
        // Invariant: the tree does not depend on the block size the encode picks.
        let (num_leaves, row_words) = (1usize << 12, 6usize);
        let data = test_words(row_words * num_leaves);
        let want = reference_tree(&data, row_words, row_words);
        for log_block in [0usize, 3, 5, 6, 9, 12] {
            let builder = Builder::with_cut(num_leaves, row_words, row_words, 0);
            // Blocks arrive out of order, as the encode's tasks finish.
            for b in (0..num_leaves >> log_block).rev() {
                let rows = row_words << log_block;
                builder.absorb(b << log_block, &data[b * rows..][..rows]);
            }
            assert_eq!(&builder.finish().nodes[..], &want[..], "log_block={log_block}");
        }
        // A cut tree is the full tree without its lowest levels, whatever the block size, of whole rows or not.
        for (leaf_words, log_block) in [(6usize, 4usize), (6, 5), (6, 9), (6, 12), (5, 9), (5, 12)] {
            let want = reference_tree(&data, row_words, leaf_words);
            let builder = Builder::with_cut(num_leaves, row_words, leaf_words, CUT);
            for b in (0..num_leaves >> log_block).rev() {
                let rows = row_words << log_block;
                builder.absorb(b << log_block, &data[b * rows..][..rows]);
            }
            assert_eq!(
                &builder.finish().nodes[..],
                &want[CutTree::<OUT_LEN>::start(num_leaves, CUT)..],
                "leaf_words={leaf_words} log_block={log_block}"
            );
        }
    }

    #[test]
    #[should_panic(expected = "every leaf absorbed")]
    fn a_missing_block_is_rejected() {
        let data = vec![F64::ZERO; 8 * 16];
        let builder = Builder::new(16, 8, 8);
        builder.absorb(0, &data[..64]);
        let _ = builder.finish();
    }

    #[test]
    #[should_panic(expected = "a block absorbed twice")]
    fn a_repeated_block_is_rejected() {
        let data = vec![F64::ZERO; 8 * 16];
        let builder = Builder::new(16, 8, 8);
        builder.absorb(8, &data[..64]);
        builder.absorb(8, &data[..64]);
    }
}

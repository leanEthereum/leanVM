//! The Merkle tree over the `2^32` one-time keys. A pruned key has a range of its leaves:
//! node `j` of a level is real when a leaf of the range is under it, the hash of its two
//! children, and otherwise a random surrogate node, derived from the seed in place of its subtree.

#[cfg(feature = "std")]
use core::ops::RangeInclusive;
#[cfg(feature = "std")]
use std::{
    borrow::Cow,
    fs::File,
    io,
    sync::{Arc, Mutex},
};

use crate::*;

/// The lowest level a [`Tree`] stores, whose nodes each have `2^10` leaves under them.
pub(crate) const CACHED_LEVEL: usize = 10;

/// The lowest level a [`Tree`] keeps in memory when it reads [`CACHED_LEVEL`] from a file: the specification's key
/// keeps `2^13 - 1` nodes, and a path reads the `2^10` nodes of [`CACHED_LEVEL`] under one node of this level.
#[cfg(feature = "std")]
pub(crate) const FILE_RESIDENT_LEVEL: usize = 20;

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

/// The leaves of `leaves` under node `j` of `level`, which must have one of them under it.
#[cfg(feature = "std")]
fn leaves_under(leaves: &RangeInclusive<LeafIndex>, level: usize, j: u32) -> RangeInclusive<LeafIndex> {
    let first = u64::from(j) << level;
    let last = first + (1 << level) - 1;
    (first as LeafIndex).max(*leaves.start())..=(last as LeafIndex).min(*leaves.end())
}

/// Reads `buf.len()` bytes of `file` from `offset`, without moving a cursor shared with other readers.
#[cfg(feature = "std")]
pub(crate) fn read_at(file: &File, buf: &mut [u8], offset: u64) -> io::Result<()> {
    #[cfg(unix)]
    {
        std::os::unix::fs::FileExt::read_exact_at(file, buf, offset)
    }
    #[cfg(windows)]
    {
        let mut done = 0;
        while done < buf.len() {
            match std::os::windows::fs::FileExt::seek_read(file, &mut buf[done..], offset + done as u64)? {
                0 => return Err(io::ErrorKind::UnexpectedEof.into()),
                read => done += read,
            }
        }
        Ok(())
    }
    #[cfg(not(any(unix, windows)))]
    {
        let _ = (file, buf, offset);
        Err(io::ErrorKind::Unsupported.into())
    }
}

/// A file holding the nodes of [`CACHED_LEVEL`] of a key over `leaves`, from `offset` on, as
/// [`Tree::cached`] gives them.
#[cfg(feature = "std")]
struct LevelFile {
    file: File,
    offset: u64,
}

#[cfg(feature = "std")]
impl LevelFile {
    /// The nodes of [`CACHED_LEVEL`] above `under`, leaves of the key's range that starts at `first`.
    fn read(&self, first: LeafIndex, under: &RangeInclusive<LeafIndex>) -> io::Result<Vec<Digest>> {
        let start = above(*under.start(), CACHED_LEVEL);
        let mut nodes = vec![[0; N]; (above(*under.end(), CACHED_LEVEL) - start) as usize + 1];
        let skipped = u64::from(start - above(first, CACHED_LEVEL)) * N as u64;
        read_at(&self.file, nodes.as_flattened_mut(), self.offset + skipped)?;
        Ok(nodes)
    }

    /// Levels [`CACHED_LEVEL`] to [`FILE_RESIDENT_LEVEL`] under node `j` of [`FILE_RESIDENT_LEVEL`], from the file.
    fn levels_under(
        &self,
        pp: &PublicParam,
        seed: &SecretKey,
        leaves: &RangeInclusive<LeafIndex>,
        j: u32,
    ) -> io::Result<Levels> {
        let under = leaves_under(leaves, FILE_RESIDENT_LEVEL, j);
        let base = self.read(*leaves.start(), &under)?;
        let nodes = levels(pp, seed, &under, CACHED_LEVEL, FILE_RESIDENT_LEVEL, base);
        Ok(Levels { under, nodes })
    }
}

/// The real nodes of consecutive levels under one node: of `under`, the key's leaves under that node, level
/// `from + k` at `nodes[k]`, where `from` is the lowest of the levels.
#[cfg(feature = "std")]
struct Levels {
    under: RangeInclusive<LeafIndex>,
    nodes: Vec<Vec<Digest>>,
}

#[cfg(feature = "std")]
impl Levels {
    /// The top level's one node.
    fn top(&self) -> Digest {
        self.nodes.last().unwrap()[0]
    }
}

/// The [`Levels`] under the [`KEPT`] nodes of one level used last, a path's or a preparation's, by node index.
/// They hold no secret: keeping them only spares a path the work of computing them again.
#[cfg(feature = "std")]
#[derive(Default)]
struct Recent(Mutex<Vec<(u32, Arc<Levels>)>>);

/// How many [`Levels`] a [`Recent`] keeps: the current leaf's, and the next leaf's once prepared.
#[cfg(feature = "std")]
const KEPT: usize = 2;

#[cfg(feature = "std")]
impl Recent {
    /// The levels under node `j`, if kept.
    fn get(&self, j: u32) -> Option<Arc<Levels>> {
        let kept = self.0.lock().unwrap_or_else(|e| e.into_inner());
        kept.iter().find(|(k, _)| *k == j).map(|(_, levels)| Arc::clone(levels))
    }

    /// Keeps `levels`, under node `j`, in place of the levels used least recently.
    fn keep(&self, j: u32, levels: Arc<Levels>) {
        let mut kept = self.0.lock().unwrap_or_else(|e| e.into_inner());
        kept.retain(|(k, _)| *k != j);
        kept.insert(0, (j, levels));
        kept.truncate(KEPT);
    }

    /// The levels under node `j`: kept, or made by `make` and then kept.
    fn get_or_keep(&self, j: u32, make: impl FnOnce() -> io::Result<Levels>) -> io::Result<Arc<Levels>> {
        if let Some(levels) = self.get(j) {
            self.keep(j, Arc::clone(&levels));
            return Ok(levels);
        }
        // Made outside the lock: a path does not wait for another one's work.
        let levels = Arc::new(make()?);
        self.keep(j, Arc::clone(&levels));
        Ok(levels)
    }
}

/// Levels `0..=CACHED_LEVEL` above `leaves`, which are under one node of [`CACHED_LEVEL`].
#[cfg(feature = "std")]
pub(crate) fn subtree(pp: &PublicParam, seed: &SecretKey, leaves: &RangeInclusive<LeafIndex>) -> Vec<Vec<Digest>> {
    let base = wots_public_leaves(pp, seed, *leaves.start(), leaves.clone().count());
    levels(pp, seed, leaves, 0, CACHED_LEVEL, base)
}

/// A key's tree over `leaves`, every leaf unless the key is pruned: its real nodes from
/// [`CACHED_LEVEL`] up. It keeps them in memory, level `CACHED_LEVEL + k` at `upper[k]`, or reads
/// [`CACHED_LEVEL`] from `file` and keeps the levels from [`FILE_RESIDENT_LEVEL`] up, level
/// `FILE_RESIDENT_LEVEL + k` at `upper[k]`.
///
/// It also keeps the levels below those, under the nodes the last paths used: `lower`, levels 0 to [`CACHED_LEVEL`]
/// under nodes of [`CACHED_LEVEL`], and with a file `middle`, levels [`CACHED_LEVEL`] to [`FILE_RESIDENT_LEVEL`] under
/// nodes of [`FILE_RESIDENT_LEVEL`]. Paths at consecutive leaves then compute them once per node.
#[cfg(feature = "std")]
pub(crate) struct Tree {
    pub(crate) leaves: RangeInclusive<LeafIndex>,
    upper: Vec<Vec<Digest>>,
    file: Option<LevelFile>,
    lower: Recent,
    middle: Recent,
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
        Self {
            leaves,
            upper,
            file: None,
            lower: Recent::default(),
            middle: Recent::default(),
        }
    }

    /// The tree whose nodes of [`CACHED_LEVEL`] are in `file` from `offset` on, as [`Self::cached`] gives them. It
    /// reads the file once, one node of [`FILE_RESIDENT_LEVEL`] at a time, and keeps it to read again for paths. With
    /// `next`, a leaf of the tree, it keeps the levels a path at `next` needs, as [`Self::prepare`] does, without
    /// reading the file again.
    pub(crate) fn from_file(
        pp: &PublicParam,
        seed: &SecretKey,
        leaves: RangeInclusive<LeafIndex>,
        file: File,
        offset: u64,
        next: Option<LeafIndex>,
    ) -> io::Result<Self> {
        let file = LevelFile { file, offset };
        let middle = Recent::default();
        let resident = (above(*leaves.start(), FILE_RESIDENT_LEVEL)..=above(*leaves.end(), FILE_RESIDENT_LEVEL))
            .map(|j| {
                let levels = file.levels_under(pp, seed, &leaves, j)?;
                let top = levels.top();
                if next.is_some_and(|next| above(next, FILE_RESIDENT_LEVEL) == j) {
                    middle.keep(j, Arc::new(levels));
                }
                Ok(top)
            })
            .collect::<io::Result<_>>()?;
        let upper = levels(pp, seed, &leaves, FILE_RESIDENT_LEVEL, LOG_LIFETIME, resident);
        let tree = Self {
            leaves,
            upper,
            file: Some(file),
            lower: Recent::default(),
            middle,
        };
        if let Some(next) = next {
            tree.lower(pp, seed, next);
        }
        Ok(tree)
    }

    /// The lowest level the tree keeps in memory.
    fn resident_level(&self) -> usize {
        if self.file.is_some() {
            FILE_RESIDENT_LEVEL
        } else {
            CACHED_LEVEL
        }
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

    /// The nodes at [`CACHED_LEVEL`], read from the file if the tree has one.
    pub(crate) fn cached(&self) -> io::Result<Cow<'_, [Digest]>> {
        match &self.file {
            None => Ok(Cow::Borrowed(&self.upper[0])),
            Some(file) => Ok(Cow::Owned(file.read(*self.leaves.start(), &self.leaves)?)),
        }
    }

    pub(crate) fn root(&self) -> Digest {
        self.upper[LOG_LIFETIME - self.resident_level()][0]
    }

    /// Levels 0 to [`CACHED_LEVEL`] under the node of [`CACHED_LEVEL`] above `leaf`, a leaf of the tree.
    fn lower(&self, pp: &PublicParam, seed: &SecretKey, leaf: LeafIndex) -> Arc<Levels> {
        let make = || {
            let under = subtree_leaves(&self.leaves, leaf);
            let nodes = subtree(pp, seed, &under);
            Ok(Levels { under, nodes })
        };
        self.lower
            .get_or_keep(above(leaf, CACHED_LEVEL), make)
            .expect("a subtree reads no file")
    }

    /// With a file, levels [`CACHED_LEVEL`] to [`FILE_RESIDENT_LEVEL`] under the node of [`FILE_RESIDENT_LEVEL`] above
    /// `leaf`, a leaf of the tree. Read from the file, they must hash to that node, which the tree keeps.
    fn middle(&self, pp: &PublicParam, seed: &SecretKey, leaf: LeafIndex) -> io::Result<Option<Arc<Levels>>> {
        let Some(file) = &self.file else {
            return Ok(None);
        };
        let j = above(leaf, FILE_RESIDENT_LEVEL);
        let make = || {
            let levels = file.levels_under(pp, seed, &self.leaves, j)?;
            let kept = self.upper[0][(j - above(*self.leaves.start(), FILE_RESIDENT_LEVEL)) as usize];
            if levels.top() != kept {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "the leanXMSS tree cache file changed since the key was loaded",
                ));
            }
            Ok(levels)
        };
        self.middle.get_or_keep(j, make).map(Some)
    }

    /// Computes and keeps the levels below the ones the tree keeps that a path at `leaf`, a leaf of the tree, needs,
    /// so that the path computes none. It fails as [`Self::path`] does.
    pub(crate) fn prepare(&self, pp: &PublicParam, seed: &SecretKey, leaf: LeafIndex) -> io::Result<()> {
        self.middle(pp, seed, leaf)?;
        self.lower(pp, seed, leaf);
        Ok(())
    }

    /// The path of `leaf`, a leaf of the tree.
    ///
    /// A tree that reads [`CACHED_LEVEL`] from a file fails when the file cannot be read, and with
    /// [`io::ErrorKind::InvalidData`] when the nodes read do not hash to the node of [`FILE_RESIDENT_LEVEL`] it keeps.
    /// It reads the file only for a node of [`FILE_RESIDENT_LEVEL`] whose levels it does not keep.
    pub(crate) fn path(
        &self,
        pp: &PublicParam,
        seed: &SecretKey,
        leaf: LeafIndex,
    ) -> io::Result<[Digest; LOG_LIFETIME]> {
        // The file first: one that cannot be read fails before the subtree is hashed.
        let middle = self.middle(pp, seed, leaf)?;
        let lower = self.lower(pp, seed, leaf);
        let resident = self.resident_level();
        Ok(core::array::from_fn(|level| {
            let (nodes, first) = if level < CACHED_LEVEL {
                (&lower.nodes[level], *lower.under.start())
            } else if level < resident {
                let middle = middle.as_ref().expect("a tree that reads a file");
                (&middle.nodes[level - CACHED_LEVEL], *middle.under.start())
            } else {
                (&self.upper[level - resident], *self.leaves.start())
            };
            node_or_surrogate(pp, seed, nodes, first, level, above(leaf, level) ^ 1)
        }))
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

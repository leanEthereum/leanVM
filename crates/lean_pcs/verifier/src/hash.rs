//! SHAKE256-320, the hash of leanPCS: its digests, the Merkle tree and the roots and openings of a proof.

use verifier::{K, RATE, STATE_LANES, Transcript, Tree, VerifierError, keccak_f, require};

use crate::SECURITY_BITS;

/// The bytes of a digest.
pub const DIGEST_BYTES: usize = 40;

// A collision among the digests costs `2^SECURITY_BITS` hashes.
const _: () = assert!(8 * DIGEST_BYTES == 2 * SECURITY_BITS as usize);

/// 320 bits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Digest(pub [u8; DIGEST_BYTES]);

impl Digest {
    /// Its five 64-bit words.
    pub fn words(&self) -> [u64; DIGEST_BYTES / 8] {
        std::array::from_fn(|i| u64::from_le_bytes(self.0.as_chunks().0[i]))
    }
}

/// SHAKE256 (FIPS 202) of `data`, read to 320 bits: the sponge over Keccak-f\[1600\] in 136-byte blocks, the last
/// holding the remaining 0 to 135 bytes and the padding `0x1F ‖ 0^* ‖ 0x80`, then the first 40 bytes of the state.
pub fn shake256_320(data: &[u8]) -> Digest {
    let (blocks, tail) = data.as_chunks::<RATE>();
    let mut last = [0u8; RATE];
    last[..tail.len()].copy_from_slice(tail);
    last[tail.len()] ^= 0x1F;
    last[RATE - 1] ^= 0x80;
    let mut state = [0u64; STATE_LANES];
    for block in blocks.iter().chain([&last]) {
        for (lane, word) in state.iter_mut().zip(block.as_chunks().0) {
            *lane ^= u64::from_le_bytes(*word);
        }
        keccak_f(&mut state);
    }
    let mut digest = [0u8; DIGEST_BYTES];
    for (bytes, lane) in digest.as_chunks_mut().0.iter_mut().zip(state) {
        *bytes = lane.to_le_bytes();
    }
    Digest(digest)
}

/// A node of the Merkle tree: the hash of its two children, left then right.
fn hash_pair(left: &Digest, right: &Digest) -> Digest {
    shake256_320([left.0, right.0].as_flattened())
}

/// A leaf of the Merkle tree: the hash of its words, little-endian.
fn hash_leaf(leaf: &[K]) -> Digest {
    shake256_320(
        leaf.iter()
            .map(|word| word.to_bytes())
            .collect::<Vec<_>>()
            .as_flattened(),
    )
}

/// The trees of leanPCS, of SHAKE256-320.
pub(crate) struct ShakeTree;

impl Tree for ShakeTree {
    type Root = Digest;

    /// A root travels as two scalars: its first three words, then its last two and a zero word.
    fn next_root(transcript: &mut Transcript) -> Result<Digest, VerifierError> {
        let (low, high) = (transcript.next_scalar()?, transcript.next_scalar()?);
        require(high.c2 == 0, VerifierError::MerkleRootMismatch)?;
        let words = [low.c0, low.c1, low.c2, high.c0, high.c1].map(u64::to_le_bytes);
        Ok(Digest(words.as_flattened().try_into().expect("five words")))
    }

    /// The leaves at `queries` in a tree of `2^height` leaves, authenticated against `root`, one for each query
    /// ([`open_levels`]).
    fn open(
        transcript: &mut Transcript,
        root: Digest,
        height: usize,
        queries: &[u64],
        row_words: usize,
        leaf_words: usize,
    ) -> Result<Vec<Vec<K>>, VerifierError> {
        let (positions, leaves, _) = open_levels(transcript, root, height, queries, row_words, leaf_words)?;
        let leaf_at = |query: &u64| leaves[positions.binary_search(query).expect("a queried position")].clone();
        Ok(queries.iter().map(leaf_at).collect())
    }
}

/// A level of an opening: every node the paths climb through and its sibling, by index, ascending.
type Level = Vec<(u64, Digest)>;

/// An opening's distinct positions, their leaves and its levels.
type Opened = (Vec<u64>, Vec<Vec<K>>, Vec<Level>);

/// Reads and checks the opening at `queries` in a tree of `2^height` leaves against `root`: the distinct positions,
/// ascending, their leaves, and each level's nodes, the bottom level first. Each leaf is `leaf_words - row_words`
/// zeros, then the row the proof carries.
///
/// The proof holds the opening at its end, read from the back a token at a time: the rows at the distinct
/// positions, ascending, their words little-endian, then each sibling no path gives, bottom level first, left to
/// right. Every query is below `2^height`, as sampling makes it, and there is at least one, as every level has.
fn open_levels(
    transcript: &mut Transcript,
    root: Digest,
    height: usize,
    queries: &[u64],
    row_words: usize,
    leaf_words: usize,
) -> Result<Opened, VerifierError> {
    let mut positions = queries.to_vec();
    positions.sort_unstable();
    positions.dedup();
    let mut leaves: Vec<Vec<K>> = Vec::with_capacity(positions.len());
    for _ in &positions {
        let mut leaf = vec![K::ZERO; leaf_words - row_words];
        let (row, _) = transcript.back(8 * row_words)?.as_chunks();
        leaf.extend(row.iter().map(|&word| K(u64::from_le_bytes(word))));
        leaves.push(leaf);
    }
    let mut nodes: Vec<(u64, Digest)> = (positions.iter().zip(&leaves))
        .map(|(&position, leaf)| (position, hash_leaf(leaf)))
        .collect();
    let mut levels = Vec::with_capacity(height);
    for _ in 0..height {
        let mut level: Level = Vec::with_capacity(2 * nodes.len());
        let mut parents = Vec::with_capacity(nodes.len());
        let mut rest = nodes.iter().peekable();
        while let Some(&(index, node)) = rest.next() {
            let sibling = match rest.next_if(|&&(next, _)| next == index ^ 1) {
                Some(&(_, sibling)) => sibling,
                None => Digest(transcript.back(DIGEST_BYTES)?.try_into().expect("a digest")),
            };
            let (left, right) = if index % 2 == 0 {
                (node, sibling)
            } else {
                (sibling, node)
            };
            level.extend([(index & !1, left), (index | 1, right)]);
            parents.push((index >> 1, hash_pair(&left, &right)));
        }
        nodes = parents;
        levels.push(level);
    }
    require(
        nodes.iter().all(|&(_, node)| node == root),
        VerifierError::MerkleRootMismatch,
    )?;
    Ok((positions, leaves, levels))
}

/// One query's path: its position, its whole leaf and its siblings, the bottom level first.
#[doc(hidden)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShakePath {
    pub leaf_index: u64,
    pub leaf: Vec<K>,
    pub siblings: Vec<Digest>,
}

thread_local! {
    /// What [`RecordedTree`] opened on this thread: a level's paths, one for each query, in the order sampled.
    static OPENED: std::cell::RefCell<Vec<Vec<ShakePath>>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// The paths [`RecordedTree`] opened on this thread since the last call.
pub(crate) fn take_opened() -> Vec<Vec<ShakePath>> {
    OPENED.with(|opened| opened.take())
}

/// [`ShakeTree`], which also keeps every path it opens ([`take_opened`]).
pub(crate) struct RecordedTree;

impl Tree for RecordedTree {
    type Root = Digest;

    fn next_root(transcript: &mut Transcript) -> Result<Digest, VerifierError> {
        ShakeTree::next_root(transcript)
    }

    fn open(
        transcript: &mut Transcript,
        root: Digest,
        height: usize,
        queries: &[u64],
        row_words: usize,
        leaf_words: usize,
    ) -> Result<Vec<Vec<K>>, VerifierError> {
        let (positions, leaves, levels) = open_levels(transcript, root, height, queries, row_words, leaf_words)?;
        let at = |query: u64| positions.binary_search(&query).expect("a queried position");
        let sibling = |level: &Level, index: u64| level[level.binary_search_by_key(&index, |node| node.0).unwrap()].1;
        let path = |&query: &u64| ShakePath {
            leaf_index: query,
            leaf: leaves[at(query)].clone(),
            siblings: (levels.iter().enumerate())
                .map(|(height, level)| sibling(level, query >> height ^ 1))
                .collect(),
        };
        let paths: Vec<ShakePath> = queries.iter().map(path).collect();
        let rows = paths.iter().map(|path| path.leaf.clone()).collect();
        OPENED.with(|opened| opened.borrow_mut().push(paths));
        Ok(rows)
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use verifier::E;

    use super::*;
    use crate::{element_bytes, ood_point};

    fn transcript(proof: &[u8]) -> Transcript<'_> {
        Transcript::new(proof, verifier::Digest([0; 32]), verifier::Digest([0; 32]), true)
    }

    /// Every query set of trees of up to 8 leaves, a leaf a zero word then its row of two: the opening reads back, and
    /// a changed, short or long one fails. [`RecordedTree`] returns the same rows and errors, and records each query's
    /// path of the tree only when the opening passes.
    #[test]
    fn open_reads_the_opening_the_doc_gives() {
        let leaf = |q: u64| vec![K(0), K(q + 1), K(7 * q + 3)];
        for height in 0..=3 {
            let n = 1u64 << height;
            let mut levels = vec![(0..n).map(|q| hash_leaf(&leaf(q))).collect::<Vec<_>>()];
            for level in 0..height {
                let parents = (levels[level].as_chunks().0.iter())
                    .map(|[left, right]| hash_pair(left, right))
                    .collect();
                levels.push(parents);
            }
            for mask in 1u64..1 << n {
                let set: Vec<u64> = (0..n).filter(|q| mask >> q & 1 == 1).collect();
                let queries: Vec<u64> = set.iter().rev().chain(&set[..1]).copied().collect();
                // The tokens in the order they are read, then the proof that carries them last first.
                let mut tokens: Vec<Vec<u8>> = set
                    .iter()
                    .map(|&q| leaf(q)[1..].iter().flat_map(|word| word.to_bytes()).collect())
                    .collect();
                let mut known: BTreeSet<u64> = set.iter().copied().collect();
                for level in &levels[..height] {
                    let missing: BTreeSet<u64> = known.iter().map(|i| i ^ 1).filter(|i| !known.contains(i)).collect();
                    tokens.extend(missing.iter().map(|&i| level[i as usize].0.to_vec()));
                    known = known.iter().map(|i| i >> 1).collect();
                }
                let proof: Vec<u8> = tokens.into_iter().rev().flatten().collect();
                let open = |proof: &[u8]| {
                    let mut transcript = transcript(proof);
                    let rows = ShakeTree::open(&mut transcript, levels[height][0], height, &queries, 2, 3)?;
                    transcript.finish().map(|_| rows)
                };
                let rows: Vec<Vec<K>> = queries.iter().map(|&q| leaf(q)).collect();
                assert_eq!(open(&proof), Ok(rows.clone()));
                let record = |proof: &[u8]| {
                    let mut transcript = transcript(proof);
                    let rows = RecordedTree::open(&mut transcript, levels[height][0], height, &queries, 2, 3)?;
                    transcript.finish().map(|_| rows)
                };
                take_opened();
                assert_eq!(record(&proof), Ok(rows));
                let paths: Vec<ShakePath> = queries
                    .iter()
                    .map(|&q| ShakePath {
                        leaf_index: q,
                        leaf: leaf(q),
                        siblings: (0..height).map(|h| levels[h][(q >> h ^ 1) as usize]).collect(),
                    })
                    .collect();
                assert_eq!(take_opened(), [paths]);
                for at in 0..proof.len() {
                    let mut bad = proof.clone();
                    bad[at] ^= 1;
                    assert_eq!(open(&bad), Err(VerifierError::MerkleRootMismatch));
                    assert_eq!(record(&bad), Err(VerifierError::MerkleRootMismatch));
                    assert!(take_opened().is_empty());
                }
                assert_eq!(open(&proof[1..]), Err(VerifierError::ProofExhausted));
                assert_eq!(open(&[&[0], &proof[..]].concat()), Err(VerifierError::ProofNotConsumed));
            }
        }
    }

    /// A root reads back from its two scalars, and not with a nonzero sixth word.
    #[test]
    fn a_root_is_five_words_and_a_zero_word() {
        let root = shake256_320(b"root");
        let [w0, w1, w2, w3, w4] = root.words();
        let proof = |last: u64| [E::new(w0, w1, w2).to_bytes(), E::new(w3, w4, last).to_bytes()].concat();
        assert_eq!(ShakeTree::next_root(&mut transcript(&proof(0))), Ok(root));
        assert_eq!(
            ShakeTree::next_root(&mut transcript(&proof(1))),
            Err(VerifierError::MerkleRootMismatch)
        );
    }

    /// SHAKE256 of the bytes `00 01 ..` (mod 256), read to 320 bits, from Python's `hashlib.shake_256`, on each side of
    /// a block boundary.
    const VECTORS: [(usize, &str); 6] = [
        (
            0,
            "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762fd75dc4ddd8c0f200",
        ),
        (
            1,
            "b8d01df855f7075882c636f6ddeacf41e5de0bbf30042ef0a86e36f4b8600d546c516501a6a3c821",
        ),
        (
            135,
            "c45dae624ad8a2f5aa7bac9d7557737fd91c96eedb70a6be5574d57a844eade07f4056bf081a1098",
        ),
        (
            136,
            "b7ff4073b3f5a8eabd6e17705ca7f6761a31058f9df781a6a47e3a3063b9d67a757e8dbf043dac48",
        ),
        (
            137,
            "01d90952c642a5eb2a8fc9d713f843a45d7ac05132dddcb2efc9bebc27e37bcbe42130c36f354025",
        ),
        (
            300,
            "bced6f4208dce0e6bc155ae057d0589bbfa798b46c7866d107e8d14aee3a46e9a292d82d60f77802",
        ),
    ];

    #[test]
    fn shake256_320_matches_the_reference() {
        for (len, expected) in VECTORS {
            let data: Vec<u8> = (0..len).map(|i| i as u8).collect();
            let hex: String = shake256_320(&data).0.iter().map(|byte| format!("{byte:02x}")).collect();
            assert_eq!(hex, expected, "{len} bytes");
        }
    }

    /// The root over the one-byte leaves `0x00` and `0x01` is a test case of the EIP draft. Its out-of-domain point at
    /// `n = 1` is pinned.
    #[test]
    fn the_root_and_its_ood_point_are_pinned() {
        let hex = |bytes: &[u8]| bytes.iter().map(|byte| format!("{byte:02x}")).collect::<String>();
        let root = hash_pair(&shake256_320(&[0]), &shake256_320(&[1]));
        assert_eq!(
            hex(&root.0),
            "cfb91657fdb6811fc595cea5c2faf48aa6afa670677db0e7b54387a138d65625a90be13cba746d91"
        );
        assert_eq!(
            hex(&element_bytes(ood_point(1, &root)[0])),
            "a0466945fbc06cdd46464a539ce2cc13899000ba7624787e"
        );
    }
}

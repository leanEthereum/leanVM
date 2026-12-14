// CREDIT: the pruning idea is scaraven's (https://github.com/scaraven).

//! Proof transport and Fiat-Shamir.
//!
//! A proof is bytes read by two cursors until they meet: 24 bytes a scalar, 32 a digest, 8 a word. The front cursor
//! reads every absorbed value, in transcript order. The back cursor reads the Merkle openings from the end, a token at
//! a time: a row, its words little-endian, or a 32-byte sibling, each the last bytes left. An opening is the rows at
//! the distinct positions, ascending, then each sibling no path gives, bottom level first, left to right.

use crate::field::{E, K};
use crate::hash::{Digest, STATE_LANES, keccak_f};
use crate::merkle::{MerklePath, hash_leaf, hash_pair};
use crate::multilinear::poly_eval;
use crate::{VerifierError, require};

const DS_OBSERVE: u64 = 1;
const DS_POW_NONCE: u64 = 4;
/// Scalars that wait to be absorbed: four, a scalar taking four rate lanes, its three limbs and a tag.
pub const RATE_SCALARS: usize = 4;
/// Challenges a permutation gives in a packed draw: four, one per four rate lanes.
pub const PACKED_CHALLENGES: usize = 4;

/// A duplex sponge over Keccak-f\[1600\], in overwrite mode. The rate is lanes 0..16 and the capacity lanes 16..25. A
/// permutation writes waiting scalar `i` over lanes `4i..4i+4`, zeroes the rest of the rate and keeps the capacity. A
/// fifth scalar, or a challenge, permutes what waits, and every challenge outside a packed draw
/// ([`Self::samples_packed`]) takes a permutation of its own.
#[derive(Debug)]
pub struct Sponge {
    state: [u64; STATE_LANES],
    pending: [(E, u64); RATE_SCALARS],
    n_pending: usize,
    /// The challenge a grind's permutation drew, which the next [`Self::sample`] returns.
    ground: Option<E>,
}

impl Sponge {
    /// One permutation of the IV and the public input, from the zero state.
    pub fn new(fiat_shamir_iv: Digest, public_input: Digest) -> Self {
        let mut state = [0u64; STATE_LANES];
        state[..4].copy_from_slice(&fiat_shamir_iv.words());
        state[4..8].copy_from_slice(&public_input.words());
        Self {
            state: {
                keccak_f(&mut state);
                state
            },
            pending: [(E::ZERO, 0); RATE_SCALARS],
            n_pending: 0,
            ground: None,
        }
    }

    fn duplex(&mut self) {
        self.state[..4 * RATE_SCALARS].fill(0);
        for (i, &(value, tag)) in self.pending[..self.n_pending].iter().enumerate() {
            self.state[4 * i..4 * i + 4].copy_from_slice(&[value.c0, value.c1, value.c2, tag]);
        }
        keccak_f(&mut self.state);
        self.n_pending = 0;
    }

    fn absorb(&mut self, value: E, tag: u64) {
        assert!(self.ground.is_none(), "a grind is followed by a challenge");
        if self.n_pending == RATE_SCALARS {
            self.duplex();
        }
        self.pending[self.n_pending] = (value, tag);
        self.n_pending += 1;
    }

    pub fn observe(&mut self, value: E) {
        self.absorb(value, DS_OBSERVE);
    }

    pub fn sample(&mut self) -> E {
        self.ground.take().unwrap_or_else(|| {
            self.duplex();
            self.challenge()
        })
    }

    /// The challenge a permutation's output gives: its first two cells as words, `cell_0 + y^2 cell_1`, that is
    /// `sum_(i < 4) lane_i y^i`, whose limbs are `lane_0 + lane_3`, `lane_1 + lane_3` and `lane_2`.
    fn challenge(&self) -> E {
        self.challenge_at(0)
    }

    /// The challenge cells `2i` and `2i + 1` of a permutation's output give, as [`Self::challenge`] reads cells 0 and 1.
    fn challenge_at(&self, i: usize) -> E {
        let s = &self.state[4 * i..4 * i + 4];
        E::new(s[0] ^ s[3], s[1] ^ s[3], s[2])
    }

    /// `count` challenges, four to a permutation: each permutation takes whatever waits, and its rate's four pairs of
    /// cells give the next four ([`Self::challenge_at`]). The draw's length is fixed by the protocol and the shape
    /// before it. A packed draw never follows a grind.
    pub fn samples_packed(&mut self, count: usize) -> Vec<E> {
        assert!(self.ground.is_none(), "a grind is followed by a challenge");
        let mut out = Vec::with_capacity(count);
        while out.len() < count {
            self.duplex();
            let take = (count - out.len()).min(PACKED_CHALLENGES);
            out.extend((0..take).map(|i| self.challenge_at(i)));
        }
        out
    }

    /// Absorb a grinding nonce and permute: the output gives the next challenge, kept for [`Self::sample`], and its
    /// fourth lane is returned, the proof of work. The challenge stays uniform given that lane.
    fn absorb_nonce(&mut self, nonce: E) -> u64 {
        self.absorb(nonce, DS_POW_NONCE);
        self.duplex();
        self.ground = Some(self.challenge());
        self.state[3]
    }
}

/// Round-by-round target (bits): every verifier message's error is at most `2^-SECURITY_BITS`. Outside the PCS an
/// error is `N / |E|`, with no list factor as the root's OOD sample binds the commitment to one polynomial: `N < 2^64`
/// (a sum-check round's degree, the link's at most `n_rows + 2 + BYTECODE_SLOT_BITS` on the row side and the pointer
/// width plus one on the index side) and `|E| = 2^192`, so no such message grinds.
pub const SECURITY_BITS: u32 = 128;

/// What a walk read of the proof: its scalars, and each Merkle opening as one whole path per query, in the order
/// the verifier sampled them.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Read {
    pub scalars: Vec<E>,
    pub openings: Vec<Vec<MerklePath>>,
}

pub struct Transcript<'a> {
    /// The bytes between the cursors.
    proof: &'a [u8],
    sponge: Sponge,
    read: Read,
    checked: bool, // false for a replay, which walks the proof and checks none of it
}

impl<'a> Transcript<'a> {
    pub fn new(proof: &'a [u8], fiat_shamir_iv: Digest, public_input: Digest, checked: bool) -> Self {
        Self {
            proof,
            sponge: Sponge::new(fiat_shamir_iv, public_input),
            read: Read::default(),
            checked,
        }
    }

    /// Whether the proof's checks run. Every one a replay skips is behind this, and nothing else is but
    /// work only a check reads.
    pub fn checked(&self) -> bool {
        self.checked
    }

    pub fn sample(&mut self) -> E {
        self.sponge.sample()
    }

    /// How many scalars have been read.
    pub fn scalars_read(&self) -> usize {
        self.read.scalars.len()
    }

    pub fn samples(&mut self, count: usize) -> Vec<E> {
        (0..count).map(|_| self.sample()).collect()
    }

    /// `count` challenges, four to a permutation ([`Sponge::samples_packed`]).
    pub fn samples_packed(&mut self, count: usize) -> Vec<E> {
        self.sponge.samples_packed(count)
    }

    fn bytes<const N: usize>(&mut self) -> Result<[u8; N], VerifierError> {
        let (bytes, rest) = self.proof.split_first_chunk().ok_or(VerifierError::ProofExhausted)?;
        self.proof = rest;
        Ok(*bytes)
    }

    fn word(&mut self) -> Result<K, VerifierError> {
        Ok(K(u64::from_le_bytes(self.bytes()?)))
    }

    /// The last `n` bytes left, for the back cursor.
    fn back(&mut self, n: usize) -> Result<&'a [u8], VerifierError> {
        let at = self.proof.len().checked_sub(n).ok_or(VerifierError::ProofExhausted)?;
        let (rest, token) = self.proof.split_at(at);
        self.proof = rest;
        Ok(token)
    }

    fn next(&mut self) -> Result<E, VerifierError> {
        let value = E::new(self.word()?.0, self.word()?.0, self.word()?.0);
        self.read.scalars.push(value);
        Ok(value)
    }

    /// A digest, its four words, observed and recorded as its two halves.
    pub fn next_digest(&mut self) -> Result<Digest, VerifierError> {
        let digest = Digest(self.bytes()?);
        let (low, high) = digest.halves();
        for half in [low, high] {
            self.read.scalars.push(half);
            self.sponge.observe(half);
        }
        Ok(digest)
    }

    pub fn next_scalar(&mut self) -> Result<E, VerifierError> {
        let value = self.next()?;
        self.sponge.observe(value);
        Ok(value)
    }

    pub fn next_scalars(&mut self, count: usize) -> Result<Vec<E>, VerifierError> {
        (0..count).map(|_| self.next_scalar()).collect()
    }

    /// The nonce is absorbed with its own tag, and the permutation that draws the next challenge must leave its fourth
    /// lane with the low `bits` bits zero. A grind of zero bits is nothing: no nonce, no permutation.
    pub fn grind_check(&mut self, bits: u32) -> Result<(), VerifierError> {
        if bits == 0 {
            return Ok(());
        }
        let nonce = self.next()?;
        let pow = self.sponge.absorb_nonce(nonce);
        if self.checked {
            let mask = 1u64.checked_shl(bits).map_or(u64::MAX, |bit| bit - 1);
            require(pow & mask == 0, VerifierError::GrindingNonce)?;
        }
        Ok(())
    }

    /// The leaves at `queries` in a tree of `2^height` leaves, authenticated against `root`: each leaf is
    /// `leaf_words - row_words` zeros, then the row the proof carries. A replay hashes too, to record the paths. Every
    /// query is below `2^height`, as sampling makes it: a larger one would open the leaf at its residue.
    pub fn merkle(
        &mut self,
        root: Digest,
        height: usize,
        queries: &[u64],
        row_words: usize,
        leaf_words: usize,
    ) -> Result<Vec<Vec<K>>, VerifierError> {
        let mut positions = queries.to_vec();
        positions.sort_unstable();
        positions.dedup();
        let mut leaves = Vec::with_capacity(positions.len());
        for position in positions {
            let mut leaf = vec![K::ZERO; leaf_words - row_words];
            let (row, _) = self.back(8 * row_words)?.as_chunks();
            leaf.extend(row.iter().map(|&word| K(u64::from_le_bytes(word))));
            leaves.push((position, leaf));
        }
        // Level by level, ascending, every node the paths climb through beside its sibling, read where no path gives it.
        let mut nodes: Vec<(u64, Digest)> = leaves.iter().map(|(q, leaf)| (*q, hash_leaf(leaf))).collect();
        let mut levels = Vec::with_capacity(height);
        for _ in 0..height {
            let mut level = Vec::with_capacity(2 * nodes.len());
            let mut rest = nodes.iter().copied().peekable();
            while let Some((index, node)) = rest.next() {
                let sibling = match rest.next_if(|&(next, _)| next == index ^ 1) {
                    Some((_, sibling)) => sibling,
                    None => Digest(self.back(32)?.try_into().unwrap()),
                };
                let pair = [(index, node), (index ^ 1, sibling)];
                level.extend(if index % 2 == 0 { pair } else { [pair[1], pair[0]] });
            }
            nodes = level
                .chunks(2)
                .map(|pair| (pair[0].0 >> 1, hash_pair(&pair[0].1.0, &pair[1].1.0)))
                .collect();
            levels.push(level);
        }
        require(
            !self.checked || nodes.iter().all(|&(_, node)| node == root),
            VerifierError::MerkleRootMismatch,
        )?;
        fn find<T>(nodes: &[(u64, T)], index: u64) -> &T {
            &nodes[nodes.binary_search_by_key(&index, |node| node.0).unwrap()].1
        }
        let path = |&query: &u64| MerklePath {
            leaf_index: query,
            leaf: find(&leaves, query).clone(),
            siblings: levels
                .iter()
                .enumerate()
                .map(|(level, nodes)| find(nodes, query >> level ^ 1).0)
                .collect(),
        };
        let paths: Vec<MerklePath> = queries.iter().map(path).collect();
        let rows = paths.iter().map(|path| path.leaf.clone()).collect();
        self.read.openings.push(paths);
        Ok(rows)
    }

    /// returns q(X) := c0 + c1X + c2X^2 + ...
    pub fn sumcheck_round_poly(
        &mut self,
        count: usize,
        claim: E,
        eq_factor: Option<E>,
    ) -> Result<Vec<E>, VerifierError> {
        Ok(match eq_factor {
            // `q(0) + q(1) == claim`. The transcript contains c0, c2, c3 ...
            None => {
                let constant = self.next_scalar()?;
                let tail = self.next_scalars(count - 2)?;
                [vec![constant, claim + tail.iter().sum()], tail].concat()
            }
            // `(1 + r) q(0) + r q(1) == claim`. The transcript contains c1, c2, c3 ... (r := eq_factor)
            Some(eq_factor) => {
                let tail = self.next_scalars(count - 1)?;
                [vec![claim + eq_factor * tail.iter().sum::<E>()], tail].concat()
            }
        })
    }

    /// The cursors meet, nothing of the proof left unread: what the walk read.
    pub fn finish(self) -> Result<Read, VerifierError> {
        require(self.proof.is_empty(), VerifierError::ProofNotConsumed)?;
        Ok(self.read)
    }
}

pub fn sumcheck(
    transcript: &mut Transcript,
    mut claim: E,
    count: usize,
    equalities: &[Option<E>],
) -> Result<(Vec<E>, E), VerifierError> {
    let mut point = Vec::with_capacity(equalities.len());
    for &equality in equalities {
        let message = transcript.sumcheck_round_poly(count, claim, equality)?;
        let challenge = transcript.sample();
        point.push(challenge);
        claim = poly_eval(&message, challenge);
    }
    Ok((point, claim))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;

    /// Every query set of trees of up to 8 leaves: the opening reads back, and a changed, short or long one fails.
    #[test]
    fn merkle_reads_the_opening_the_doc_gives() {
        let (row_words, leaf_words) = (2, 3);
        let leaf = |q: u64| vec![K(0), K(q + 1), K(7 * q + 3)];
        for height in 0..=3 {
            let n = 1u64 << height;
            let mut levels = vec![(0..n).map(|q| hash_leaf(&leaf(q))).collect::<Vec<_>>()];
            for level in 0..height {
                let up = levels[level]
                    .chunks(2)
                    .map(|pair| hash_pair(&pair[0].0, &pair[1].0))
                    .collect();
                levels.push(up);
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
                let open = |proof: &[u8], checked: bool| {
                    let mut transcript = Transcript::new(proof, Digest([0; 32]), Digest([0; 32]), checked);
                    let rows = transcript.merkle(levels[height][0], height, &queries, row_words, leaf_words)?;
                    Ok::<_, VerifierError>((rows, transcript.finish()?))
                };
                let (rows, read) = open(&proof, true).expect("an honest opening");
                for ((&q, row), path) in queries.iter().zip(&rows).zip(&read.openings[0]) {
                    let siblings: Vec<_> = (0..height)
                        .map(|level| levels[level][(q >> level ^ 1) as usize].0)
                        .collect();
                    assert_eq!((row, path.leaf_index, &path.siblings), (&leaf(q), q, &siblings));
                }
                for at in 0..proof.len() {
                    let mut bad = proof.clone();
                    bad[at] ^= 1;
                    assert_eq!(open(&bad, true).err(), Some(VerifierError::MerkleRootMismatch));
                    assert!(open(&bad, false).is_ok());
                }
                assert_eq!(open(&proof[1..], true).err(), Some(VerifierError::ProofExhausted));
                assert_eq!(
                    open(&[&[0], &proof[..]].concat(), true).err(),
                    Some(VerifierError::ProofNotConsumed)
                );
            }
        }
    }

    /// A leaf with a nonzero word where the opening puts a zero does not open.
    #[test]
    fn merkle_rejects_a_leaf_with_a_nonzero_left_out_word() {
        let leaf = |q: u64, head: u64| vec![K(head), K(q + 1), K(7 * q + 3)];
        let leaves: Vec<Digest> = (0..2).map(|q| hash_leaf(&leaf(q, u64::from(q == 1)))).collect();
        let root = hash_pair(&leaves[0].0, &leaves[1].0);
        let open = |q: u64| {
            let mut proof = leaves[(q ^ 1) as usize].0.to_vec();
            proof.extend(leaf(q, 0)[1..].iter().flat_map(|word| word.to_bytes()));
            let mut transcript = Transcript::new(&proof, Digest([0; 32]), Digest([0; 32]), true);
            transcript.merkle(root, 1, &[q], 2, 3).map(drop)
        };
        assert_eq!(open(0), Ok(()));
        assert_eq!(open(1), Err(VerifierError::MerkleRootMismatch));
    }
}

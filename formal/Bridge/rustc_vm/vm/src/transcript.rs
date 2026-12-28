//! The transcript (`NativeVm/Model/Transcript.lean`): the duplex sponge, the proof's bytes between
//! their two cursors, the roots read. The model's monad `VM = StateT TState Option` is
//! `&mut TState` and an `Option` result, `None` its rejection.
//!
//! The proof is read as `crates/verifier`'s `transcript.rs` reads it: the front cursor takes every
//! scalar (24 bytes) and digest (32 bytes); the back cursor takes the Merkle openings from the end,
//! a row or a 32-byte sibling at a time, each the last bytes left.

use crate::field::{EW, ZERO, poly_eval, sum_e};
use crate::keccak::{Digest, State, digest_eq, hash_pair, keccak_f, keccak256_words};
use crate::whir::{LEVEL_CAP, QUERY_CAP};

/// `dsObserve`.
const DS_OBSERVE: u64 = 1;
/// `dsPowNonce`.
const DS_POW_NONCE: u64 = 4;
/// `rateScalars`.
const RATE_SCALARS: usize = 4;
/// The most roots: one per level of the longest ladder (`maxRoots`).
pub const MAX_ROOTS: usize = LEVEL_CAP;
/// The most words of a leaf: level `0`'s, a word per lane.
pub const MAX_LEAF_WORDS: usize = 64;

/// A waiting scalar and its tag.
#[derive(Clone, Copy)]
#[repr(C)]
pub struct Pending {
    pub x: EW,
    pub tag: u64,
}

/// `SpongeW`: the Keccak state, the waiting scalars with their tags, the ground challenge.
#[derive(Clone, Copy)]
#[repr(C)]
pub struct SpongeW {
    pub state: State,
    pub pending: [Pending; RATE_SCALARS],
    pub n_pending: usize,
    pub ground: Option<EW>,
}

impl SpongeW {
    /// `duplexInput`, in place: the waiting scalars' three limbs and tags over the rate, zeros up
    /// to lane `16`, the capacity kept.
    #[inline(never)]
    fn duplex_input(&mut self) {
        for (i, chunk) in self.state[..16].chunks_exact_mut(4).enumerate() {
            let lanes = if i < self.n_pending {
                let Pending { x, tag } = self.pending[i];
                [x.c0, x.c1, x.c2, tag]
            } else {
                [0; 4]
            };
            for (lane, value) in chunk.iter_mut().zip(lanes) {
                *lane = value;
            }
        }
    }

    /// `duplex`: permute, the queue emptied.
    #[inline(never)]
    fn duplex(&mut self) {
        self.duplex_input();
        keccak_f(&mut self.state);
        self.n_pending = 0;
    }

    /// `absorb`: a full queue is permuted first.
    #[inline(never)]
    fn absorb(&mut self, x: EW, tag: u64) {
        if self.n_pending >= RATE_SCALARS {
            self.duplex();
        }
        if let Some(slot) = self.pending.get_mut(self.n_pending) {
            *slot = Pending { x, tag };
            self.n_pending += 1;
        }
    }

    /// `challengeOf`: the state's first four lanes reduced modulo `y³ + y + 1`.
    #[inline(always)]
    fn challenge_of(state: &State) -> EW {
        EW::new(state[0] ^ state[3], state[1] ^ state[3], state[2])
    }

    /// `squeeze`: the ground challenge, or the challenge from a new permutation.
    #[inline(never)]
    fn squeeze(&mut self) -> EW {
        match self.ground.take() {
            Some(c) => c,
            None => {
                self.duplex();
                Self::challenge_of(&self.state)
            }
        }
    }

    /// `absorbNonce`: absorb the nonce with `dsPowNonce` and permute; the fourth lane, the next
    /// challenge ground.
    #[inline(never)]
    fn absorb_nonce(&mut self, nonce: EW) -> u64 {
        self.absorb(nonce, DS_POW_NONCE);
        self.duplex();
        self.ground = Some(Self::challenge_of(&self.state));
        self.state[3]
    }
}

/// `RootW`: a root read, with its tree's height, its leaves' width, and the words of a leaf the
/// proof carries, the ones before them zero.
#[derive(Clone, Copy, Default)]
#[repr(C)]
pub struct RootW {
    pub digest: Digest,
    pub height: u64,
    pub width: u64,
    pub row: u64,
}

/// A node of a level: its position and its digest.
#[derive(Clone, Copy)]
#[repr(C)]
pub struct Node {
    pub key: u64,
    pub digest: Digest,
}

/// An opening's working words: the distinct positions, ascending, and the level's nodes and the
/// next level's, alternately.
#[repr(C)]
pub struct MerkleW {
    positions: [u64; QUERY_CAP],
    nodes: [[Node; QUERY_CAP]; 2],
}

/// `TState`: the sponge, the proof's bytes between the cursors, the roots read.
#[repr(C)]
pub struct TState<'a> {
    pub sponge: SpongeW,
    pub proof: &'a [u8],
    pub roots: [RootW; MAX_ROOTS],
    pub n_roots: usize,
}

/// The little-endian word of the eight bytes of `bytes` from `at`, which must be there.
#[inline(always)]
fn word_at(bytes: &[u8], at: usize) -> Option<u64> {
    bytes.get(at..)?.first_chunk().map(|word| u64::from_le_bytes(*word))
}

/// A digest's four little-endian words.
#[inline(always)]
fn digest_words(bytes: &[u8]) -> Option<Digest> {
    Some([
        word_at(bytes, 0)?,
        word_at(bytes, 8)?,
        word_at(bytes, 16)?,
        word_at(bytes, 24)?,
    ])
}

/// The leaves an opening read: the rows in the proof, read in place, the row of the `k`-th distinct
/// position the `k`-th from the end.
#[derive(Clone, Copy)]
#[repr(C)]
pub struct Rows<'a, 'b> {
    bytes: &'a [u8],
    positions: &'b [u64],
    /// The words of a row, and the zero words before them in its leaf.
    row: usize,
    zeros: usize,
}

impl Rows<'_, '_> {
    /// The bytes of the `k`-th distinct position's row.
    #[inline(always)]
    fn row_bytes(&self, k: usize) -> Option<&[u8]> {
        let end = self.bytes.len().checked_sub(k.checked_mul(8 * self.row)?)?;
        self.bytes.get(end.checked_sub(8 * self.row)?..end)
    }

    /// Word `i` of the `k`-th distinct position's leaf; `0` past its end.
    #[inline(always)]
    fn leaf_word(&self, k: usize, i: usize) -> u64 {
        match i.checked_sub(self.zeros) {
            Some(at) => self.row_bytes(k).and_then(|row| word_at(row, 8 * at)).unwrap_or(0),
            None => 0,
        }
    }

    /// The leaf at `position`, a queried one, into `out`, zero prefix included; its full width.
    #[inline(never)]
    pub fn leaf(&self, position: u64, out: &mut [u64; MAX_LEAF_WORDS]) -> Option<usize> {
        let k = self.positions.iter().position(|&p| p == position)?;
        let width = self.zeros + self.row;
        for (i, slot) in out.get_mut(..width)?.iter_mut().enumerate() {
            *slot = self.leaf_word(k, i);
        }
        Some(width)
    }
}

/// `insD`: add `x` to the ascending `sorted[..n]` unless it is there; the new count.
#[inline(never)]
fn ins_d(sorted: &mut [u64; QUERY_CAP], n: usize, x: u64) -> usize {
    let mut i = 0;
    while i < n && sorted[i % QUERY_CAP] < x {
        i += 1;
    }
    if i < n && sorted[i % QUERY_CAP] == x {
        return n;
    }
    let mut j = n.min(QUERY_CAP - 1);
    while j > i {
        sorted[j % QUERY_CAP] = sorted[(j - 1) % QUERY_CAP];
        j -= 1;
    }
    sorted[i % QUERY_CAP] = x;
    n + 1
}

/// `require`.
#[inline(always)]
pub fn require(c: bool) -> Option<()> {
    if c { Some(()) } else { None }
}

/// `powOkW`: the low `bits` bits of the proof of work are zero.
#[inline(always)]
fn pow_ok_w(bits: u32, pow: u64) -> bool {
    if bits >= 64 {
        pow == 0
    } else {
        pow & ((1u64 << bits) - 1) == 0
    }
}

/// The largest round polynomial, `2^2 + 1` coefficients.
pub const MAX_COUNT: usize = 5;

impl<'a> TState<'a> {
    /// The start (`verify`'s `start`): the seed, the cursors at the proof's ends, no root.
    #[inline(always)]
    pub fn new(seed: State, proof: &'a [u8]) -> Self {
        Self {
            sponge: SpongeW {
                state: seed,
                pending: [Pending { x: ZERO, tag: 0 }; RATE_SCALARS],
                n_pending: 0,
                ground: None,
            },
            proof,
            roots: [RootW::default(); MAX_ROOTS],
            n_roots: 0,
        }
    }

    /// `nextScalar`: the front cursor's next scalar, unobserved, rejecting where the cursors meet or
    /// while a grind's challenge waits.
    #[inline(never)]
    fn next_scalar(&mut self) -> Option<EW> {
        if self.sponge.ground.is_some() {
            return None;
        }
        let (scalar, rest) = self.proof.split_first_chunk::<24>()?;
        self.proof = rest;
        Some(EW::new(word_at(scalar, 0)?, word_at(scalar, 8)?, word_at(scalar, 16)?))
    }

    /// The back cursor's next token: the last `n` bytes left.
    #[inline(always)]
    fn back(&mut self, n: usize) -> Option<&'a [u8]> {
        let (rest, token) = self.proof.split_at_checked(self.proof.len().checked_sub(n)?)?;
        self.proof = rest;
        Some(token)
    }

    /// The back cursor's next sibling.
    #[inline(never)]
    fn back_digest(&mut self) -> Option<Digest> {
        digest_words(self.back(32)?)
    }

    /// `readScalar`.
    #[inline(never)]
    pub fn read_scalar(&mut self) -> Option<EW> {
        let x = self.next_scalar()?;
        self.sponge.absorb(x, DS_OBSERVE);
        Some(x)
    }

    /// `readScalars`, as many as `out` holds.
    #[inline(never)]
    pub fn read_scalars(&mut self, out: &mut [EW]) -> Option<()> {
        for slot in out.iter_mut() {
            *slot = self.read_scalar()?;
        }
        Some(())
    }

    /// Read a digest from the front and absorb its low half then its high half, each zero-extended.
    #[inline(never)]
    pub fn read_digest(&mut self) -> Option<Digest> {
        require(self.sponge.ground.is_none())?;
        let (bytes, rest) = self.proof.split_first_chunk::<32>()?;
        let [w0, w1, w2, w3] = digest_words(bytes)?;
        self.proof = rest;
        self.sponge.absorb(EW::new(w0, w1, 0), DS_OBSERVE);
        self.sponge.absorb(EW::new(w2, w3, 0), DS_OBSERVE);
        Some([w0, w1, w2, w3])
    }

    /// `sampleChallenge`.
    #[inline(always)]
    pub fn sample_challenge(&mut self) -> EW {
        self.sponge.squeeze()
    }

    /// `sampleChallenges`, as many as `out` holds.
    #[inline(never)]
    pub fn sample_challenges(&mut self, out: &mut [EW]) {
        for slot in out.iter_mut() {
            *slot = self.sample_challenge();
        }
    }

    /// `grind bits`.
    #[inline(never)]
    pub fn grind(&mut self, bits: u32) -> Option<()> {
        if bits == 0 {
            return Some(());
        }
        let nonce = self.next_scalar()?;
        let pow = self.sponge.absorb_nonce(nonce);
        require(pow_ok_w(bits, pow))
    }

    /// `readCommitment height width row`: a digest and its Merkle tree shape.
    #[inline(never)]
    pub fn read_commitment(&mut self, height: u64, width: u64, row: u64) -> Option<()> {
        let digest = self.read_digest()?;
        let slot = self.roots.get_mut(self.n_roots)?;
        *slot = RootW {
            digest,
            height,
            width,
            row,
        };
        self.n_roots += 1;
        Some(())
    }

    /// A level of an opening: each of the level's `nodes`, ascending, hashed with its sibling, the
    /// next node or else the back cursor's next token, into `next`; the parents' count.
    #[inline(never)]
    fn climb_level(&mut self, nodes: &[Node], next: &mut [Node; QUERY_CAP]) -> Option<usize> {
        let (mut i, mut parents) = (0, 0);
        while let Some(node) = nodes.get(i) {
            i += 1;
            let sibling = match nodes.get(i) {
                Some(other) if other.key == node.key ^ 1 => {
                    i += 1;
                    other.digest
                }
                _ => self.back_digest()?,
            };
            let digest = if node.key % 2 == 0 {
                hash_pair(&node.digest, &sibling)
            } else {
                hash_pair(&sibling, &node.digest)
            };
            *next.get_mut(parents)? = Node {
                key: node.key >> 1,
                digest,
            };
            parents += 1;
        }
        Some(parents)
    }

    /// `queryOpenings i queries`: the opening of root `i` at `queries`, read from the back: the
    /// rows at the distinct positions, ascending, then level by level each sibling no path gives;
    /// every path climbs to the root. Its leaves.
    #[inline(never)]
    pub fn query_openings<'b>(&mut self, i: usize, queries: &[u64], m: &'b mut MerkleW) -> Option<Rows<'a, 'b>> {
        let root = *self.roots.get(..self.n_roots)?.get(i)?;
        let height = usize::try_from(root.height).ok()?;
        let (width, row) = (usize::try_from(root.width).ok()?, usize::try_from(root.row).ok()?);
        let zeros = width.checked_sub(row)?;
        require(width <= MAX_LEAF_WORDS)?;
        // `sortD`.
        let mut n = 0;
        for &q in queries {
            n = ins_d(&mut m.positions, n, q);
        }
        let MerkleW { positions, nodes } = m;
        let rows = Rows {
            bytes: self.back((8 * row).checked_mul(n)?)?,
            positions: positions.get(..n)?,
            row,
            zeros,
        };
        for (k, (node, &key)) in nodes[0].iter_mut().zip(rows.positions).enumerate() {
            *node = Node {
                key,
                digest: keccak256_words(width, 8 * width, |i| rows.leaf_word(k, i)),
            };
        }
        let mut level_n = n;
        for level in 0..height {
            let [even, odd] = &mut *nodes;
            let (level_nodes, next) = if level % 2 == 0 { (&*even, odd) } else { (&*odd, even) };
            level_n = self.climb_level(level_nodes.get(..level_n)?, next)?;
        }
        for node in nodes.get(height % 2)?.get(..level_n)? {
            require(digest_eq(&node.digest, &root.digest))?;
        }
        Some(rows)
    }

    /// `sumcheckRoundPoly count claim eq`: the round polynomial into `msg[..count]`.
    #[inline(never)]
    fn sumcheck_round_poly(
        &mut self,
        count: usize,
        claim: EW,
        eq: Option<EW>,
        msg: &mut [EW; MAX_COUNT],
    ) -> Option<()> {
        require((2..=MAX_COUNT).contains(&count))?;
        match eq {
            None => {
                msg[0] = self.read_scalar()?;
                let tail = msg.get_mut(2..count)?;
                self.read_scalars(tail)?;
                msg[1] = claim + sum_e(tail);
            }
            Some(eq_factor) => {
                let tail = msg.get_mut(1..count)?;
                self.read_scalars(tail)?;
                msg[0] = claim + eq_factor * sum_e(tail);
            }
        }
        Some(())
    }

    /// `sumcheck claim count equalities`: a round per entry of `out`, round `i`'s equality factor
    /// `equality(i)`; the challenges into `out`, and the final claim.
    #[inline(never)]
    pub fn sumcheck(
        &mut self,
        claim: EW,
        count: usize,
        equality: impl Fn(usize) -> Option<EW>,
        out: &mut [EW],
    ) -> Option<EW> {
        let mut claim = claim;
        let mut msg = [ZERO; MAX_COUNT];
        for (i, slot) in out.iter_mut().enumerate() {
            self.sumcheck_round_poly(count, claim, equality(i), &mut msg)?;
            let challenge = self.sample_challenge();
            *slot = challenge;
            claim = poly_eval(msg.get(..count)?, challenge);
        }
        Some(claim)
    }

    /// `sumcheckPlain claim count rounds`, `rounds` the length of `out`.
    #[inline(always)]
    pub fn sumcheck_plain(&mut self, claim: EW, count: usize, out: &mut [EW]) -> Option<EW> {
        self.sumcheck(claim, count, |_| None, out)
    }
}

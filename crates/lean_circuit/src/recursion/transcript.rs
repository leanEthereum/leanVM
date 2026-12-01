//! A child proof's transcript and Merkle openings, inside the recursion circuit.
//!
//! The transcript is the verifier's Keccak duplex sponge, a row per permutation: each row absorbs up to four scalars,
//! carries the nine lanes past the rate from the permutation before it by pulling that permutation's last output
//! tuple, and squeezes a challenge from its own first two output lanes.
//! Each scalar the proof sends becomes a wire at the row that absorbs it, so what the circuit computes with is what the
//! transcript hashed.
//!
//! A Merkle opening is a row per Keccak-256 block of the leaf, whose lanes become wires, a row per level of the path,
//! its direction a bit of the query position, and a row that matches the top node against the root.

use keccak256::STATE_LANES;
use verifier::{E, K, MerklePath, Proof, RATE_SCALARS};

use super::builder::{Builder, Call, Var, ZERO};
use super::tables::{
    BT_CHUNK, BT_ID, CD_OUT, CD_PREV, GR_ACT, GR_ACT_ID, GR_BITS, GR_LOW, GR_MASK, IN_IV, IN_OUT, IN_PI, IN_PUSH,
    IN_REQ, IN_STMT, IW_ID, IW_IV, IW_OUT, IW_PI, IW_REQ, Kind, LF_HAS_PREV, LF_IS_PAD, LF_PAD, LF_PREV, LF_PUSH,
    LF_REQ, LF_STATE, MK_B, MK_BIT, MK_CHILD, MK_REQ, MK_SIB, MR_CHILD, MR_ID, MR_PUSH, SP_CAP, SP_OUT, SP_PREV,
    SP_PUSH, SP_PUSH_OUT, SP_REQ, SP_SLOTS, SP_TAG, SP_USED,
};
use crate::programs::common::{PAD_FIRST, PAD_LAST, RATE_LANES};

/// The tag of an observed scalar.
const DS_OBSERVE: u64 = 1;
/// The tag of a proof-of-work nonce.
const DS_POW_NONCE: u64 = 4;

/// Where the proof's data comes from: a proof, or zeros of the right shape when only the circuit is wanted.
pub trait Source {
    /// The next scalar of the stream.
    fn next(&mut self) -> E;
    /// The next phase's Merkle paths: `count` of them, `height` siblings and `words` leaf words each.
    fn paths(&mut self, count: usize, height: usize, words: usize) -> Vec<MerklePath>;
    /// Whether the data was read in full and had the shape asked for: no scalar or phase left over, no path count,
    /// leaf or sibling count other than the protocol's.
    fn framed(&self) -> bool {
        true
    }
}

/// A proof's data, read in order.
pub struct ProofSource<'a> {
    proof: &'a Proof,
    stream: usize,
    phase: usize,
    /// Whether every read found the shape it asked for.
    shaped: bool,
}

impl<'a> ProofSource<'a> {
    /// The data of `proof`, from its start.
    pub fn new(proof: &'a Proof) -> Self {
        Self {
            proof,
            stream: 0,
            phase: 0,
            shaped: true,
        }
    }
}

impl Source for ProofSource<'_> {
    fn next(&mut self) -> E {
        let value = self.proof.stream.get(self.stream).copied();
        self.shaped &= value.is_some();
        self.stream += 1;
        value.unwrap_or(E::new(0, 0))
    }

    fn paths(&mut self, count: usize, height: usize, words: usize) -> Vec<MerklePath> {
        let paths = self.proof.merkle_openings.get(self.phase).cloned().unwrap_or_default();
        self.phase += 1;
        self.shaped &= paths.len() == count
            && paths
                .iter()
                .all(|p| p.leaf.len() == words && p.siblings.len() == height);
        // A proof of the wrong shape is read as zeros where it falls short; the circuit then fails on the values.
        (0..count)
            .map(|q| {
                let mut path = paths.get(q).cloned().unwrap_or_else(|| zero_path(height, words));
                path.leaf.resize(words, K(0));
                path.siblings.resize(height, [0; 32]);
                path
            })
            .collect()
    }

    fn framed(&self) -> bool {
        self.shaped && self.stream == self.proof.stream.len() && self.phase == self.proof.merkle_openings.len()
    }
}

fn zero_path(height: usize, words: usize) -> MerklePath {
    MerklePath {
        leaf_index: 0,
        leaf: vec![K(0); words],
        siblings: vec![[0; 32]; height],
    }
}

/// Zeros of every shape: the data that builds the circuit alone.
#[derive(Debug, Default)]
pub struct ShapeSource;

impl Source for ShapeSource {
    fn next(&mut self) -> E {
        E::new(0, 0)
    }

    fn paths(&mut self, count: usize, height: usize, words: usize) -> Vec<MerklePath> {
        vec![zero_path(height, words); count]
    }
}

/// A flat scalar stream with no Merkle openings, used for standalone Fiat-Shamir sumchecks such as deferred wiring.
pub struct StreamSource<'a> {
    scalars: &'a [E],
    pos: usize,
}

impl<'a> StreamSource<'a> {
    /// Start reading from `scalars`.
    pub fn new(scalars: &'a [E]) -> Self {
        Self { scalars, pos: 0 }
    }
}

impl Source for StreamSource<'_> {
    fn next(&mut self) -> E {
        let v = self.scalars.get(self.pos).copied().unwrap_or(E::new(0, 0));
        self.pos += 1;
        v
    }

    fn paths(&mut self, count: usize, height: usize, words: usize) -> Vec<MerklePath> {
        vec![zero_path(height, words); count]
    }

    fn framed(&self) -> bool {
        self.pos == self.scalars.len()
    }
}

/// A scalar waiting in the sponge's rate: an absorbed wire, or a nonce no row reads.
enum Pending {
    Value(Var),
    Nonce(E),
}

/// A query position the verifier sampled: its value in K, as a wire, and its bits, low first.
#[derive(Clone, Debug)]
pub struct Query {
    /// The position, an element of K.
    pub position: Var,
    /// Its bits, low first.
    pub bits: Vec<Var>,
}

/// The transcript of one child proof.
pub struct Transcript<'s> {
    source: &'s mut dyn Source,
    pending: Vec<Pending>,
    prev: Call,
    ground: Option<Var>,
    /// Optional boolean wire gating all verifier assertions, grinds, and Merkle root checks on this transcript.
    active: Option<Var>,
}

impl<'s> Transcript<'s> {
    /// The sponge started from the child's IV and its public input, the first output of `statement`: the `INIT` row.
    /// Returns the transcript and the public input's four lanes, as wires.
    pub fn new(b: &mut Builder, source: &'s mut dyn Source, iv: [u64; 4], statement: &Call) -> (Self, [Var; 4]) {
        let k = b.kind(Kind::Init);
        let row = b.row(k);
        let pi = &statement.output[..4];
        let mut input = [0u64; STATE_LANES];
        input[..4].copy_from_slice(&iv);
        input[4..8].copy_from_slice(pi);
        let call = b.keccak(input);
        b.read_wide(statement);
        for (l, &lane) in statement.output[..16].iter().enumerate() {
            b.set(k, row, IN_PI + l, lane);
        }
        b.set(k, row, IN_OUT, call.output[0]);
        b.set(k, row, IN_OUT + 1, call.output[1]);
        b.set_reg(k, row, IN_REQ, super::builder::id(call.exponent).0);
        b.set_reg(k, row, IN_STMT, super::builder::id(statement.exponent).0);
        for (i, &w) in iv.iter().enumerate() {
            b.set_reg(k, row, IN_IV + i, w);
        }
        let public = std::array::from_fn(|l| b.produce(k, row, l as u64, E::new(pi[l], 0), Some(IN_PUSH + l)));
        let tx = Self {
            source,
            pending: Vec::new(),
            prev: call,
            ground: None,
            active: None,
        };
        (tx, public)
    }

    /// Start a sponge whose 32-byte IV and 32-byte public input arrive as pairs of `E` wires: the `INIT_WIRE` row.
    pub fn from_wires(b: &mut Builder, source: &'s mut dyn Source, iv: [Var; 2], pi: [Var; 2]) -> Self {
        let k = b.kind(Kind::InitWire);
        let row = b.row(k);
        let inputs = [iv[0].clone(), iv[1].clone(), pi[0].clone(), pi[1].clone()];
        let mut keccak_in = [0u64; STATE_LANES];
        for (s, v) in inputs.iter().enumerate() {
            let val = v.value();
            keccak_in[2 * s] = val.c0;
            keccak_in[2 * s + 1] = val.c1;
            b.set_e(k, row, IW_IV + 2 * s, val);
            let w = b.wire_of(v);
            b.read(w, k, row, IW_ID + s);
        }
        let call = b.keccak(keccak_in);
        b.set(k, row, IW_OUT, call.output[0]);
        b.set(k, row, IW_OUT + 1, call.output[1]);
        b.set_reg(k, row, IW_REQ, super::builder::id(call.exponent).0);
        let _ = IW_PI;
        Self {
            source,
            pending: Vec::new(),
            prev: call,
            ground: None,
            active: None,
        }
    }

    /// Resume a transcript from a cloned capacity state (produced by [`Self::fork_cap_for_rates`]).
    pub fn resume(source: &'s mut dyn Source, prev: Call, active: Option<Var>) -> Self {
        Self {
            source,
            pending: Vec::new(),
            prev,
            ground: None,
            active,
        }
    }

    /// Gate all assertions, grinds, and Merkle root checks of this transcript by boolean wire `active`.
    pub fn set_active(&mut self, active: Var) {
        self.active = Some(active);
    }

    /// Whether the transcript is active in the witness currently being built.
    pub fn is_active(&self) -> bool {
        self.active.as_ref().is_none_or(|a| a.value() != ZERO)
    }

    /// Assert `a == c` (gated by `self.active` if present).
    pub fn assert_eq(&self, b: &mut Builder, a: &Var, c: &Var, what: &str) {
        match &self.active {
            None => b.assert_eq(a, c, what),
            Some(act) => b.assert_eq_if(act, a, c, what),
        }
    }

    /// Assert `v != 0` (gated by `self.active` if present).
    pub fn assert_nonzero(&self, b: &mut Builder, v: &Var, what: &str) {
        match &self.active {
            None => b.assert_nonzero(v, what),
            Some(act) => b.assert_nonzero_if(act, v, what),
        }
    }

    /// Duplicate the current sponge's nine carried capacity lanes onto four fresh request IDs via `CAP_DUP`, so four
    /// rate-specialized WHIR branches can continue from the exact same Fiat-Shamir state without extra Keccak calls.
    pub fn fork_cap_for_rates(self, b: &mut Builder) -> [Call; 4] {
        assert!(self.pending.is_empty(), "fork requires empty pending rate");
        assert!(self.ground.is_none(), "fork requires no unconsumed grind");
        let k = b.kind(Kind::CapDup);
        let row = b.row(k);
        for l in 0..9 {
            b.set(k, row, l, self.prev.output[16 + l]);
        }
        b.read_full(&self.prev);
        b.set_reg(k, row, CD_PREV, super::builder::id(self.prev.exponent).0);
        let base = b.requests.take(4);
        std::array::from_fn(|r| {
            let exp = base + r as u64;
            b.set_reg(k, row, CD_OUT + r, super::builder::id(exp).0);
            Call {
                exponent: exp,
                index: usize::MAX,
                output: self.prev.output,
            }
        })
    }

    /// Read a free witness scalar from the source as a `HINT` wire without absorbing it into the sponge.
    pub fn hint_scalar(&mut self, b: &mut Builder) -> Var {
        b.hint(self.source.next())
    }

    /// Absorb an already-computed wire/variable into the transcript by reading it from the source and constraining
    /// equality.
    pub fn observe_var(&mut self, b: &mut Builder, var: &Var) {
        let absorbed = self.next_scalar(b);
        b.assert_eq(&absorbed, var, "observe wire in transcript");
    }

    /// The next scalar of the proof, observed: a wire its duplex will push.
    pub fn next_scalar(&mut self, b: &mut Builder) -> Var {
        let value = self.source.next();
        if self.pending.len() == RATE_SCALARS {
            self.duplex(b, false, 0);
        }
        let v = b.unbound(value);
        self.pending.push(Pending::Value(v.clone()));
        v
    }

    /// The next `count` scalars.
    pub fn next_scalars(&mut self, b: &mut Builder, count: usize) -> Vec<Var> {
        (0..count).map(|_| self.next_scalar(b)).collect()
    }

    /// A challenge: the grind's output if one is waiting, else a duplex's.
    pub fn sample(&mut self, b: &mut Builder) -> Var {
        if let Some(v) = self.ground.take() {
            return v;
        }
        self.duplex(b, false, 0).expect("a duplex squeezes")
    }

    /// `count` challenges.
    pub fn samples(&mut self, b: &mut Builder, count: usize) -> Vec<Var> {
        (0..count).map(|_| self.sample(b)).collect()
    }

    /// A proof of work of `bits` bits: the nonce absorbed, a duplex whose output lane 2 has its low `bits` bits zero,
    /// and its first two lanes the next challenge.
    pub fn grind(&mut self, b: &mut Builder, bits: u32) {
        if bits == 0 {
            return;
        }
        let nonce = self.source.next();
        if self.pending.len() == RATE_SCALARS {
            self.duplex(b, false, 0);
        }
        self.pending.push(Pending::Nonce(nonce));
        self.ground = self.duplex(b, true, bits);
    }

    /// One permutation: a `SPONGE` row, or a `GRIND` row checking `bits` bits of output lane 2.
    /// Returns the squeezed challenge, a wire pushed only if read.
    fn duplex(&mut self, b: &mut Builder, grind: bool, bits: u32) -> Option<Var> {
        assert!(self.ground.is_none(), "a grind is followed by a challenge");
        let gated = grind && self.active.is_some();
        let kind = match (grind, gated) {
            (false, _) => Kind::Sponge,
            (true, false) => Kind::Grind,
            (true, true) => Kind::GrindGated,
        };
        let k = b.kind(kind);
        let row = b.row(k);
        let mut input = self.prev.output;
        input[..16].fill(0);
        for (s, pending) in std::mem::take(&mut self.pending).into_iter().enumerate() {
            let (value, tag) = match pending {
                Pending::Value(v) => {
                    b.bind(&v, k, row, s as u64, Some(SP_PUSH + s));
                    (v.value(), DS_OBSERVE)
                }
                Pending::Nonce(n) => (n, DS_POW_NONCE),
            };
            input[4 * s..4 * s + 4].copy_from_slice(&[value.c0, value.c1, 0, tag]);
            b.set_e(k, row, SP_SLOTS + 2 * s, value);
            b.set_reg(k, row, SP_USED + s, 1);
            b.set_reg(k, row, SP_TAG + s, tag);
        }
        for l in 0..9 {
            b.set(k, row, SP_CAP + l, self.prev.output[16 + l]);
        }
        b.read_full(&self.prev);
        b.set_reg(k, row, SP_PREV, super::builder::id(self.prev.exponent).0);
        let call = b.keccak(input);
        b.set_reg(k, row, SP_REQ, super::builder::id(call.exponent).0);
        let lanes = if grind { 16 } else { 2 };
        for l in 0..lanes {
            b.set(k, row, SP_OUT + l, call.output[l]);
        }
        if grind {
            b.read_wide(&call);
            let pow = call.output[2];
            for i in 0..64 {
                b.set(k, row, GR_BITS + i, pow >> i & 1);
                b.set_reg(k, row, GR_MASK + i, u64::from(i < bits as usize));
            }
            if gated {
                let low = if bits >= 64 { pow } else { pow & ((1u64 << bits) - 1) };
                let act = self.active.as_ref().expect("gated implies active");
                b.set(k, row, GR_LOW, low);
                b.set(k, row, GR_ACT, act.value().c0);
                let w = b.wire_of(act);
                b.read(w, k, row, GR_ACT_ID);
            }
            if self.is_active() {
                b.check(
                    bits >= 64 && pow == 0 || bits < 64 && pow & ((1 << bits) - 1) == 0,
                    "a grinding nonce",
                );
            }
        }
        self.prev = call;
        let challenge = E::new(call.output[0], call.output[1]);
        Some(b.produce(k, row, 4, challenge, Some(SP_PUSH_OUT)))
    }

    /// Record whether the proof was read in full and in the protocol's shape: a check on the values alone, since the
    /// circuit reads only what the protocol reads.
    pub fn finish(&self, b: &mut Builder) {
        if self.is_active() {
            b.check(
                self.source.framed(),
                "the child's proof is read in full, in the protocol's shape",
            );
        }
    }

    /// The positions of `count` queries into a domain of `2^depth` points, each sample's 128 bits cut into
    /// `128 / depth` positions of `depth` bits: a `BITS` row per sample.
    pub fn sample_queries(&mut self, b: &mut Builder, depth: usize, count: usize) -> Vec<Query> {
        assert!((1..=64).contains(&depth), "a position fits a word");
        let chunks = 128 / depth;
        let mut out = Vec::with_capacity(count);
        while out.len() < count {
            let sample = self.sample(b);
            let k = b.kind(Kind::Bits(depth));
            let row = b.row(k);
            let w = b.wire_of(&sample);
            b.read(w, k, row, BT_ID);
            let value = sample.value();
            let word = u128::from(value.c0) | u128::from(value.c1) << 64;
            for j in 0..128 {
                b.set(k, row, j, (word >> j) as u64 & 1);
            }
            for chunk in 0..chunks.min(count - out.len()) {
                let position = (word >> (chunk * depth)) as u64 & ((1u64 << (depth - 1) << 1) - 1);
                let position = b.produce(k, row, chunk as u64, E::new(position, 0), Some(BT_CHUNK + chunk));
                let bits = (0..depth)
                    .map(|i| {
                        let j = chunk * depth + i;
                        let bit = (word >> j) as u64 & 1;
                        b.produce(k, row, (chunks + j) as u64, E::new(bit, 0), Some(BT_CHUNK + chunks + j))
                    })
                    .collect();
                out.push(Query { position, bits });
            }
        }
        out
    }

    /// The next phase's openings at `queries` against `root` (its two halves): each leaf hashed, its path walked, its
    /// top node matched against the root.
    /// Returns each leaf's words, as wires.
    pub fn merkle(&mut self, b: &mut Builder, root: [&Var; 2], queries: &[Query], words: usize) -> Vec<Vec<Var>> {
        let outer = b.scope("merkle");
        let height = queries.first().map_or(0, |q| q.bits.len());
        let paths = self.source.paths(queries.len(), height, words);
        let root = [b.wire(root[0]), b.wire(root[1])];
        let out = queries
            .iter()
            .zip(&paths)
            .map(|(query, path)| {
                // The circuit hashes the path at the sampled position whatever the opening says; a native verifier
                // also rejects an opening that names another one.
                if self.is_active() {
                    b.check(
                        path.leaf_index == query.position.value().c0,
                        "a Merkle opening's position",
                    );
                }
                let (leaf, mut node) = hash_leaf(b, &path.leaf);
                for (level, sibling) in path.siblings.iter().enumerate() {
                    node = merkle_level(b, &node, sibling, &query.bits[level]);
                }
                if let Some(act) = &self.active {
                    let top_lanes = digest_of_call(b, &node);
                    let y = E::new(0, 1);
                    let top0 = top_lanes[0].clone() + top_lanes[1].scale(y);
                    let top1 = top_lanes[2].clone() + top_lanes[3].scale(y);
                    b.assert_eq_if(act, &top0, &root[0], "a Merkle root");
                    b.assert_eq_if(act, &top1, &root[1], "a Merkle root");
                } else {
                    let k = b.kind(Kind::Root);
                    let row = b.row(k);
                    b.read_wide(&node);
                    for (l, &lane) in node.output[..16].iter().enumerate() {
                        b.set(k, row, l, lane);
                    }
                    b.set_reg(k, row, MR_CHILD, super::builder::id(node.exponent).0);
                    for (h, half) in root.iter().enumerate() {
                        let w = b.wire_of(half);
                        b.read(w, k, row, MR_ID + h);
                        let v = half.value();
                        b.check(
                            v.c0 == node.output[2 * h] && v.c1 == node.output[2 * h + 1],
                            "a Merkle root",
                        );
                    }
                }
                leaf
            })
            .collect::<Vec<_>>();
        b.scope(outer);
        out
    }
}

/// Read the four 64-bit digest lanes of a Keccak `call` as `K`-embedded wires via `ROOT_GATED`.
pub(super) fn digest_of_call(b: &mut Builder, call: &Call) -> [Var; 4] {
    let k = b.kind(Kind::RootGated);
    let row = b.row(k);
    b.read_wide(call);
    for (l, &lane) in call.output[..16].iter().enumerate() {
        b.set(k, row, l, lane);
    }
    b.set_reg(k, row, MR_CHILD, super::builder::id(call.exponent).0);
    std::array::from_fn(|l| b.produce(k, row, l as u64, E::new(call.output[l], 0), Some(MR_PUSH + l)))
}

/// Keccak-256 of a leaf's words: a `LEAF` row per block, its data lanes pushed as wires.
/// Returns the words and the last block's call, whose first four output lanes are the digest.
pub(super) fn hash_leaf(b: &mut Builder, words: &[K]) -> (Vec<Var>, Call) {
    let blocks = words.len() / RATE_LANES + 1;
    let tail = words.len() - (blocks - 1) * RATE_LANES;
    let k = b.kind(Kind::Leaf);
    let mut out = Vec::with_capacity(words.len());
    let mut prev: Option<Call> = None;
    for block in 0..blocks {
        let row = b.row(k);
        let last = block + 1 == blocks;
        let mut lanes = [0u64; RATE_LANES];
        for (l, lane) in lanes.iter_mut().enumerate() {
            let i = block * RATE_LANES + l;
            if let Some(&word) = words.get(i) {
                *lane = word.0;
                out.push(b.produce(k, row, l as u64, E::from(word), Some(LF_PUSH + l)));
            } else {
                debug_assert!(last, "only the last block pads");
                let pad = if l == tail { PAD_FIRST } else { 0 } | if l == RATE_LANES - 1 { PAD_LAST } else { 0 };
                *lane = pad;
                b.set_reg(k, row, LF_IS_PAD + l, 1);
                b.set_reg(k, row, LF_PAD + l, pad);
            }
            b.set(k, row, l, *lane);
        }
        let mut input = prev.map_or([0; STATE_LANES], |c| c.output);
        if let Some(c) = &prev {
            for (l, &lane) in c.output.iter().enumerate() {
                b.set(k, row, LF_STATE + l, lane);
            }
            b.read_wide(c);
            b.read_full(c);
            b.set_reg(k, row, LF_HAS_PREV, 1);
            b.set_reg(k, row, LF_PREV, super::builder::id(c.exponent).0);
        }
        for (slot, &lane) in input.iter_mut().zip(&lanes) {
            *slot ^= lane;
        }
        let call = b.keccak(input);
        b.set_reg(k, row, LF_REQ, super::builder::id(call.exponent).0);
        prev = Some(call);
    }
    (out, prev.expect("a leaf has a block"))
}

/// One level of a path: the node, its sibling and the direction bit, hashed in order.
fn merkle_level(b: &mut Builder, node: &Call, sibling: &[u8; 32], bit: &Var) -> Call {
    let k = b.kind(Kind::Merkle);
    let row = b.row(k);
    b.read_wide(node);
    for (l, &lane) in node.output[..16].iter().enumerate() {
        b.set(k, row, l, lane);
    }
    let sib = crate::programs::common::lanes::<4>(sibling);
    for (l, &lane) in sib.iter().enumerate() {
        b.set(k, row, MK_SIB + l, lane);
    }
    let right = bit.value().c0 & 1 == 1;
    b.set(k, row, MK_B, u64::from(right));
    let w = b.wire_of(bit);
    b.read(w, k, row, MK_BIT);
    let digest = &node.output[..4];
    let (left, right) = if right { (&sib[..], digest) } else { (digest, &sib[..]) };
    let mut input = [0u64; STATE_LANES];
    input[..4].copy_from_slice(left);
    input[4..8].copy_from_slice(right);
    input[8] = PAD_FIRST;
    input[RATE_LANES - 1] = PAD_LAST;
    let call = b.keccak(input);
    b.set_reg(k, row, MK_REQ, super::builder::id(call.exponent).0);
    b.set_reg(k, row, MK_CHILD, super::builder::id(node.exponent).0);
    call
}

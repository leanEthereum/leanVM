//! What the programs share: lanes of hash inputs, request identifiers, the claim list's sponge and the statement.
//!
//! A program's public input is its statement, the leanVM aggregate's shape without the deferred bytecode claim.
//! It is the Keccak-256 of a domain seed, the leanXMSS claim list's digest, the leanSPHINCS one's and the DA digest, 32
//! bytes each.
//! A claim list's digest is the Keccak-256 of its claims, 64 bytes each, as the leanVM guest hashes it.

use keccak256::{RATE, STATE_LANES};
use verifier::K;
use verifier::circuit::{
    CallOutput, Channels, Direction, Expr, KeccakChannels, Structure, Table, TableBuilder, gpow, keccak_call,
    single_column,
};

use crate::witness::{CircuitWitness, TableWitness};

/// Keccak-256's first padding byte, in the low byte of its lane.
pub const PAD_FIRST: u64 = 0x01;
/// Keccak-256's last padding byte, the high byte of the rate's last lane.
pub const PAD_LAST: u64 = 0x80 << 56;
/// Lanes of the rate.
pub const RATE_LANES: usize = RATE / 8;

/// The 64-bit little-endian lanes of `bytes`, zero past them.
pub fn lanes<const N: usize>(bytes: &[u8]) -> [u64; N] {
    std::array::from_fn(|l| {
        let mut word = [0u8; 8];
        for (i, slot) in word.iter_mut().enumerate() {
            *slot = bytes.get(8 * l + i).copied().unwrap_or(0);
        }
        u64::from_le_bytes(word)
    })
}

/// The 32 bytes of four lanes.
pub fn bytes_of(lanes: [u64; 4]) -> [u8; 32] {
    let mut out = [0u8; 32];
    for (chunk, lane) in out.as_chunks_mut::<8>().0.iter_mut().zip(lanes) {
        *chunk = lane.to_le_bytes();
    }
    out
}

/// A Keccak-256 input that fits one block: `message` lanes, then the padding at byte `8 * message.len()`.
pub fn one_block<T: Clone>(message: &[T], constant: impl Fn(u64) -> T) -> [T; STATE_LANES] {
    assert!(message.len() < RATE_LANES, "a one-block message");
    let pad = |l: usize| {
        let first = if l == message.len() { PAD_FIRST } else { 0 };
        let last = if l == RATE_LANES - 1 { PAD_LAST } else { 0 };
        first | last
    };
    std::array::from_fn(|l| match message.get(l) {
        Some(lane) => lane.clone(),
        None => constant(pad(l)),
    })
}

/// A one-block input of polynomials.
pub fn one_block_expr(message: &[Expr]) -> [Expr; STATE_LANES] {
    one_block(message, |c| Expr::constant(K(c)))
}

/// A one-block input of values.
pub fn one_block_lanes(message: &[u64]) -> [u64; STATE_LANES] {
    one_block(message, |c| c)
}

/// Disjoint ranges of request identifiers: every call of a circuit is `g^e` for an `e` no other call shares.
/// The exponents start at 1, so every range's `e - 1` is an exponent too.
#[derive(Debug)]
pub struct Requests {
    next: u64,
}

impl Default for Requests {
    fn default() -> Self {
        Self { next: 1 }
    }
}

impl Requests {
    /// The first of `count` fresh exponents.
    pub fn take(&mut self, count: u64) -> u64 {
        let base = self.next;
        self.next += count;
        base
    }
}

/// `g^(base + stride z)`, the identifier of row `z`'s call among `stride` a row, as a structure column.
pub fn row_ids(base: u64, stride: u64, log_height: usize) -> Structure {
    Structure::gpow_index(base, stride, log_height)
}

/// The indicator of the rows other than row 0.
pub fn not_first(log_height: usize) -> Structure {
    Structure::constant(K(1)) + Structure::pattern(0, log_height)
}

/// The channels the programs share.
#[derive(Clone, Copy, Debug)]
pub struct SharedChannels {
    /// The public tuple's channel.
    pub public: K,
    /// The Keccak component's channels.
    pub keccak: KeccakChannels,
}

impl SharedChannels {
    /// Fresh channels.
    pub fn new(channels: &mut Channels) -> Self {
        Self {
            public: channels.fresh(),
            keccak: KeccakChannels::new(channels),
        }
    }
}

/// The claim list's sponge: a row per Keccak-256 block of the list's `64 n` bytes, each row the block's 17 lanes, the
/// 7 lanes after them (a claim may run into the next block), and the state entering the block.
/// Every claim is pushed once, keyed `g^j`, on the claim channel, from the row its first lane is in.
#[derive(Clone, Debug)]
pub struct ClaimList {
    /// The number of claims.
    pub claims: u64,
    /// The number of Keccak-256 blocks, and rows.
    pub blocks: u64,
    /// The request identifier exponent of block 0's call, block `b`'s the `b`-th after it.
    pub requests: u64,
    /// The sponge's table.
    pub table: usize,
    message: [Expr; RATE_LANES],
    next: [Expr; 7],
    state: [Expr; STATE_LANES],
}

/// Lanes a claim takes: the public key, then the message.
pub const CLAIM_LANES: usize = 8;

impl ClaimList {
    /// The sponge over `claims` claims: its table, appended to `tables`.
    pub fn build(
        tables: &mut Vec<Table>,
        shared: &SharedChannels,
        channels: &mut Channels,
        claim_channel: K,
        requests: &mut Requests,
        claims: u64,
    ) -> Self {
        assert!(claims > 0, "an empty list hashes the empty string, a constant");
        let stream = CLAIM_LANES as u64 * claims;
        let blocks = 8 * stream / RATE as u64 + 1;
        let base = requests.take(blocks);
        let wire = channels.fresh();
        let mut t = TableBuilder::new("claim list", blocks);
        let bits = t.log_height();
        let message: [Expr; RATE_LANES] = t.committed_array("m");
        let next: [Expr; 7] = t.committed_array("next");
        let state: [Expr; STATE_LANES] = t.committed_array("state");
        let not_first = t.structure("not first", not_first(bits));
        let last = t.structure("last", Structure::pattern(blocks - 1, bits));
        let first = t.structure("first", Structure::pattern(0, bits));
        let not_last = t.structure("not last", Structure::less_than(blocks - 1, bits));

        // Block 0 starts from the zero state.
        for lane in &state {
            t.constrain(&(&first * lane));
        }
        // The last block holds the padding past the stream.
        let end = (stream - 17 * (blocks - 1)) as usize;
        for (l, lane) in message.iter().enumerate().skip(end) {
            let first = if l == end { PAD_FIRST } else { 0 };
            let pad = first | if l == RATE_LANES - 1 { PAD_LAST } else { 0 };
            t.constrain(&(&last * &(lane.clone() + K(pad))));
        }
        // The seven lanes after a block are the next block's first seven.
        let ids = t.structure("id", Structure::gpow_index(0, 1, bits));
        let next_ids = t.structure("next id", Structure::gpow_index(1, 1, bits));
        let wire_tuple = |id: &Expr, lanes: &[Expr]| [vec![Expr::constant(wire), id.clone()], lanes.to_vec()].concat();
        t.flush(
            Direction::Push,
            "claim list: next lanes".into(),
            wire_tuple(&next_ids, &next),
            Some(&not_last),
        );
        t.flush(
            Direction::Pull,
            "claim list: first lanes".into(),
            wire_tuple(&ids, &message[..7]),
            Some(&not_first),
        );

        // The sponge: block b's call absorbs its lanes into the state the previous call left.
        let req = t.structure("req", row_ids(base, 1, bits));
        let prev_req = t.structure("previous req", row_ids(base - 1, 1, bits));
        let input: [Expr; STATE_LANES] = std::array::from_fn(|l| match message.get(l) {
            Some(m) => &state[l] + m,
            None => state[l].clone(),
        });
        verifier::circuit::keccak_inputs(&mut t, &shared.keccak, "claim list: block", &req, &input, None);
        let full = CallOutput::Full(Box::new(state.clone()));
        verifier::circuit::keccak_outputs(
            &mut t,
            &shared.keccak,
            "claim list: state",
            &prev_req,
            &full,
            Some(&not_first),
        );

        // The claims, by the class of the row index modulo 8: a period is 8 blocks of 17 lanes, 17 claims of 8.
        let extended: Vec<Expr> = message.iter().chain(&next).cloned().collect();
        for class in 0..8u64 {
            if bits < 3 && class >= 1 << bits {
                continue;
            }
            let selector = Structure::pattern(class, 3.min(bits));
            let first_claim = (17 * class).div_ceil(8);
            let last_claim = (17 * class + 16) / 8;
            for within in first_claim..=last_claim {
                let offset = (8 * within - 17 * class) as usize;
                // Claim `17 q + within` exists while `q < ceil((claims - within) / 17)`, the rows below 8 times that.
                let periods = claims.saturating_sub(within).div_ceil(17);
                let rows = (8 * periods).min(1 << bits);
                let gate = selector.times(&Structure::less_than(rows, bits));
                if gate.values(bits).iter().all(|&v| v == 0) {
                    continue;
                }
                let gate = t.structure(format!("claim gate {class}.{within}"), gate);
                let steps: Vec<u64> = (0..bits).map(|i| if i < 3 { 0 } else { 17 << (i - 3) }).collect();
                let id = t.structure(
                    format!("claim id {class}.{within}"),
                    Structure::gpow_affine(within, &steps),
                );
                let coords = [
                    vec![Expr::constant(claim_channel), id],
                    extended[offset..offset + CLAIM_LANES].to_vec(),
                ];
                t.flush(
                    Direction::Push,
                    format!("claim {class}.{within}"),
                    coords.concat(),
                    Some(&gate),
                );
            }
        }
        let table = tables.len();
        tables.push(t.build());
        Self {
            claims,
            blocks,
            requests: base,
            table,
            message,
            next,
            state,
        }
    }

    /// The request identifier of the last block's call, whose first four output lanes are the list's digest.
    pub fn final_request(&self) -> u64 {
        self.requests + self.blocks - 1
    }

    /// Fill the sponge's rows from the claims' lanes and record its calls.
    /// Returns the digest's lanes.
    pub fn fill(&self, witness: &mut CircuitWitness, claims: &[[u64; CLAIM_LANES]]) -> [u64; 4] {
        assert_eq!(claims.len() as u64, self.claims);
        let mut bytes: Vec<u8> = claims.iter().flatten().flat_map(|l| l.to_le_bytes()).collect();
        let digest = keccak256::hash(&bytes);
        let n = bytes.len();
        let blocks = self.blocks as usize;
        bytes.resize(blocks * RATE + 7 * 8, 0);
        bytes[n] ^= PAD_FIRST as u8;
        bytes[blocks * RATE - 1] ^= 0x80;
        // The lanes past the last block stay zero: the last row's next lanes are free.
        bytes[blocks * RATE..].fill(0);
        let mut state = [0u64; STATE_LANES];
        for b in 0..blocks {
            let block: [u64; RATE_LANES] = lanes(&bytes[b * RATE..]);
            let next: [u64; 7] = lanes(&bytes[(b + 1) * RATE..]);
            let t = &mut witness.tables[self.table];
            for (lane, &v) in self.message.iter().zip(&block) {
                t.set(b, lane, v);
            }
            for (lane, &v) in self.next.iter().zip(&next) {
                t.set(b, lane, v);
            }
            for (lane, &v) in self.state.iter().zip(&state) {
                t.set(b, lane, v);
            }
            let mut input = state;
            for (slot, &m) in input.iter_mut().zip(&block) {
                *slot ^= m;
            }
            let last = b + 1 == blocks;
            state = witness.keccak(gpow(self.requests + b as u64).0, input, true, !last);
        }
        let out = lanes::<4>(&digest);
        assert_eq!(&state[..4], &out, "the sponge is Keccak-256");
        out
    }
}

/// What a part of the statement is: a constant, or a claim list's digest, pulled from the list's last call.
#[derive(Clone, Debug)]
pub enum Part {
    Constant([u64; 4]),
    List(u64),
}

/// The statement: one row that pulls the public tuple and the claim lists' digests and hashes them.
#[derive(Clone, Debug)]
pub struct Statement {
    /// The statement's table.
    pub table: usize,
    /// The request identifier exponent of its call.
    pub request: u64,
    parts: [Part; 3],
    pulled: Vec<[Expr; 16]>,
    output: [Expr; 16],
}

/// The statement's first 32 bytes: a domain seed.
pub fn statement_seed() -> [u64; 4] {
    lanes(&keccak256::hash(b"leanCircuit statement v1"))
}

/// The digest of the empty claim list.
pub fn empty_list_digest() -> [u64; 4] {
    lanes(&keccak256::hash(&[]))
}

impl Statement {
    /// The statement over the leanXMSS list's digest, the leanSPHINCS list's and the DA digest.
    pub fn build(tables: &mut Vec<Table>, shared: &SharedChannels, requests: &mut Requests, parts: [Part; 3]) -> Self {
        let request = requests.take(1);
        let mut t = TableBuilder::new("statement", 1);
        let output: [Expr; 16] = t.committed_array("statement");
        let mut public = vec![Expr::constant(shared.public)];
        public.extend(output[..4].iter().cloned());
        t.pull("statement: public", public);
        let mut pulled = Vec::new();
        let mut message: Vec<Expr> = statement_seed().map(|l| Expr::constant(K(l))).to_vec();
        for (p, part) in parts.iter().enumerate() {
            match part {
                Part::Constant(lanes) => message.extend(lanes.map(|l| Expr::constant(K(l)))),
                Part::List(req) => {
                    let digest: [Expr; 16] = t.committed_array(&format!("digest {p}"));
                    let req = Expr::constant(gpow(*req));
                    let wide = CallOutput::Wide(Box::new(digest.clone()));
                    verifier::circuit::keccak_outputs(&mut t, &shared.keccak, "statement: list", &req, &wide, None);
                    message.extend(digest[..4].iter().cloned());
                    pulled.push(digest);
                }
            }
        }
        let req = Expr::constant(gpow(request));
        let input = one_block_expr(&message);
        keccak_call(
            &mut t,
            &shared.keccak,
            "statement",
            &req,
            &input,
            &CallOutput::Wide(Box::new(output.clone())),
            None,
        );
        let table = tables.len();
        tables.push(t.build());
        Self {
            table,
            request,
            parts,
            pulled,
            output,
        }
    }

    /// Fill the row from the parts' digests and record the call.
    /// Returns the public input.
    pub fn fill(&self, witness: &mut CircuitWitness, digests: [[u64; 4]; 3]) -> [u8; 32] {
        let mut message: Vec<u64> = statement_seed().to_vec();
        let mut pulled = self.pulled.iter();
        for (part, digest) in self.parts.iter().zip(digests) {
            if let Part::Constant(lanes) = part {
                assert_eq!(*lanes, digest, "a constant part is what it says");
            }
            message.extend(digest);
            if let Part::List(req) = part {
                let columns = pulled.next().expect("a column set per list");
                let call = witness
                    .keccak
                    .iter()
                    .find(|c| c.req == gpow(*req).0)
                    .expect("the list was filled first");
                let out = call.output;
                fill_lanes(&mut witness.tables[self.table], 0, columns, &out[..16]);
            }
        }
        let out = witness.keccak(gpow(self.request).0, one_block_lanes(&message), true, false);
        fill_lanes(&mut witness.tables[self.table], 0, &self.output, &out[..16]);
        bytes_of([out[0], out[1], out[2], out[3]])
    }
}

/// Set `columns` of row `row` to `values`.
pub fn fill_lanes(table: &mut TableWitness, row: usize, columns: &[Expr], values: &[u64]) {
    for (c, &v) in columns.iter().zip(values) {
        table.columns[single_column(c)][row] = v;
    }
}

/// The digest of a claim list, as the circuit's sponge computes it: the Keccak-256 of the claims' bytes.
pub fn list_digest(claims: &[[u64; CLAIM_LANES]]) -> [u64; 4] {
    let bytes: Vec<u8> = claims.iter().flatten().flat_map(|l| l.to_le_bytes()).collect();
    lanes(&keccak256::hash(&bytes))
}

/// A claim's lanes: the public key's 32 bytes, then the message's.
pub fn claim_lanes(public_key: &[u8; 32], message: &[u8; 32]) -> [u64; CLAIM_LANES] {
    lanes(&[&public_key[..], &message[..]].concat())
}

/// The statement a verifier recomputes from the claims, the public input of their proof.
pub fn native_statement(lists: [[u64; 4]; 2], da: [u64; 4]) -> [u8; 32] {
    let mut message: Vec<u64> = statement_seed().to_vec();
    message.extend(lists.iter().flatten());
    message.extend(da);
    let mut state = one_block_lanes(&message);
    keccak256::keccak_f(&mut state);
    bytes_of([state[0], state[1], state[2], state[3]])
}

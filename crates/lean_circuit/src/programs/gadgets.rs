//! The two gadgets leanXMSS and leanSPHINCS share: WOTS+C's chains, and a sponge two Keccak blocks a row.
//!
//! A gadget builds one table and states what its owner must push and pull to drive it: the owner's tuples are the
//! gadget's interface, and the bus is the only thing that joins them.

use keccak256::STATE_LANES;
use verifier::K;
use verifier::circuit::{
    CallOutput, Channels, Direction, Expr, Structure, Table, TableBuilder, gpow, keccak_call, keccak_inputs,
    keccak_outputs,
};

use super::common::{PAD_FIRST, PAD_LAST, RATE_LANES, Requests, SharedChannels, one_block, row_ids};
use super::fill::Fragment;

/// A lane of a hash input, as a polynomial in a table's columns or as its value: one description of an input serves
/// the circuit and its witness.
pub trait Lane: Clone {
    /// A constant lane.
    fn constant(c: u64) -> Self;
    /// The sum of two lanes, XOR on values.
    fn plus(&self, other: &Self) -> Self;
}

impl Lane for Expr {
    fn constant(c: u64) -> Self {
        Expr::constant(K(c))
    }
    fn plus(&self, other: &Self) -> Self {
        self + other
    }
}

impl Lane for u64 {
    fn constant(c: u64) -> Self {
        c
    }
    fn plus(&self, other: &Self) -> Self {
        self ^ other
    }
}

/// A scheme's WOTS+C chains with `w = 2`: chains of four positions and 128-bit encodings of 64 digits, which both
/// leanXMSS and leanSPHINCS use.
/// The scheme says how a group of 64 rows maps to its chains and what a step hashes.
///
/// Row `k` of a group holds the digit at bits `2 (63 - k)` and `2 (63 - k) + 1` of the 128-bit encoding, so the rows
/// recompose it by Horner's rule; the scheme says which chain that digit belongs to.
pub trait ChainScheme {
    /// The lanes of the one-time key that every step of every chain hashes, carried along the group's wire.
    const KEY_LANES: usize;
    /// The digits' sum over the active chains.
    const TARGET_SUM: u64;
    /// The chain of row `k` of a group, `None` for a row with no chain, whose digit is zero.
    fn chain_of_row(k: usize) -> Option<usize>;
    /// The lane value chain `chain`'s index contributes to its steps' input.
    fn tag(chain: usize) -> u64;
    /// The message lanes of the step of a chain that leaves position `step`: the key's lanes, the tag and the value,
    /// laid out as the scheme hashes them, one Keccak block.
    fn message<L: Lane>(key: &[L], tag: &L, step: usize, value: &[L; 2]) -> Vec<L>;
}

/// Rows of a group: one per digit of the encoding.
pub const GROUP: usize = 64;
/// Positions of a chain.
const POSITIONS: usize = 4;

/// The chains of `groups` one-time keys, a group of 64 rows each.
///
/// The rows of a group form one wire from row 0 to row 63, which carries the key's lanes, the product of `g^d` over
/// the digits `d`, and the encoding recomposed from them: its owner pushes the wire's start and pulls its end, where
/// the product must be `g^TARGET_SUM` (times `g^3` per row with no chain) and the recomposition the encoding.
/// A digit is a thermometer code `g_s = [d <= s]`, which gates the steps from the digit to the chain's end, and a
/// row's last value is the chain's end, pushed to the one-time key's sponge.
#[derive(Clone, Debug)]
pub struct Chains {
    /// The chains' table.
    pub table: usize,
    /// The exponent of the first step's request identifier.
    pub requests: u64,
    wire: K,
    /// The channel the chains' ends are pushed on.
    pub tip: K,
    key: Vec<Expr>,
    code: [Expr; 3],
    values: [[Expr; 2]; POSITIONS],
    product: Expr,
    acc: [Expr; 2],
    target: u64,
}

/// A digit's thermometer code: `g_s = [d <= s]`.
fn thermometer(d: u8) -> [u64; 3] {
    std::array::from_fn(|s| u64::from(usize::from(d) <= s))
}

impl Chains {
    /// The table of the chains of `groups` one-time keys.
    pub fn build<S: ChainScheme>(
        name: &str,
        tables: &mut Vec<Table>,
        shared: &SharedChannels,
        channels: &mut Channels,
        requests: &mut Requests,
        groups: u64,
    ) -> Self {
        let base = requests.take(3 * GROUP as u64 * groups);
        let (wire, tip) = (channels.fresh(), channels.fresh());
        let mut t = TableBuilder::new(name, GROUP as u64 * groups);
        let bits = t.log_height();
        let key: Vec<Expr> = (0..S::KEY_LANES).map(|l| t.committed(format!("key {l}"))).collect();
        let code: [Expr; 3] = std::array::from_fn(|s| t.boolean(format!("code {s}")));
        let values: [[Expr; 2]; POSITIONS] = std::array::from_fn(|s| t.committed_array(&format!("v{s}")));
        let product = t.committed("product");
        let acc: [Expr; 2] = t.committed_array("acc");

        // The structure of a group's rows: which hold a chain, its tag, and which half of the encoding they fold into.
        let class = |f: &dyn Fn(usize) -> u64| -> Structure {
            let values: Vec<K> = (0..GROUP).map(|k| K(f(k))).collect();
            Structure::by_low_bits(&values)
        };
        let active = |k: usize| u64::from(S::chain_of_row(k).is_some());
        let high = |k: usize| u64::from(k < GROUP / 2);
        let act = t.structure("active", class(&active));
        let tag = t.structure("tag", class(&|k| S::chain_of_row(k).map_or(0, S::tag)));
        let high_s = t.structure("high", class(&high));
        let high_act = t.structure("high active", class(&|k| high(k) * active(k)));
        let low_act = t.structure("low active", class(&|k| (1 - high(k)) * active(k)));
        let idle = (0..GROUP).filter(|&k| S::chain_of_row(k).is_none()).count();

        // A thermometer code, zero on a row with no chain, whose steps are then all off.
        t.constrain(&(&code[0] * &(code[1].clone() + K(1))));
        t.constrain(&(&code[1] * &(code[2].clone() + K(1))));
        for g in &code {
            t.constrain(&(&(act.clone() + K(1)) * g));
        }
        // The digit d = 3 - (g0 + g1 + g2), its two bits and g^d, each linear in the code.
        let low = Expr::one() + code[0].clone() + code[1].clone() + code[2].clone();
        let digit = low + &(Expr::one() + code[1].clone()) * K(2);
        let g_digit = Expr::constant(gpow(3))
            + &code[2] * (gpow(3) + gpow(2))
            + &code[1] * (gpow(2) + gpow(1))
            + &code[0] * (gpow(1) + gpow(0));
        let x2 = K(4);
        let acc_high = acc[1].clone() + &high_s * &(&acc[1] * (x2 + K(1))) + &high_act * &digit;
        let low_s = Expr::one() + high_s;
        let acc_low = acc[0].clone() + &low_s * &(&acc[0] * (x2 + K(1))) + &low_act * &digit;

        // The wire's identifiers skip one between groups, `g^(z + z / 64)`, so a group's end and the next group's start
        // never share one.
        let skip: Vec<u64> = (0..bits)
            .map(|k| (1 << k) + if k >= 6 { 1 << (k - 6) } else { 0 })
            .collect();
        let id = t.structure("id", row_ids(0, 1, bits));
        let wire_id = t.structure("wire id", Structure::gpow_affine(0, &skip));
        let next_wire_id = t.structure("next wire id", Structure::gpow_affine(1, &skip));
        let wire_in = [
            vec![
                Expr::constant(wire),
                wire_id,
                product.clone(),
                acc[0].clone(),
                acc[1].clone(),
            ],
            key.clone(),
        ];
        t.pull(format!("{name}: wire in"), wire_in.concat());
        let wire_out = [
            vec![
                Expr::constant(wire),
                next_wire_id,
                &product * &g_digit,
                acc_low,
                acc_high,
            ],
            key.clone(),
        ];
        t.push(format!("{name}: wire out"), wire_out.concat());
        let tip_tuple = vec![Expr::constant(tip), id, values[3][0].clone(), values[3][1].clone()];
        t.flush(Direction::Push, format!("{name}: tip"), tip_tuple, Some(&act));
        for s in 0..POSITIONS - 1 {
            let req = t.structure(format!("step req {s}"), row_ids(base + s as u64, 3, bits));
            let message = S::message(&key, &tag, s, &values[s]);
            let input = one_block(&message, |c| Expr::constant(K(c)));
            let output = CallOutput::Digest16(values[s + 1].clone());
            keccak_call(
                &mut t,
                &shared.keccak,
                &format!("{name}: step {s}"),
                &req,
                &input,
                &output,
                Some(&code[s]),
            );
        }
        let table = tables.len();
        tables.push(t.build());
        Self {
            table,
            requests: base,
            wire,
            tip,
            key,
            code,
            values,
            product,
            acc,
            target: S::TARGET_SUM + 3 * idle as u64,
        }
    }

    /// The exponents of the identifiers of group `w`'s start and end: `65 w` and `65 w + 64`.
    pub fn wire_exponents(group: u64) -> (u64, u64) {
        (65 * group, 65 * group + 64)
    }

    /// The tuple the owner pushes to start group `w`, `id = g^(65 w)`, with the key's lanes.
    pub fn start(&self, id: Expr, key: &[Expr]) -> Vec<Expr> {
        [
            vec![Expr::constant(self.wire), id, Expr::one(), Expr::zero(), Expr::zero()],
            key.to_vec(),
        ]
        .concat()
    }

    /// The tuple the owner pulls at the end of group `w`, `id = g^(65 w + 64)`: the target sum met, the encoding
    /// recomposed, and the key unchanged.
    pub fn end(&self, id: Expr, encoding: &[Expr; 2], key: &[Expr]) -> Vec<Expr> {
        let target = Expr::constant(gpow(self.target));
        [
            vec![
                Expr::constant(self.wire),
                id,
                target,
                encoding[0].clone(),
                encoding[1].clone(),
            ],
            key.to_vec(),
        ]
        .concat()
    }

    /// The exponent of the identifier of chain `chain`'s end in group `group`, which the sponge pulls.
    pub fn tip_exponent<S: ChainScheme>(group: u64, chain: usize) -> u64 {
        let k = (0..GROUP)
            .find(|&k| S::chain_of_row(k) == Some(chain))
            .expect("every chain has a row");
        GROUP as u64 * group + k as u64
    }

    /// Fill group `group`'s rows into table slot `slot` of `fragment`, its calls with them: the key's lane values,
    /// each chain's digit and its value at that position.
    /// Returns each chain's end.
    pub fn fill<S: ChainScheme>(
        &self,
        fragment: &mut Fragment,
        slot: usize,
        group: u64,
        key: &[u64],
        digits: &[u8],
        starts: &[[u64; 2]],
    ) -> Vec<[u64; 2]> {
        let mut tips = vec![[0u64; 2]; digits.len()];
        let (mut product, mut acc) = (K(1), [0u64; 2]);
        for k in 0..GROUP {
            let row = fragment.row(slot);
            fragment.set_all(slot, row, &self.key, key);
            fragment.set(slot, row, &self.product, product.0);
            fragment.set_all(slot, row, &self.acc, &acc);
            let z = GROUP as u64 * group + k as u64;
            let (d, chain) = match S::chain_of_row(k) {
                Some(chain) => (digits[chain], Some(chain)),
                None => (3, None),
            };
            if let Some(chain) = chain {
                fragment.set_all(slot, row, &self.code, &thermometer(d));
                let tag = S::tag(chain);
                let mut value = starts[chain];
                for s in usize::from(d)..POSITIONS {
                    fragment.set_all(slot, row, &self.values[s], &value);
                    if s + 1 < POSITIONS {
                        let message = S::message(key, &tag, s, &value);
                        let req = gpow(self.requests + 3 * z + s as u64).0;
                        let next = fragment.call(req, one_block(&message, |c| c), false, false);
                        value = [next[0], next[1]];
                    }
                }
                tips[chain] = value;
            }
            product = product * gpow(u64::from(d));
            let digit = if chain.is_some() { u64::from(d) } else { 0 };
            if k < GROUP / 2 {
                acc[1] = acc[1] << 2 | digit;
            } else {
                acc[0] = acc[0] << 2 | digit;
            }
        }
        assert_eq!(product, gpow(self.target), "the digits meet the target sum");
        tips
    }
}

/// A lane of a sponge's header: pulled from the owner's header tuple, or a constant.
#[derive(Clone, Copy, Debug)]
pub enum HeaderLane {
    /// A lane the owner's header tuple gives.
    Pulled,
    /// A constant lane.
    Constant(u64),
}

/// Keccak-256 over messages of a fixed shape, two blocks a row: a header, then `items` values of two lanes each, which
/// the sponge pulls from an item channel, each keyed by an identifier the scheme gives.
///
/// Group `w` of `rows` rows hashes one message: its owner pushes the header's pulled lanes keyed `g^w`, and reads the
/// digest from the last block's call.
#[derive(Clone, Debug)]
pub struct Sponge {
    /// The sponge's table.
    pub table: usize,
    /// The exponent of the first call's request identifier.
    pub requests: u64,
    /// Rows a message takes.
    pub rows: usize,
    /// The channel of the owner's header tuple.
    pub header_channel: K,
    message: Vec<Expr>,
    state: [Expr; STATE_LANES],
    middle: [Expr; STATE_LANES],
    stream: usize,
    wide_digest: bool,
}

/// Lanes of a sponge row: two blocks of the rate.
pub const SPONGE_LANES: usize = 2 * RATE_LANES;

/// What an owner adds to a sponge's table, given its message columns.
pub type Extension<'a> = dyn Fn(&mut TableBuilder, &[Expr]) + 'a;

/// The shape of a sponge's messages.
pub struct SpongeShape<'a> {
    /// The table's name.
    pub name: &'a str,
    /// The number of messages.
    pub groups: u64,
    /// The header's lanes.
    pub header: &'a [HeaderLane],
    /// The number of two-lane items after the header.
    pub items: usize,
    /// The channel the items are pulled from.
    pub item_channel: K,
    /// The exponent of item `i` of group `w`'s identifier: `stride * w + offset(i)`.
    pub item_stride: u64,
    /// The offset part of an item's identifier exponent.
    pub item_offset: &'a dyn Fn(usize) -> u64,
    /// Lanes of free data after the items, which the message carries and nothing pulls.
    pub free: usize,
    /// Whether the consumer of the digest reads 32 bytes, rather than 16.
    pub wide_digest: bool,
    /// What the owner adds to the sponge's table, from its message columns: more columns, constraints and flushes.
    pub extend: Option<&'a Extension<'a>>,
}

impl Sponge {
    /// The table of the sponge over `shape`'s messages.
    pub fn build(
        tables: &mut Vec<Table>,
        shared: &SharedChannels,
        channels: &mut Channels,
        requests: &mut Requests,
        shape: &SpongeShape,
    ) -> Self {
        let name = shape.name;
        let stream = shape.header.len() + 2 * shape.items + shape.free;
        assert!(shape.header.len().is_multiple_of(2), "the items start on a cell");
        let blocks = (8 * stream + 1).div_ceil(8 * RATE_LANES);
        let rows = blocks / 2;
        assert!(
            blocks == 2 * rows && rows.is_power_of_two(),
            "a message of a power of two of block pairs"
        );
        let row_bits = rows.trailing_zeros() as usize;
        let base = requests.take(2 * rows as u64 * shape.groups);
        let header_channel = channels.fresh();
        let mut t = TableBuilder::new(name, rows as u64 * shape.groups);
        let bits = t.log_height();
        let message: Vec<Expr> = (0..SPONGE_LANES).map(|l| t.committed(format!("m{l}"))).collect();
        let state: [Expr; STATE_LANES] = t.committed_array("state");
        let middle: [Expr; STATE_LANES] = t.committed_array("middle");
        let active_rows = Structure::less_than(rows as u64 * shape.groups, bits);
        let class = |b: usize| Structure::pattern(b as u64, row_bits);
        let first = t.structure("first", class(0));
        let not_first = t.structure("not first", Structure::constant(K(1)) + class(0));
        for lane in &state {
            t.constrain(&(&first * lane));
        }

        // The header, in row 0's first lanes.
        let mut pulled = vec![Expr::constant(header_channel)];
        let group_id = t.structure("group id", Structure::gpow_affine(0, &high_steps(row_bits, 1, bits)));
        pulled.push(group_id);
        for (l, lane) in shape.header.iter().enumerate() {
            match lane {
                HeaderLane::Pulled => pulled.push(message[l].clone()),
                HeaderLane::Constant(c) => t.constrain(&(&first * &(message[l].clone() + K(*c)))),
            }
        }
        // A header of constants alone has nothing to pull.
        if pulled.len() > 2 {
            t.flush(Direction::Pull, format!("{name}: header"), pulled, Some(&first));
        }

        // The message's end: the padding, on the active rows of the row it falls in.
        let total = blocks * RATE_LANES;
        for b in 0..rows {
            let padding: Vec<(usize, u64)> = (0..SPONGE_LANES)
                .filter(|l| SPONGE_LANES * b + l >= stream)
                .map(|l| {
                    let at = SPONGE_LANES * b + l;
                    let first = if at == stream { PAD_FIRST } else { 0 };
                    (l, first | if at == total - 1 { PAD_LAST } else { 0 })
                })
                .collect();
            if padding.is_empty() {
                continue;
            }
            let selector = t.structure(format!("padding row {b}"), class(b).times(&active_rows));
            for (l, pad) in padding {
                t.constrain(&(&selector * &(message[l].clone() + K(pad))));
            }
        }

        // The items, a cell each: cell k of row b is cell 17 b + k of the message.
        let header_cells = shape.header.len() / 2;
        for k in 0..RATE_LANES {
            let item = |b: usize| {
                (RATE_LANES * b + k)
                    .checked_sub(header_cells)
                    .filter(|&i| i < shape.items)
            };
            let valid: Vec<K> = (0..rows).map(|b| K(u64::from(item(b).is_some()))).collect();
            if valid.iter().all(|&v| v == K(0)) {
                continue;
            }
            let offsets: Vec<K> = (0..rows)
                .map(|b| gpow(item(b).map_or(0, |i| (shape.item_offset)(i))))
                .collect();
            let gate = t.structure(format!("item gate {k}"), Structure::by_low_bits(&valid));
            let id = Structure::gpow_affine(0, &high_steps(row_bits, shape.item_stride, bits))
                .times(&Structure::by_low_bits(&offsets));
            let id = t.structure(format!("item id {k}"), id);
            let tuple = vec![
                Expr::constant(shape.item_channel),
                id,
                message[2 * k].clone(),
                message[2 * k + 1].clone(),
            ];
            t.flush(Direction::Pull, format!("{name}: item {k}"), tuple, Some(&gate));
        }

        // Two blocks a row, the state carried from row to row.
        let absorb = |state: &[Expr; STATE_LANES], m: &[Expr]| -> [Expr; STATE_LANES] {
            std::array::from_fn(|l| match m.get(l) {
                Some(m) => &state[l] + m,
                None => state[l].clone(),
            })
        };
        let req_a = t.structure("req a", row_ids(base, 2, bits));
        let req_b = t.structure("req b", row_ids(base + 1, 2, bits));
        let req_prev = t.structure("req previous b", row_ids(base - 1, 2, bits));
        let k = &shared.keccak;
        let full_middle = CallOutput::Full(Box::new(middle.clone()));
        keccak_call(
            &mut t,
            k,
            &format!("{name}: block a"),
            &req_a,
            &absorb(&state, &message[..RATE_LANES]),
            &full_middle,
            None,
        );
        keccak_inputs(
            &mut t,
            k,
            &format!("{name}: block b"),
            &req_b,
            &absorb(&middle, &message[RATE_LANES..]),
            None,
        );
        let carried = CallOutput::Full(Box::new(state.clone()));
        keccak_outputs(
            &mut t,
            k,
            &format!("{name}: state"),
            &req_prev,
            &carried,
            Some(&not_first),
        );
        if let Some(extend) = shape.extend {
            extend(&mut t, &message);
        }
        let table = tables.len();
        tables.push(t.build());
        Self {
            table,
            requests: base,
            rows,
            header_channel,
            message,
            state,
            middle,
            stream,
            wide_digest: shape.wide_digest,
        }
    }

    /// The exponent of group `w`'s last call, whose first two output lanes are its digest.
    pub fn digest_request(&self, group: u64) -> u64 {
        self.requests + 2 * (self.rows as u64 * group + self.rows as u64 - 1) + 1
    }

    /// The exponents of the digest calls of the groups, `g^(base + stride w)` with this base and stride.
    pub fn digest_requests(&self) -> (u64, u64) {
        (self.digest_request(0), 2 * self.rows as u64)
    }

    /// Fill group `group`'s rows into table slot `slot` of `fragment`, and its calls: the message's lanes, header,
    /// items then free data.
    /// Returns the last call's output, whose first lanes are the digest, and the group's first row in the fragment.
    pub fn fill(&self, fragment: &mut Fragment, slot: usize, group: u64, lanes: &[u64]) -> ([u64; STATE_LANES], usize) {
        assert_eq!(lanes.len(), self.stream, "a message of the sponge's shape");
        let total = 2 * self.rows * RATE_LANES;
        let blocks = (8 * self.stream + 1).div_ceil(8 * RATE_LANES);
        let mut stream = lanes.to_vec();
        stream.resize(total, 0);
        stream[self.stream] ^= PAD_FIRST;
        stream[blocks * RATE_LANES - 1] ^= PAD_LAST;
        let mut state = [0u64; STATE_LANES];
        let absorb = |state: [u64; STATE_LANES], m: &[u64]| -> [u64; STATE_LANES] {
            std::array::from_fn(|l| state[l] ^ m.get(l).copied().unwrap_or(0))
        };
        let mut first = 0;
        for b in 0..self.rows {
            let row = fragment.row(slot);
            if b == 0 {
                first = row;
            }
            let z = self.rows as u64 * group + b as u64;
            let m = &stream[SPONGE_LANES * b..SPONGE_LANES * (b + 1)];
            fragment.set_all(slot, row, &self.message, m);
            fragment.set_all(slot, row, &self.state, &state);
            let middle = fragment.call(
                gpow(self.requests + 2 * z).0,
                absorb(state, &m[..RATE_LANES]),
                true,
                true,
            );
            fragment.set_all(slot, row, &self.middle, &middle);
            let last = b + 1 == self.rows;
            let wide = !last || self.wide_digest;
            state = fragment.call(
                gpow(self.requests + 2 * z + 1).0,
                absorb(middle, &m[RATE_LANES..]),
                wide,
                !last,
            );
        }
        let bytes: Vec<u8> = lanes.iter().flat_map(|l| l.to_le_bytes()).collect();
        let digest = keccak256::hash(&bytes);
        assert_eq!(&digest[..8], &state[0].to_le_bytes(), "the sponge is Keccak-256");
        (state, first)
    }
}

/// The row-index steps of `g^(stride * (z >> shift))` over `bits` bits.
pub fn high_steps(shift: usize, stride: u64, bits: usize) -> Vec<u64> {
    (0..bits)
        .map(|i| if i < shift { 0 } else { stride << (i - shift) })
        .collect()
}

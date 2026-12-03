//! The recorder every part of the recursion circuit writes through: wires that carry extension-field values from the
//! row that makes them to the rows that read them, and the rows of the tables that make and read them.
//!
//! A wire is made once, by one *producer* slot of one row, which pushes `(W, id, v0, v1)` on the wire channel `W`,
//! `id = g^e` affine in its row index.
//! A row that reads it pulls the same tuple, `id` a registered column: the wiring, like leanVM's bytecode, is part of
//! the circuit.
//! A wire read by several rows goes through `DUP` rows, each pulling it once and pushing up to four copies; a wire read
//! by none is pulled by a `DUP` row that pushes nothing, or not pushed at all if its producer's push is gated.
//! The bus then balances exactly when every reader holds what its producer pushed.
//!
//! A variable is a linear combination of wires with extension-field constants: sums and constant multiples cost
//! nothing, and only the operands of a product, the terms of an assertion and the values a table reads become wires,
//! through `LIN` rows when they are not one already.
//!
//! Every row records its values as it is made, so the same code builds the circuit and its witness.
//! The circuit depends on the child's shape alone: no choice of row, column or constant ever reads a value.

use std::collections::HashMap;

use smallvec::{SmallVec, smallvec};

use keccak256::STATE_LANES;
use verifier::circuit::{
    Channels, Column, Expr, KeccakChannels, Structure, Table, TableBuilder, gpow, keccak_component,
};
use verifier::{E, K};

use super::tables::{Def, Kind};
use crate::programs::common::Requests;
use crate::witness::{CircuitWitness, KeccakCall, TableWitness};

/// One in the extension field.
pub const ONE: E = E::new(1, 0);
/// Zero in the extension field.
pub const ZERO: E = E::new(0, 0);

/// A wire's index.
pub type Wire = u32;

/// A slot of a row whose registered column holds a wire's identifier, or a producer's push gate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Endpoint {
    /// The table kind.
    pub kind: usize,
    /// The row.
    pub row: u32,
    /// The registered column.
    pub column: u16,
}

#[derive(Clone, Debug)]
struct WireInfo {
    value: E,
    /// The exponent of its producer slot's identifier.
    exponent: u64,
    /// The producer's push gate, if its push is gated; else the push is unconditional.
    gate: Option<Endpoint>,
    /// The phase that made it, which its copies are charged to.
    scope: usize,
}

/// The `DUP` rows a resolution made, as the wire each copies; the wiring is fixed, so a witness of the same circuit
/// makes the same rows and only their values change.
#[derive(Clone, Debug, Default)]
pub struct DupPlan {
    /// The wire each `DUP` row copies, in row order.
    pub sources: Vec<u32>,
    /// The wires and reads the resolution saw.
    pub wires: usize,
    /// The reads.
    pub reads: usize,
}

/// What [`Builder::finish_padded`] returns: the tables, the Keccak table's index, the witness, the profile, the row
/// counts per kind, and the resolved wiring's `DUP` rows.
pub type PaddedFinish = (
    Vec<Table>,
    usize,
    CircuitWitness,
    Profile,
    Vec<(Kind, usize)>,
    Option<std::sync::Arc<DupPlan>>,
);

/// A combination's terms: most have one or two.
type Terms = SmallVec<[(E, Wire); 2]>;

/// A linear combination of wires, `sum c_i w_i + constant`, with its value.
#[derive(Clone, Debug)]
pub struct Var {
    terms: Terms,
    constant: E,
    value: E,
}

impl Var {
    /// The constant `c`.
    pub fn constant(c: E) -> Self {
        Self {
            terms: Terms::new(),
            constant: c,
            value: c,
        }
    }

    /// The constant zero.
    pub fn zero() -> Self {
        Self::constant(ZERO)
    }

    /// The constant one.
    pub fn one() -> Self {
        Self::constant(ONE)
    }

    /// Its value in the witness being built.
    pub fn value(&self) -> E {
        self.value
    }

    /// Whether it is a constant, with no wire.
    pub fn is_constant(&self) -> bool {
        self.terms.is_empty()
    }

    /// The constant it is, if it is one.
    pub fn as_constant(&self) -> Option<E> {
        self.is_constant().then_some(self.constant)
    }

    /// `c * self`.
    pub fn scale(&self, c: E) -> Self {
        if c == ZERO {
            return Self::zero();
        }
        Self {
            terms: self.terms.iter().map(|&(k, w)| (k * c, w)).collect(),
            constant: self.constant * c,
            value: self.value * c,
        }
    }

    /// `c * self` for `c` in the base field.
    pub fn scale_k(&self, c: K) -> Self {
        self.scale(E::from(c))
    }

    fn wire(w: Wire, value: E) -> Self {
        Self {
            terms: smallvec![(ONE, w)],
            constant: ZERO,
            value,
        }
    }

    /// The wire it is, if it is exactly one wire.
    fn as_wire(&self) -> Option<Wire> {
        match self.terms[..] {
            [(c, w)] if c == ONE && self.constant == ZERO => Some(w),
            _ => None,
        }
    }

    /// The terms with each wire once and no zero coefficient, in a fixed order.
    fn normalized_terms(&self) -> Terms {
        let mut map: SmallVec<[(Wire, E); 4]> = SmallVec::with_capacity(self.terms.len());
        if self.terms.len() <= 32 {
            for &(c, w) in &self.terms {
                match map.iter_mut().find(|(x, _)| *x == w) {
                    Some(entry) => entry.1 += c,
                    None => map.push((w, c)),
                }
            }
        } else {
            let mut index: HashMap<Wire, usize> = HashMap::with_capacity(self.terms.len());
            for &(c, w) in &self.terms {
                match index.get(&w) {
                    Some(&i) => map[i].1 += c,
                    None => {
                        index.insert(w, map.len());
                        map.push((w, c));
                    }
                }
            }
        }
        map.into_iter()
            .filter(|&(_, c)| c != ZERO)
            .map(|(w, c)| (c, w))
            .collect()
    }
}

impl std::ops::Add<&Var> for &Var {
    type Output = Var;
    fn add(self, other: &Var) -> Var {
        let mut terms = self.terms.clone();
        terms.extend_from_slice(&other.terms);
        Var {
            terms,
            constant: self.constant + other.constant,
            value: self.value + other.value,
        }
    }
}

impl std::ops::Add for Var {
    type Output = Var;
    fn add(mut self, other: Var) -> Var {
        self.terms.extend(other.terms);
        self.constant += other.constant;
        self.value += other.value;
        self
    }
}

impl std::ops::AddAssign<&Var> for Var {
    fn add_assign(&mut self, other: &Var) {
        self.terms.extend_from_slice(&other.terms);
        self.constant += other.constant;
        self.value += other.value;
    }
}

impl std::ops::Add<E> for Var {
    type Output = Var;
    fn add(mut self, c: E) -> Var {
        self.constant += c;
        self.value += c;
        self
    }
}

/// A combination as a key: its terms' coefficients and wires, its constant.
type Combination = (SmallVec<[(u64, u64, Wire); 2]>, u64, u64);

/// A fast hasher for the builder's own keys (wire indices and field limbs): FxHash's multiply-rotate.
#[derive(Default, Clone, Copy)]
pub(crate) struct FxHasher(u64);

impl std::hash::Hasher for FxHasher {
    fn write(&mut self, bytes: &[u8]) {
        for chunk in bytes.chunks(8) {
            let mut b = [0u8; 8];
            b[..chunk.len()].copy_from_slice(chunk);
            self.write_u64(u64::from_le_bytes(b));
        }
    }
    fn write_u64(&mut self, x: u64) {
        self.0 = (self.0.rotate_left(5) ^ x).wrapping_mul(0x51_7c_c1_b7_27_22_0a_95);
    }
    fn write_u32(&mut self, x: u32) {
        self.write_u64(u64::from(x));
    }
    fn write_usize(&mut self, x: usize) {
        self.write_u64(x as u64);
    }
    fn finish(&self) -> u64 {
        self.0
    }
}

type FxMap<K, V> = HashMap<K, V, std::hash::BuildHasherDefault<FxHasher>>;

/// Rows per phase and kind: where the circuit's size goes.
pub type Profile = Vec<(String, String, u64)>;

/// A table's rows as they are recorded: committed values and registered values, both row-major.
#[derive(Clone, Debug, Default)]
pub(crate) struct Rec {
    /// The committed values, row-major.
    pub committed: Vec<u64>,
    /// The registered values, row-major.
    pub registered: Vec<u64>,
    /// The rows so far.
    pub rows: u32,
}

/// One recorded call to the Keccak component, which a later row may still claim more outputs of.
#[derive(Clone, Copy, Debug)]
pub struct Call {
    /// The exponent of its request identifier, `req = g^e`.
    pub exponent: u64,
    /// Its index among the recorded calls.
    pub index: usize,
    /// Its output lanes.
    pub output: [u64; STATE_LANES],
}

/// `g^e` for `e < 2^48`, by four tables of `2^12` powers: three products instead of a square-and-multiply.
pub fn id(e: u64) -> K {
    static TABLES: std::sync::OnceLock<Vec<[K; 4096]>> = std::sync::OnceLock::new();
    let tables = TABLES.get_or_init(|| {
        (0..4)
            .map(|level| {
                let step = gpow(1u64 << (12 * level));
                let mut table = [K(1); 4096];
                for i in 1..4096 {
                    table[i] = table[i - 1] * step;
                }
                table
            })
            .collect()
    });
    assert!(e < 1 << 48, "an exponent of the recursion circuit");
    (0..4).fold(K(1), |acc, level| {
        acc * tables[level][(e >> (12 * level)) as usize & 4095]
    })
}

/// Where each table kind's wire identifiers start: kind `k`'s exponents are `(k + 1) 2^40 + slots * row + slot`.
const KIND_SPACING: u64 = 1 << 40;

/// The recorder.
pub struct Builder {
    wires: Vec<WireInfo>,
    /// Every read, as the wire and the slot that reads it, in order.
    reads: Vec<(Wire, Endpoint)>,
    kinds: Vec<Kind>,
    recs: Vec<Rec>,
    calls: Vec<KeccakCall>,
    /// The request identifiers, shared with the gadgets that build tables of their own.
    pub requests: Requests,
    /// The channel names, shared likewise.
    pub channels: Channels,
    /// The wire channel.
    pub wire: K,
    /// The Keccak component's channels and the public tuple's.
    pub shared: crate::programs::common::SharedChannels,
    /// Assertions that failed on the values: an invalid child proof, or a bug.
    failures: Vec<String>,
    /// The phase rows are being made for, and the rows each phase made per kind: where the circuit's size goes.
    scope: usize,
    scopes: Vec<&'static str>,
    profile: Vec<Vec<u64>>,
    /// The wire each linear combination already became, so a combination read twice is made once.
    made: FxMap<Combination, Wire>,
    /// Kinds kept in one table whatever their row count, so a fixed point cannot flip between one and two pieces.
    pub whole: Vec<Kind>,
    /// The resolved wiring's `DUP` rows, recorded: the wire each copies, in row order, with the wire and read counts.
    pub dup_plan: Option<std::sync::Arc<DupPlan>>,
    /// Whether `resolve` replayed `dup_plan`.
    planned: bool,
    /// Probe: time spent per scope.
    pub scope_time: Vec<f64>,
    scope_clock: Option<std::time::Instant>,
}

impl Default for Builder {
    fn default() -> Self {
        Self::new()
    }
}

impl Builder {
    /// An empty recorder, its channels fresh.
    pub fn new() -> Self {
        let mut channels = Channels::default();
        let shared = crate::programs::common::SharedChannels::new(&mut channels);
        let wire = channels.fresh();
        Self {
            wires: Vec::new(),
            reads: Vec::new(),
            kinds: Vec::new(),
            recs: Vec::new(),
            calls: Vec::new(),
            requests: Requests::default(),
            channels,
            wire,
            shared,
            failures: Vec::new(),
            scope: 0,
            scopes: vec![""],
            profile: vec![Vec::new()],
            made: FxMap::default(),
            whole: Vec::new(),
            dup_plan: None,
            planned: false,
            scope_time: vec![0.0],
            scope_clock: std::env::var_os("LC_TIME").map(|_| std::time::Instant::now()),
        }
    }

    /// Name the phase the next rows are made for; returns the previous one.
    pub fn scope(&mut self, scope: &'static str) -> &'static str {
        let index = self.scopes.iter().position(|&s| s == scope).unwrap_or_else(|| {
            self.scopes.push(scope);
            self.profile.push(Vec::new());
            self.scope_time.push(0.0);
            self.scopes.len() - 1
        });
        if let Some(c) = self.scope_clock.as_mut() {
            self.scope_time[self.scope] += c.elapsed().as_secs_f64();
            *c = std::time::Instant::now();
        }
        self.scopes[std::mem::replace(&mut self.scope, index)]
    }

    /// Rows per phase and kind, the wiring's copies under `"wiring"`.
    pub fn profile(&self) -> Profile {
        let mut out: Vec<(String, String, u64)> = Vec::new();
        for (scope, counts) in self.scopes.iter().zip(&self.profile) {
            for (k, &n) in counts.iter().enumerate() {
                if n > 0 {
                    out.push(((*scope).to_owned(), self.kinds[k].name(), n));
                }
            }
        }
        out.sort();
        out
    }

    /// Probe: print time per scope.
    pub fn print_scope_times(&self) {
        if self.scope_clock.is_some() {
            for (n, t) in self.scopes.iter().zip(&self.scope_time) {
                eprintln!("SCOPE {n:<20} {:>7.1} ms", t * 1e3);
            }
        }
    }

    /// Probe: committed cells and Keccak calls recorded so far (rows times committed width, before padding).
    pub(crate) fn probe_size(&self) -> (u64, u64) {
        let cells = self
            .kinds
            .iter()
            .zip(&self.recs)
            .map(|(k, r)| u64::from(r.rows) * k.widths().0 as u64)
            .sum();
        (cells, self.calls.len() as u64)
    }

    /// The index of a table kind, registered on first use.
    pub(crate) fn kind(&mut self, kind: Kind) -> usize {
        if let Some(k) = self.kinds.iter().position(|x| *x == kind) {
            return k;
        }
        self.kinds.push(kind);
        self.recs.push(Rec::default());
        self.kinds.len() - 1
    }

    /// A new row of table kind `k`, zero everywhere; returns its index.
    pub(crate) fn row(&mut self, k: usize) -> u32 {
        let (committed, registered) = self.kinds[k].widths();
        let rec = &mut self.recs[k];
        rec.committed.resize(rec.committed.len() + committed, 0);
        rec.registered.resize(rec.registered.len() + registered, 0);
        rec.rows += 1;
        let counts = &mut self.profile[self.scope];
        if counts.len() <= k {
            counts.resize(k + 1, 0);
        }
        counts[k] += 1;
        self.recs[k].rows - 1
    }

    /// Set a committed column of a row.
    pub(crate) fn set(&mut self, k: usize, row: u32, column: usize, value: u64) {
        let width = self.kinds[k].widths().0;
        self.recs[k].committed[row as usize * width + column] = value;
    }

    /// Set the two committed columns `column`, `column + 1` of a row to an extension element's limbs.
    pub(crate) fn set_e(&mut self, k: usize, row: u32, column: usize, value: E) {
        self.set(k, row, column, value.c0);
        self.set(k, row, column + 1, value.c1);
    }

    /// Set a registered column of a row.
    pub(crate) fn set_reg(&mut self, k: usize, row: u32, column: usize, value: u64) {
        let width = self.kinds[k].widths().1;
        self.recs[k].registered[row as usize * width + column] = value;
    }

    /// A new wire made by slot `slot` of row `row` of kind `k`, its push gated by registered column `gate` if any.
    pub(crate) fn produce(&mut self, k: usize, row: u32, slot: u64, value: E, gate: Option<usize>) -> Var {
        let slots = self.kinds[k].slots();
        debug_assert!(slot < slots, "a producer slot of the table");
        let exponent = (k as u64 + 1) * KIND_SPACING + slots * u64::from(row) + slot;
        let w = self.wires.len() as Wire;
        self.wires.push(WireInfo {
            value,
            exponent,
            gate: gate.map(|column| Endpoint {
                kind: k,
                row,
                column: column as u16,
            }),
            scope: self.scope,
        });
        Var::wire(w, value)
    }

    /// A new wire whose producer row is bound later: a transcript absorbs a value before the duplex that pushes it
    /// exists.
    pub(crate) fn unbound(&mut self, value: E) -> Var {
        let w = self.wires.len() as Wire;
        self.wires.push(WireInfo {
            value,
            exponent: u64::MAX,
            gate: None,
            scope: self.scope,
        });
        Var::wire(w, value)
    }

    /// Make slot `slot` of row `row` of kind `k` the producer of the unbound wire `v`.
    pub(crate) fn bind(&mut self, v: &Var, k: usize, row: u32, slot: u64, gate: Option<usize>) {
        let w = v.as_wire().expect("a wire to bind");
        let slots = self.kinds[k].slots();
        let info = &mut self.wires[w as usize];
        assert_eq!(info.exponent, u64::MAX, "a wire has one producer");
        info.exponent = (k as u64 + 1) * KIND_SPACING + slots * u64::from(row) + slot;
        info.gate = gate.map(|column| Endpoint {
            kind: k,
            row,
            column: column as u16,
        });
    }

    /// The wire a variable is exactly, if it is one: the operand a table reads.
    pub(crate) fn wire_of(&mut self, v: &Var) -> Wire {
        self.materialize(v)
    }

    /// The exponent of kind `k`'s first identifier, for its table's affine identifier columns.
    pub(crate) fn id_base(k: usize) -> u64 {
        (k as u64 + 1) * KIND_SPACING
    }

    /// Row `row` of kind `k` reads wire `w` through registered column `column`.
    pub(crate) fn read(&mut self, w: Wire, k: usize, row: u32, column: usize) {
        self.reads.push((
            w,
            Endpoint {
                kind: k,
                row,
                column: column as u16,
            },
        ));
    }

    /// Record an assertion's outcome on the values.
    pub(crate) fn check(&mut self, holds: bool, what: &str) {
        if !holds {
            self.failures.push(what.to_owned());
        }
    }

    /// The assertions that failed so far.
    pub fn failures(&self) -> &[String] {
        &self.failures
    }

    /// A free witness value: a `HINT` row's wire.
    pub fn hint(&mut self, value: E) -> Var {
        let k = self.kind(Kind::Hint);
        let row = self.row(k);
        self.set_e(k, row, 0, value);
        self.produce(k, row, 0, value, None)
    }

    /// The wire `v` is, making it with `LIN` rows if it is not one.
    pub fn wire(&mut self, v: &Var) -> Var {
        let w = self.materialize(v);
        Var::wire(w, v.value)
    }

    fn materialize(&mut self, v: &Var) -> Wire {
        if let Some(w) = v.as_wire() {
            return w;
        }
        let terms = v.normalized_terms();
        if let [(c, w)] = terms[..]
            && c == ONE
            && v.constant == ZERO
        {
            return w;
        }
        let key = (
            terms.iter().map(|&(c, w)| (c.c0, c.c1, w)).collect(),
            v.constant.c0,
            v.constant.c1,
        );
        if let Some(&w) = self.made.get(&key) {
            return w;
        }
        let w = self
            .linear(&terms, v.constant, false)
            .expect("a LIN row that is not an assertion makes a wire");
        self.made.insert(key, w);
        w
    }

    /// `LIN` rows for `sum terms + constant`: four terms a row, each row after the first carrying the previous one's
    /// output in its first slot.
    /// With `assert`, the last row is a `LINZ` row that constrains the sum to zero instead of pushing it.
    fn linear(&mut self, terms: &[(E, Wire)], constant: E, assert: bool) -> Option<Wire> {
        let mut pending: Vec<(E, Wire)> = terms.to_vec();
        let mut carry: Option<Wire> = None;
        loop {
            let room = if carry.is_some() { 3 } else { 4 };
            let last = pending.len() <= room;
            let take: Vec<(E, Wire)> = pending.drain(..pending.len().min(room)).collect();
            let mut slots: Vec<(E, Wire)> = carry.map(|w| (ONE, w)).into_iter().collect();
            slots.extend(take);
            let kind = if last && assert { Kind::LinZ } else { Kind::Lin };
            let k = self.kind(kind);
            let row = self.row(k);
            let offset = if last { constant } else { ZERO };
            let mut value = offset;
            for (i, &(c, w)) in slots.iter().enumerate() {
                let x = self.wires[w as usize].value;
                value += c * x;
                self.set_e(k, row, 2 * i, x);
                self.read(w, k, row, super::tables::LIN_ID + i);
                self.set_reg(k, row, super::tables::LIN_GATE + i, 1);
                self.set_reg(k, row, super::tables::LIN_COEFF + 2 * i, c.c0);
                self.set_reg(k, row, super::tables::LIN_COEFF + 2 * i + 1, c.c1);
            }
            self.set_reg(k, row, super::tables::LIN_CONST, offset.c0);
            self.set_reg(k, row, super::tables::LIN_CONST + 1, offset.c1);
            if last && assert {
                self.check(value == ZERO, "a linear assertion");
                return None;
            }
            let out = self.produce(k, row, 0, value, None);
            let w = out.as_wire().expect("a fresh wire");
            if last {
                return Some(w);
            }
            carry = Some(w);
        }
    }

    /// `a * b`.
    pub fn mul(&mut self, a: &Var, b: &Var) -> Var {
        self.mul_add(a, b, &Var::zero())
    }

    /// `a * b + c`, one `MUL` row; a constant factor makes it linear, and no row.
    ///
    /// An operand `alpha w + k`, one wire scaled plus a constant, is read as its wire, the scale and the constant
    /// moved into the result's linear part; any other operand becomes a wire through `LIN` rows first.
    pub fn mul_add(&mut self, a: &Var, b: &Var, c: &Var) -> Var {
        if let Some(k) = a.as_constant() {
            return b.scale(k) + c.clone();
        }
        if let Some(k) = b.as_constant() {
            return a.scale(k) + c.clone();
        }
        let (alpha, wa, ka) = self.operand(a);
        let (beta, wb, kb) = self.operand(b);
        let (va, vb) = (self.wires[wa as usize].value, self.wires[wb as usize].value);
        // (alpha wa + ka)(beta wb + kb) = alpha beta wa wb + alpha kb wa + beta ka wb + ka kb.
        let linear = Var::wire(wa, va).scale(alpha * kb) + Var::wire(wb, vb).scale(beta * ka) + (ka * kb);
        let addend = linear + c.clone();
        let k = self.kind(Kind::Mul);
        let row = self.row(k);
        if alpha * beta == ONE {
            let (slot, rest) = self.split_addend(&addend);
            let value = self.mul_row(k, row, wa, wb, slot);
            self.produce(k, row, 0, value, None) + rest
        } else {
            let value = self.mul_row(k, row, wa, wb, None);
            self.produce(k, row, 0, value, None).scale(alpha * beta) + addend
        }
    }

    /// An operand as `alpha w + k`: its wire when it has one term, else the wire its terms make.
    fn operand(&mut self, v: &Var) -> (E, Wire, E) {
        let terms = v.normalized_terms();
        if let [(alpha, w)] = terms[..] {
            return (alpha, w, v.constant);
        }
        let wires = Var {
            terms,
            constant: ZERO,
            value: v.value + v.constant,
        };
        (ONE, self.materialize(&wires), v.constant)
    }

    /// `a * b + c == 0`, one `MULZ` row: the third operand a wire, the constant a registered column.
    pub fn assert_mul_add_zero(&mut self, a: &Var, b: &Var, c: &Var, what: &str) {
        if a.is_constant() || b.is_constant() {
            let v = self.mul_add(a, b, c);
            return self.assert_zero(&v, what);
        }
        let (alpha, wa, ka) = self.operand(a);
        let (beta, wb, kb) = self.operand(b);
        let (va, vb) = (self.wires[wa as usize].value, self.wires[wb as usize].value);
        // Divide through by alpha beta, nonzero: wa wb + (the rest) / (alpha beta) == 0.
        let scale = (alpha * beta).inv();
        let linear = Var::wire(wa, va).scale(alpha * kb) + Var::wire(wb, vb).scale(beta * ka) + (ka * kb);
        let addend = (linear + c.clone()).scale(scale);
        let wires = Var {
            terms: addend.terms.clone(),
            constant: ZERO,
            value: addend.value + addend.constant,
        };
        let slot = (!wires.is_constant()).then(|| self.materialize(&wires));
        let k = self.kind(Kind::MulZ);
        let row = self.row(k);
        let value = self.mul_row(k, row, wa, wb, slot) + addend.constant;
        self.set_reg(k, row, super::tables::MULZ_CONST, addend.constant.c0);
        self.set_reg(k, row, super::tables::MULZ_CONST + 1, addend.constant.c1);
        self.check(value == ZERO, what);
    }

    /// The addend's wire for a `MUL` row's third slot, if one term is a wire with coefficient one, and the rest.
    fn split_addend(&self, c: &Var) -> (Option<Wire>, Var) {
        let terms = c.normalized_terms();
        match terms.iter().position(|&(k, _)| k == ONE) {
            None => (None, c.clone()),
            Some(i) => {
                let w = terms[i].1;
                let rest: Terms = terms
                    .iter()
                    .enumerate()
                    .filter(|&(j, _)| j != i)
                    .map(|(_, &t)| t)
                    .collect();
                let value = c.value + self.wires[w as usize].value;
                (
                    Some(w),
                    Var {
                        terms: rest,
                        constant: c.constant,
                        value,
                    },
                )
            }
        }
    }

    /// Fill a `MUL` or `MULZ` row's operands and return `a b + c`.
    fn mul_row(&mut self, k: usize, row: u32, a: Wire, b: Wire, c: Option<Wire>) -> E {
        let (x, y) = (self.wires[a as usize].value, self.wires[b as usize].value);
        self.set_e(k, row, 0, x);
        self.set_e(k, row, 2, y);
        self.read(a, k, row, super::tables::MUL_ID);
        self.read(b, k, row, super::tables::MUL_ID + 1);
        let mut value = x * y;
        if let Some(c) = c {
            let z = self.wires[c as usize].value;
            self.set_e(k, row, 4, z);
            self.read(c, k, row, super::tables::MUL_ID + 2);
            self.set_reg(k, row, super::tables::MUL_GATE, 1);
            value += z;
        }
        value
    }

    /// `v == 0`.
    pub fn assert_zero(&mut self, v: &Var, what: &str) {
        let terms = v.normalized_terms();
        if terms.is_empty() {
            assert_eq!(v.constant, ZERO, "a constant assertion that fails is a bug: {what}");
            return;
        }
        let failures = self.failures.len();
        if self.linear(&terms, v.constant, true).is_some() {
            unreachable!("an assertion makes no wire");
        }
        if self.failures.len() > failures {
            self.failures.truncate(failures);
            self.failures.push(what.to_owned());
        }
    }

    /// `a == b`.
    pub fn assert_eq(&mut self, a: &Var, b: &Var, what: &str) {
        self.assert_zero(&(a + b), what);
    }

    /// `active * (a + b) == 0`: enforces `a == b` when `active == 1`.
    pub fn assert_eq_if(&mut self, active: &Var, a: &Var, b: &Var, what: &str) {
        self.assert_mul_add_zero(active, &(a + b), &Var::zero(), what);
    }

    /// `v in {0, 1}`: `v * v + v == 0` in characteristic two.
    pub fn assert_bool(&mut self, v: &Var, what: &str) {
        self.assert_mul_add_zero(v, v, v, what);
    }

    /// `v != 0` when `active == 1`: `active * (v * h + 1) == 0` -> `v * (active * h) + active == 0`.
    pub fn assert_nonzero_if(&mut self, active: &Var, v: &Var, what: &str) {
        let inverse = self.hint(if active.value() == ZERO { ZERO } else { v.value().inv() });
        let prod = self.mul(v, &inverse);
        self.assert_mul_add_zero(active, &(prod + ONE), &Var::zero(), what);
    }

    /// `v != 0`, by the inverse it has: `v * h + 1 == 0` for a hinted `h`.
    pub fn assert_nonzero(&mut self, v: &Var, what: &str) {
        let inverse = self.hint(v.value().inv());
        self.assert_mul_add_zero(v, &inverse, &Var::one(), what);
    }

    /// `a^2`, one `SQR` row: one read of `a`.
    pub fn square(&mut self, a: &Var) -> Var {
        self.square_plus(a, K(0))
    }

    /// `a^2 + kappa a`, one `SQR` row: a step of the subspace polynomials `W_(i+1) = W_i^2 + W_i(beta_i) W_i`.
    pub fn square_plus(&mut self, a: &Var, kappa: K) -> Var {
        if let Some(k) = a.as_constant() {
            return Var::constant(k.square() + k * kappa);
        }
        // (alpha w + k)^2 = alpha^2 w^2 + k^2, and kappa (alpha w + k) is linear: only a scale-free wire needs a row.
        let (alpha, w, k0) = self.operand(a);
        let x = self.wires[w as usize].value;
        let k = self.kind(Kind::Sqr);
        let row = self.row(k);
        self.set_e(k, row, 0, x);
        self.read(w, k, row, 0);
        if alpha == ONE && k0 == ZERO {
            self.set_reg(k, row, 1, kappa.0);
            return self.produce(k, row, 0, x.square() + x * kappa, None);
        }
        let sq = self.produce(k, row, 0, x.square(), None);
        sq.scale(alpha.square()) + Var::constant(k0.square()) + a.scale_k(kappa)
    }

    /// Record a Keccak call; whether a caller reads its second and third output tuples is settled later.
    pub fn keccak(&mut self, input: [u64; STATE_LANES]) -> Call {
        let exponent = self.requests.take(1);
        let mut output = input;
        keccak256::keccak_f(&mut output);
        self.calls.push(KeccakCall {
            req: id(exponent).0,
            input,
            wide: false,
            full: false,
            output,
        });
        Call {
            exponent,
            index: self.calls.len() - 1,
            output,
        }
    }

    /// A caller reads the call's output lanes 2 to 15.
    pub fn read_wide(&mut self, call: &Call) {
        if call.index == usize::MAX {
            return;
        }
        let c = &mut self.calls[call.index];
        assert!(!c.wide, "one reader of each output tuple");
        c.wide = true;
    }

    /// A caller reads the call's output lanes 16 to 24.
    pub fn read_full(&mut self, call: &Call) {
        if call.index == usize::MAX {
            return;
        }
        let c = &mut self.calls[call.index];
        assert!(!c.full, "one reader of each output tuple");
        c.full = true;
    }

    fn pad_and_resolve(&mut self, targets: &[(Kind, usize)]) -> Vec<(Kind, usize)> {
        // Reserve one zero wire for padding arithmetic rows and one unused zero wire whose sink `DUP` row can be
        // extended into a chain if `Dup` needs padding rows.
        let pad_zero = self.hint(ZERO);
        let pad_dup_seed = self.hint(ZERO);
        let pad_dup_wire = pad_dup_seed.as_wire().expect("hint produces a wire");

        let target_of = |kind: Kind| targets.iter().find(|&&(k, _)| k == kind).map(|&(_, n)| n);
        let current_of = |b: &Self, kind: Kind| {
            b.kinds
                .iter()
                .position(|&k| k == kind)
                .map_or(0, |idx| b.recs[idx].rows as usize)
        };

        for kind in [Kind::Mul, Kind::Sqr, Kind::MulZ, Kind::Lin, Kind::LinZ, Kind::Hint] {
            if let Some(target) = target_of(kind) {
                let cur = current_of(self, kind);
                for _ in cur..target {
                    match kind {
                        Kind::Mul => {
                            let _ = self.mul(&pad_zero, &pad_zero);
                        }
                        Kind::Sqr => {
                            let _ = self.square(&pad_zero);
                        }
                        Kind::MulZ => {
                            self.assert_mul_add_zero(&pad_zero, &pad_zero, &Var::zero(), "pad");
                        }
                        Kind::Lin => {
                            let _ = self.linear(&[], ZERO, false);
                        }
                        Kind::LinZ => {
                            let _ = self.linear(&[], ZERO, true);
                        }
                        Kind::Hint => {
                            let _ = self.hint(ZERO);
                        }
                        _ => unreachable!(),
                    }
                }
            }
        }

        tracing::info_span!("Resolve wiring").in_scope(|| self.resolve());

        // Extend `pad_dup_seed`'s sink `DUP` row into a chain if `Dup` needs padding up to its target.
        if let Some(target_dup) = target_of(Kind::Dup) {
            let dup_k = self.kind(Kind::Dup);
            let cur_dup = self.recs[dup_k].rows as usize;
            if cur_dup < target_dup && self.planned {
                // Replayed wiring: the chain's rows carry zeros; their registered values are the key's.
                for _ in cur_dup..target_dup {
                    let new_row = self.row(dup_k);
                    self.set_e(dup_k, new_row, 0, ZERO);
                }
            } else if cur_dup < target_dup {
                let seed_id = id(self.wires[pad_dup_wire as usize].exponent).0;
                let n_reg = Kind::Dup.widths().1;
                let sink_row = (0..cur_dup)
                    .find(|&r| self.recs[dup_k].registered[r * n_reg + super::tables::DUP_IN] == seed_id)
                    .expect("pad_dup_seed has a sink DUP row") as u32;
                let mut prev_row = sink_row;
                for _ in cur_dup..target_dup {
                    self.set_reg(dup_k, prev_row, super::tables::DUP_GATE, 1);
                    let next_exp = Self::id_base(dup_k) + 4 * u64::from(prev_row);
                    let new_row = self.row(dup_k);
                    self.set_e(dup_k, new_row, 0, ZERO);
                    self.set_reg(dup_k, new_row, super::tables::DUP_IN, id(next_exp).0);
                    prev_row = new_row;
                }
            }
        }

        self.kinds
            .iter()
            .zip(&self.recs)
            .map(|(&kind, rec)| (kind, rec.rows as usize))
            .collect()
    }

    /// Like [`Self::finish`], but pads each recorded arithmetic/wiring table kind up to `targets` so that a fixed-point
    /// recursion circuit produces the exact same table shapes across different witness runs.
    ///
    /// Returns `(tables, keccak_idx, witness, profile, row_counts)`.
    pub fn finish_padded(mut self, extra: Vec<(Table, TableWitness)>, targets: &[(Kind, usize)]) -> PaddedFinish {
        let counts = self.pad_and_resolve(targets);
        let plan = self.dup_plan.take();
        let (tables, keccak, witness, profile) = self.finish_resolved(extra);
        (tables, keccak, witness, profile, counts, plan)
    }

    /// Fast witness-only counterpart to [`Self::finish_padded`]: skips rebuilding `Table`s and `Structure::registered`
    /// columns, populating only the committed columns of `circuit` directly.
    pub fn finish_padded_witness_only(
        mut self,
        extra_witnesses: Vec<TableWitness>,
        targets: &[(Kind, usize)],
        circuit: &verifier::circuit::Circuit,
    ) -> CircuitWitness {
        let t0 = std::time::Instant::now();
        let _ = self.pad_and_resolve(targets);
        let t1 = std::time::Instant::now();
        // The committed columns, transposed from the recorded rows, one column per task.
        let mut pieces_of: Vec<(usize, usize, usize, usize)> = Vec::new();
        for (k, kind) in self.kinds.iter().enumerate() {
            let rec = &self.recs[k];
            if rec.rows == 0 {
                continue;
            }
            let parts = if self.whole.contains(kind) {
                whole_piece(rec.rows as usize)
            } else {
                pieces(rec.rows as usize)
            };
            for &(start, len, _) in &parts {
                pieces_of.push((k, start, len, kind.widths().0));
            }
        }
        let jobs: Vec<(usize, usize)> = (pieces_of.iter().enumerate())
            .flat_map(|(p, &(_, _, _, n))| (0..n).map(move |c| (p, c)))
            .collect();
        let recs = &self.recs;
        let mut transposed = parallel::map_collect(jobs.len(), |j| {
            let (p, c) = jobs[j];
            let (k, start, len, n) = pieces_of[p];
            let committed = &recs[k].committed;
            (start..start + len)
                .map(|row| committed[row * n + c])
                .collect::<Vec<u64>>()
        })
        .into_iter();
        let mut witnesses = Vec::with_capacity(circuit.tables.len());
        for (t_idx, &(_, _, len, n)) in pieces_of.iter().enumerate() {
            let table = &circuit.tables[t_idx];
            debug_assert_eq!(table.rows as usize, len);
            let mut columns: Vec<Vec<u64>> = vec![Vec::new(); table.columns.len()];
            for column in columns.iter_mut().take(n) {
                *column = transposed.next().expect("a column per job");
            }
            witnesses.push(TableWitness { columns });
        }
        if self.scope_clock.is_some() {
            eprintln!(
                "TIME resolve {:.1} ms, transpose {:.1} ms",
                (t1 - t0).as_secs_f64() * 1e3,
                t1.elapsed().as_secs_f64() * 1e3
            );
        }
        witnesses.extend(extra_witnesses);
        let keccak_table = &circuit.tables[circuit.keccak.table];
        let mut keccak_witness = TableWitness::zeros(keccak_table);
        for (row, call) in self.calls.iter().enumerate() {
            keccak_witness.columns[crate::KECCAK_REQ][row] = call.req;
            keccak_witness.columns[crate::KECCAK_WIDE][row] = u64::from(call.wide);
            keccak_witness.columns[crate::KECCAK_FULL][row] = u64::from(call.full);
        }
        witnesses.push(keccak_witness);
        debug_assert_eq!(witnesses.len(), circuit.tables.len());
        CircuitWitness {
            tables: witnesses,
            keccak: self.calls,
        }
    }

    /// Append a call made by a gadget that fills a table of its own.
    pub fn record_call(&mut self, call: KeccakCall) {
        self.calls.push(call);
    }

    /// Resolve the wiring: every reader's identifier, the copies of wires read more than once, the pushes of wires
    /// read by no one; then the tables, `extra` (gadgets' tables with their witness) and the Keccak component.
    ///
    /// Returns the circuit's tables with the Keccak component last, its index, and the witness.
    pub fn finish(mut self, extra: Vec<(Table, TableWitness)>) -> (Vec<Table>, usize, CircuitWitness, Profile) {
        tracing::info_span!("Resolve wiring").in_scope(|| self.resolve());
        self.finish_resolved(extra)
    }

    fn finish_resolved(self, extra: Vec<(Table, TableWitness)>) -> (Vec<Table>, usize, CircuitWitness, Profile) {
        let profile = self.profile();
        let mut tables = Vec::new();
        let mut witnesses = Vec::new();
        for (k, kind) in self.kinds.iter().enumerate() {
            let rec = &self.recs[k];
            if rec.rows == 0 {
                continue;
            }
            let parts = if self.whole.contains(kind) {
                whole_piece(rec.rows as usize)
            } else {
                pieces(rec.rows as usize)
            };
            for (i, &(start, len, log)) in parts.iter().enumerate() {
                let name = if parts.len() == 1 {
                    kind.name()
                } else {
                    format!("{} {i}", kind.name())
                };
                let piece = Piece { name, start, len, log };
                let (table, witness) = build_table(kind, k, rec, &piece, self.wire, &self.shared.keccak);
                tables.push(table);
                witnesses.push(witness);
            }
        }
        for (table, witness) in extra {
            tables.push(table);
            witnesses.push(witness);
        }
        let keccak = keccak_component(&self.shared.keccak, self.calls.len() as u64);
        let mut keccak_witness = TableWitness::zeros(&keccak);
        for (row, call) in self.calls.iter().enumerate() {
            keccak_witness.columns[crate::KECCAK_REQ][row] = call.req;
            keccak_witness.columns[crate::KECCAK_WIDE][row] = u64::from(call.wide);
            keccak_witness.columns[crate::KECCAK_FULL][row] = u64::from(call.full);
        }
        tables.push(keccak);
        witnesses.push(keccak_witness);
        let index = tables.len() - 1;
        (
            tables,
            index,
            CircuitWitness {
                tables: witnesses,
                keccak: self.calls,
            },
            profile,
        )
    }

    /// Each wire's readers get its identifier, through `DUP` rows when it has several; a wire with no reader is
    /// sunk, or its gated push switched off.
    fn resolve(&mut self) {
        let dup = self.kind(Kind::Dup);
        if let Some(plan) = self.dup_plan.clone()
            && plan.wires == self.wires.len()
            && plan.reads == self.reads.len()
        {
            // The wiring is the recorded one: only the copies' values are new.
            self.planned = true;
            let start = self.recs[dup].rows as usize;
            let n_c = Kind::Dup.widths().0;
            let n_r = Kind::Dup.widths().1;
            let rec = &mut self.recs[dup];
            rec.rows += plan.sources.len() as u32;
            rec.committed.resize((start + plan.sources.len()) * n_c, 0);
            rec.registered.resize((start + plan.sources.len()) * n_r, 0);
            let wires = &self.wires;
            let rows = &mut rec.committed[start * n_c..];
            for (row, &w) in rows.chunks_exact_mut(n_c).zip(&plan.sources) {
                let v = wires[w as usize].value;
                row[0] = v.c0;
                row[1] = v.c1;
            }
            return;
        }
        let mut sources: Vec<u32> = Vec::new();
        let (n_wires, n_reads) = (self.wires.len(), self.reads.len());
        // The reads grouped by wire, in the order they were made: a counting sort.
        let mut starts = vec![0usize; self.wires.len() + 1];
        for &(w, _) in &self.reads {
            starts[w as usize + 1] += 1;
        }
        for i in 0..self.wires.len() {
            starts[i + 1] += starts[i];
        }
        let mut grouped = vec![
            Endpoint {
                kind: 0,
                row: 0,
                column: 0
            };
            self.reads.len()
        ];
        let mut next = starts.clone();
        for &(w, e) in &self.reads {
            grouped[next[w as usize]] = e;
            next[w as usize] += 1;
        }
        let readers_of = |w: usize| starts[w]..starts[w + 1];
        for w in 0..self.wires.len() {
            self.scope = self.wires[w].scope;
            let readers = &grouped[readers_of(w)];
            let (exponent, gate, value) = (self.wires[w].exponent, self.wires[w].gate, self.wires[w].value);
            assert_ne!(exponent, u64::MAX, "every wire is bound to its producer");
            if readers.is_empty() {
                if gate.is_none() {
                    let row = self.row(dup);
                    self.set_e(dup, row, 0, value);
                    sources.push(w as u32);
                    self.set_reg(dup, row, super::tables::DUP_IN, id(exponent).0);
                }
                continue;
            }
            if let Some(gate) = gate {
                self.set_reg(gate.kind, gate.row, gate.column as usize, 1);
            }
            // The readers in chunks: a chain of DUP rows, each serving three and passing the wire on in its fourth slot,
            // the last serving up to four.
            let mut source = exponent;
            let mut rest: &[Endpoint] = readers;
            loop {
                if rest.len() == 1 {
                    let e = rest[0];
                    self.set_reg(e.kind, e.row, e.column as usize, id(source).0);
                    break;
                }
                let row = self.row(dup);
                self.set_e(dup, row, 0, value);
                sources.push(w as u32);
                self.set_reg(dup, row, super::tables::DUP_IN, id(source).0);
                let serve = if rest.len() <= 4 { rest.len() } else { 3 };
                let out = |slot: u64| Self::id_base(dup) + 4 * u64::from(row) + slot;
                for (slot, e) in rest[..serve].iter().enumerate() {
                    self.set_reg(e.kind, e.row, e.column as usize, id(out(slot as u64)).0);
                    self.set_reg(dup, row, super::tables::DUP_GATE + slot, 1);
                }
                rest = &rest[serve..];
                if rest.is_empty() {
                    break;
                }
                self.set_reg(dup, row, super::tables::DUP_GATE + 3, 1);
                source = out(3);
            }
        }
        self.dup_plan = Some(std::sync::Arc::new(DupPlan {
            sources,
            wires: n_wires,
            reads: n_reads,
        }));
    }
}

/// One table of a kind's rows: rows `start..start + len`, of height `2^log`.
struct Piece {
    name: String,
    start: usize,
    len: usize,
    log: usize,
}

/// A kind's rows cut into tables of powers of two: the halves of the next power of two while the rows fill no more
/// than three quarters of it, so that padding wastes less than a quarter of any table.
fn whole_piece(rows: usize) -> Vec<(usize, usize, usize)> {
    vec![(0, rows, (usize::BITS - rows.saturating_sub(1).leading_zeros()) as usize)]
}

fn pieces(rows: usize) -> Vec<(usize, usize, usize)> {
    let mut out = Vec::new();
    let (mut start, mut rest) = (0, rows);
    loop {
        let log = (usize::BITS - rest.saturating_sub(1).leading_zeros()) as usize;
        if rest <= 1 << 10 || 4 * rest > 3 << log {
            out.push((start, rest, log));
            return out;
        }
        let piece = 1 << (log - 1);
        out.push((start, piece, log - 1));
        start += piece;
        rest -= piece;
    }
}

/// One piece of a recorded kind as a circuit table and its witness.
fn build_table(
    kind: &Kind,
    k: usize,
    rec: &Rec,
    piece: &Piece,
    wire: K,
    keccak: &KeccakChannels,
) -> (Table, TableWitness) {
    let (n_committed, n_registered) = kind.widths();
    let rows = piece.start..piece.start + piece.len;
    let mut t = TableBuilder::with_height(piece.name.clone(), piece.len as u64, piece.log);
    let committed: Vec<Expr> = (0..n_committed).map(|c| t.committed(format!("c{c}"))).collect();
    let registered: Vec<Expr> = (0..n_registered)
        .map(|r| {
            let values = rows.clone().map(|row| rec.registered[row * n_registered + r]).collect();
            t.structure(format!("r{r}"), Structure::registered(values))
        })
        .collect();
    let slots = kind.slots();
    let base = Builder::id_base(k) + slots * piece.start as u64;
    let ids: Vec<Expr> = (0..slots)
        .map(|s| t.structure(format!("id{s}"), Structure::gpow_index(base + s, slots, piece.log)))
        .collect();
    let mut def = Def {
        t,
        c: committed,
        r: registered,
        ids,
        wire,
        keccak,
    };
    kind.define(&mut def);
    let table = def.t.build();
    let mut columns: Vec<Vec<u64>> = table.columns.iter().map(|_| Vec::new()).collect();
    for (c, column) in columns.iter_mut().enumerate().take(n_committed) {
        debug_assert_eq!(table.columns[c], Column::Committed);
        *column = rows.clone().map(|row| rec.committed[row * n_committed + c]).collect();
    }
    (table, TableWitness { columns })
}

#[cfg(test)]
mod tests {
    use verifier::circuit::{Circuit, KeccakSpec};

    use super::*;
    use crate::programs::common::{Part, Statement};

    fn e(seed: u64) -> E {
        E::new(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15), seed.rotate_left(17) ^ 0xA5)
    }

    /// A circuit of `body`'s rows, with a statement of constants so the public tuple has its pull.
    fn build(body: impl FnOnce(&mut Builder)) -> (Circuit, CircuitWitness, [u8; 32], Vec<String>) {
        let mut b = Builder::new();
        body(&mut b);
        let mut tables = Vec::new();
        let statement = Statement::build(
            &mut tables,
            &b.shared,
            &mut b.requests,
            std::array::from_fn(|_| Part::Constant([1; 4])),
        );
        let mut scratch = CircuitWitness {
            tables: tables.iter().map(TableWitness::zeros).collect(),
            keccak: Vec::new(),
        };
        let public = statement.fill(&mut scratch, [[1; 4]; 3]);
        for call in &scratch.keccak {
            b.record_call(*call);
        }
        let failures = b.failures().to_vec();
        let shared = b.shared;
        let (tables, keccak, witness, _) = b.finish(tables.into_iter().zip(scratch.tables).collect());
        let circuit = Circuit {
            name: "builder test".into(),
            tables,
            keccak: KeccakSpec {
                table: keccak,
                channels: shared.keccak,
            },
            public_channel: shared.public,
        };
        (circuit, witness, public, failures)
    }

    /// Products of scaled and shifted operands, squares, a sum read many times, and assertions: the values are the
    /// field's, the witness satisfies the circuit, and a changed operand or a false assertion fails it.
    #[test]
    fn arithmetic_and_wiring() {
        let body = |b: &mut Builder, lie: bool| {
            let (x, y, z) = (b.hint(e(1)), b.hint(e(2)), b.hint(e(3)));
            // (3 x + 5)(y + 7) + z: one row whatever the scales and shifts.
            let a = x.scale(e(3)) + e(5);
            let c = y.clone() + e(7);
            let p = b.mul_add(&a, &c, &z);
            assert_eq!(p.value(), (e(3) * e(1) + e(5)) * (e(2) + e(7)) + e(3));
            let s = b.square_plus(&p, K(9));
            assert_eq!(s.value(), p.value().square() + p.value() * K(9));
            // A sum of several wires, read by ten products.
            let sum = x.clone() + y.clone() + z.clone() + s.clone();
            let mut acc = Var::one();
            for _ in 0..10 {
                acc = b.mul(&acc, &sum);
            }
            assert_eq!(acc.value(), sum.value().pow(10));
            let claimed = if lie { acc.value() + ONE } else { acc.value() };
            let h = b.hint(claimed);
            b.assert_eq(&h, &acc, "the tenth power");
            b.assert_nonzero(&x, "x");
            b.assert_mul_add_zero(&x, &y, &Var::constant(e(1) * e(2)), "x y");
        };
        let (circuit, witness, public, failures) = build(|b| body(b, false));
        assert!(failures.is_empty(), "{failures:?}");
        if let Err(errors) = crate::check(&circuit, &witness, &public) {
            panic!(
                "{}",
                errors.iter().take(8).map(|e| format!("\n  {e}")).collect::<String>()
            );
        }
        let (circuit, witness, public, failures) = build(|b| body(b, true));
        assert_eq!(failures, ["the tenth power"]);
        assert!(crate::check(&circuit, &witness, &public).is_err(), "a false assertion");
        // A changed operand in a product row.
        let (circuit, mut bad, public, _) = build(|b| body(b, false));
        let mul = circuit
            .tables
            .iter()
            .position(|t| t.name == "mul")
            .expect("a MUL table");
        bad.tables[mul].columns[2][0] ^= 1;
        assert!(crate::check(&circuit, &bad, &public).is_err(), "a changed operand");
    }

    /// The table-driven powers are `g^e`, at the edges of each table and of the exponents a circuit forms.
    #[test]
    fn identifiers_are_powers_of_g() {
        for e in [
            0u64,
            1,
            4095,
            4096,
            (1 << 24) - 1,
            1 << 24,
            1 << 40,
            (1 << 40) + 77,
            5 << 40 | 12_345,
            (1 << 48) - 1,
        ] {
            assert_eq!(id(e), gpow(e), "g^{e}");
        }
    }

    /// The pieces of a kind's rows lie end to end, each a power of two at most a quarter empty, but a last small one.
    #[test]
    fn pieces_tile_the_rows() {
        for rows in [1usize, 5, 1024, 1025, 3000, 49_153, 98_304, 98_305, 131_072, 200_000] {
            let parts = pieces(rows);
            let mut next = 0;
            for (i, &(start, len, log)) in parts.iter().enumerate() {
                assert_eq!(start, next, "{rows}: end to end");
                assert!(len <= 1 << log && len > 0, "{rows}: a piece holds its rows");
                if i + 1 < parts.len() {
                    assert_eq!(len, 1 << log, "{rows}: the first pieces are full");
                } else if len > 1 << 10 {
                    assert!(4 * len > 3 << log, "{rows}: the last piece is three quarters full");
                }
                next += len;
            }
            assert_eq!(next, rows);
        }
    }
}

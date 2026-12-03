//! leanCircuit: proofs of fixed circuits over leanVM's proof system, with no virtual machine.
//!
//! A circuit is a list of tables.
//! Each table has a public number of rows and columns of four kinds: committed, structure (a public function of the
//! row index, never committed), and the input and output lanes of the Keccak component.
//! A table states degree-two constraints on each row and flushes tuples to the bus, pushed or pulled, each tuple a
//! list of degree-two polynomials in the row's columns, optionally switched on row by row by a boolean gate column.
//! A proof shows that every constraint vanishes on every row and that the pushed and pulled tuples are equal
//! multisets.
//! Wires, functions and ledgers are disciplines of that bus.
//!
//! The protocol is leanVM's: one stacked commitment, the bus's grand products by GKR, one table sumcheck, the Keccak
//! reduction over the committed states, and one WHIR opening.
//! What changes is the arithmetization: no memory, no bytecode, no state channel.
//! The public input is bound as a tuple the verifier pushes itself, and structure columns are evaluated by the
//! verifier in closed form.

mod expr;
mod keccak;
mod layout;
mod registered;
mod structure;
mod verify;

pub use expr::{Expr, Monomial};
pub use keccak::{
    CallOutput, KECCAK_FULL, KECCAK_REQ, KECCAK_WIDE, KeccakChannels, keccak_call, keccak_component, keccak_inputs,
    keccak_output_part, keccak_outputs,
};
pub use layout::CircuitLayout;
pub use registered::{RegisteredSlot, RegisteredStack};
pub use structure::{G, Separable, Structure, gpow};
pub use verify::{bus_depth, stacked_claims, table_claims, verify_circuit, verify_circuit_with_iv};

use crate::field::K;
use crate::hash::{Digest, STATE_LANES, keccak_hash};
use crate::layout::BUS_BITS;

/// The protocol version a circuit's Fiat-Shamir IV leads with.
pub const CIRCUIT_TAG: &[u8] = b"leancircuit-v1";

/// What a column of a table is.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Column {
    /// A column the prover commits.
    Committed,
    /// A public function of the row index, which the verifier evaluates itself.
    Structure(Structure),
    /// Input lane `l` of the Keccak component's permutation, committed in the Keccak reduction's states.
    KeccakIn(usize),
    /// Output lane `l` of the Keccak component's permutation, which the Keccak reduction proves.
    KeccakOut(usize),
}

/// Which side of the bus a flush is on.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Direction {
    Push,
    Pull,
}

/// One tuple a table flushes on each of its rows.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Flush {
    /// Pushed or pulled.
    pub direction: Direction,
    /// The tuple's coordinates, at most `2^BUS_BITS`, the first a constant that names the channel.
    pub coords: Vec<Expr>,
    /// A boolean column, committed or structure: the row flushes where it is 1.
    /// A gated flush's coordinates are linear.
    pub gate: Option<usize>,
    /// What the flush is, for diagnostics.
    pub label: String,
}

/// One table of a circuit.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Table {
    /// Its name, for diagnostics.
    pub name: String,
    /// The rows that flush: the first `rows` of its `2^log_height`.
    pub rows: u64,
    /// The log of its height.
    /// Every constraint holds on all `2^log_height` rows, and the rows past `rows` hold the padding row.
    pub log_height: usize,
    /// Its columns, in local order.
    pub columns: Vec<Column>,
    /// Each column's names, for diagnostics.
    pub names: Vec<String>,
    /// The values a padding row holds in its committed columns, zero elsewhere.
    pub padding: Vec<K>,
    /// Polynomials that vanish on every row.
    pub constraints: Vec<Expr>,
    /// The tuples each active row flushes.
    pub flushes: Vec<Flush>,
}

impl Table {
    /// Its number of columns.
    pub fn width(&self) -> usize {
        self.columns.len()
    }
}

/// A circuit: its tables, which of them is the Keccak component, and the channel the public input rides.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Circuit {
    /// Its name, which its Fiat-Shamir IV binds with everything else.
    pub name: String,
    /// The tables.
    pub tables: Vec<Table>,
    /// The Keccak component: its table, whose rows are the Keccak reduction's permutations, and its channels.
    pub keccak: KeccakSpec,
    /// The channel of the public tuple `(public_channel, pi_0, pi_1, pi_2, pi_3)`, which the verifier pushes from the
    /// public input's four words.
    pub public_channel: K,
}

/// Where a circuit's Keccak component is, and the channels it answers on.
///
/// The component's table must be exactly the one `keccak_component` builds from these channels: its pairing of rows
/// to calls rests on every tuple of a row sharing the row's request identifier.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct KeccakSpec {
    /// The component's table.
    pub table: usize,
    /// The component's channels.
    pub channels: KeccakChannels,
}

/// The indicator of a table's padding rows, the rows from `rows` on.
pub fn padding_indicator(rows: u64, log_height: usize) -> Structure {
    Structure::constant(K(1)) + Structure::less_than(rows, log_height)
}

/// Why a circuit is not well formed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MalformedCircuit(pub String);

impl std::fmt::Display for MalformedCircuit {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "malformed circuit: {}", self.0)
    }
}

impl std::error::Error for MalformedCircuit {}

impl Circuit {
    /// The public tuple's coordinates for a public input.
    pub fn public_tuple(&self, public_input: &[u8; 32]) -> [K; 5] {
        let [w0, w1, w2, w3] = Digest(*public_input).words();
        [self.public_channel, K(w0), K(w1), K(w2), K(w3)]
    }

    /// The Fiat-Shamir IV: the hash of the protocol version and of every part of the circuit, so a proof of one
    /// circuit verifies for no other.
    pub fn fiat_shamir_iv(&self) -> Digest {
        let mut out = CIRCUIT_TAG.to_vec();
        let put = |out: &mut Vec<u8>, v: u64| out.extend(v.to_le_bytes());
        let put_str = |out: &mut Vec<u8>, s: &str| {
            out.extend((s.len() as u64).to_le_bytes());
            out.extend(s.as_bytes());
        };
        let put_expr = |out: &mut Vec<u8>, e: &Expr| {
            put(out, e.terms().len() as u64);
            for &(m, c) in e.terms() {
                let (kind, a, b) = match m {
                    Monomial::One => (0, 0, 0),
                    Monomial::Linear(a) => (1, a, 0),
                    Monomial::Quadratic(a, b) => (2, a, b),
                };
                for v in [kind, a as u64, b as u64, c.0] {
                    put(out, v);
                }
            }
        };
        put_str(&mut out, &self.name);
        put(&mut out, self.keccak.table as u64);
        put(&mut out, self.public_channel.0);
        put(&mut out, self.tables.len() as u64);
        for t in &self.tables {
            put_str(&mut out, &t.name);
            for v in [t.rows, t.log_height as u64, t.columns.len() as u64] {
                put(&mut out, v);
            }
            for (column, padding) in t.columns.iter().zip(&t.padding) {
                match column {
                    Column::Committed => put(&mut out, 0),
                    Column::Structure(s) => {
                        put(&mut out, 1);
                        // A registered column is bound by its length and digest.
                        match &s.registered {
                            None => put(&mut out, 0),
                            Some(r) => {
                                put(&mut out, 1 + r.values().len() as u64);
                                out.extend(r.digest());
                            }
                        }
                        put(&mut out, s.terms.len() as u64);
                        for term in &s.terms {
                            put(&mut out, term.coeff.0);
                            put(&mut out, term.factors.len() as u64);
                            for &(a, b) in &term.factors {
                                put(&mut out, a.0);
                                put(&mut out, b.0);
                            }
                        }
                    }
                    Column::KeccakIn(l) => put(&mut out, 2 + 2 * *l as u64),
                    Column::KeccakOut(l) => put(&mut out, 3 + 2 * *l as u64),
                }
                put(&mut out, padding.0);
            }
            put(&mut out, t.constraints.len() as u64);
            for c in &t.constraints {
                put_expr(&mut out, c);
            }
            put(&mut out, t.flushes.len() as u64);
            for f in &t.flushes {
                put(&mut out, u64::from(f.direction == Direction::Push));
                put(&mut out, f.gate.map_or(u64::MAX, |g| g as u64));
                put(&mut out, f.coords.len() as u64);
                for c in &f.coords {
                    put_expr(&mut out, c);
                }
            }
        }
        keccak_hash(&out)
    }

    /// Check that the circuit is one the protocol proves soundly: degrees at most two, tuples at most `2^BUS_BITS`
    /// wide, gated flushes linear with a boolean committed gate, the Keccak lanes each once in the Keccak table, and
    /// every table at least as tall as its rows and its structure columns.
    ///
    /// # Errors
    ///
    /// The first rule broken.
    pub fn validate(&self) -> Result<(), MalformedCircuit> {
        let fail = |what: String| Err(MalformedCircuit(what));
        for (t, table) in self.tables.iter().enumerate() {
            let at = |what: &str| format!("table {} ({}): {what}", t, table.name);
            if table.names.len() != table.width() || table.padding.len() != table.width() {
                return fail(at("names and padding are per column"));
            }
            if table.log_height > crate::MAX_TABLE_LOG || table.rows > 1 << table.log_height {
                return fail(at("more rows than its height"));
            }
            let is_keccak = self.keccak.table == t;
            let mut lanes = [[false; STATE_LANES]; 2];
            for (c, column) in table.columns.iter().enumerate() {
                match column {
                    Column::Committed => {}
                    Column::Structure(s) => {
                        if s.bits() > table.log_height {
                            return fail(at(&format!("structure column {c} reads bits past the height")));
                        }
                        if table.padding[c] != K(0) {
                            return fail(at("a structure column has no padding value"));
                        }
                        if s.registered
                            .as_ref()
                            .is_some_and(|r| r.values().len() as u64 > table.rows)
                            || s.registered.is_some() && !s.terms.is_empty()
                        {
                            return fail(at(&format!(
                                "registered column {c} runs past the active rows or has separable terms"
                            )));
                        }
                    }
                    Column::KeccakIn(l) | Column::KeccakOut(l) => {
                        let side = usize::from(matches!(column, Column::KeccakOut(_)));
                        if !is_keccak || *l >= STATE_LANES || std::mem::replace(&mut lanes[side][*l], true) {
                            return fail(at("a Keccak lane outside the Keccak table, or twice"));
                        }
                    }
                }
            }
            if is_keccak && lanes.iter().flatten().any(|&seen| !seen) {
                return fail(at("the Keccak table holds every input and output lane"));
            }
            let in_range = |e: &Expr| e.columns().iter().all(|&c| c < table.width());
            for constraint in &table.constraints {
                if constraint.degree() > 2 || !in_range(constraint) {
                    return fail(at("a constraint of degree above two or past the columns"));
                }
            }
            for flush in &table.flushes {
                if flush.coords.len() > 1 << BUS_BITS || flush.coords.iter().any(|e| !in_range(e)) {
                    return fail(at(&format!(
                        "flush {} is too wide or reads past the columns",
                        flush.label
                    )));
                }
                if let Some(gate) = flush.gate {
                    let boolean = &(&Expr::col(gate) * &Expr::col(gate)) + &Expr::col(gate);
                    // A committed gate is boolean and zero on every padding row, so a padding row's leaf is the
                    // identity whatever else it holds, as an ungated one's is. A structure gate is boolean when every
                    // term's constant and factors are bits: a sum of such terms is then a XOR of bits.
                    let pinned = || {
                        table.rows == 1 << table.log_height
                            || table.columns.iter().enumerate().any(|(c, column)| {
                                *column == Column::Structure(padding_indicator(table.rows, table.log_height))
                                    && table.constraints.contains(&(&Expr::col(c) * &Expr::col(gate)))
                            })
                    };
                    let bit = |k: K| k == K(0) || k == K(1);
                    let gate_ok = match table.columns.get(gate) {
                        Some(Column::Committed) => {
                            table.padding[gate] == K(0) && table.constraints.contains(&boolean) && pinned()
                        }
                        Some(Column::Structure(s)) => {
                            s.terms
                                .iter()
                                .all(|t| bit(t.coeff) && t.factors.iter().all(|&(a, b)| bit(a) && bit(b)))
                                && s.registered.as_ref().is_none_or(|r| r.values().iter().all(|&v| v <= 1))
                        }
                        _ => false,
                    };
                    if !gate_ok || flush.coords.iter().any(|e| e.degree() > 1) {
                        return fail(at(&format!(
                            "flush {} needs a boolean gate (a committed column zero on padding, or a structure \
                             column) and linear coordinates",
                            flush.label
                        )));
                    }
                }
            }
        }
        for table in &self.tables {
            if table.flushes.is_empty() {
                return fail(format!("table {} flushes nothing", table.name));
            }
        }
        // The stacked opening's batching challenge is drawn under the ring switch's grind, which the Keccak reduction
        // brings.
        let table = self
            .tables
            .get(self.keccak.table)
            .ok_or_else(|| MalformedCircuit("no Keccak table".into()))?;
        if *table != keccak_component(&self.keccak.channels, table.rows) {
            return fail("the Keccak table is the component's".into());
        }
        Ok(())
    }
}

/// Builds one table, column by column.
#[derive(Debug)]
pub struct TableBuilder {
    table: Table,
}

impl TableBuilder {
    /// A table of `rows` active rows, of height the least power of two holding them.
    pub fn new(name: impl Into<String>, rows: u64) -> Self {
        Self::with_height(name, rows, crate::multilinear::log2_ceil(rows))
    }

    /// A table of `rows` active rows and height `2^log_height`.
    pub fn with_height(name: impl Into<String>, rows: u64, log_height: usize) -> Self {
        Self {
            table: Table {
                name: name.into(),
                rows,
                log_height,
                columns: Vec::new(),
                names: Vec::new(),
                padding: Vec::new(),
                constraints: Vec::new(),
                flushes: Vec::new(),
            },
        }
    }

    /// The height's log.
    pub fn log_height(&self) -> usize {
        self.table.log_height
    }

    /// The number of columns so far.
    pub fn width(&self) -> usize {
        self.table.columns.len()
    }

    fn add(&mut self, column: Column, name: String) -> Expr {
        self.table.columns.push(column);
        self.table.names.push(name);
        self.table.padding.push(K(0));
        Expr::col(self.table.columns.len() - 1)
    }

    /// A new committed column, zero on padding rows.
    pub fn committed(&mut self, name: impl Into<String>) -> Expr {
        self.add(Column::Committed, name.into())
    }

    /// `N` new committed columns, `name_0` to `name_{N-1}`.
    pub fn committed_array<const N: usize>(&mut self, name: &str) -> [Expr; N] {
        std::array::from_fn(|i| self.committed(format!("{name}_{i}")))
    }

    /// A new committed boolean column, its booleanity a constraint.
    pub fn boolean(&mut self, name: impl Into<String>) -> Expr {
        let b = self.committed(name);
        self.constrain(&(&(&b * &b) + &b));
        b
    }

    /// A structure column.
    pub fn structure(&mut self, name: impl Into<String>, s: Structure) -> Expr {
        self.add(Column::Structure(s), name.into())
    }

    /// A Keccak lane column, input or output.
    pub fn keccak_lane(&mut self, column: Column) -> Expr {
        let name = format!("{column:?}");
        self.add(column, name)
    }

    /// Set the padding value of a committed column.
    pub fn pad(&mut self, column: &Expr, value: K) {
        self.table.padding[single_column(column)] = value;
    }

    /// A constraint: `e` vanishes on every row.
    pub fn constrain(&mut self, e: &Expr) {
        assert!(e.degree() <= 2, "a constraint has degree at most two");
        if !e.is_zero() {
            self.table.constraints.push(e.clone());
        }
    }

    /// `a == b` on every row.
    pub fn assert_eq(&mut self, a: &Expr, b: &Expr) {
        self.constrain(&(a + b));
    }

    /// Push a tuple on every active row.
    pub fn push(&mut self, label: impl Into<String>, coords: Vec<Expr>) {
        self.flush(Direction::Push, label.into(), coords, None);
    }

    /// Pull a tuple on every active row.
    pub fn pull(&mut self, label: impl Into<String>, coords: Vec<Expr>) {
        self.flush(Direction::Pull, label.into(), coords, None);
    }

    /// Flush a tuple on the rows where the boolean column `gate` is 1.
    pub fn flush(&mut self, direction: Direction, label: String, coords: Vec<Expr>, gate: Option<&Expr>) {
        let gate = gate.map(single_column);
        self.table.flushes.push(Flush {
            direction,
            coords,
            gate,
            label,
        });
    }

    /// The table, each committed gate pinned to zero on the padding rows.
    pub fn build(mut self) -> Table {
        let mut gates: Vec<usize> = (self.table.flushes.iter())
            .filter_map(|f| f.gate)
            .filter(|&g| self.table.columns[g] == Column::Committed)
            .collect();
        gates.sort_unstable();
        gates.dedup();
        if !gates.is_empty() && self.table.rows < 1 << self.table.log_height {
            let padding = padding_indicator(self.table.rows, self.table.log_height);
            let inactive = self.structure("padding row", padding);
            for g in gates {
                self.constrain(&(&inactive * &Expr::col(g)));
            }
        }
        self.table
    }
}

/// The index of a polynomial that is one column.
///
/// # Panics
///
/// If it is not exactly one column with coefficient one.
pub fn single_column(e: &Expr) -> usize {
    match e.terms() {
        [(Monomial::Linear(c), K(1))] => *c,
        _ => panic!("expected a single column, got {e:?}"),
    }
}

/// Distinct channel names, as constants: the first coordinate of every tuple.
#[derive(Debug, Default)]
pub struct Channels {
    next: u64,
}

impl Channels {
    /// A channel no other call of this registry returns.
    pub fn fresh(&mut self) -> K {
        self.next += 1;
        // Far from every identifier a circuit forms, which are small powers of g.
        gpow(1 << 40 | self.next)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A circuit of one gated push, pulled by a second table, and a Keccak component of one honest call's height.
    fn gated(rows: u64, log_height: usize) -> Circuit {
        let mut channels = Channels::default();
        let public_channel = channels.fresh();
        let channel = channels.fresh();
        let keccak = KeccakChannels::new(&mut channels);
        let mut t = TableBuilder::with_height("t", rows, log_height);
        let g = t.boolean("g");
        let x = t.committed("x");
        t.flush(
            Direction::Push,
            "push".into(),
            vec![Expr::constant(channel), x.clone()],
            Some(&g),
        );
        let mut u = TableBuilder::new("u", 1);
        let y = u.committed("y");
        u.pull("pull", vec![Expr::constant(channel), y]);
        Circuit {
            name: "gated".into(),
            tables: vec![t.build(), u.build(), keccak_component(&keccak, 1)],
            keccak: KeccakSpec {
                table: 2,
                channels: keccak,
            },
            public_channel,
        }
    }

    /// A committed gate must be pinned to zero on the padding rows: without it, a padding row could flush a genuine
    /// tuple, since its leaf `1 + gate (1 + fingerprint)` carries the fingerprint's `beta` where the gate is 1.
    #[test]
    fn a_committed_gate_is_pinned_on_padding_rows() {
        let circuit = gated(1, 2);
        circuit.validate().expect("the builder pins the gate");
        let mut unpinned = circuit.clone();
        let pin = unpinned.tables[0].constraints.len() - 1;
        unpinned.tables[0].constraints.remove(pin);
        assert!(
            unpinned.validate().is_err(),
            "a gate free on the padding rows is refused"
        );
        // A table with no padding row needs no pin.
        let full = gated(4, 2);
        assert_eq!(full.tables[0].constraints.len(), 1, "booleanity alone");
        full.validate().expect("no padding row");
    }

    /// The padding indicator is 1 exactly on the rows from `rows` on.
    #[test]
    fn the_padding_indicator_marks_the_padding_rows() {
        for log_height in 0..5 {
            for rows in 0..=1u64 << log_height {
                let indicator = padding_indicator(rows, log_height);
                for z in 0..1u64 << log_height {
                    assert_eq!(indicator.at(z), K(u64::from(z >= rows)), "rows {rows} row {z}");
                }
            }
        }
    }

    /// A committed gate needs its booleanity constraint.
    #[test]
    fn a_committed_gate_is_boolean() {
        let mut circuit = gated(4, 2);
        circuit.tables[0].constraints.clear();
        assert!(circuit.validate().is_err());
    }

    /// The Keccak table is the component's, exactly.
    #[test]
    fn the_keccak_table_is_the_component() {
        let mut circuit = gated(1, 2);
        circuit.tables[2].flushes[0].coords.remove(1); // an input tuple without its request identifier
        assert!(circuit.validate().is_err());
    }

    /// The Fiat-Shamir IV binds every part of the circuit.
    #[test]
    fn the_iv_binds_every_part() {
        let base = gated(1, 2);
        let iv = base.fiat_shamir_iv();
        let edits: [&dyn Fn(&mut Circuit); 8] = [
            &|c| c.name.push('x'),
            &|c| c.public_channel = K(c.public_channel.0 ^ 1),
            &|c| c.tables[0].rows = 2,
            &|c| c.tables[0].padding[1] = K(9),
            &|c| c.tables[0].flushes[0].gate = None,
            &|c| c.tables[0].constraints[0] = Expr::col(1),
            &|c| {
                let s = c.tables[0].width() - 1;
                if let Column::Structure(st) = &mut c.tables[0].columns[s] {
                    st.terms[0].coeff = K(st.terms[0].coeff.0 ^ 4);
                }
            },
            &|c| {
                let s = c.tables[0].width() - 1;
                if let Column::Structure(st) = &mut c.tables[0].columns[s] {
                    let term = st
                        .terms
                        .iter_mut()
                        .find(|t| !t.factors.is_empty())
                        .expect("a term reads a bit");
                    term.factors[0].1 = K(term.factors[0].1.0 ^ 4);
                }
            },
        ];
        for (i, edit) in edits.iter().enumerate() {
            let mut c = base.clone();
            edit(&mut c);
            assert_ne!(c.fiat_shamir_iv(), iv, "edit {i}");
        }
    }

    /// A structure gate whose terms are not all bits may take values other than 0 and 1.
    #[test]
    fn a_structure_gate_is_boolean() {
        let mut circuit = gated(4, 2);
        let table = &mut circuit.tables[0];
        table
            .columns
            .push(Column::Structure(Structure::pattern(1, 2).scaled(K(3))));
        table.names.push("s".into());
        table.padding.push(K(0));
        table.flushes[0].gate = Some(table.width() - 1);
        assert!(circuit.validate().is_err());
        // A factor that is not a bit, under a bit coefficient.
        let s = circuit.tables[0].width() - 1;
        let mut factor = Structure::pattern(1, 2);
        factor.terms[0].factors[1] = (K(1), K(2));
        circuit.tables[0].columns[s] = Column::Structure(factor);
        assert!(circuit.validate().is_err());
        circuit.tables[0].columns[s] = Column::Structure(Structure::pattern(1, 2));
        circuit.validate().expect("a pattern is boolean");
    }
}

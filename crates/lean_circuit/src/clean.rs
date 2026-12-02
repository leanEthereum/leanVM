//! Clean circuit interchange format (`LCIR1` / `LCWT1`) for Lean 4 Clean frontends.
//!
//! A Lean 4 Clean package defines tables, degree-two constraints, bus interactions, and witness generators over
//! `K = GF(2)[x]/(x^64 + x^4 + x^3 + x + 1)` and exports them into the compact little-endian binary formats decoded
//! here into [`verifier::circuit::Circuit`] and [`CircuitWitness`].

use std::fmt;
use std::sync::OnceLock;

use keccak256::STATE_LANES;
use verifier::K;
use verifier::circuit::{
    Circuit, Column, Direction, Expr, Flush, KeccakChannels, KeccakSpec, MalformedCircuit, Monomial, Separable,
    Structure, Table, TableBuilder, keccak_component,
};

use crate::witness::{CircuitWitness, TableWitness};

/// Magic header for serialized Clean circuits.
pub const CIRCUIT_MAGIC: &[u8; 8] = b"LCIR1\0\0\0";

/// Magic header for serialized Clean witnesses.
pub const WITNESS_MAGIC: &[u8; 8] = b"LCWT1\0\0\0";

/// Magic header for serialized Clean table blueprints (`TableBlueprint` bundles for parameterized tables).
pub const BLUEPRINT_MAGIC: &[u8; 8] = b"LCTB1\0\0\0";

/// Magic header for Clean-compiled Universal `R` metadata (`LURM1`).
pub const UNIVERSAL_META_MAGIC: &[u8; 8] = b"LURM1\0\0\0";

/// Why decoding a Clean circuit or witness failed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CleanError {
    /// Header magic did not match `LCIR1` or `LCWT1`.
    BadMagic,
    /// Input ended before the expected value was read.
    UnexpectedEof,
    /// Trailing bytes remained after decoding.
    TrailingBytes(usize),
    /// A UTF-8 string field was invalid.
    InvalidUtf8,
    /// An enum tag or flag byte was out of range.
    InvalidTag(&'static str, u8),
    /// A count or length exceeded what the circuit or input allows.
    InvalidLength(&'static str),
    /// The decoded circuit failed [`Circuit::validate`].
    Malformed(MalformedCircuit),
}

impl fmt::Display for CleanError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::BadMagic => write!(f, "invalid Clean IR magic header"),
            Self::UnexpectedEof => write!(f, "unexpected end of Clean IR stream"),
            Self::TrailingBytes(n) => write!(f, "{n} trailing bytes in Clean IR stream"),
            Self::InvalidUtf8 => write!(f, "invalid UTF-8 string in Clean IR"),
            Self::InvalidTag(what, tag) => write!(f, "invalid {what} tag {tag}"),
            Self::InvalidLength(what) => write!(f, "invalid length for {what}"),
            Self::Malformed(e) => write!(f, "{e}"),
        }
    }
}

impl std::error::Error for CleanError {}

impl From<MalformedCircuit> for CleanError {
    fn from(e: MalformedCircuit) -> Self {
        Self::Malformed(e)
    }
}

struct Reader<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Reader<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    fn remaining(&self) -> usize {
        self.bytes.len() - self.pos
    }

    fn take(&mut self, n: usize) -> Result<&'a [u8], CleanError> {
        let end = self.pos.checked_add(n).ok_or(CleanError::UnexpectedEof)?;
        if end > self.bytes.len() {
            return Err(CleanError::UnexpectedEof);
        }
        let slice = &self.bytes[self.pos..end];
        self.pos = end;
        Ok(slice)
    }

    fn u8(&mut self) -> Result<u8, CleanError> {
        Ok(self.take(1)?[0])
    }

    fn u32(&mut self) -> Result<u32, CleanError> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()))
    }

    fn u64(&mut self) -> Result<u64, CleanError> {
        Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap()))
    }

    fn string(&mut self) -> Result<String, CleanError> {
        let len = self.u32()? as usize;
        let bytes = self.take(len)?;
        String::from_utf8(bytes.to_vec()).map_err(|_| CleanError::InvalidUtf8)
    }

    fn expr(&mut self) -> Result<Expr, CleanError> {
        let n_terms = self.u32()? as usize;
        // Each term is at least 9 bytes (1 tag + 8 coeff).
        if n_terms > self.remaining() / 9 {
            return Err(CleanError::UnexpectedEof);
        }
        let mut terms = Vec::with_capacity(n_terms);
        for _ in 0..n_terms {
            let tag = self.u8()?;
            let monomial = match tag {
                0 => Monomial::One,
                1 => Monomial::Linear(self.u32()? as usize),
                2 => {
                    let a = self.u32()? as usize;
                    let b = self.u32()? as usize;
                    Monomial::Quadratic(a.min(b), a.max(b))
                }
                other => return Err(CleanError::InvalidTag("monomial", other)),
            };
            let coeff = K(self.u64()?);
            terms.push((monomial, coeff));
        }
        Ok(Expr::from_terms(terms))
    }

    fn finish(self) -> Result<(), CleanError> {
        let rem = self.remaining();
        if rem != 0 {
            return Err(CleanError::TrailingBytes(rem));
        }
        Ok(())
    }
}

fn push_str(out: &mut Vec<u8>, s: &str) {
    out.extend_from_slice(&(s.len() as u32).to_le_bytes());
    out.extend_from_slice(s.as_bytes());
}

fn push_expr(out: &mut Vec<u8>, expr: &Expr) {
    out.extend_from_slice(&(expr.terms().len() as u32).to_le_bytes());
    for &(m, c) in expr.terms() {
        match m {
            Monomial::One => out.push(0),
            Monomial::Linear(a) => {
                out.push(1);
                out.extend_from_slice(&(a as u32).to_le_bytes());
            }
            Monomial::Quadratic(a, b) => {
                out.push(2);
                out.extend_from_slice(&(a as u32).to_le_bytes());
                out.extend_from_slice(&(b as u32).to_le_bytes());
            }
        }
        out.extend_from_slice(&c.0.to_le_bytes());
    }
}

/// Encode `circuit` into `LCIR1` bytes.
///
/// The Keccak component table must be the last table of `circuit`, as produced by [`decode_circuit`] and the standard
/// circuit builders.
///
/// # Errors
///
/// Returns [`CleanError::Malformed`] if `circuit` fails validation or [`CleanError::InvalidLength`] if the Keccak table
/// is not the final table.
pub fn encode_circuit(circuit: &Circuit) -> Result<Vec<u8>, CleanError> {
    circuit.validate()?;
    if circuit.keccak.table + 1 != circuit.tables.len() {
        return Err(CleanError::InvalidLength("keccak table must be last"));
    }
    let keccak_rows = circuit.tables[circuit.keccak.table].rows;
    let user_tables = &circuit.tables[..circuit.keccak.table];

    let mut out = Vec::new();
    out.extend_from_slice(CIRCUIT_MAGIC);
    push_str(&mut out, &circuit.name);
    out.extend_from_slice(&circuit.public_channel.0.to_le_bytes());
    for c in circuit.keccak.channels.inputs {
        out.extend_from_slice(&c.0.to_le_bytes());
    }
    for c in circuit.keccak.channels.outputs {
        out.extend_from_slice(&c.0.to_le_bytes());
    }
    out.extend_from_slice(&keccak_rows.to_le_bytes());
    out.extend_from_slice(&(user_tables.len() as u32).to_le_bytes());

    for table in user_tables {
        push_str(&mut out, &table.name);
        out.extend_from_slice(&table.rows.to_le_bytes());
        out.extend_from_slice(&(table.log_height as u32).to_le_bytes());
        out.extend_from_slice(&(table.columns.len() as u32).to_le_bytes());
        for (i, col) in table.columns.iter().enumerate() {
            push_str(&mut out, &table.names[i]);
            match col {
                Column::Committed => {
                    out.push(0);
                    out.extend_from_slice(&table.padding[i].0.to_le_bytes());
                }
                Column::Structure(s) => {
                    if let Some(reg) = &s.registered {
                        out.push(2);
                        let vals = reg.values();
                        out.extend_from_slice(&(vals.len() as u32).to_le_bytes());
                        for &v in vals {
                            out.extend_from_slice(&v.to_le_bytes());
                        }
                    } else {
                        out.push(1);
                        out.extend_from_slice(&(s.terms.len() as u32).to_le_bytes());
                        for term in &s.terms {
                            out.extend_from_slice(&term.coeff.0.to_le_bytes());
                            out.extend_from_slice(&(term.factors.len() as u32).to_le_bytes());
                            for &(a, b) in &term.factors {
                                out.extend_from_slice(&a.0.to_le_bytes());
                                out.extend_from_slice(&b.0.to_le_bytes());
                            }
                        }
                    }
                }
                Column::KeccakIn(_) | Column::KeccakOut(_) => {
                    return Err(CleanError::InvalidLength("unexpected keccak column in user table"));
                }
            }
        }
        out.extend_from_slice(&(table.constraints.len() as u32).to_le_bytes());
        for c in &table.constraints {
            push_expr(&mut out, c);
        }
        out.extend_from_slice(&(table.flushes.len() as u32).to_le_bytes());
        for flush in &table.flushes {
            out.push(match flush.direction {
                Direction::Push => 0,
                Direction::Pull => 1,
            });
            match flush.gate {
                None => out.push(0),
                Some(g) => {
                    out.push(1);
                    out.extend_from_slice(&(g as u32).to_le_bytes());
                }
            }
            push_str(&mut out, &flush.label);
            out.extend_from_slice(&(flush.coords.len() as u32).to_le_bytes());
            for coord in &flush.coords {
                push_expr(&mut out, coord);
            }
        }
    }
    Ok(out)
}

/// Decode an `LCIR1` byte stream into a validated [`Circuit`].
///
/// The Keccak component table is constructed from the encoded channels and row count and appended as the final table.
///
/// # Errors
///
/// Returns [`CleanError`] on truncated/malformed input or if the resulting circuit fails [`Circuit::validate`].
pub fn decode_circuit(bytes: &[u8]) -> Result<Circuit, CleanError> {
    let mut r = Reader::new(bytes);
    if r.take(8)? != CIRCUIT_MAGIC {
        return Err(CleanError::BadMagic);
    }
    let name = r.string()?;
    let public_channel = K(r.u64()?);
    let keccak_channels = KeccakChannels {
        inputs: [K(r.u64()?), K(r.u64()?)],
        outputs: [K(r.u64()?), K(r.u64()?), K(r.u64()?)],
    };
    let keccak_rows = r.u64()?;
    let n_tables = r.u32()? as usize;
    if n_tables > r.remaining() {
        return Err(CleanError::UnexpectedEof);
    }

    let mut tables = Vec::with_capacity(n_tables + 1);
    for _ in 0..n_tables {
        let t_name = r.string()?;
        let rows = r.u64()?;
        let log_height = r.u32()? as usize;
        let n_cols = r.u32()? as usize;
        if n_cols > r.remaining() {
            return Err(CleanError::UnexpectedEof);
        }
        let mut columns = Vec::with_capacity(n_cols);
        let mut names = Vec::with_capacity(n_cols);
        let mut padding = Vec::with_capacity(n_cols);
        for _ in 0..n_cols {
            let col_name = r.string()?;
            let kind = r.u8()?;
            match kind {
                0 => {
                    columns.push(Column::Committed);
                    padding.push(K(r.u64()?));
                }
                1 => {
                    let n_terms = r.u32()? as usize;
                    if n_terms > r.remaining() / 12 {
                        return Err(CleanError::UnexpectedEof);
                    }
                    let mut terms = Vec::with_capacity(n_terms);
                    for _ in 0..n_terms {
                        let coeff = K(r.u64()?);
                        let n_factors = r.u32()? as usize;
                        if n_factors > r.remaining() / 16 {
                            return Err(CleanError::UnexpectedEof);
                        }
                        let mut factors = Vec::with_capacity(n_factors);
                        for _ in 0..n_factors {
                            factors.push((K(r.u64()?), K(r.u64()?)));
                        }
                        terms.push(Separable { coeff, factors });
                    }
                    columns.push(Column::Structure(Structure::separable(terms)));
                    padding.push(K(0));
                }
                2 => {
                    let n_vals = r.u32()? as usize;
                    if n_vals > r.remaining() / 8 {
                        return Err(CleanError::UnexpectedEof);
                    }
                    let mut vals = Vec::with_capacity(n_vals);
                    for _ in 0..n_vals {
                        vals.push(r.u64()?);
                    }
                    columns.push(Column::Structure(Structure::registered(vals)));
                    padding.push(K(0));
                }
                other => return Err(CleanError::InvalidTag("column", other)),
            }
            names.push(col_name);
        }

        let n_constraints = r.u32()? as usize;
        if n_constraints > r.remaining() / 4 {
            return Err(CleanError::UnexpectedEof);
        }
        let mut constraints = Vec::with_capacity(n_constraints);
        for _ in 0..n_constraints {
            constraints.push(r.expr()?);
        }

        let n_flushes = r.u32()? as usize;
        if n_flushes > r.remaining() / 4 {
            return Err(CleanError::UnexpectedEof);
        }
        let mut flushes = Vec::with_capacity(n_flushes);
        for _ in 0..n_flushes {
            let direction = match r.u8()? {
                0 => Direction::Push,
                1 => Direction::Pull,
                other => return Err(CleanError::InvalidTag("direction", other)),
            };
            let gate = match r.u8()? {
                0 => None,
                1 => Some(r.u32()? as usize),
                other => return Err(CleanError::InvalidTag("gate flag", other)),
            };
            let label = r.string()?;
            let n_coords = r.u32()? as usize;
            if n_coords > r.remaining() / 4 {
                return Err(CleanError::UnexpectedEof);
            }
            let mut coords = Vec::with_capacity(n_coords);
            for _ in 0..n_coords {
                coords.push(r.expr()?);
            }
            flushes.push(Flush {
                direction,
                coords,
                gate,
                label,
            });
        }

        tables.push(Table {
            name: t_name,
            rows,
            log_height,
            columns,
            names,
            padding,
            constraints,
            flushes,
        });
    }
    r.finish()?;

    let keccak_table = tables.len();
    tables.push(keccak_component(&keccak_channels, keccak_rows));
    let circuit = Circuit {
        name,
        tables,
        keccak: KeccakSpec {
            table: keccak_table,
            channels: keccak_channels,
        },
        public_channel,
    };
    circuit.validate()?;
    Ok(circuit)
}

/// Encode `witness` and `public_input` for `circuit` into `LCWT1` bytes.
///
/// # Errors
///
/// Returns [`CleanError::InvalidLength`] if table or row counts do not match `circuit`.
pub fn encode_witness(
    circuit: &Circuit,
    witness: &CircuitWitness,
    public_input: &[u8; 32],
) -> Result<Vec<u8>, CleanError> {
    if circuit.keccak.table + 1 != circuit.tables.len() || witness.tables.len() != circuit.tables.len() {
        return Err(CleanError::InvalidLength("witness table count"));
    }
    let user_tables = circuit.keccak.table;
    let mut out = Vec::new();
    out.extend_from_slice(WITNESS_MAGIC);
    out.extend_from_slice(public_input);
    out.extend_from_slice(&(user_tables as u32).to_le_bytes());
    for t in 0..user_tables {
        let table = &circuit.tables[t];
        let tw = &witness.tables[t];
        if tw.columns.len() != table.columns.len() {
            return Err(CleanError::InvalidLength("table column count"));
        }
        let committed: Vec<&Vec<u64>> = table
            .columns
            .iter()
            .zip(&tw.columns)
            .filter_map(|(c, vals)| matches!(c, Column::Committed).then_some(vals))
            .collect();
        out.extend_from_slice(&(committed.len() as u32).to_le_bytes());
        for col_vals in committed {
            if col_vals.len() != table.rows as usize {
                return Err(CleanError::InvalidLength("column row count"));
            }
            out.extend_from_slice(&(col_vals.len() as u32).to_le_bytes());
            for &v in col_vals {
                out.extend_from_slice(&v.to_le_bytes());
            }
        }
    }
    let expected_keccak = circuit.tables[circuit.keccak.table].rows as usize;
    if witness.keccak.len() != expected_keccak {
        return Err(CleanError::InvalidLength("keccak call count"));
    }
    out.extend_from_slice(&(witness.keccak.len() as u32).to_le_bytes());
    for call in &witness.keccak {
        out.extend_from_slice(&call.req.to_le_bytes());
        let flags = u8::from(call.wide) | (u8::from(call.full) << 1);
        out.push(flags);
        for &lane in &call.input {
            out.extend_from_slice(&lane.to_le_bytes());
        }
    }
    Ok(out)
}

/// Decode an `LCWT1` byte stream for `circuit` into `(CircuitWitness, public_input)`.
///
/// Computes the Keccak permutation outputs for every recorded call and populates the Keccak component table's committed
/// columns.
///
/// # Errors
///
/// Returns [`CleanError`] on truncated/malformed input or shape mismatch with `circuit`.
pub fn decode_witness(circuit: &Circuit, bytes: &[u8]) -> Result<(CircuitWitness, [u8; 32]), CleanError> {
    if circuit.keccak.table + 1 != circuit.tables.len() {
        return Err(CleanError::InvalidLength("keccak table must be last"));
    }
    let mut r = Reader::new(bytes);
    if r.take(8)? != WITNESS_MAGIC {
        return Err(CleanError::BadMagic);
    }
    let mut public_input = [0u8; 32];
    public_input.copy_from_slice(r.take(32)?);

    let n_tables = r.u32()? as usize;
    if n_tables != circuit.keccak.table {
        return Err(CleanError::InvalidLength("witness table count"));
    }

    let mut tables = Vec::with_capacity(circuit.tables.len());
    for t in 0..n_tables {
        let table = &circuit.tables[t];
        let expected_committed = table.columns.iter().filter(|c| matches!(c, Column::Committed)).count();
        let n_committed = r.u32()? as usize;
        if n_committed != expected_committed {
            return Err(CleanError::InvalidLength("committed column count"));
        }
        let mut columns = Vec::with_capacity(table.columns.len());
        for col in &table.columns {
            match col {
                Column::Committed => {
                    let n_rows = r.u32()? as usize;
                    if n_rows != table.rows as usize {
                        return Err(CleanError::InvalidLength("column row count"));
                    }
                    if n_rows > r.remaining() / 8 {
                        return Err(CleanError::UnexpectedEof);
                    }
                    let mut vals = Vec::with_capacity(n_rows);
                    for _ in 0..n_rows {
                        vals.push(r.u64()?);
                    }
                    columns.push(vals);
                }
                _ => columns.push(Vec::new()),
            }
        }
        tables.push(TableWitness { columns });
    }
    tables.push(TableWitness::zeros(&circuit.tables[circuit.keccak.table]));

    let mut witness = CircuitWitness {
        tables,
        keccak: Vec::new(),
    };
    let n_keccak = r.u32()? as usize;
    let expected_keccak = circuit.tables[circuit.keccak.table].rows as usize;
    if n_keccak != expected_keccak {
        return Err(CleanError::InvalidLength("keccak call count"));
    }
    // Each call is 8 (req) + 1 (flags) + 25 * 8 (input) = 209 bytes.
    if n_keccak > r.remaining() / (9 + STATE_LANES * 8) {
        return Err(CleanError::UnexpectedEof);
    }
    for _ in 0..n_keccak {
        let req = r.u64()?;
        let flags = r.u8()?;
        if flags > 3 {
            return Err(CleanError::InvalidTag("keccak flags", flags));
        }
        let wide = flags & 1 != 0;
        let full = flags & 2 != 0;
        let mut input = [0u64; STATE_LANES];
        for lane in &mut input {
            *lane = r.u64()?;
        }
        witness.keccak(req, input, wide, full);
    }
    r.finish()?;
    witness.finish_keccak(circuit);
    Ok((witness, public_input))
}

/// Symbolic bus channel tag in a Clean [`TableBlueprint`], resolved to live circuit channels at instantiation time.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum ChannelTag {
    /// No prepended constant channel: `coords[0]` already holds the dynamic channel expression.
    Raw = 0,
    /// Recursion wire bus channel.
    Wire = 1,
    /// Keccak input part 0 (`lanes 0..14`).
    KeccakIn0 = 2,
    /// Keccak input part 1 (`lanes 14..25`).
    KeccakIn1 = 3,
    /// Keccak output part 0 (`lanes 0..2`).
    KeccakOut0 = 4,
    /// Keccak output part 1 (`lanes 2..16`).
    KeccakOut1 = 5,
    /// Keccak output part 2 (`lanes 16..25`).
    KeccakOut2 = 6,
    /// `ClaimBlock` stream start channel.
    ClaimStart = 7,
    /// `ClaimBlock` carry chain channel.
    ClaimCarry = 8,
    /// `ClaimBlock` stream done channel.
    ClaimDone = 9,
    /// `ClaimBlock` shared claim pool channel.
    ClaimPool = 10,
}

impl ChannelTag {
    fn from_u8(tag: u8) -> Result<Self, CleanError> {
        match tag {
            0 => Ok(Self::Raw),
            1 => Ok(Self::Wire),
            2 => Ok(Self::KeccakIn0),
            3 => Ok(Self::KeccakIn1),
            4 => Ok(Self::KeccakOut0),
            5 => Ok(Self::KeccakOut1),
            6 => Ok(Self::KeccakOut2),
            7 => Ok(Self::ClaimStart),
            8 => Ok(Self::ClaimCarry),
            9 => Ok(Self::ClaimDone),
            10 => Ok(Self::ClaimPool),
            other => Err(CleanError::InvalidTag("blueprint channel", other)),
        }
    }
}

/// One bus flush in a Clean [`TableBlueprint`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlueprintFlush {
    /// Push or pull.
    pub direction: Direction,
    /// Optional boolean gate column index.
    pub gate: Option<usize>,
    /// Diagnostic label.
    pub label: String,
    /// Symbolic channel tag prepended to `coords` (unless [`ChannelTag::Raw`]).
    pub channel: ChannelTag,
    /// Coordinate polynomials (without the constant channel coordinate when `channel != Raw`).
    pub coords: Vec<Expr>,
}

/// Clean-compiled constraints and bus flushes for a parameterized table (recursion gadgets and `ClaimBlock`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TableBlueprint {
    /// Unique blueprint name (e.g., `"mul"`, `"sponge"`, `"bits 8"`, `"claim block"`).
    pub name: String,
    /// Total expected table column width (`n_committed + n_registered + n_slots` or structure + committed).
    pub width: usize,
    /// Degree-at-most-two constraints compiled from Clean `assertZero`.
    pub constraints: Vec<Expr>,
    /// Bus flushes compiled from Clean `Channel.*` interactions.
    pub flushes: Vec<BlueprintFlush>,
}

impl TableBlueprint {
    /// Instantiate this Clean-compiled blueprint onto a [`TableBuilder`] whose columns have already been allocated.
    ///
    /// # Panics
    ///
    /// If `t.width()` does not match `self.width`.
    pub fn apply_to_builder(&self, t: &mut TableBuilder, resolve_channel: impl Fn(ChannelTag) -> K) {
        assert_eq!(
            t.width(),
            self.width,
            "Clean blueprint '{}' width mismatch (expected {}, got {})",
            self.name,
            self.width,
            t.width()
        );
        for c in &self.constraints {
            t.constrain(c);
        }
        for fl in &self.flushes {
            let mut coords = Vec::with_capacity(fl.coords.len() + usize::from(fl.channel != ChannelTag::Raw));
            if fl.channel != ChannelTag::Raw {
                coords.push(Expr::constant(resolve_channel(fl.channel)));
            }
            coords.extend(fl.coords.iter().cloned());
            let gate_expr = fl.gate.map(Expr::col);
            t.flush(fl.direction, fl.label.clone(), coords, gate_expr.as_ref());
        }
    }
}

/// A collection of Clean-compiled [`TableBlueprint`]s encoded in `LCTB1`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlueprintBundle {
    /// All blueprints in the bundle.
    pub tables: Vec<TableBlueprint>,
}

impl BlueprintBundle {
    /// Look up a blueprint by name.
    pub fn get(&self, name: &str) -> Option<&TableBlueprint> {
        self.tables.iter().find(|t| t.name == name)
    }
}

/// Encode a [`BlueprintBundle`] into `LCTB1` bytes.
pub fn encode_blueprints(bundle: &BlueprintBundle) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(BLUEPRINT_MAGIC);
    out.extend_from_slice(&(bundle.tables.len() as u32).to_le_bytes());
    for bp in &bundle.tables {
        push_str(&mut out, &bp.name);
        out.extend_from_slice(&(bp.width as u32).to_le_bytes());
        out.extend_from_slice(&(bp.constraints.len() as u32).to_le_bytes());
        for c in &bp.constraints {
            push_expr(&mut out, c);
        }
        out.extend_from_slice(&(bp.flushes.len() as u32).to_le_bytes());
        for fl in &bp.flushes {
            out.push(match fl.direction {
                Direction::Push => 0,
                Direction::Pull => 1,
            });
            match fl.gate {
                None => out.push(0),
                Some(g) => {
                    out.push(1);
                    out.extend_from_slice(&(g as u32).to_le_bytes());
                }
            }
            push_str(&mut out, &fl.label);
            out.push(fl.channel as u8);
            out.extend_from_slice(&(fl.coords.len() as u32).to_le_bytes());
            for coord in &fl.coords {
                push_expr(&mut out, coord);
            }
        }
    }
    out
}

/// Decode an `LCTB1` byte stream into a [`BlueprintBundle`].
///
/// # Errors
///
/// Returns [`CleanError`] on malformed header, invalid tags, truncated data, or trailing bytes.
pub fn decode_blueprints(bytes: &[u8]) -> Result<BlueprintBundle, CleanError> {
    let mut r = Reader::new(bytes);
    if r.take(8)? != BLUEPRINT_MAGIC {
        return Err(CleanError::BadMagic);
    }
    let n_tables = r.u32()? as usize;
    if n_tables > r.remaining() / 16 {
        return Err(CleanError::UnexpectedEof);
    }
    let mut tables = Vec::with_capacity(n_tables);
    for _ in 0..n_tables {
        let name = r.string()?;
        let width = r.u32()? as usize;
        let n_constraints = r.u32()? as usize;
        if n_constraints > r.remaining() / 4 {
            return Err(CleanError::UnexpectedEof);
        }
        let mut constraints = Vec::with_capacity(n_constraints);
        for _ in 0..n_constraints {
            constraints.push(r.expr()?);
        }
        let n_flushes = r.u32()? as usize;
        if n_flushes > r.remaining() / 11 {
            return Err(CleanError::UnexpectedEof);
        }
        let mut flushes = Vec::with_capacity(n_flushes);
        for _ in 0..n_flushes {
            let direction = match r.u8()? {
                0 => Direction::Push,
                1 => Direction::Pull,
                other => return Err(CleanError::InvalidTag("direction", other)),
            };
            let gate = match r.u8()? {
                0 => None,
                1 => Some(r.u32()? as usize),
                other => return Err(CleanError::InvalidTag("gate flag", other)),
            };
            let label = r.string()?;
            let channel = ChannelTag::from_u8(r.u8()?)?;
            let n_coords = r.u32()? as usize;
            if n_coords > r.remaining() / 4 {
                return Err(CleanError::UnexpectedEof);
            }
            let mut coords = Vec::with_capacity(n_coords);
            for _ in 0..n_coords {
                coords.push(r.expr()?);
            }
            flushes.push(BlueprintFlush {
                direction,
                gate,
                label,
                channel,
                coords,
            });
        }
        tables.push(TableBlueprint {
            name,
            width,
            constraints,
            flushes,
        });
    }
    r.finish()?;
    Ok(BlueprintBundle { tables })
}

/// Embedded `LCIR1` bytes for the Clean-compiled leanXMSS (16-signature) leaf circuit.
pub const XMSS_16_LCIR: &[u8] = include_bytes!("../clean_artifacts/xmss_16.lcir");

/// Embedded `LCIR1` bytes for the Clean-compiled leanSPHINCS (4-signature) leaf circuit.
pub const SPHINCS_4_LCIR: &[u8] = include_bytes!("../clean_artifacts/sphincs_4.lcir");

/// Embedded `LCIR1` bytes for the Clean-compiled fixed-key LeanDA (1..=32 blobs) leaf circuit.
pub const FIXED_DA_LCIR: &[u8] = include_bytes!("../clean_artifacts/fixed_da.lcir");

/// Embedded `LCTB1` bytes for all Clean-compiled recursion table blueprints (`tables.rs` + `ClaimBlock`).
pub const RECURSION_TABLES_LCTB: &[u8] = include_bytes!("../clean_artifacts/recursion_tables.lctb");

/// Embedded `LURM1` metadata exported by Lean 4 Clean (`LeanCircuit.Circuits.UniversalR.buildUniversalR`).
///
/// Cryptographically binds the converged Universal `R` circuit's 32-byte `fiat_shamir_iv()` and per-`Kind` row
/// targets while staying well below the 1 MiB artifact limit.
pub const UNIVERSAL_R_LURM: &[u8] = include_bytes!("../clean_artifacts/universal_r.lurm");

/// Decoded `LURM1` metadata exported by Lean 4 Clean for Universal `R`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UniversalMeta {
    /// Fixed leanXMSS leaf signature capacity.
    pub xmss_cap: usize,
    /// Fixed leanSPHINCS leaf signature capacity.
    pub sphincs_cap: usize,
    /// Fixed `ClaimBlock` row capacity.
    pub claim_cap_blocks: usize,
    /// Internal leaf PCS `log_inv_rate`.
    pub leaf_rate: usize,
    /// Fixed `rec1` PCS `log_inv_rate`.
    pub rec1_rate: usize,
    /// Converged `Circuit::fiat_shamir_iv()` computed in Lean 4 Clean.
    pub iv: verifier::Digest,
    /// Total number of tables in Universal `R` (including Keccak).
    pub n_tables: usize,
    /// Converged `CircuitLayout::stack_log`.
    pub stack_log: usize,
    /// Converged `RegisteredStack::vars` (`k_reg`).
    pub k_reg: usize,
    /// Converged number of registered structure slots.
    pub reg_slots: usize,
    /// Converged Keccak table row count.
    pub keccak_rows: u64,
    /// Converged `(pad_kind_tag, rows)` targets.
    pub targets: Vec<(u8, usize)>,
}

/// Decode a `LURM1` metadata artifact produced by `clean_circuit export-universal-meta`.
///
/// # Errors
///
/// Returns [`CleanError`] on malformed header, invalid tags, truncated data, or trailing bytes.
pub fn decode_universal_meta(bytes: &[u8]) -> Result<UniversalMeta, CleanError> {
    let mut r = Reader::new(bytes);
    if r.take(8)? != UNIVERSAL_META_MAGIC {
        return Err(CleanError::BadMagic);
    }
    let xmss_cap = r.u32()? as usize;
    let sphincs_cap = r.u32()? as usize;
    let claim_cap_blocks = r.u32()? as usize;
    let leaf_rate = r.u32()? as usize;
    let rec1_rate = r.u32()? as usize;
    let mut iv_bytes = [0u8; 32];
    for i in 0..4 {
        iv_bytes[i * 8..(i + 1) * 8].copy_from_slice(&r.u64()?.to_le_bytes());
    }
    let n_tables = r.u32()? as usize;
    let stack_log = r.u32()? as usize;
    let k_reg = r.u32()? as usize;
    let reg_slots = r.u32()? as usize;
    let keccak_rows = r.u64()?;
    let n_targets = r.u32()? as usize;
    if n_targets > r.remaining() / 5 {
        return Err(CleanError::UnexpectedEof);
    }
    let mut targets = Vec::with_capacity(n_targets);
    for _ in 0..n_targets {
        let tag = r.u8()?;
        if tag > 6 {
            return Err(CleanError::InvalidTag("pad_kind", tag));
        }
        let rows = r.u32()? as usize;
        targets.push((tag, rows));
    }
    r.finish()?;
    Ok(UniversalMeta {
        xmss_cap,
        sphincs_cap,
        claim_cap_blocks,
        leaf_rate,
        rec1_rate,
        iv: verifier::Digest(iv_bytes),
        n_tables,
        stack_log,
        k_reg,
        reg_slots,
        keccak_rows,
        targets,
    })
}

/// Decoded Clean-compiled leanXMSS (16-signature) leaf [`Circuit`].
pub fn xmss_16_circuit() -> &'static Circuit {
    static CELL: OnceLock<Circuit> = OnceLock::new();
    CELL.get_or_init(|| decode_circuit(XMSS_16_LCIR).expect("valid Clean xmss_16.lcir"))
}

/// Decoded Clean-compiled leanSPHINCS (4-signature) leaf [`Circuit`].
pub fn sphincs_4_circuit() -> &'static Circuit {
    static CELL: OnceLock<Circuit> = OnceLock::new();
    CELL.get_or_init(|| decode_circuit(SPHINCS_4_LCIR).expect("valid Clean sphincs_4.lcir"))
}

/// Decoded Clean-compiled fixed-key LeanDA leaf [`Circuit`].
pub fn fixed_da_circuit() -> &'static Circuit {
    static CELL: OnceLock<Circuit> = OnceLock::new();
    CELL.get_or_init(|| decode_circuit(FIXED_DA_LCIR).expect("valid Clean fixed_da.lcir"))
}

/// Decoded Clean-compiled recursion table [`BlueprintBundle`] (`tables.rs` gadgets + `ClaimBlock`).
pub fn recursion_blueprints() -> &'static BlueprintBundle {
    static CELL: OnceLock<BlueprintBundle> = OnceLock::new();
    CELL.get_or_init(|| decode_blueprints(RECURSION_TABLES_LCTB).expect("valid Clean recursion_tables.lctb"))
}

/// Decoded Lean 4 Clean Universal `R` metadata (`universal_r.lurm`).
pub fn universal_r_meta() -> &'static UniversalMeta {
    static CELL: OnceLock<UniversalMeta> = OnceLock::new();
    CELL.get_or_init(|| decode_universal_meta(UNIVERSAL_R_LURM).expect("valid Clean universal_r.lurm"))
}

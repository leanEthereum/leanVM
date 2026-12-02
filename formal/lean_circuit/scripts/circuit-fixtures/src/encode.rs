//! Two writers of circuits that do not validate them, for the malformed cases, and a reader of the second.
//!
//! * `lcir_unchecked`: the `LCIR1` bytes `encode_circuit` writes, without its `Circuit::validate`: a malformed
//!   circuit the format can express, which `decode_circuit` must reject.
//! * `whole` / `read_whole`: the verifier's circuit written whole, `LCVC1\0\0\0`, for what `LCIR1` cannot express (a
//!   Keccak lane in a user table, a registered column with separable terms, a Keccak table other than the
//!   component's): every table, the Keccak table among them, and every column's padding value. A string is its `u32`
//!   byte length and its bytes, a count a `u32`, a word a `u64`, all little-endian; a polynomial as in `LCIR1`. The
//!   circuit: the magic, its name, the public channel, the Keccak table's index (`u32`), the five Keccak channels,
//!   the tables. A table: its name, rows, log-height (`u32`), columns, constraints, flushes as in `LCIR1`. A column:
//!   its name, its kind (`0` committed, `1` structure, `2` Keccak input lane, `3` Keccak output lane), a structure
//!   column's registered flag (`u8`) and values then its separable terms, a lane's index (`u32`), then its padding
//!   value.

use std::sync::Arc;

use verifier::K;
use verifier::circuit::{
    Circuit, Column, Direction, Expr, Flush, KeccakChannels, KeccakSpec, Monomial, Separable, Structure, Table,
};

/// The magic of a circuit written whole.
pub const WHOLE_MAGIC: &[u8; 8] = b"LCVC1\0\0\0";

fn count(out: &mut Vec<u8>, n: usize) {
    out.extend(u32::try_from(n).expect("a u32 count").to_le_bytes());
}

fn string(out: &mut Vec<u8>, s: &str) {
    count(out, s.len());
    out.extend(s.as_bytes());
}

fn expr(out: &mut Vec<u8>, e: &Expr) {
    count(out, e.terms().len());
    for &(m, c) in e.terms() {
        match m {
            Monomial::One => out.push(0),
            Monomial::Linear(a) => {
                out.push(1);
                count(out, a);
            }
            Monomial::Quadratic(a, b) => {
                out.push(2);
                count(out, a);
                count(out, b);
            }
        }
        out.extend(c.0.to_le_bytes());
    }
}

fn terms(out: &mut Vec<u8>, terms: &[Separable]) {
    count(out, terms.len());
    for term in terms {
        out.extend(term.coeff.0.to_le_bytes());
        count(out, term.factors.len());
        for &(a, b) in &term.factors {
            out.extend(a.0.to_le_bytes());
            out.extend(b.0.to_le_bytes());
        }
    }
}

fn constraints_and_flushes(out: &mut Vec<u8>, table: &Table) {
    count(out, table.constraints.len());
    for c in &table.constraints {
        expr(out, c);
    }
    count(out, table.flushes.len());
    for flush in &table.flushes {
        out.push(u8::from(flush.direction == Direction::Pull));
        match flush.gate {
            None => out.push(0),
            Some(g) => {
                out.push(1);
                count(out, g);
            }
        }
        string(out, &flush.label);
        count(out, flush.coords.len());
        for coord in &flush.coords {
            expr(out, coord);
        }
    }
}

/// `encode_circuit` without its validation. The Keccak table must be last, and the user tables hold no Keccak lane
/// and no column both registered and separable, which `LCIR1` cannot express.
pub fn lcir_unchecked(circuit: &Circuit) -> Vec<u8> {
    assert_eq!(
        circuit.keccak.table + 1,
        circuit.tables.len(),
        "the Keccak table is last"
    );
    let mut out = lean_circuit::clean::CIRCUIT_MAGIC.to_vec();
    string(&mut out, &circuit.name);
    out.extend(circuit.public_channel.0.to_le_bytes());
    for c in circuit
        .keccak
        .channels
        .inputs
        .iter()
        .chain(&circuit.keccak.channels.outputs)
    {
        out.extend(c.0.to_le_bytes());
    }
    out.extend(circuit.tables[circuit.keccak.table].rows.to_le_bytes());
    let user = &circuit.tables[..circuit.keccak.table];
    count(&mut out, user.len());
    for table in user {
        string(&mut out, &table.name);
        out.extend(table.rows.to_le_bytes());
        count(&mut out, table.log_height);
        count(&mut out, table.width());
        for (c, column) in table.columns.iter().enumerate() {
            string(&mut out, &table.names[c]);
            match column {
                Column::Committed => {
                    out.push(0);
                    out.extend(table.padding[c].0.to_le_bytes());
                }
                Column::Structure(s) => match &s.registered {
                    Some(r) => {
                        assert!(s.terms.is_empty(), "LCIR1 has no column both registered and separable");
                        out.push(2);
                        count(&mut out, r.values().len());
                        for v in r.values() {
                            out.extend(v.to_le_bytes());
                        }
                    }
                    None => {
                        out.push(1);
                        terms(&mut out, &s.terms);
                    }
                },
                _ => panic!("LCIR1 has no Keccak lane in a user table"),
            }
        }
        constraints_and_flushes(&mut out, table);
    }
    out
}

/// The verifier's circuit written whole (the module's doc).
pub fn whole(circuit: &Circuit) -> Vec<u8> {
    let mut out = WHOLE_MAGIC.to_vec();
    string(&mut out, &circuit.name);
    out.extend(circuit.public_channel.0.to_le_bytes());
    count(&mut out, circuit.keccak.table);
    for c in circuit
        .keccak
        .channels
        .inputs
        .iter()
        .chain(&circuit.keccak.channels.outputs)
    {
        out.extend(c.0.to_le_bytes());
    }
    count(&mut out, circuit.tables.len());
    for table in &circuit.tables {
        string(&mut out, &table.name);
        out.extend(table.rows.to_le_bytes());
        count(&mut out, table.log_height);
        count(&mut out, table.width());
        for (c, column) in table.columns.iter().enumerate() {
            string(&mut out, &table.names[c]);
            match column {
                Column::Committed => out.push(0),
                Column::Structure(s) => {
                    out.push(1);
                    match &s.registered {
                        None => out.push(0),
                        Some(r) => {
                            out.push(1);
                            count(&mut out, r.values().len());
                            for v in r.values() {
                                out.extend(v.to_le_bytes());
                            }
                        }
                    }
                    terms(&mut out, &s.terms);
                }
                Column::KeccakIn(l) => {
                    out.push(2);
                    count(&mut out, *l);
                }
                Column::KeccakOut(l) => {
                    out.push(3);
                    count(&mut out, *l);
                }
            }
            out.extend(table.padding[c].0.to_le_bytes());
        }
        constraints_and_flushes(&mut out, table);
    }
    out
}

/// A reader of bytes, `None` past their end.
struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn bytes(&mut self, length: usize) -> Option<&'a [u8]> {
        let (head, rest) = self.0.split_at_checked(length)?;
        self.0 = rest;
        Some(head)
    }

    fn u8(&mut self) -> Option<u8> {
        Some(self.bytes(1)?[0])
    }

    fn u32(&mut self) -> Option<usize> {
        Some(u32::from_le_bytes(self.bytes(4)?.try_into().ok()?) as usize)
    }

    fn u64(&mut self) -> Option<u64> {
        Some(u64::from_le_bytes(self.bytes(8)?.try_into().ok()?))
    }

    fn string(&mut self) -> Option<String> {
        let n = self.u32()?;
        String::from_utf8(self.bytes(n)?.to_vec()).ok()
    }

    fn many<T>(&mut self, mut item: impl FnMut(&mut Self) -> Option<T>) -> Option<Vec<T>> {
        let n = self.u32()?;
        if n > self.0.len() {
            return None;
        }
        (0..n).map(|_| item(self)).collect()
    }

    fn expr(&mut self) -> Option<Expr> {
        let terms = self.many(|r| {
            let m = match r.u8()? {
                0 => Monomial::One,
                1 => Monomial::Linear(r.u32()?),
                2 => {
                    let (a, b) = (r.u32()?, r.u32()?);
                    Monomial::Quadratic(a.min(b), a.max(b))
                }
                _ => return None,
            };
            Some((m, K(r.u64()?)))
        })?;
        Some(Expr::from_terms(terms))
    }
}

/// The circuit of `whole`'s bytes, unvalidated; `None` if they are not one.
pub fn read_whole(bytes: &[u8]) -> Option<Circuit> {
    let mut r = Reader(bytes);
    if r.bytes(8)? != WHOLE_MAGIC {
        return None;
    }
    let name = r.string()?;
    let public_channel = K(r.u64()?);
    let table = r.u32()?;
    let channels = KeccakChannels {
        inputs: [K(r.u64()?), K(r.u64()?)],
        outputs: [K(r.u64()?), K(r.u64()?), K(r.u64()?)],
    };
    let tables = r.many(|r| {
        let name = r.string()?;
        let rows = r.u64()?;
        let log_height = r.u32()?;
        let columns = r.many(|r| {
            let name = r.string()?;
            let column = match r.u8()? {
                0 => Column::Committed,
                1 => {
                    let registered = match r.u8()? {
                        0 => None,
                        1 => Structure::registered(r.many(Reader::u64)?).registered,
                        _ => return None,
                    };
                    let terms = r.many(|r| {
                        let coeff = K(r.u64()?);
                        let factors = r.many(|r| Some((K(r.u64()?), K(r.u64()?))))?;
                        Some(Separable { coeff, factors })
                    })?;
                    Column::Structure(Structure { terms, registered })
                }
                2 => Column::KeccakIn(r.u32()?),
                3 => Column::KeccakOut(r.u32()?),
                _ => return None,
            };
            Some((name, column, K(r.u64()?)))
        })?;
        let constraints = r.many(Reader::expr)?;
        let flushes = r.many(|r| {
            let direction = match r.u8()? {
                0 => Direction::Push,
                1 => Direction::Pull,
                _ => return None,
            };
            let gate = match r.u8()? {
                0 => None,
                1 => Some(r.u32()?),
                _ => return None,
            };
            let label = r.string()?;
            let coords = r.many(Reader::expr)?;
            Some(Flush {
                direction,
                coords,
                gate,
                label,
            })
        })?;
        let (names, rest): (Vec<String>, Vec<(Column, K)>) = columns.into_iter().map(|(n, c, p)| (n, (c, p))).unzip();
        let (columns, padding) = rest.into_iter().unzip();
        Some(Table {
            name,
            rows,
            log_height,
            columns,
            names,
            padding,
            constraints,
            flushes,
        })
    })?;
    r.0.is_empty().then_some(Circuit {
        name,
        tables,
        keccak: KeccakSpec { table, channels },
        public_channel,
    })
}

/// A registered column with separable terms too, which no builder makes.
pub fn registered_with_terms(values: Vec<u64>, terms: Vec<Separable>) -> Structure {
    let registered: Option<Arc<_>> = Structure::registered(values).registered;
    Structure { terms, registered }
}

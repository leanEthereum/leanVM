//! A direct check of a witness against its circuit, with no proof: every constraint on every row, and the bus's
//! tuples counted as exact multisets.
//!
//! A proof of a witness this check rejects does not verify, and the check says which table, constraint, row or tuple
//! is wrong.
//! It is for building circuits and their tests, and it is slow: it evaluates every polynomial at every row.

use std::collections::HashMap;

use verifier::K;
use verifier::circuit::{Circuit, Column, Direction};

use crate::witness::CircuitWitness;

/// Where a witness fails its circuit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CheckError {
    /// A constraint of a table does not vanish on a row.
    Constraint {
        table: String,
        constraint: usize,
        row: usize,
    },
    /// The circuit is not well formed.
    Malformed(verifier::circuit::MalformedCircuit),
    /// A gate takes a value other than 0 and 1 on a row.
    GateNotBoolean {
        table: String,
        flush: String,
        row: usize,
        value: u64,
    },
    /// A tuple is pushed and pulled a different number of times: `excess` pushes more than pulls, first flushed by
    /// `label`.
    Unbalanced {
        label: String,
        tuple: Vec<u64>,
        excess: i64,
    },
}

impl std::fmt::Display for CheckError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Constraint { table, constraint, row } => {
                write!(f, "table {table}: constraint {constraint} fails on row {row}")
            }
            Self::Malformed(why) => write!(f, "{why}"),
            Self::GateNotBoolean {
                table,
                flush,
                row,
                value,
            } => {
                write!(f, "table {table}: the gate of {flush} is {value} on row {row}")
            }
            Self::Unbalanced { label, tuple, excess } => {
                write!(f, "{label}: tuple {tuple:x?} pushed {excess:+} more times than pulled")
            }
        }
    }
}

impl std::error::Error for CheckError {}

/// Every column of table `t` at every row of its height.
fn columns(circuit: &Circuit, witness: &CircuitWitness, t: usize) -> Vec<Vec<u64>> {
    let table = &circuit.tables[t];
    let n = 1usize << table.log_height;
    table
        .columns
        .iter()
        .enumerate()
        .map(|(c, column)| {
            let mut values = match column {
                Column::Committed => witness.tables[t].columns[c].clone(),
                Column::Structure(s) => return s.values(table.log_height),
                Column::KeccakIn(l) => witness.keccak.iter().map(|call| call.input[*l]).collect(),
                Column::KeccakOut(l) => witness.keccak.iter().map(|call| call.output[*l]).collect(),
            };
            values.resize(n, table.padding[c].0);
            values
        })
        .collect()
}

/// Check `witness` against `circuit` on `public_input`.
///
/// # Errors
///
/// The first constraint that fails, else every tuple whose pushes and pulls differ.
pub fn check(circuit: &Circuit, witness: &CircuitWitness, public_input: &[u8; 32]) -> Result<(), Vec<CheckError>> {
    circuit.validate().map_err(|why| vec![CheckError::Malformed(why)])?;
    let mut counts: HashMap<Vec<u64>, (i64, String)> = HashMap::new();
    let public: Vec<u64> = circuit.public_tuple(public_input).iter().map(|k| k.0).collect();
    counts.insert(public, (1, "public input".into()));
    for (t, table) in circuit.tables.iter().enumerate() {
        let values = columns(circuit, witness, t);
        for row in 0..1usize << table.log_height {
            let at = |c: usize| K(values[c][row]);
            for (i, constraint) in table.constraints.iter().enumerate() {
                if constraint.eval_k(at) != K(0) {
                    return Err(vec![CheckError::Constraint {
                        table: table.name.clone(),
                        constraint: i,
                        row,
                    }]);
                }
            }
            if row as u64 >= table.rows {
                continue;
            }
            for flush in &table.flushes {
                if let Some(g) = flush.gate {
                    // A valid circuit's gates are boolean on every row its constraints hold on.
                    if values[g][row] == 0 {
                        continue;
                    }
                }
                let tuple: Vec<u64> = flush.coords.iter().map(|e| e.eval_k(at).0).collect();
                let entry = counts.entry(tuple).or_insert((0, flush.label.clone()));
                entry.0 += if flush.direction == Direction::Push { 1 } else { -1 };
            }
        }
    }
    let mut errors: Vec<CheckError> = counts
        .into_iter()
        .filter(|(_, (excess, _))| *excess != 0)
        .map(|(tuple, (excess, label))| CheckError::Unbalanced { label, tuple, excess })
        .collect();
    errors.sort_by(|a, b| format!("{a}").cmp(&format!("{b}")));
    if errors.is_empty() { Ok(()) } else { Err(errors) }
}

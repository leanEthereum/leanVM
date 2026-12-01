//! Filling a program's witness in parallel: each signature, or other unit of work, writes its own rows of each table,
//! row-major, and its calls; the fragments are then laid end to end and transposed into the tables' columns.

use keccak256::STATE_LANES;
use verifier::circuit::{Circuit, Expr, single_column};

use crate::witness::{CircuitWitness, KeccakCall};

/// One unit's rows of some tables, row-major, and the calls it made.
#[derive(Clone, Debug)]
pub struct Fragment {
    /// Per table slot: its width and its rows, row-major.
    tables: Vec<(usize, Vec<u64>)>,
    calls: Vec<KeccakCall>,
}

impl Fragment {
    /// An empty fragment over tables of these widths.
    pub fn new(widths: &[usize]) -> Self {
        Self {
            tables: widths.iter().map(|&w| (w, Vec::new())).collect(),
            calls: Vec::new(),
        }
    }

    /// Append a zero row to table slot `slot`, and return its index within the fragment.
    pub fn row(&mut self, slot: usize) -> usize {
        let (width, rows) = &mut self.tables[slot];
        rows.resize(rows.len() + *width, 0);
        rows.len() / *width - 1
    }

    /// Set a column of a row of table slot `slot`.
    pub fn set(&mut self, slot: usize, row: usize, column: &Expr, value: u64) {
        let (width, rows) = &mut self.tables[slot];
        rows[row * *width + single_column(column)] = value;
    }

    /// Set several columns of a row to several values.
    pub fn set_all(&mut self, slot: usize, row: usize, columns: &[Expr], values: &[u64]) {
        assert_eq!(columns.len(), values.len(), "a value per column");
        for (column, &value) in columns.iter().zip(values) {
            self.set(slot, row, column, value);
        }
    }

    /// Record a call and return its output.
    pub fn call(&mut self, req: u64, input: [u64; STATE_LANES], wide: bool, full: bool) -> [u64; STATE_LANES] {
        let mut output = input;
        keccak256::keccak_f(&mut output);
        self.calls.push(KeccakCall {
            req,
            input,
            wide,
            full,
            output,
        });
        output
    }
}

/// Lay `fragments` end to end in tables `slots` of `witness`, in order, and append their calls.
///
/// # Panics
///
/// If the rows do not fill each table's active rows exactly.
pub fn assemble(witness: &mut CircuitWitness, circuit: &Circuit, slots: &[usize], fragments: &[Fragment]) {
    for (slot, &t) in slots.iter().enumerate() {
        let width = circuit.tables[t].width();
        let parts: Vec<&[u64]> = fragments.iter().map(|f| &f.tables[slot].1[..]).collect();
        let rows: usize = parts.iter().map(|p| p.len() / width).sum();
        assert_eq!(
            rows as u64, circuit.tables[t].rows,
            "table {} has its rows",
            circuit.tables[t].name
        );
        parallel::chunks_mut(&mut witness.tables[t].columns, 1, |c, column| {
            let column = &mut column[0];
            if column.is_empty() {
                return;
            }
            let mut row = 0;
            for part in &parts {
                for r in part.chunks_exact(width) {
                    column[row] = r[c];
                    row += 1;
                }
            }
        });
    }
    for f in fragments {
        witness.keccak.extend_from_slice(&f.calls);
    }
}

//! A circuit's witness: each table's committed columns, and the inputs of the Keccak component's permutations.

use keccak256::STATE_LANES;
use verifier::circuit::{Circuit, Column, Expr, Table, single_column};

/// One table's committed columns, `rows` values each; a column that is not committed holds nothing.
#[derive(Clone, Debug)]
pub struct TableWitness {
    /// Per local column, its values on the active rows, empty for a column that is not committed.
    pub columns: Vec<Vec<u64>>,
}

impl TableWitness {
    /// Zeros in every committed column of `table`, over its active rows.
    pub fn zeros(table: &Table) -> Self {
        let columns = (table.columns.iter())
            .map(|c| match c {
                Column::Committed => vec![0; table.rows as usize],
                _ => Vec::new(),
            })
            .collect();
        Self { columns }
    }

    /// Set column `column` (a single column) at `row`.
    pub fn set(&mut self, row: usize, column: &Expr, value: u64) {
        self.columns[single_column(column)][row] = value;
    }

    /// The value of column `column` at `row`.
    pub fn get(&self, row: usize, column: &Expr) -> u64 {
        self.columns[single_column(column)][row]
    }
}

/// One permutation of the Keccak component: the call it answers, its input, and whether the call reads the second and
/// third output tuples.
#[derive(Clone, Copy, Debug)]
pub struct KeccakCall {
    /// The request identifier of the call it answers.
    pub req: u64,
    /// The permutation's input lanes.
    pub input: [u64; STATE_LANES],
    /// Whether the call reads output lanes 2 to 15.
    pub wide: bool,
    /// Whether the call reads output lanes 16 to 24.
    pub full: bool,
    /// The permutation's output lanes.
    pub output: [u64; STATE_LANES],
}

pub use verifier::circuit::{KECCAK_FULL, KECCAK_REQ, KECCAK_WIDE};

/// A circuit's whole witness.
#[derive(Clone, Debug)]
pub struct CircuitWitness {
    /// Per table, its committed columns.
    /// The Keccak table's are filled from the recorded calls.
    pub tables: Vec<TableWitness>,
    /// The Keccak component's permutations, row by row.
    pub keccak: Vec<KeccakCall>,
}

impl CircuitWitness {
    /// Zeros everywhere, no permutation.
    pub fn zeros(circuit: &Circuit) -> Self {
        Self {
            tables: circuit.tables.iter().map(TableWitness::zeros).collect(),
            keccak: Vec::new(),
        }
    }

    /// Record a call: its permutation's output, the call appended as the component's next row.
    pub fn keccak(&mut self, req: u64, input: [u64; STATE_LANES], wide: bool, full: bool) -> [u64; STATE_LANES] {
        let mut output = input;
        keccak256::keccak_f(&mut output);
        self.keccak.push(KeccakCall {
            req,
            input,
            wide,
            full,
            output,
        });
        output
    }

    /// Write the recorded calls into the Keccak table's committed columns.
    ///
    /// # Panics
    ///
    /// If the circuit's Keccak table has fewer rows than calls were recorded.
    pub fn finish_keccak(&mut self, circuit: &Circuit) {
        let k = circuit.keccak.table;
        let rows = circuit.tables[k].rows as usize;
        assert_eq!(self.keccak.len(), rows, "one Keccak row per recorded call");
        let table = &mut self.tables[k];
        for (row, call) in self.keccak.iter().enumerate() {
            table.columns[KECCAK_REQ][row] = call.req;
            table.columns[KECCAK_WIDE][row] = u64::from(call.wide);
            table.columns[KECCAK_FULL][row] = u64::from(call.full);
        }
    }
}

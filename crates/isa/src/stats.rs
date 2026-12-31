//! The statistics a proof returns with it.

use verifier::layout::N_TABLES;

/// Run statistics returned with a proof.
#[derive(Clone, Debug, Default)]
pub struct Stats {
    /// Executed instructions.
    pub cycles: usize,
    /// Rows per table the program executed, in the order of [`Self::TABLES`].
    pub table_heights: [usize; N_TABLES],
    /// Committed words: the columns' lengths, before the stack's pad to a power of two.
    pub total_committed: usize,
    /// Cells actually touched, before the pad to a power of two.
    pub memory_used: usize,
}

impl Stats {
    /// Table names in `table_heights` order.
    pub const TABLES: [&'static str; N_TABLES] = ["XOR", "GFMUL", "SET", "DEREF", "JUMP", "KECCAK"];
}

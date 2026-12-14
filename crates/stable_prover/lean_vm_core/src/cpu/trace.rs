//! Per-opcode trace rows, emitted during execution and assembled into a [`Trace`].
//!
//! A row carries only what the witness fill cannot recover: the step's `(pc, fp)` and its cycle, `step`. Everything
//! else is a function of those: operands and immediates come from `prog[pc]`, addresses from `fp` plus those operands,
//! and values from the final memory image, which is write-once and so still holds what each accessed cell held at the
//! time it was accessed. The exceptions are a `DEREF`'s store cell, which depends on the pointer the run read, and a
//! `KECCAK`'s input lanes and fills, which the run derives from its reads ([`Krow`]).

/// A row of `XOR`, `MUL`, `SET` or `JUMP`: an `XOR`/`MUL` row's three cells are `fp + a`, `fp + b`, `fp + c`.
pub(crate) struct Row {
    pub(crate) pc: u32,
    pub(crate) fp: u32,
    pub(crate) step: u32,
}

/// `DEREF` row: `store` is the cell the pointer names, `p·g^{o2}`'s index.
pub(crate) struct Drow {
    pub(crate) pc: u32,
    pub(crate) fp: u32,
    pub(crate) step: u32,
    pub(crate) store: u32,
}

/// `KECCAK` row: its `Row`'s, and `fill`, `fill0` and `fill1`: the read limb that holds no lane, then a placed write's
/// untouched limb and its partial limbs' other bytes. Its input lanes are the trace's `keccak_inputs`.
#[derive(Clone, Copy)]
pub(crate) struct Krow {
    pub(crate) pc: u32,
    pub(crate) fp: u32,
    pub(crate) step: u32,
    pub(crate) fill: [u64; 3],
}

pub(crate) struct Trace {
    pub(crate) xor: Vec<Row>,
    pub(crate) mul: Vec<Row>,
    pub(crate) set: Vec<Row>,
    pub(crate) deref: Vec<Drow>,
    pub(crate) jump: Vec<Row>,
    pub(crate) keccak: Vec<Krow>,
    /// Each `KECCAK` row's input lanes.
    pub(crate) keccak_inputs: Vec<[u64; primitives::hash::STATE_LANES]>,
}

impl Trace {
    /// Rows per instruction table, in [`crate::cpu::Stats::TABLES`] order.
    pub(crate) fn row_counts(&self) -> [usize; crate::tables::N_TABLES] {
        [
            self.xor.len(),
            self.mul.len(),
            self.set.len(),
            self.deref.len(),
            self.jump.len(),
            self.keccak.len(),
        ]
    }
}

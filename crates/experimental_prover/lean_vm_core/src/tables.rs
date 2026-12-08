//! Per-instruction tables (`doc/leanvm/body/07-instruction-tables.tex`). Each opcode is one [`Table`] impl that declares,
//! in one place, its committed columns, how to fill them from the trace, its bus
//! interactions (flushes), the read-count columns that feed the count channel,
//! and its degree-2 constraint. Column indices here are *local* (`0..n_committed_columns`);
//! `cpu`'s schema offsets them to global witness columns.
//!
//! Columns are `K`-valued (`F64`). The pc/fp, operands, counts, opcodes and
//! separators are single `K`-columns; a **machine word** (memory value) is
//! 128-bit (`E = F128`), committed as TWO `K`-lane columns. Nothing a row
//! DERIVES is a column at all: an operand address `fp·o`, an `XOR`/`MUL` result,
//! the `DEREF` store, the `JUMP` successors are each written out as the degree-2
//! bus coordinate that carries them (§sec:m3), which leaves `JUMP`'s is-nonzero
//! indicator as the one identity any table still has. Every identity is `K`-valued,
//! so a relation on machine words is written out lane by lane. A table hands its
//! identities to the table sumcheck as a degree-2 form ([`Table::constraint`]).

use crate::cpu::{Jrow, Memory, Op, Rows, Trace};
use crate::leaf::BusForm;
use crate::leaf::Coord::{self, Col, Const, GCol, Prod};
use primitives::field::{F64, F128, mul_by_g};
use primitives::hash::STATE_LANES;
use std::mem::MaybeUninit;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use verifier::keccak::output_words;
use verifier::layout::{
    KECCAK_FLAG_IN_ODD, KECCAK_FLAG_OUT_ALL, KECCAK_FLAG_OUT_ODD, KECCAK_FLAG_OUT_TWO, KECCAK_FLAG_PAD,
    KECCAK_FLAG_READ_OUT, KECCAK_FLAG_WINDOW, KECCAK_FLAGS, WINDOWS, pad_bit, value_of_cell, window_pieces,
};

// ---- the identities ----------------------------------------------------------
//
// EVERY identity is `K`-valued, like the columns it reads and like the bus
// coordinates (§sec:air). A relation between machine WORDS is therefore written out
// lane by lane, with the tower multiplication unrolled by hand ([`TOWER_LANES`]),
// rather than assembled into one `E` equation.

/// The tower product `x·y` in `E = K[y]/(y²+x·y+1)` as two lane sums: lane `i` is
/// `Σ g^e·x_j·y_k` over `(j, k, e)` in `TOWER_LANES[i]`, so `c0 = x0y0 + x1y1` and
/// `c1 = x0y1 + x1y0 + g·x1y1`; written once here for `MUL`'s result coordinate
/// ([`arith_result`]) and the test that pins it against the field.
const TOWER_LANES: [&[(usize, usize, u32)]; 2] = [&[(0, 0, 0), (1, 1, 0)], &[(0, 1, 0), (1, 0, 0), (1, 1, 1)]];

/// One lane of the tower product, in the columns' own field. Only the test that
/// checks [`TOWER_LANES`] against the field needs it: `MUL`'s result rides the bus
/// as a coordinate ([`arith_result`]), and `JUMP`'s condition is `K`-valued, so no
/// identity assembles a tower product any more.
#[cfg(test)]
fn tower_lane(lane: usize, x: [F64; 2], y: [F64; 2]) -> F64 {
    TOWER_LANES[lane]
        .iter()
        .map(|&(j, k, e)| g_pow(e as usize) * x[j] * y[k])
        .sum()
}

// ---- shared bus vocabulary ---------------------------------------------------

/// `g^k` at compile time (`g = x`, so repeated `mul_by_g` from `g^0 = 1`).
const fn g_pow(k: usize) -> F64 {
    let mut acc = F64::ONE;
    let mut i = 0;
    while i < k {
        acc = mul_by_g(acc);
        i += 1;
    }
    acc
}

// Domain separators (coordinate 0 of every bus tuple): the g-powers g^0, g^1, g^2.
pub(crate) const SEP_STATE: F64 = g_pow(0);
pub(crate) const SEP_MEM: F64 = g_pow(1);
pub(crate) const SEP_BYTECODE: F64 = g_pow(2);

// Opcodes (coordinate 3 of a bytecode tuple).
pub(crate) const OP_XOR: F64 = g_pow(0);
pub(crate) const OP_MUL: F64 = g_pow(1);
pub(crate) const OP_SET: F64 = g_pow(2);
pub(crate) const OP_DEREF: F64 = g_pow(3);
pub(crate) const OP_JUMP: F64 = g_pow(4);
pub(crate) const OP_KECCAK: F64 = g_pow(5);

// ---- flush builder -----------------------------------------------------------

/// Collects a table's push/pull bus interactions in *local* column indices. The
/// push/pull of a memory-checked entry differ only by one coordinate carrying the
/// post-increment `g·count` (`GCol`) instead of the pre-increment (`Col`); these
/// helpers encode that pairing so each table reads declaratively.
pub struct FlushBuilder {
    pub(crate) push: Vec<Vec<Coord>>,
    pub(crate) pull: Vec<Vec<Coord>>,
}

impl FlushBuilder {
    pub(crate) fn new() -> Self {
        Self {
            push: Vec::new(),
            pull: Vec::new(),
        }
    }

    fn pair(&mut self, push: Vec<Coord>, pull: Vec<Coord>) {
        self.push.push(push);
        self.pull.push(pull);
    }

    /// Fall-through state step: the next pc is `g·pc`, fp unchanged.
    pub(crate) fn state_step(&mut self, pc: usize, fp: usize) {
        self.pair(
            vec![Const(SEP_STATE), GCol(pc, 1), Col(fp)],
            vec![Const(SEP_STATE), Col(pc), Col(fp)],
        );
    }

    /// Explicit state transition (JUMP): push the next state, which the row
    /// DERIVES from its columns rather than committing, and pull `(pc, fp)`.
    pub(crate) fn state_derived(&mut self, pc: usize, fp: usize, npc: Coord, nfp: Coord) {
        self.pair(
            vec![Const(SEP_STATE), npc, nfp],
            vec![Const(SEP_STATE), Col(pc), Col(fp)],
        );
    }

    /// Bytecode read at `pc`: the program tuple (opcode + twelve operand slots),
    /// with the per-pc execution count advanced by ×g on the push side.
    pub(crate) fn bytecode(&mut self, pc: usize, count: usize, opcode: F64, operands: &[Coord]) {
        let mut push = vec![Const(SEP_BYTECODE), Col(pc), GCol(count, 1), Const(opcode)];
        let mut pull = vec![Const(SEP_BYTECODE), Col(pc), Col(count), Const(opcode)];
        push.extend_from_slice(operands);
        pull.extend_from_slice(operands);
        self.pair(push, pull);
    }

    /// The shape every memory interaction shares: the word at `addr` carried as
    /// two value coordinates, with the cell's access count advanced by ×g on the
    /// push side. A value the row DERIVES rather than commits (an `XOR`/`MUL`
    /// result, a `DEREF` store) is passed here as its form: the cell then holds
    /// whatever the form says, which removes both the value columns and the
    /// identity that used to tie them (§sec:m3).
    pub(crate) fn memory_coords(&mut self, addr: Coord, count: usize, vals: [Coord; 2]) {
        self.memory_pushing(GCol(count, 1), addr, count, vals);
    }

    /// [`Self::memory_coords`] when the column `flag` is 1. The push's counter is `count·(1 + flag·(g + 1))`:
    /// `g·count` at 1, and the pull's `count` at 0, so the pair cancels and touches no cell.
    pub(crate) fn memory_coords_if(&mut self, flag: usize, addr: Coord, count: usize, vals: [Coord; 2]) {
        let counter = Coord::Sum(vec![Col(count), Prod(flag, count, 1), Prod(flag, count, 0)]);
        self.memory_pushing(counter, addr, count, vals);
    }

    fn memory_pushing(&mut self, counter: Coord, addr: Coord, count: usize, vals: [Coord; 2]) {
        let mut push = vec![Const(SEP_MEM), addr.clone(), counter];
        let mut pull = vec![Const(SEP_MEM), addr, Col(count)];
        push.extend_from_slice(&vals);
        pull.extend(vals);
        self.pair(push, pull);
    }

    /// Memory access: read the two-limb word at `addr`.
    pub(crate) fn memory(&mut self, addr: Coord, count: usize, val0: usize, val1: usize) {
        self.memory_coords(addr, count, [Col(val0), Col(val1)]);
    }

    /// Memory read of a K-valued word: the high limb is literal zero. Used where
    /// the word is carried by a single K column (e.g. the DEREF pointer). Sound
    /// because the bus balances only if the stored value's HI lane is likewise 0.
    pub(crate) fn memory_k(&mut self, addr: Coord, count: usize, val: usize) {
        self.memory_coords(addr, count, [Col(val), Const(F64::ZERO)]);
    }
}

// ---- fill context ------------------------------------------------------------

/// Inputs a table needs to fill its columns: the trace rows, the final memory
/// image (for read values), and `g^0..` for O(1) address/operand lookups.
pub struct FillCtx<'a> {
    pub(crate) trace: &'a Trace,
    pub(crate) mem: &'a Memory,
    pub(crate) gpow: &'a [F64],
    pub(crate) prog: &'a [Op],
    /// This table's height `2^tau`, the length of every window in `out`. Rows past the
    /// trace's are padding rows, each holding `padding` ([`Table::padding`]).
    height: usize,
    padding: Vec<F64>,
    /// How many columns [`Self::runs`] wrote: a fill that skipped some would leave the stacked witness holding
    /// uninitialized slots, so [`fill_table`] checks it.
    filled: AtomicUsize,
}

/// Where one column's values go: its window in the stacked witness, or a private
/// buffer if the column is virtual.
pub(crate) type ColumnOut<'a> = &'a mut [MaybeUninit<F64>];

/// Rows a fill gathers before streaming them out: whole cache lines of each column.
const RUN: usize = 32;

impl<'a> FillCtx<'a> {
    pub(crate) fn new(
        trace: &'a Trace,
        mem: &'a Memory,
        gpow: &'a [F64],
        prog: &'a [Op],
        height: usize,
        padding: Vec<F64>,
    ) -> Self {
        Self {
            trace,
            mem,
            gpow,
            prog,
            height,
            padding,
            filled: AtomicUsize::new(0),
        }
    }

    /// `g^i`, from `gpow` or computed past it: a `DEREF`'s `o2` can exceed every cell the run used.
    fn g_at(&self, i: u32) -> F64 {
        self.gpow.get(i as usize).copied().unwrap_or_else(|| F64(isa::g_pow(i)))
    }

    /// The three frame offsets of an `XOR`/`MUL` row. A row records
    /// only its `(pc, fp)`; the operands are the instruction's, so they are read
    /// back from the bytecode rather than copied into every row (§the trace rows
    /// in `cpu::trace`).
    fn ternary_operands(&self, pc: u32) -> (u32, u32, u32) {
        match self.prog[pc as usize] {
            Op::Xor { a, b, c } | Op::Mul { a, b, c } => (a, b, c),
            op => unreachable!("a three-operand row's pc {pc} holds {op:?}"),
        }
    }

    /// [`Self::runs`] from one closure per row, which returns the row's local columns.
    fn cols<const N: usize, R: Sync>(&self, out: &mut [ColumnOut], rows: &Rows<R>, f: impl Fn(&R) -> [F64; N] + Sync) {
        self.runs(out, rows.len(), |start, len, buf: &mut [_; N]| {
            for j in 0..len {
                for (column, v) in buf.iter_mut().zip(f(rows.get(start + j))) {
                    column[j] = v;
                }
            }
        });
    }

    /// Write all `N` local columns in one pass, so a row, its instruction and the words it names are read once:
    /// `f(start, len, buf)` writes trace rows `start..start + len` of column `c` to `buf[c][..len]`, and each column
    /// holds its padding value to the end of its window. A column with no window is held elsewhere (a KECCAK input
    /// lane, by `q_keccak`) and is not written.
    fn runs<const N: usize>(
        &self,
        out: &mut [ColumnOut],
        n_rows: usize,
        f: impl Fn(usize, usize, &mut [[F64; RUN]; N]) + Sync,
    ) {
        let n = self.height;
        assert_eq!(out.len(), N, "a fill writes every column of its table");
        assert!(n_rows <= n, "a table's rows must fit its cube");
        let dst: [Option<parallel::SendPtr<F64>>; N] = std::array::from_fn(|c| {
            (!out[c].is_empty()).then(|| {
                assert_eq!(out[c].len(), n, "column {c} has the wrong window length");
                parallel::SendPtr(out[c].as_mut_ptr().cast::<F64>())
            })
        });
        self.filled.store(N, Relaxed);
        let padding: [[F64; RUN]; N] = std::array::from_fn(|c| [self.padding[c]; RUN]);
        // A run of rows is gathered column by column, then streamed out: the
        // stack is read by a later pass, so its lines need not be fetched.
        parallel::for_each_chunk(n.div_ceil(RUN), |first, end| {
            // SAFETY: the region drops at the end of this scope, before anything else accesses what it copies.
            let stream = unsafe { primitives::stream::Stream::new() };
            for b in first..end {
                let start = b * RUN;
                let len = RUN.min(n - start);
                let mut buf = padding;
                if start < n_rows {
                    f(start, len.min(n_rows - start), &mut buf);
                }
                for (p, column) in dst.iter().zip(&buf) {
                    if let Some(p) = p {
                        // SAFETY: block `b` writes rows `start..start + len` of each window, in bounds and disjoint
                        // from every other block's, and the dispatch blocks until every write is finished.
                        unsafe { stream.copy_uninit(p.add(start), &column[..len]) };
                    }
                }
            }
        });
    }

    /// The two `K`-lanes of the 128-bit word in memory cell `addr`.
    fn limbs(&self, addr: u32) -> [F64; 2] {
        self.mem.word(addr as usize).to_limbs().map(F64)
    }
}

/// Fill one table's columns and check that every window was written. The stack is
/// allocated uninitialized, so a table that wrote nothing would be read as
/// indeterminate bytes rather than caught by a length mismatch.
pub(crate) fn fill_table(table: &dyn Table, ctx: &FillCtx, out: &mut [ColumnOut]) {
    table.fill(ctx, out);
    assert_eq!(ctx.filled.load(Relaxed), out.len(), "a table left columns unwritten");
}

// ---- the trait ---------------------------------------------------------------

/// One instruction table. Indices in [`flushes`](Table::flushes) and
/// [`count_columns`](Table::count_columns) are local to this table.
pub trait Table: Sync {
    /// Number of committed columns (local indices `0..n_committed_columns`).
    fn n_committed_columns(&self) -> usize;
    /// Local indices of this table's read-count columns: the `g^{count}` values
    /// recording how many times each accessed cell (and the pc) was read. The
    /// framework treats them specially: each gets its own single-column "count"
    /// bus block.
    fn count_columns(&self) -> &'static [usize];
    /// The row a padding row holds, past the rows the program executed
    /// (§sec:e2e-pad). Public, since every verifier evaluates the table's bus forms
    /// at it, and it has to satisfy the table's constraint. All zeros by default,
    /// which satisfies `JUMP`'s.
    fn padding(&self) -> Vec<F64> {
        vec![F64::ZERO; self.n_committed_columns()]
    }
    /// How many identities [`constraint`](Table::constraint) folds.
    /// Sizes this table's slice of the batch's disjoint `xi`-range (§constraints).
    /// Defaults to none, which is every table but `JUMP`: a relation whose value
    /// rides the bus as a coordinate needs no identity to tie it (§sec:m3).
    fn n_constraints(&self) -> usize {
        0
    }
    /// The table's identities as one degree-2 form over its columns, in local order
    /// (e.g. `jump::V_COND`), identity `i` weighted by `pows[i]`, this table's slice of
    /// the batch's `xi`-powers. The form vanishes on every valid row (§sec:air). The
    /// slice is exactly [`n_constraints`](Table::n_constraints) long: an identity
    /// indexed past its end panics rather than reaching into the next table's range.
    /// The default is the constraint-free case; a table that declares constraints and
    /// forgets to state them trips the assert instead of dropping them.
    fn constraint(&self, pows: &[F128]) -> BusForm {
        assert!(pows.is_empty(), "a table with constraints must state them");
        BusForm::new(self.n_committed_columns())
    }
    /// Declare the table's bus interactions.
    fn flushes(&self, f: &mut FlushBuilder);
    /// Fill this table's columns from the trace: `out[i]` is local column `i`'s
    /// window, already at its padded length. Every window must be written in full, by
    /// one `FillCtx::runs` or `FillCtx::cols` over all the columns.
    fn fill(&self, ctx: &FillCtx, out: &mut [ColumnOut]);
}

/// The tables in fixed order `[XOR, MUL, SET, DEREF, JUMP, KECCAK]`, the
/// order of `row_counts` / `taus` throughout `cpu`.
pub const N_TABLES: usize = 6;

pub fn tables() -> [&'static dyn Table; N_TABLES] {
    [
        &Arith { is_xor: true },
        &Arith { is_xor: false },
        &SetTable,
        &DerefTable,
        &JumpTable,
        &KeccakTable,
    ]
}

/// Each table's least log height: 0, but the Keccak reduction's block of steps for `KECCAK`.
pub const TABLE_LOG_FLOORS: [usize; N_TABLES] = [0, 0, 0, 0, 0, crate::keccak::MIN_STEPS.ilog2() as usize];

/// What each cell a `KECCAK` row touches is addressed by, in flush order (the four `m` cells, the
/// four `tail` cells, `b8`, the four `cap` cells, then the thirteen output cells): the offset
/// operand it follows, in the order of their bytecode slots ([`KeccakOp`]), and how far.
const KECCAK_CELLS: [(usize, u32); crate::keccak::ROW_CELLS] = {
    let mut t = [(0, 0); crate::keccak::ROW_CELLS];
    let mut c = 0;
    while c < t.len() {
        t[c] = match c {
            0..4 => (c, 0),
            4..8 => (4, c as u32 - 4),
            8 => (5, 0),
            9..13 => (6, c as u32 - 9),
            _ => (7, c as u32 - 13),
        };
        c += 1;
    }
    t
};

/// A `KECCAK` instruction: its offset operands `m`, `tail`, `b8`, `cap` and `out` in the order of
/// their bytecode slots, its two layout flags, the output cells it writes and whether it reads its output.
#[derive(Clone, Copy)]
pub(crate) struct KeccakOp {
    offsets: [u32; 8],
    pub(crate) in_odd: bool,
    pub(crate) out_odd: bool,
    pub(crate) out_cells: crate::cpu::OutCells,
    pub(crate) read_out: bool,
}

impl KeccakOp {
    pub(crate) fn of(op: &Op) -> Self {
        match *op {
            Op::Keccak {
                m,
                tail,
                b8,
                cap,
                out,
                in_odd,
                out_odd,
                out_cells,
                read_out,
            } => Self {
                offsets: [m[0], m[1], m[2], m[3], tail, b8, cap, out],
                in_odd,
                out_odd,
                out_cells,
                read_out,
            },
            op => unreachable!("not a KECCAK: {op:?}"),
        }
    }

    /// Cell `c` (in flush order) of a row at frame `fp`.
    pub(crate) fn cell(&self, fp: u32, c: usize) -> u32 {
        let (offset, step) = self.cell_parts(c);
        fp + offset + step
    }

    /// Cell `c` of a row at frame `fp` is `fp + offset + step`.
    pub(crate) fn cell_parts(&self, c: usize) -> (u32, u32) {
        let (operand, step) = KECCAK_CELLS[c];
        (self.offsets[operand], step)
    }

    /// The step's input, from the lanes it reads: those, or in place mode their preimage.
    pub(crate) fn input(&self, mut read: [u64; STATE_LANES]) -> [u64; STATE_LANES] {
        if self.read_out {
            primitives::hash::keccak_f_inv(&mut read);
        }
        read
    }

    /// The step's output, from the lanes it reads: their permutation, or in place mode those.
    pub(crate) fn output(&self, mut read: [u64; STATE_LANES]) -> [u64; STATE_LANES] {
        if !self.read_out {
            primitives::hash::keccak_f(&mut read);
        }
        read
    }

    /// The flags, in the order of their bits in the bytecode (`verifier::layout::KECCAK_FLAGS`).
    fn flags(&self) -> [bool; KECCAK_FLAGS] {
        let (two, all) = self.out_cells.flags();
        let window = self.out_cells.window();
        std::array::from_fn(|k| match k {
            KECCAK_FLAG_IN_ODD => self.in_odd,
            KECCAK_FLAG_OUT_ODD => self.out_odd,
            KECCAK_FLAG_OUT_TWO => two,
            KECCAK_FLAG_OUT_ALL => all,
            KECCAK_FLAG_READ_OUT => self.read_out,
            KECCAK_FLAG_PAD => self.out_cells.pad(),
            _ => window == Some(2 * (k - KECCAK_FLAG_WINDOW)),
        })
    }
}

/// The one limb of a row's read cells that holds no lane, `(cell, high)`, in the even layout and
/// in the odd one.
const FREE_LIMB: [(usize, bool); 2] = [free_limb(false), free_limb(true)];

const fn free_limb(odd: bool) -> (usize, bool) {
    let lanes = verifier::layout::keccak_cell_lanes(odd);
    let mut c = 0;
    loop {
        match lanes[c] {
            (None, _) => return (c, false),
            (_, None) => return (c, true),
            _ => c += 1,
        }
    }
}

// ---- XOR / MUL ---------------------------------------------------------------

/// `XOR` and `MUL_NATIVE` share their column layout, flushes, and fill; they
/// differ only in the opcode tag and in how the destination cell's value rides
/// the bus (`v_A + v_B` for `XOR`, `v_A·v_B` in `E = K[y]/(y²+x·y+1)` for `MUL`).
/// Neither commits that value and neither has an identity: the destination's
/// memory flush carries the result as a degree-≤2 coordinate over the operand
/// lanes, so bus balance IS the assertion (§sec:m3).
struct Arith {
    is_xor: bool,
}

mod arith {
    pub const PC: usize = 0;
    pub const FP: usize = 1;
    pub const OA: usize = 2;
    pub const OB: usize = 3;
    pub const OC: usize = 4;
    // No absolute-address columns: the memory bus carries `fp·o` as a product
    // coordinate (§sec:m3), which is why there is no address binding below.
    // The two read words, two K-limbs each. The third word (the result) is DERIVED.
    pub const VA_LO: usize = 5;
    pub const VA_HI: usize = 6;
    pub const VB_LO: usize = 7;
    pub const VB_HI: usize = 8;
    pub const RA: usize = 9;
    pub const RB: usize = 10;
    pub const RC: usize = 11;
    pub const RBC: usize = 12;
    pub const N: usize = 13;
}

/// The result word's two K-lanes as forms over the operand lanes. For `XOR`
/// that is the lane-wise sum; for `MUL` it is the tower product, unrolled through
/// [`TOWER_LANES`].
fn arith_result(is_xor: bool) -> [Coord; 2] {
    use arith::*;
    if is_xor {
        return [
            Coord::Sum(vec![Col(VA_LO), Col(VB_LO)]),
            Coord::Sum(vec![Col(VA_HI), Col(VB_HI)]),
        ];
    }
    let (a, b) = ([VA_LO, VA_HI], [VB_LO, VB_HI]);
    let lane = |i: usize| Coord::Sum(TOWER_LANES[i].iter().map(|&(j, k, e)| Prod(a[j], b[k], e)).collect());
    [lane(0), lane(1)]
}

impl Table for Arith {
    fn n_committed_columns(&self) -> usize {
        arith::N
    }
    fn count_columns(&self) -> &'static [usize] {
        use arith::*;
        &[RA, RB, RC, RBC]
    }
    fn flushes(&self, f: &mut FlushBuilder) {
        use arith::*;
        f.state_step(PC, FP);
        f.bytecode(
            PC,
            RBC,
            if self.is_xor { OP_XOR } else { OP_MUL },
            &[Col(OA), Col(OB), Col(OC), Const(F64::ZERO), Const(F64::ZERO)],
        );
        f.memory(Prod(FP, OA, 0), RA, VA_LO, VA_HI);
        f.memory(Prod(FP, OB, 0), RB, VB_LO, VB_HI);
        f.memory_coords(Prod(FP, OC, 0), RC, arith_result(self.is_xor));
    }
    fn fill(&self, ctx: &FillCtx, out: &mut [ColumnOut]) {
        let rows = if self.is_xor { &ctx.trace.xor } else { &ctx.trace.mul };
        ctx.cols(out, rows, |r| {
            let (a, b, c) = ctx.ternary_operands(r.pc);
            let (va, vb) = (ctx.limbs(r.fp + a), ctx.limbs(r.fp + b));
            [
                ctx.g_at(r.pc),
                ctx.g_at(r.fp),
                ctx.g_at(a),
                ctx.g_at(b),
                ctx.g_at(c),
                va[0],
                va[1],
                vb[0],
                vb[1],
                ctx.g_at(r.ra),
                ctx.g_at(r.rb),
                ctx.g_at(r.rc),
                ctx.g_at(r.bytecode_read),
            ]
        });
    }
}

// ---- SET ---------------------------------------------------------------------

struct SetTable;

mod set {
    pub const PC: usize = 0;
    pub const FP: usize = 1;
    pub const O: usize = 2;
    // The stored immediate's two K-limbs ride the bytecode's spare slots.
    pub const K_LO: usize = 3;
    pub const K_HI: usize = 4;
    pub const R: usize = 5;
    pub const RBC: usize = 6;
    pub const N: usize = 7;
}

impl Table for SetTable {
    fn n_committed_columns(&self) -> usize {
        set::N
    }
    fn count_columns(&self) -> &'static [usize] {
        use set::*;
        &[R, RBC]
    }
    fn flushes(&self, f: &mut FlushBuilder) {
        use set::*;
        f.state_step(PC, FP);
        // The immediate's two limbs occupy bytecode operand slots o2, o3
        // (matching layout::operands for SET).
        f.bytecode(
            PC,
            RBC,
            OP_SET,
            &[Col(O), Col(K_LO), Col(K_HI), Const(F64::ZERO), Const(F64::ZERO)],
        );
        // The stored constant K is the cell's value.
        f.memory(Prod(FP, O, 0), R, K_LO, K_HI);
    }
    fn fill(&self, ctx: &FillCtx, out: &mut [ColumnOut]) {
        let rows = &ctx.trace.set;
        ctx.cols(out, rows, |r| {
            // The offset and the stored immediate are the instruction's.
            let (o, k) = match ctx.prog[r.pc as usize] {
                Op::Set { o, k } => (o, crate::cpu::from_scalar(k)),
                op => unreachable!("a SET row's pc {} holds {op:?}", r.pc),
            };
            let [k_lo, k_hi] = k.to_limbs().map(F64);
            [
                ctx.g_at(r.pc),
                ctx.g_at(r.fp),
                ctx.g_at(o),
                k_lo,
                k_hi,
                ctx.g_at(r.r),
                ctx.g_at(r.bytecode_read),
            ]
        });
    }
}

// ---- DEREF -------------------------------------------------------------------

struct DerefTable;

mod deref {
    pub const PC: usize = 0;
    pub const FP: usize = 1;
    pub const O1: usize = 2;
    pub const O2: usize = 3;
    pub const O3: usize = 4;
    pub const FPC: usize = 5;
    pub const FFP: usize = 6;
    // The pointer word is a SINGLE K-lane, so its extension limbs are provably
    // zero: they are NOT committed, and the memory read carries literal zeros
    // there. Being a column is what puts it in K, and the pointer-relative
    // address it forms on the bus, `p·obe`, is a K product for the same reason.
    pub const P: usize = 7;
    // The local cell, a full 128-bit word. The store target is DERIVED from it,
    // the two flags, `pc` and `fp`, so it is no column.
    pub const V3_LO: usize = 8;
    pub const V3_HI: usize = 9;
    pub const R1: usize = 10;
    pub const R2: usize = 11;
    pub const R3: usize = 12;
    pub const RBC: usize = 13;
    pub const N: usize = 14;
}

/// The stored word's two K-lanes as forms:
/// `v_2 = (1+f_pc+f_fp)·v_3 + f_pc·(g²·pc) + f_fp·fp`, the flag-selected source
/// of §sec:tab-deref. The `pc` source is the virtual return target `g²·pc`, a
/// free `×g²` on the product coordinate. Only the low lane takes the two K-valued
/// sources; the high one is the gated local lane alone.
fn deref_store() -> [Coord; 2] {
    use deref::*;
    let gated = |v: usize| vec![Col(v), Prod(FPC, v, 0), Prod(FFP, v, 0)];
    let mut lo = gated(V3_LO);
    lo.push(Prod(FPC, PC, 2));
    lo.push(Prod(FFP, FP, 0));
    [Coord::Sum(lo), Coord::Sum(gated(V3_HI))]
}

impl Table for DerefTable {
    fn n_committed_columns(&self) -> usize {
        deref::N
    }
    fn count_columns(&self) -> &'static [usize] {
        use deref::*;
        &[R1, R2, R3, RBC]
    }
    fn flushes(&self, f: &mut FlushBuilder) {
        use deref::*;
        f.state_step(PC, FP);
        f.bytecode(PC, RBC, OP_DEREF, &[Col(O1), Col(O2), Col(O3), Col(FPC), Col(FFP)]);
        // The pointer cell and the local cell are frame-relative; the store target
        // is pointer-relative, so its address is `p·obe`, and its value is the
        // flag-selected source rather than a column.
        f.memory_k(Prod(FP, O1, 0), R1, P);
        f.memory_coords(Prod(P, O2, 0), R2, deref_store());
        f.memory(Prod(FP, O3, 0), R3, V3_LO, V3_HI);
    }
    fn fill(&self, ctx: &FillCtx, out: &mut [ColumnOut]) {
        let rows = &ctx.trace.deref;
        // Offsets and store mode are the instruction's. Neither the store target's
        // address nor its value is committed.
        ctx.cols(out, rows, |r| {
            let (o1, o2, o3, mode) = match ctx.prog[r.pc as usize] {
                Op::Deref { o1, o2, o3, mode } => (o1, o2, o3, mode),
                op => unreachable!("a DEREF row's pc {} holds {op:?}", r.pc),
            };
            let p = ctx.mem.word((r.fp + o1) as usize);
            debug_assert!(p.as_base().is_some(), "deref pointer must be K-valued");
            let v3 = ctx.limbs(r.fp + o3);
            [
                ctx.g_at(r.pc),
                ctx.g_at(r.fp),
                ctx.g_at(o1),
                ctx.g_at(o2),
                ctx.g_at(o3),
                F64(u64::from(mode.f_pc())),
                F64(u64::from(mode.f_fp())),
                F64(p.c0),
                v3[0],
                v3[1],
                ctx.g_at(r.r1),
                ctx.g_at(r.r2),
                ctx.g_at(r.r3),
                ctx.g_at(r.bytecode_read),
            ]
        });
    }
}

// ---- JUMP --------------------------------------------------------------------

struct JumpTable;

mod jump {
    pub const PC: usize = 0;
    pub const FP: usize = 1;
    pub const OC: usize = 2;
    pub const OD: usize = 3;
    pub const OF: usize = 4;
    // The condition, destination and frame words are all K-valued, so each is a
    // SINGLE lane read through `memory_k`: bus balance forces the stored words
    // into K, exactly as for the DEREF pointer. A guest branches on g-powers,
    // never on an arbitrary word: `assert a != b` takes an inverse hint instead
    // of a branch (§sec:prog-div-ne).
    pub const V_COND: usize = 5;
    pub const V_PC: usize = 6;
    pub const V_FP: usize = 7;
    pub const RC: usize = 8;
    pub const RD: usize = 9;
    pub const RF: usize = 10;
    pub const RBC: usize = 11;
    // Local witness columns (committed, never flushed): the inverse hint `w = c⁻¹`
    // and the taken indicator `b = [c ≠ 0]` it certifies (the `JUMP` table in
    // `doc/leanvm/body/07-instruction-tables.tex`). Both are single K lanes.
    pub const W: usize = 12;
    pub const B: usize = 13;
    pub const N: usize = 14;
}

impl Table for JumpTable {
    fn n_committed_columns(&self) -> usize {
        jump::N
    }
    fn count_columns(&self) -> &'static [usize] {
        use jump::*;
        &[RC, RD, RF, RBC]
    }
    fn n_constraints(&self) -> usize {
        2 // the two indicator identities; the selections ride the state push
    }
    /// `b = cond·w` and `cond·(b+1) = 0` (§sec:tab-jump), weighted `pows[0]` and `pows[1]`.
    ///
    /// The two relations together force `b = [cond ≠ 0]`: when `cond ≠ 0` the second
    /// gives `b = 1` (and the first `w = cond⁻¹`); when `cond = 0` the first gives
    /// `b = 0`. The two selections need no identity: the state push carries each as its
    /// own degree-2 coordinate (§sec:m3).
    ///
    /// The condition is `K`-valued, so both identities are single-lane. Its memory
    /// flush carries literal zeros above the low limb (`memory_k`), so a word outside
    /// `K` cannot balance the bus; the interpreter rejects one outright.
    fn constraint(&self, pows: &[F128]) -> BusForm {
        use jump::*;
        let mut form = BusForm::new(N);
        form.coeffs[B] = pows[0];
        form.coeffs[V_COND] = pows[1];
        form.prods = vec![(V_COND, W, pows[0]), (V_COND, B, pows[1])];
        form
    }
    fn flushes(&self, f: &mut FlushBuilder) {
        use jump::*;
        // The successor state is DERIVED: `b·d + (b+1)·g·pc` and `b·f + (b+1)·fp`,
        // each degree 2 in K columns, so neither successor is committed. Written
        // out in characteristic 2 as `b·d + b·(g·pc) + g·pc`.
        f.state_derived(
            PC,
            FP,
            Coord::Sum(vec![Prod(B, V_PC, 0), Prod(B, PC, 1), GCol(PC, 1)]),
            Coord::Sum(vec![Prod(B, V_FP, 0), Prod(B, FP, 0), Col(FP)]),
        );
        f.bytecode(
            PC,
            RBC,
            OP_JUMP,
            &[Col(OC), Col(OD), Col(OF), Const(F64::ZERO), Const(F64::ZERO)],
        );
        f.memory_k(Prod(FP, OC, 0), RC, V_COND);
        f.memory_k(Prod(FP, OD, 0), RD, V_PC);
        f.memory_k(Prod(FP, OF, 0), RF, V_FP);
    }
    fn fill(&self, ctx: &FillCtx, out: &mut [ColumnOut]) {
        use jump::*;
        let rows = &ctx.trace.jump;
        let ins = |r: &Jrow| match ctx.prog[r.pc as usize] {
            Op::Jump { oc, od, of } => (oc, od, of),
            op => unreachable!("a JUMP row's pc {} holds {op:?}", r.pc),
        };
        let cell = |r: &Jrow, o: u32| ctx.mem.word((r.fp + o) as usize);
        ctx.runs(out, rows.len(), |start, len, buf: &mut [_; N]| {
            // The is-nonzero witness `w = c⁻¹` (0 where c = 0) by one batched Montgomery inversion per run: column
            // `W` first holds the running product `acc` of the nonzero conditions before its row, and `acc` ends as
            // their full product (nonzero, hence invertible). The conditions lie in K, a subfield, so the inversion
            // runs in K.
            let mut acc = F64::ONE;
            for j in 0..len {
                let r = rows.get(start + j);
                let (oc, od, of) = ins(r);
                // The three cells are K-valued on every row, taken or not (`cpu::execute` rejects anything else),
                // so each is one lane and the memory flush carries literal zeros above it.
                let c = cell(r, oc);
                debug_assert!(c.as_base().is_some(), "a JUMP condition outside K at pc {}", r.pc);
                let c = F64(c.c0);
                let row = [
                    ctx.g_at(r.pc),
                    ctx.g_at(r.fp),
                    ctx.g_at(oc),
                    ctx.g_at(od),
                    ctx.g_at(of),
                    c,
                    F64(cell(r, od).c0),
                    F64(cell(r, of).c0),
                    ctx.g_at(r.rc),
                    ctx.g_at(r.rd),
                    ctx.g_at(r.rf),
                    ctx.g_at(r.bytecode_read),
                    acc,
                    F64(u64::from(!c.is_zero())),
                ];
                for (column, v) in buf.iter_mut().zip(row) {
                    column[j] = v;
                }
                if !c.is_zero() {
                    acc *= c;
                }
            }
            let mut inv = acc.inv();
            for j in (0..len).rev() {
                let c = buf[V_COND][j];
                if c.is_zero() {
                    buf[W][j] = F64::ZERO;
                } else {
                    buf[W][j] *= inv;
                    inv *= c;
                }
            }
        });
    }
}

// ---- KECCAK ---------------------------------------------------------------------

/// `KECCAK` (“KECCAK” in `doc/leanvm/body/07-instruction-tables.tex`): the Keccak-f\[1600\]
/// permutation of a state in memory. The four `m` cells and `b8` are addressed *independently*
/// at `fp·o_i` (`o_i = g^{m[i]}`), so a caller hashing e.g. `(tweak, pp)` need not copy them into
/// adjacent cells; the four `tail` cells, the four `cap` cells and the thirteen output cells are
/// consecutive runs based at `fp·o_T`, `fp·o_C` and `fp·o_O`. No address is committed: each rides
/// the bus as the product `fp·o_X·g^k` (§sec:m3). The permutation relating output lanes to input
/// lanes carries no table constraint either: it is proven by the Keccak reduction over
/// `q_keccak` (§keccak), which leaves this table with no identity of its own.
///
/// The cells read and written hold the lanes in the layout their flag names
/// ([`verifier::layout::keccak_cell_lanes`]), the flags bound by the bytecode read, so a cell's limb is the
/// form `a + flag·(a + b)` of its lane in either layout, of degree two. The one limb of a read
/// cell that holds no lane is the column `FREE`; written, it is zero. The input lanes and the
/// output words are value columns, listed in `n_committed_columns` (they need a local index for
/// the flushes), but `cpu` treats them as VIRTUAL ([`crate::cpu::keccak_value`]): the input lanes
/// are `q_keccak`'s slots, which hold those words, so their claims route there and the fill leaves
/// them alone, and the output words' claims are the Keccak reduction's claim on the output.
struct KeccakTable;

pub(crate) mod keccakt {
    use crate::keccak::ROW_CELLS;
    use primitives::hash::STATE_LANES;
    use verifier::keccak::OUTPUT_WORDS;
    use verifier::layout::WINDOWS;

    pub const PC: usize = 0;
    pub const FP: usize = 1;
    pub const O_M0: usize = 2; // the g-powers of the eight offset operands, as `KeccakOp` orders them
    pub const IN_ODD: usize = O_M0 + 8; // the flags, flag `k` at `IN_ODD + k`: the layout read …
    pub const OUT_ODD: usize = IN_ODD + 1; // … and the layout written
    pub const OUT_TWO: usize = OUT_ODD + 1; // whether output cell 1 is written …
    pub const OUT_ALL: usize = OUT_TWO + 1; // … and cells 2..13
    pub const READ_OUT: usize = OUT_ALL + 1; // place mode
    pub const WIN0: usize = READ_OUT + 1; // the window at byte offset `2 k`, at `WIN0 + k`
    pub const PAD: usize = WIN0 + WINDOWS; // windows hold the padding byte
    pub const FREE: usize = PAD + 1; // the read limb that holds no lane
    pub const V_IN: usize = FREE + 1; // the 25 input lanes, in lane order …
    pub const V_OUT: usize = V_IN + STATE_LANES; // … the 25 output lanes …
    pub const PIECES: usize = V_OUT + STATE_LANES; // … and the output's pieces
    pub const R0: usize = V_OUT + OUTPUT_WORDS; // one read count per cell, in flush order
    pub const RBC: usize = R0 + ROW_CELLS;
    pub const N: usize = RBC + 1;
}

/// A cell limb holding lane `even` in the even layout and `odd` in the odd one, as `flag`
/// selects: `a + flag·(a + b)`, a missing lane being `missing`.
fn layout_limb(even: Option<usize>, odd: Option<usize>, values: usize, flag: usize, missing: Option<usize>) -> Coord {
    let col = |lane: Option<usize>| lane.map(|l| values + l).or(missing);
    let (a, b) = (col(even), col(odd));
    if a == b {
        return a.map_or(Const(F64::ZERO), Col);
    }
    Coord::Sum(
        [a.map(Col), a.map(|a| Prod(flag, a, 0)), b.map(|b| Prod(flag, b, 0))]
            .into_iter()
            .flatten()
            .collect(),
    )
}

/// `coord` plus the terms `more`, as one sum.
fn plus(coord: Coord, more: Vec<Coord>) -> Coord {
    if more.is_empty() {
        return coord;
    }
    let mut terms = match coord {
        Coord::Sum(terms) => terms,
        term => vec![term],
    };
    terms.extend(more);
    Coord::Sum(terms)
}

/// What the window flags add to output limb `t` of value `v`'s cell pair, lane `lane` in the even layout if any: flag
/// `k` times the lane plus the window's limb, its pieces at their bits (`verifier::layout::window_pieces`), and the
/// padding flag times both times the padding byte where it falls (`verifier::layout::pad_bit`).
fn window_terms(v: usize, t: usize, lane: Option<usize>) -> Vec<Coord> {
    use keccakt::*;
    (0..WINDOWS)
        .flat_map(|k| {
            let pieces = window_pieces(v, t, k).map(move |(piece, m)| Prod(WIN0 + k, PIECES + piece, 16 * m as u32));
            let padding = pad_bit(t, k).map(|bit| Prod(PAD, WIN0 + k, bit as u32));
            pieces
                .chain(lane.map(|lane| Prod(WIN0 + k, V_OUT + lane, 0)))
                .chain(padding)
        })
        .collect()
}

impl Table for KeccakTable {
    fn n_committed_columns(&self) -> usize {
        keccakt::N
    }
    fn count_columns(&self) -> &'static [usize] {
        const COUNTS: [usize; crate::keccak::ROW_CELLS + 1] = {
            let mut c = [0usize; crate::keccak::ROW_CELLS + 1];
            let mut i = 0;
            while i < crate::keccak::ROW_CELLS {
                c[i] = keccakt::R0 + i;
                i += 1;
            }
            c[crate::keccak::ROW_CELLS] = keccakt::RBC;
            c
        };
        &COUNTS
    }
    /// Zeros, but for the output words: a padding row, like the Keccak reduction's padding
    /// steps, permutes zeros, in the even layout.
    fn padding(&self) -> Vec<F64> {
        let mut row = vec![F64::ZERO; keccakt::N];
        let mut out = [0; STATE_LANES];
        primitives::hash::keccak_f(&mut out);
        for (k, w) in output_words(&out).into_iter().enumerate() {
            row[keccakt::V_OUT + k] = F64(w);
        }
        row
    }
    fn n_constraints(&self) -> usize {
        KECCAK_FLAGS
    }
    /// `flag·(flag + 1)` for each flag, weighted `pows[k]` for flag `k`: the bytecode binds only the flags' combination
    /// `Σ_k g^k·flag_k`, which pins bits alone.
    fn constraint(&self, pows: &[F128]) -> BusForm {
        let mut form = BusForm::new(keccakt::N);
        for (k, &w) in pows.iter().enumerate() {
            form.coeffs[keccakt::IN_ODD + k] = w;
            form.prods.push((keccakt::IN_ODD + k, keccakt::IN_ODD + k, w));
        }
        form
    }
    fn flushes(&self, f: &mut FlushBuilder) {
        use crate::keccak::STATE_CELLS;
        use keccakt::*;
        use verifier::layout::keccak_cell_lanes;
        f.state_step(PC, FP);
        // The offsets, then the flags in one slot, flag `k` as `g^k`.
        let mut operands: Vec<Coord> = (O_M0..IN_ODD).map(Col).collect();
        operands.push(Coord::Sum(
            (0..KECCAK_FLAGS).map(|k| GCol(IN_ODD + k, k as u32)).collect(),
        ));
        f.bytecode(PC, RBC, OP_KECCAK, &operands);
        // Thirteen cells read, then up to thirteen written: output cell 0 always, cell 1 as `OUT_TWO` says, the
        // rest as `OUT_ALL` says. A consecutive cell is a free ×g on the product's g-power. In place mode a read
        // limb holds the output lane (`READ_OUT·(a_in + a_out)` more), and under a window flag each value's output cell
        // pair holds its window ([`window_terms`] more).
        let (even, odd) = (keccak_cell_lanes(false), keccak_cell_lanes(true));
        let lanes = |cell: usize, limb: usize| match limb {
            0 => (even[cell].0, odd[cell].0),
            _ => (even[cell].1, odd[cell].1),
        };
        for (c, &(operand, step)) in KECCAK_CELLS.iter().enumerate() {
            let limb = |limb: usize| match c.checked_sub(STATE_CELLS) {
                None => {
                    let (e, o) = lanes(c, limb);
                    let place = e.map(|e| vec![Prod(READ_OUT, V_IN + e, 0), Prod(READ_OUT, V_OUT + e, 0)]);
                    plus(layout_limb(e, o, V_IN, IN_ODD, Some(FREE)), place.unwrap_or_default())
                }
                Some(s) => {
                    let (e, o) = lanes(s, limb);
                    let layout = layout_limb(e, o, V_OUT, OUT_ODD, None);
                    match value_of_cell(s) {
                        Some((v, t)) => plus(layout, window_terms(v, t + limb, e)),
                        None => layout,
                    }
                }
            };
            let (addr, vals) = (Prod(FP, O_M0 + operand, step), [limb(0), limb(1)]);
            match c.checked_sub(STATE_CELLS) {
                None | Some(0) => f.memory_coords(addr, R0 + c, vals),
                Some(1) => f.memory_coords_if(OUT_TWO, addr, R0 + c, vals),
                Some(_) => f.memory_coords_if(OUT_ALL, addr, R0 + c, vals),
            }
        }
    }
    /// Every column but the input lanes, which are `q_keccak`'s and have no window here. The output words are the
    /// state read, permuted or, in place mode, as read, since a row writes only the output cells its bytecode requests.
    fn fill(&self, ctx: &FillCtx, out: &mut [ColumnOut]) {
        use crate::keccak::state_of_cells;
        use keccakt::*;
        let rows = &ctx.trace.keccak;
        ctx.cols(out, rows, |r| {
            let k = KeccakOp::of(&ctx.prog[r.pc as usize]);
            let (cell, high) = FREE_LIMB[usize::from(k.in_odd)];
            let free = ctx.mem.word(k.cell(r.fp, cell) as usize);
            let read = state_of_cells(k.in_odd, |c| ctx.mem.word(k.cell(r.fp, c) as usize));
            let output = k.output(read);
            let mut v = [F64::ZERO; N];
            v[PC] = ctx.g_at(r.pc);
            v[FP] = ctx.g_at(r.fp);
            v[O_M0..IN_ODD].copy_from_slice(&k.offsets.map(|o| ctx.g_at(o)));
            v[IN_ODD..FREE].copy_from_slice(&k.flags().map(|b| F64(u64::from(b))));
            v[FREE] = F64(if high { free.c1 } else { free.c0 });
            v[V_OUT..R0].copy_from_slice(&output_words(&output).map(F64));
            v[R0..RBC].copy_from_slice(&r.r.map(|c| ctx.g_at(c)));
            v[RBC] = ctx.g_at(r.bytecode_read);
            v
        });
    }
}

/// The fewest committed columns of a table's row: a run of `n` steps commits at least `n` times
/// it, which bounds the steps of a provable run (the interpreter's step limit).
pub(crate) const MIN_COMMITTED_COLUMNS: usize = {
    let widths = [arith::N, set::N, deref::N, jump::N, keccakt::N];
    let mut min = widths[0];
    let mut i = 1;
    while i < widths.len() {
        if widths[i] < min {
            min = widths[i];
        }
        i += 1;
    }
    min
};

#[cfg(test)]
mod tests {
    use super::*;
    use primitives::field::powers;

    const C: F128 = F128::new(0x0123_4567_89ab_cdef, 0xfeed_face_dead_beef);

    /// The hand-unrolled tower product IS `E`'s multiplication, lane by lane. `MUL`'s
    /// result coordinate is written out from [`TOWER_LANES`] and rides the bus, where
    /// nothing checks it against the field at run time, so pin the unrolling here.
    #[test]
    fn unrolled_tower_product_matches_field_product() {
        let lanes = |v: F128| v.to_limbs().map(F64);
        let (x, y) = (C, C * C + F128::ONE);
        let got = [0, 1].map(|i| tower_lane(i, lanes(x), lanes(y)).0);
        assert_eq!(F128::from_limbs(got), x * y);
    }

    /// `JUMP`'s two identities vanish on an honest row, taken or not.
    #[test]
    fn jump_identities_vanish_on_an_honest_row() {
        let pows = powers(F128::new(0x9e37_79b9_7f4a_7c15, 0x1234_5678_9abc_def0), 2);
        // The condition is K-valued (`memory_k` on its read, §sec:tab-jump), so the
        // pair is single-lane: `w = c⁻¹` in K too.
        for cond in [F64::ZERO, F64(0x9e37_79b9_7f4a_7c15)] {
            let mut row = vec![F64::ZERO; jump::N];
            let w = cond.inv();
            row[jump::V_COND] = cond;
            row[jump::W] = w;
            row[jump::B] = if cond.is_zero() { F64::ZERO } else { F64::ONE };
            let row: Vec<F128> = row.into_iter().map(F128::from).collect();
            assert_eq!(
                JumpTable.constraint(&pows).eval(&row, false),
                F128::ZERO,
                "cond = {cond:?}"
            );
        }
    }
}

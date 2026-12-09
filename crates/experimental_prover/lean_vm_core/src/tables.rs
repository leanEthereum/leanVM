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

/// `N` consecutive columns from `first`.
const fn consecutive<const N: usize>(first: usize) -> [usize; N] {
    let mut c = [0; N];
    let mut i = 0;
    while i < N {
        c[i] = first + i;
        i += 1;
    }
    c
}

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

    /// [`Self::memory_coords`] when one of the columns `flags`, at most one of which is 1, is. The push's counter
    /// is `count·(1 + flag·(g + 1))`: `g·count` at 1, and the pull's `count` at 0, so the pair cancels and touches
    /// no cell.
    pub(crate) fn memory_coords_if_any(&mut self, flags: &[usize], addr: Coord, count: usize, vals: [Coord; 2]) {
        self.memory_toggled(Col(count), flags, addr, count, vals);
    }

    /// [`Self::memory_coords`] unless one of the columns `gates`, at most one of which is 1, is: then the push's
    /// counter is the pull's and the pair cancels.
    pub(crate) fn memory_coords_unless(&mut self, gates: &[usize], addr: Coord, count: usize, vals: [Coord; 2]) {
        self.memory_toggled(GCol(count, 1), gates, addr, count, vals);
    }

    /// A memory pair whose push counter is `counter`, swapped between `count` and `g·count` by each of `flags` at 1.
    fn memory_toggled(&mut self, counter: Coord, flags: &[usize], addr: Coord, count: usize, vals: [Coord; 2]) {
        let mut counter = vec![counter];
        for &flag in flags {
            counter.extend([Prod(flag, count, 1), Prod(flag, count, 0)]);
        }
        self.memory_pushing(Coord::Sum(counter), addr, count, vals);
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
    /// The `KECCAK` rows' input lanes, lane `l` of row `j` at `l·2^tau + j`: the committed states' first slots.
    pub(crate) keccak_inputs: &'a [F64],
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
        keccak_inputs: &'a [F64],
        height: usize,
        padding: Vec<F64>,
    ) -> Self {
        Self {
            trace,
            mem,
            gpow,
            prog,
            keccak_inputs,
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

/// Per message cell a `KECCAK` reads, its operand (an index into [`KeccakOp`]'s offsets) and the step past it.
const KECCAK_CELLS: [(usize, u32); isa::RATE_CELLS] =
    [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (6, 1), (7, 0)];
/// The offsets operand of the token read and of the output run.
const OPERAND_TOK: usize = 8;
const OPERAND_OUT: usize = 9;

/// A `KECCAK`'s operands: its ten offsets (the six `m`, `run`, `b8`, `tok`, `out`), its immediate and its flags.
#[derive(Clone, Copy)]
pub(crate) struct KeccakOp {
    pub(crate) offsets: [u32; 10],
    pub(crate) imm: u64,
    pub(crate) flags: isa::KeccakFlags,
}

impl KeccakOp {
    pub(crate) fn of(op: &Op) -> Self {
        match *op {
            Op::Keccak {
                m,
                run,
                b8,
                tok,
                out,
                imm,
                flags,
            } => Self {
                offsets: [m[0], m[1], m[2], m[3], m[4], m[5], run, b8, tok, out],
                imm,
                flags,
            },
            op => unreachable!("not a KECCAK: {op:?}"),
        }
    }

    pub(crate) fn cell_parts(&self, c: usize) -> (u32, u32) {
        let (operand, step) = KECCAK_CELLS[c];
        (self.offsets[operand], step)
    }

    pub(crate) fn tok(&self) -> u32 {
        self.offsets[OPERAND_TOK]
    }

    pub(crate) fn out(&self) -> u32 {
        self.offsets[OPERAND_OUT]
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

/// `KECCAK`: the Keccak-f\[1600\] permutation of a state whose rate lanes nine message cells give, the six `m` cells
/// and `b8` addressed independently, the `run` cells consecutive, in the layout the flag `in_odd` names. A continued
/// row's state is the previous row's output, its message cells the input lanes plus the previous row's output lanes
/// (`V_PREV`), and it reads the token `IDX` the previous row wrote as `g·IDX`. The input lanes are `q_keccak`'s
/// slots, the output, previous and input words' claims go to the shift sumcheck, and the verifier evaluates `IDX`
/// itself ([`crate::cpu::keccak_value`]).
struct KeccakTable;

pub(crate) mod keccakt {
    use primitives::hash::STATE_LANES;
    use verifier::keccak::{INPUT_WORDS, OUTPUT_WORDS, PREV_WORDS};

    pub const PC: usize = 0;
    pub const FP: usize = 1;
    pub const FLAG_WORD: usize = 2; // the flags, one word
    pub const FILL1: usize = 3;
    pub const O_M0: usize = 4; // the g-powers of the ten offset operands, as `KeccakOp` orders them
    pub const IMM: usize = O_M0 + 10; // the immediate added to message cell 2's high limb
    pub const FILL0: usize = IMM + 1; // the read limb that holds no lane, and a stream write's fill
    pub const V_IN: usize = FILL0 + 1; // the 25 input lanes, in lane order …
    pub const V_OUT: usize = V_IN + STATE_LANES; // … the output words
    pub const V_PREV: usize = V_OUT + OUTPUT_WORDS; // the previous row's words
    pub const IDX: usize = V_PREV + PREV_WORDS.len(); // g^row
    pub const V_INW: usize = IDX + 1; // the input words: the flags, then words of the input and fill1
    pub const R0: usize = V_INW + INPUT_WORDS; // a read count per cell, in flush order
    pub const RBC: usize = R0 + crate::keccak::ROW_CELLS;
    pub const N: usize = RBC + 1;
}
// The KECCAK columns where the verifier expects them.
const _: () = {
    use verifier::layout::{KECCAK_CNT, KECCAK_FLAG_COL, KECCAK_IDX, KECCAK_IN, KECCAK_INW, KECCAK_OUT, KECCAK_PREV};
    assert!(keccakt::FLAG_WORD == KECCAK_FLAG_COL && keccakt::V_IN == KECCAK_IN && keccakt::V_OUT == KECCAK_OUT);
    assert!(keccakt::V_PREV == KECCAK_PREV && keccakt::IDX == KECCAK_IDX);
    assert!(keccakt::V_INW == KECCAK_INW && keccakt::R0 == KECCAK_CNT);
};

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

/// A stream write's limb `k` under case `c`, as columns: the output windows and fill words it sums.
fn stream_limb(c: usize, k: usize) -> Vec<usize> {
    use keccakt::*;
    use verifier::keccak::{IW_FILL_LO, window_word};
    let lo = |b: usize| {
        if b == 0 {
            vec![]
        } else {
            vec![V_INW + IW_FILL_LO + b / 2 - 1]
        }
    };
    let hi = |b: usize| if b == 8 { vec![] } else { [vec![FILL1], lo(b)].concat() };
    let w = |s: isize| V_OUT + window_word(s);
    let o = 2 * (c % 4);
    let limbs = [
        [vec![w(-(o as isize))], lo(o)].concat(),
        vec![w(8 - o as isize)],
        [vec![w(16 - o as isize)], hi(o + 2)].concat(),
        vec![FILL0],
    ];
    if c < 4 {
        limbs[k].clone()
    } else if k == 0 {
        vec![FILL0]
    } else {
        limbs[k - 1].clone()
    }
}

impl Table for KeccakTable {
    fn n_committed_columns(&self) -> usize {
        keccakt::N
    }
    fn count_columns(&self) -> &'static [usize] {
        const { &consecutive::<{ keccakt::N - keccakt::R0 }>(keccakt::R0) }
    }
    fn padding(&self) -> Vec<F64> {
        let mut row = vec![F64::ZERO; keccakt::N];
        let mut out = [0; STATE_LANES];
        primitives::hash::keccak_f(&mut out);
        for (w, word) in verifier::keccak::output_words(&out).into_iter().enumerate() {
            row[keccakt::V_OUT + w] = F64(word);
        }
        row
    }
    fn n_constraints(&self) -> usize {
        STATE_LANES - verifier::layout::RATE_LANES + 1
    }
    fn constraint(&self, pows: &[F128]) -> BusForm {
        use keccakt::*;
        use verifier::layout::{KECCAK_FLAG_CONT_EVEN, KECCAK_FLAG_CONT_ODD, KECCAK_FLAG_NODE_L, RATE_LANES};
        let mut form = BusForm::new(N);
        // A fresh row's capacity is zero, a continued one's the previous row's.
        for (i, lane) in (RATE_LANES..STATE_LANES).enumerate() {
            let pow = pows[i];
            form.coeffs[V_IN + lane] += pow;
            for flag in [KECCAK_FLAG_CONT_EVEN, KECCAK_FLAG_CONT_ODD] {
                form.prods.push((V_INW + flag, V_PREV + lane, pow));
            }
        }
        // A left node's current child's last two bytes.
        let pow = pows[STATE_LANES - RATE_LANES];
        let node_l = V_INW + KECCAK_FLAG_NODE_L;
        form.prods.push((node_l, V_INW + verifier::keccak::IW_LO16_7, pow));
        form.prods
            .push((node_l, V_PREV + verifier::keccak::prev_word(STATE_LANES), pow));
        form
    }
    fn flushes(&self, f: &mut FlushBuilder) {
        use keccakt::*;
        use verifier::keccak::*;
        use verifier::layout::{
            KECCAK_FLAG_CHAIN, KECCAK_FLAG_CONT_EVEN, KECCAK_FLAG_CONT_ODD, KECCAK_FLAG_DIG, KECCAK_FLAG_ENC,
            KECCAK_FLAG_IN_ODD, KECCAK_FLAG_KP, KECCAK_FLAG_MORE, KECCAK_FLAG_NODE_L, KECCAK_FLAG_NODE_R,
            KECCAK_FLAG_SH, KECCAK_FLAG_START, KECCAK_FLAG_SW, KECCAK_FLAG_TRUNC, KECCAK_FLAG_W0, KECCAK_FLAG_W1,
            keccak_cell_lanes,
        };
        let flag = |k: usize| V_INW + k;
        let (in_odd, cont_e, cont_o) = (
            flag(KECCAK_FLAG_IN_ODD),
            flag(KECCAK_FLAG_CONT_EVEN),
            flag(KECCAK_FLAG_CONT_ODD),
        );
        let [kp, start, chain, node_l, node_r, dig, enc] = [
            KECCAK_FLAG_KP,
            KECCAK_FLAG_START,
            KECCAK_FLAG_CHAIN,
            KECCAK_FLAG_NODE_L,
            KECCAK_FLAG_NODE_R,
            KECCAK_FLAG_DIG,
            KECCAK_FLAG_ENC,
        ]
        .map(flag);
        let sw: [usize; 8] = std::array::from_fn(|c| flag(KECCAK_FLAG_SW + c));
        let iw = |v: usize| V_INW + v;
        let prev = |p: usize| V_PREV + p;
        let [prev_piece, prev_wm2, prev_w6, prev_w14] =
            [STATE_LANES, window_word(-2), window_word(6), window_word(14)].map(|w| prev(prev_word(w)));
        f.state_step(PC, FP);
        let mut operands: Vec<Coord> = (O_M0..IMM).map(Col).collect();
        operands.push(Col(FLAG_WORD));
        operands.push(Col(IMM));
        f.bytecode(PC, RBC, OP_KECCAK, &operands);
        let (even, odd) = (keccak_cell_lanes(false), keccak_cell_lanes(true));
        for (c, &(operand, step)) in KECCAK_CELLS.iter().enumerate() {
            let limb = |e: Option<usize>, o: Option<usize>, high: bool| {
                let mut terms = vec![layout_limb(e, o, V_IN, in_odd, Some(FILL0))];
                if let Some(e) = e {
                    terms.push(Prod(cont_e, prev(e), 0));
                }
                if let Some(o) = o {
                    terms.push(Prod(cont_o, prev(o), 0));
                }
                match (c, high) {
                    (0, false) => terms.extend(sw.map(|f| Prod(f, FILL0, 0))),
                    (1, false) => terms.push(Prod(dig, iw(IW_LO16_2), 0)),
                    (2, false) => terms.extend([Prod(kp, V_IN + 3, 0), Prod(kp, iw(IW_USW_3), 0)]),
                    (2, true) => {
                        terms.push(Col(IMM));
                        for s in 0..8 {
                            let sh = flag(KECCAK_FLAG_SH + s);
                            terms.extend([Prod(sh, V_IN + 4, 0), Prod(sh, iw(IW_VSW_4), 8 - s as u32)]);
                        }
                    }
                    (3, false) => terms.extend([Prod(chain, prev(0), 0), Prod(node_l, prev(0), 0)]),
                    (3, true) => terms.extend([Prod(chain, prev(1), 0), Prod(node_l, prev(1), 0)]),
                    (4, false) => terms.extend([
                        Prod(start, iw(IW_LO16_7), 0),
                        Prod(chain, prev_piece, 0),
                        Prod(node_r, iw(IW_LO16_7), 0),
                        Prod(node_r, prev_wm2, 0),
                        Prod(enc, iw(IW_MID_7), 0),
                    ]),
                    (4, true) => terms.push(Prod(node_r, prev_w6, 0)),
                    (5, false) => terms.extend([Prod(node_l, iw(IW_LO32_9), 0), Prod(node_r, prev_w14, 0)]),
                    _ => {}
                }
                Coord::Sum(terms)
            };
            let vals = [limb(even[c].0, odd[c].0, false), limb(even[c].1, odd[c].1, true)];
            let gates: &[usize] = match c {
                0 => &[dig],
                3 => &[start, node_r],
                4 => &[node_l],
                _ => &[],
            };
            f.memory_coords_unless(gates, Prod(FP, O_M0 + operand, step), R0 + c, vals);
        }
        let link = [cont_e, cont_o, chain, node_l, node_r];
        let token = Coord::Sum(link.iter().map(|&flag| Prod(flag, IDX, 0)).collect());
        let tok = R0 + isa::RATE_CELLS;
        f.memory_coords_if_any(&link, Prod(FP, O_M0 + OPERAND_TOK, 0), tok, [token, Const(F64::ZERO)]);
        let out = O_M0 + OPERAND_OUT;
        let (trunc, w0, w1, more) = (
            flag(KECCAK_FLAG_TRUNC),
            flag(KECCAK_FLAG_W0),
            flag(KECCAK_FLAG_W1),
            flag(KECCAK_FLAG_MORE),
        );
        let low = V_OUT + PIECE_LANE;
        let piece = V_OUT + STATE_LANES;
        // Under a stream write, each limb leaves its default for the window's.
        let gated = |mut terms: Vec<Coord>, k: usize| {
            for (c, &f) in sw.iter().enumerate() {
                terms.push(Prod(f, V_OUT + k, 0));
                terms.extend(stream_limb(c, k).into_iter().map(|col| Prod(f, col, 0)));
            }
            Coord::Sum(terms)
        };
        let first = [gated(vec![Col(V_OUT)], 0), gated(vec![Col(V_OUT + 1)], 1)];
        f.memory_coords_if_any(&[w0], Prod(FP, out, 0), tok + 1, first);
        let second = [
            gated(vec![Col(low), Prod(trunc, low, 0), Prod(trunc, piece, 0)], 2),
            gated(vec![Col(low + 1), Prod(trunc, low + 1, 0)], 3),
        ];
        f.memory_coords_if_any(&[w1], Prod(FP, out, 1), tok + 2, second);
        f.memory_coords_if_any(
            &[more],
            Prod(FP, out, 2),
            tok + 3,
            [Prod(more, IDX, 1), Const(F64::ZERO)],
        );
    }
    fn fill(&self, ctx: &FillCtx, out: &mut [ColumnOut]) {
        use keccakt::*;
        let rows = &ctx.trace.keccak;
        let height = ctx.height;
        ctx.runs(out, rows.len(), |start, len, buf: &mut [[F64; RUN]; N]| {
            for j in 0..len {
                let row = start + j;
                let r = ctx.trace.keccak_row(row);
                let k = KeccakOp::of(&ctx.prog[r.pc as usize]);
                let word = k.flags.word().expect("a program's flags encode");
                let mut lanes: [u64; STATE_LANES] = std::array::from_fn(|l| ctx.keccak_inputs[l * height + row].0);
                let mut v = [F64::ZERO; N];
                v[PC] = ctx.g_at(r.pc);
                v[FP] = ctx.g_at(r.fp);
                v[O_M0..IMM].copy_from_slice(&k.offsets.map(|o| ctx.g_at(o)));
                v[FLAG_WORD] = F64(word);
                v[IMM] = F64(k.imm);
                v[FILL0] = F64(r.fill[0]);
                v[FILL1] = F64(r.fill[1]);
                v[V_INW..R0].copy_from_slice(&verifier::keccak::input_words(&lanes, word, r.fill[1]).map(F64));
                primitives::hash::keccak_f(&mut lanes);
                v[V_OUT..V_PREV].copy_from_slice(&verifier::keccak::output_words(&lanes).map(F64));
                v[R0..RBC].copy_from_slice(&r.r.map(|c| ctx.g_at(c)));
                v[RBC] = ctx.g_at(r.bytecode_read);
                for (column, value) in buf.iter_mut().zip(v) {
                    column[j] = value;
                }
            }
        });
        // `prev` and `idx` have no window: `prev` is `out` one row down, a view of the output words' buffers, and
        // `idx` the row's g-power (`cpu::Witness::columns`).
    }
}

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
    use rand::{Rng, SeedableRng, rngs::StdRng};
    use verifier::layout::{BusBlock, build_layout};
    use verifier::{Bytecode, E};

    const C: F128 = F128::new(0x0123_4567_89ab_cdef, 0xfeed_face_dead_beef);

    /// Random rows each bus block is evaluated on, on top of the table's padding row.
    const ROWS: usize = 4;

    /// The verifier's copy of an `E` element.
    fn to_e(v: F128) -> E {
        let [c0, c1] = v.to_limbs();
        E::new(c0, c1)
    }

    /// A table coordinate's value on one row of its local columns.
    fn coord_at(c: &Coord, row: &[F64]) -> F64 {
        match c {
            Coord::Const(v) => *v,
            Coord::Col(i) => row[*i],
            Coord::GCol(i, k) => g_pow(*k as usize) * row[*i],
            Coord::Prod(i, j, k) => g_pow(*k as usize) * row[*i] * row[*j],
            Coord::Sum(cs) => cs.iter().map(|c| coord_at(c, row)).sum(),
            Coord::Index | Coord::Public(_) => unreachable!("a table's bus block carries no virtual coordinate"),
        }
    }

    /// The verifier's push, pull and count blocks of the smallest execution of a one-instruction program, each over
    /// its owner's local columns.
    fn verifier_blocks() -> [Vec<BusBlock>; 3] {
        // One `XOR` in the sixteen words of the least stacked bytecode: its opcode slot holds `g^OP_XOR`, every
        // other slot zero.
        let mut stacked = [0u64; 1 << verifier::layout::BUS_BITS];
        stacked[3] = OP_XOR.0;
        let bytecode = Bytecode::new(&stacked).expect("a one-instruction program");
        let layout = build_layout(&bytecode, 1, &[1; N_TABLES]).expect("the least sizes are valid");
        [layout.push, layout.pull, layout.count]
    }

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

    #[test]
    fn flushes_match_the_verifier_layout() {
        // Invariant: every table's push, pull and count blocks are the verifier's (`verifier::layout`), block by
        // block and coordinate by coordinate, as polynomials in the table's local columns.
        //
        // Both sides are of degree at most two with coefficients in K: agreeing on a random K row pins them up to
        // a `2/2^64` chance per coordinate.
        // Values are compared rather than terms, since the verifier merges `g*x + x` into one monomial `(g + 1)*x`.
        let blocks = verifier_blocks();
        let mut rng = StdRng::seed_from_u64(0x51ab_1e5e_7ab1_e5e5);
        for (t, table) in tables().iter().enumerate() {
            let mut flushes = FlushBuilder::new();
            table.flushes(&mut flushes);
            let counts: Vec<Vec<Coord>> = table.count_columns().iter().map(|&c| vec![Col(c)]).collect();
            let width = table.n_committed_columns();
            // Fixture state: the padding row, then `ROWS` rows of uniform K values.
            let rows: Vec<Vec<F64>> = std::iter::once(table.padding())
                .chain((0..ROWS).map(|_| (0..width).map(|_| rng.random()).collect()))
                .collect();
            for ((side, ours), theirs) in ["push", "pull", "count"]
                .into_iter()
                .zip([&flushes.push, &flushes.pull, &counts])
                .zip(&blocks)
            {
                let theirs: Vec<&Vec<_>> = theirs.iter().filter(|b| b.owner == t).map(|b| &b.coordinates).collect();
                assert_eq!(ours.len(), theirs.len(), "table {t}: {side} block count");
                for (b, (ours, theirs)) in ours.iter().zip(theirs).enumerate() {
                    assert_eq!(ours.len(), theirs.len(), "table {t}: {side} block {b}'s arity");
                    for row in &rows {
                        let lifted: Vec<E> = row.iter().map(|&v| E::new(v.0, 0)).collect();
                        for (i, (coord, form)) in ours.iter().zip(theirs).enumerate() {
                            assert_eq!(
                                E::new(coord_at(coord, row).0, 0),
                                form.evaluate(&lifted),
                                "table {t}: {side} block {b}, coordinate {i}"
                            );
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn padding_and_identities_match_the_verifier_tables() {
        // Invariant: each table's padding row and identities are the verifier's.
        //
        // The identities are compared as this side folds them, `sum_i pows[i] * C_i`.
        // They are evaluated on random E rows, as the table sumcheck evaluates the columns at a point in E.
        let theirs = verifier::layout::tables();
        assert_eq!(theirs.len(), N_TABLES, "the verifier's table count");
        let mut rng = StdRng::seed_from_u64(0x1de7_7171_e5a7_0000);
        for (t, (ours, theirs)) in tables().iter().zip(&theirs).enumerate() {
            assert_eq!(theirs.opcode, t, "the verifier lists table {t} in opcode order");
            let padding: Vec<E> = ours.padding().into_iter().map(|v| E::new(v.0, 0)).collect();
            assert_eq!(padding, theirs.padding, "table {t}: padding row");
            assert_eq!(
                ours.n_constraints(),
                theirs.n_constraints(),
                "table {t}: identity count"
            );
            let pows: Vec<F128> = (0..ours.n_constraints()).map(|_| rng.random()).collect();
            for _ in 0..ROWS {
                let row: Vec<F128> = (0..ours.n_committed_columns()).map(|_| rng.random()).collect();
                let lifted: Vec<E> = row.iter().map(|&v| to_e(v)).collect();
                let folded = (theirs.constraints)(&lifted)
                    .into_iter()
                    .zip(&pows)
                    .fold(E::new(0, 0), |acc, (c, &w)| acc + to_e(w) * c);
                assert_eq!(
                    to_e(ours.constraint(&pows).eval(&row, false)),
                    folded,
                    "table {t}: identities"
                );
            }
        }
    }
}

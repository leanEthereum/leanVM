//! The instruction tables, their bus flushes, and where every committed column sits in the stack.

use crate::bytecode::Bytecode;
use crate::field::E;
use crate::hash::{STATE_LANES, keccak_f};
use crate::keccak::{
    INPUT_WORDS, IW_PART_LO, KeccakShape, OUTPUT_WORDS, VALUE_AT, VALUE_BYTES, output_words, value_word, window_word,
};
use crate::multilinear::{Placement, log2_ceil, log2_strict, stack_offsets};
use crate::whir::INITIAL_FOLDING_FACTOR;
use crate::{VerifierError, require};
use std::collections::BTreeMap;
use std::ops::Add;

pub const BUS_BITS: usize = 4; // bus communicates tuples of 2^BUS_BITS field elements

/// A polynomial of degree at most 2 in a table's columns.
#[derive(Clone, Debug, Default)]
pub struct Form {
    terms: BTreeMap<Vec<usize>, E>, // monomial -> coefficient; [] is 1, [i] is x_i, [i, j] is x_i*x_j
}

impl Form {
    fn term(monomial: Vec<usize>, coefficient: E) -> Self {
        Self {
            terms: BTreeMap::from([(monomial, coefficient)]),
        }
    }

    pub fn add_scaled(&mut self, other: &Form, weight: E) {
        for (monomial, &coefficient) in &other.terms {
            *self.terms.entry(monomial.clone()).or_default() += weight * coefficient;
        }
    }

    /// `Σ forms`, the empty sum being the zero polynomial.
    fn sum(forms: impl IntoIterator<Item = Form>) -> Form {
        forms.into_iter().fold(Form::default(), |acc, form| acc + form)
    }

    /// Its monomials and their coefficients.
    pub fn terms(&self) -> impl Iterator<Item = (&[usize], E)> {
        self.terms.iter().map(|(monomial, &c)| (&monomial[..], c))
    }

    pub fn evaluate(&self, column: &[E]) -> E {
        self.terms
            .iter()
            .map(|(monomial, &c)| monomial.iter().fold(c, |acc, &index| acc * column[index]))
            .sum()
    }
}

impl Add for Form {
    type Output = Form;
    fn add(mut self, other: Form) -> Form {
        self.add_scaled(&other, E::ONE);
        self
    }
}

/// One block of a bus side, always owned by a table. The three blocks no table owns are the framework, on `BusLayout`.
#[derive(Clone, Debug)]
pub struct BusBlock {
    pub log_rows: usize,        // the owner's height: the block spans 2^log_rows rows
    pub rows: u64,              // ...of which the first `rows` flush, the rest being padding rows, whose leaves are 1
    pub coordinates: Vec<Form>, // the tuple flushed, over the owner's OWN local column indices; stays symbolic until its table sumcheck
    pub owner: usize,           // whose block it is, by opcode
}

/// The proof system's version, leading the Fiat-Shamir IV's preimage so that no two versions share a
/// transcript. Its length is fixed and Keccak's padding binds the preimage's, so the bytecode that
/// follows needs no length field of its own. Nothing derives it from the constants below. It stays
/// `leanvm-v1` until leanVM ships on Ethereum. Mirrored in `formal/Spec/Verifier/Lib.lean`.
pub const TAG: &[u8] = b"leanvm-v1";

// The columns no instruction table owns. They come first in the global column numbering, the tables after.
pub const NUM_GLOBAL_COLUMNS: usize = 6;
pub const MEMORY_0: usize = 0;
pub const MEMORY_1: usize = 1;
pub const MEMORY_2: usize = 2;
pub const MEMORY_FINAL_COUNTERS: usize = 3;
pub const BYTECODE_FINAL_COUNTERS: usize = 4;
pub const QKECCAK: usize = 5;

pub const K_BITS: usize = 64;

// The Keccak reduction commits a step's state every KECCAK_DEPTH rounds but the output, a lane per
// slot of q_keccak and a word per step: lane l of the state after KECCAK_DEPTH * m rounds is slot 25 m + l.
pub const KECCAK_DEPTH: usize = 12;
pub const KECCAK_MIN_STEPS_LOG: usize = 9; // the reduction is sized for at least one block of 512 steps

/// Every size a proof announces or commits is at most `2^30`: a table's rows, the memory, the bytecode and the stack.
pub const MAX_TABLE_LOG: usize = 30;
/// The least memory a proof announces, as a log: the public input's two cells.
pub const MIN_LOG_MEMORY: usize = 1;
pub const MAX_LOG_MEMORY: usize = 30;
/// The memory columns, the first global columns. Each is committed as one aligned piece per set bit of the memory's
/// size ([`MemoryPiece`]), and the bus seeds and finalizes only those cells.
pub const MEMORY_COLUMNS: usize = 4;
const _: () =
    assert!(MEMORY_0 == 0 && MEMORY_1 == 1 && MEMORY_2 == 2 && MEMORY_FINAL_COUNTERS == 3 && MEMORY_COLUMNS == 4);

/// The most pieces a memory is committed in, and the least piece of a memory in more than one.
pub const MAX_MEMORY_PIECES: usize = 3;
pub const MIN_MEMORY_PIECE_LOG: usize = 10;

/// Whether a proof may announce a memory of `cells` cells: from `2^MIN_LOG_MEMORY` to `2^MAX_LOG_MEMORY`, and a power
/// of two or at most [`MAX_MEMORY_PIECES`] set bits, none below `2^MIN_MEMORY_PIECE_LOG`.
pub fn memory_cells_valid(cells: u64) -> bool {
    (1 << MIN_LOG_MEMORY..=1 << MAX_LOG_MEMORY).contains(&cells)
        && (cells.is_power_of_two()
            || cells.count_ones() as usize <= MAX_MEMORY_PIECES
                && cells.trailing_zeros() as usize >= MIN_MEMORY_PIECE_LOG)
}

/// The least memory a proof can announce holding the cells `0..used`.
pub fn memory_cells(used: u64) -> u64 {
    let used = used.max(1 << MIN_LOG_MEMORY);
    // Rounding up at the lowest set bit is the least step that drops a set bit.
    let mut cells = used.next_multiple_of(1 << MIN_MEMORY_PIECE_LOG);
    while cells.count_ones() as usize > MAX_MEMORY_PIECES {
        cells += 1 << cells.trailing_zeros();
    }
    cells.min(used.next_power_of_two())
}

/// Cells `first..first + 2^variables` of every memory column, which each memory column commits at its own offset.
#[derive(Clone, Copy, Debug)]
pub struct MemoryPiece {
    pub first: u64,
    pub variables: usize,
    /// Each memory column's offset in the stack.
    pub index: [u64; MEMORY_COLUMNS],
}

impl MemoryPiece {
    /// Where memory column `column`'s piece sits in the stack.
    pub fn placement(&self, column: usize) -> Placement {
        Placement {
            variables: self.variables,
            index: self.index[column],
        }
    }

    /// The piece's share of a claim at `point` on a whole memory column: `eq` of the coordinates above the piece and
    /// the bits of its first cell.
    pub fn selector(&self, point: &[E]) -> E {
        Placement {
            variables: self.variables,
            index: self.first,
        }
        .eq_above(point)
    }
}

/// The pieces of a memory of `cells` cells, largest first: each its first cell and its log size, one per set bit.
/// Each is aligned to its size, as the larger pieces before it are.
pub fn memory_pieces(cells: u64) -> Vec<(u64, usize)> {
    let mut first = 0;
    (0..u64::BITS as usize)
        .rev()
        .filter(|&k| cells >> k & 1 == 1)
        .map(|k| {
            let piece = (first, k);
            first += 1 << k;
            piece
        })
        .collect()
}

/// The least run of rows a table column commits as a block of its own, as a log.
pub const MIN_RUN_LOG: usize = 6;

/// The runs of rows a column of a table with `rows` rows and `2^log_height` height commits, `(first row, log length)`:
/// at most three aligned dyadic runs, largest first, covering the rows. The rows past them are padding, zero, and
/// committed nowhere. A full table, or a short one, is one run; an empty one none.
pub fn dyadic_runs(rows: u64, log_height: usize) -> Vec<(u64, usize)> {
    if log_height <= MIN_RUN_LOG || rows >= 1 << log_height {
        return vec![(0, log_height)];
    }
    let mut runs = Vec::new();
    let mut first = 0;
    while first < rows {
        let rest = rows - first;
        let log = if runs.len() == 2 {
            log2_ceil(rest)
        } else {
            rest.ilog2() as usize
        };
        let log = log.max(MIN_RUN_LOG);
        runs.push((first, log));
        first += 1 << log;
    }
    runs
}

/// The table column `column` belongs to, `None` for a framework column.
fn table_of(column: usize) -> Option<usize> {
    (0..N_TABLES).rev().find(|&t| column >= GLOBAL_COLUMN_BASES[t])
}

/// The largest bytecode, as a log of its instructions.
pub const MAX_LOG_BYTECODE: usize = 30;
/// The PCS's least stack, as a log.
pub const MIN_STACKED_LOG: usize = 16;
pub const MAX_STACKED_LOG: usize = 30;

pub struct Layout<'a> {
    /// The memory's cells, and its log size rounded up: the bus's memory blocks span `2^log_memory` rows, of which the
    /// first `memory_cells` flush.
    pub memory_cells: u64,
    pub log_memory: usize,
    /// Where the memory columns sit: in these pieces ([`MemoryPiece`]), their placements being `None`.
    pub memory: Vec<MemoryPiece>,
    pub log_bytecode: usize,
    pub bytecode: &'a Bytecode,
    pub tables: Vec<Table>,
    pub push: Vec<BusBlock>,
    pub pull: Vec<BusBlock>,
    pub count: Vec<BusBlock>,
    /// Where each column sits, `None` for a column nothing commits (the `KECCAK` output and input words), a memory
    /// column and a table column stacked as runs.
    pub placements: Vec<Option<Placement>>,
    /// A table column stacked as runs of its rows ([`dyadic_runs`]): each run's first row and block.
    pub runs: Vec<Option<Vec<(u64, Placement)>>>,
    pub stack_log: usize,
    /// The level-0 lanes the commitment encodes ([`committed_lanes`]).
    pub stack_lanes: usize,
    pub table_log_heights: Vec<usize>,
    pub keccak: KeccakShape,
}

fn cols<const N: usize>(columns: &[&str], names: [&str; N]) -> [usize; N] {
    names.map(|name| col_index(columns, name))
}

/// The index of the column `name`, in a constant.
const fn col_index(columns: &[&str], name: &str) -> usize {
    let mut i = 0;
    loop {
        let (column, name) = (columns[i].as_bytes(), name.as_bytes());
        let mut k = 0;
        while k < column.len() && k < name.len() && column[k] == name[k] {
            k += 1;
        }
        if k == column.len() && k == name.len() {
            return i;
        }
        i += 1;
    }
}

pub fn gpow(index: u64) -> E {
    E::GEN.pow(index)
}

pub fn constant(value: E) -> Form {
    Form::term(vec![], value)
}

fn col(index: usize, exponent: u64) -> Form {
    Form::term(vec![index], gpow(exponent))
}

fn prod(a: usize, b: usize, exponent: u64) -> Form {
    Form::term(vec![a.min(b), a.max(b)], gpow(exponent))
}

/// The VM state's domain separator, the first coordinate of its bus tuples: `g^0` (§sec:arith).
pub const SEP_STATE: E = E::ONE;
/// Memory's domain separator, the first coordinate of its bus tuples: `g^1` (§sec:arith).
pub const SEP_MEM: E = E::GEN;
/// Bytecode's domain separator, the first coordinate of its bus tuples: `g^2` (§sec:arith).
pub const SEP_BYTECODE: E = E::new(4, 0, 0);

#[derive(Clone, Debug, Default)]
pub struct Flushes {
    push: Vec<Vec<Form>>,
    pull: Vec<Vec<Form>>,
}

impl Flushes {
    /// The pushed tuples, each a coordinate list, in the order of `pull`'s.
    pub fn push(&self) -> &[Vec<Form>] {
        &self.push
    }

    pub fn pull(&self) -> &[Vec<Form>] {
        &self.pull
    }

    fn pair(&mut self, push: Vec<Form>, pull: Vec<Form>) {
        self.push.push(push);
        self.pull.push(pull);
    }

    fn state_derived(&mut self, pc: usize, fp: usize, npc: Form, nfp: Form) {
        self.pair(
            vec![constant(SEP_STATE), npc, nfp],
            vec![constant(SEP_STATE), col(pc, 0), col(fp, 0)],
        );
    }

    fn state_step(&mut self, pc: usize, fp: usize) {
        self.state_derived(pc, fp, col(pc, 1), col(fp, 0));
    }

    /// A pull at `count` and a push at `counter`, the same otherwise.
    fn counted(&mut self, prefix: &[Form; 2], counter: Form, count: usize, suffix: &[Form]) {
        let side = |counter: Form| [&prefix[..], &[counter], suffix].concat();
        self.pair(side(counter), side(col(count, 0)));
    }

    fn bytecode(&mut self, pc: usize, count: usize, opcode: usize, operands: Vec<Form>) {
        let suffix = [vec![constant(gpow(opcode as u64))], operands].concat();
        self.counted(&[constant(SEP_BYTECODE), col(pc, 0)], col(count, 1), count, &suffix);
    }

    fn memory(&mut self, address: Form, count: usize, values: &[Form; 3]) {
        self.counted(&[constant(SEP_MEM), address], col(count, 1), count, values);
    }

    /// `memory` when one of the columns `flags`, at most one of which is 1, is: the push's counter is
    /// `count·(1 + flag·(g + 1))`, `g·count`, an access, or `count`, which cancels the pull and touches no cell.
    fn memory_if_any(&mut self, flags: &[usize], address: Form, count: usize, values: &[Form; 3]) {
        let toggles = flags
            .iter()
            .flat_map(|&flag| [prod(flag, count, 1), prod(flag, count, 0)]);
        let counter = Form::sum(std::iter::once(col(count, 0)).chain(toggles));
        self.counted(&[constant(SEP_MEM), address], counter, count, values);
    }

    /// The cell's limbs are the named columns, the missing high ones zero.
    fn memory_cols(&mut self, address: Form, count: usize, columns: &[usize]) {
        let values = std::array::from_fn(|limb| columns.get(limb).map_or(constant(E::ZERO), |&column| col(column, 0)));
        self.memory(address, count, &values);
    }
}

/// One instruction's table: its columns, its bus flushes, its constraints.
pub struct Table {
    pub opcode: usize, // also its index in the table list, so g^opcode is its bytecode tag
    pub columns: Vec<String>,
    pub padding: Vec<E>, // the row a padding row holds
    pub flushes: Flushes,
    pub constraints: fn(&[E]) -> Vec<E>,
}

impl Table {
    pub fn n_constraints(&self) -> usize {
        (self.constraints)(&vec![E::ZERO; self.width()]).len()
    }

    pub fn width(&self) -> usize {
        self.columns.len()
    }

    fn count_columns(&self) -> impl Iterator<Item = usize> {
        (0..self.width()).filter(|&i| self.columns[i].starts_with("cnt"))
    }
}

fn flushes_arith(opcode: usize, multiply: bool) -> Flushes {
    let [pc, fp, o_a, o_b, o_c, cnt_a, cnt_b, cnt_c, cnt_bc] = cols(
        ARITH_COLUMNS,
        ["pc", "fp", "o_a", "o_b", "o_c", "cnt_a", "cnt_b", "cnt_c", "cnt_bc"],
    );
    let va = cols(ARITH_COLUMNS, ["va_0", "va_1", "va_2"]);
    let vb = cols(ARITH_COLUMNS, ["vb_0", "vb_1", "vb_2"]);
    let mut flushes = Flushes::default();
    flushes.state_step(pc, fp);
    let operands = vec![
        col(o_a, 0),
        col(o_b, 0),
        col(o_c, 0),
        constant(E::ZERO),
        constant(E::ZERO),
    ];
    flushes.bytecode(pc, cnt_bc, opcode, operands);
    flushes.memory_cols(prod(fp, o_a, 0), cnt_a, &va);
    flushes.memory_cols(prod(fp, o_b, 0), cnt_b, &vb);
    // Each product lane's terms `va_j vb_k`, as (j, k): y^3 = y + 1.
    const TOWER_LANES: [&[(usize, usize)]; 3] = [
        &[(0, 0), (1, 2), (2, 1)],
        &[(0, 1), (1, 0), (1, 2), (2, 1), (2, 2)],
        &[(0, 2), (1, 1), (2, 0), (2, 2)],
    ];
    let result = if multiply {
        TOWER_LANES.map(|lane| Form::sum(lane.iter().map(|&(j, k)| prod(va[j], vb[k], 0))))
    } else {
        std::array::from_fn(|i| col(va[i], 0) + col(vb[i], 0))
    };
    flushes.memory(prod(fp, o_c, 0), cnt_c, &result);
    flushes
}

fn flushes_set() -> Flushes {
    let [pc, fp, o, cnt, cnt_bc] = cols(SET_COLUMNS, ["pc", "fp", "o", "cnt", "cnt_bc"]);
    let k = cols(SET_COLUMNS, ["k_0", "k_1", "k_2"]);
    let mut flushes = Flushes::default();
    flushes.state_step(pc, fp);
    let operands = vec![col(o, 0), col(k[0], 0), col(k[1], 0), col(k[2], 0), constant(E::ZERO)];
    flushes.bytecode(pc, cnt_bc, OP_SET, operands);
    flushes.memory_cols(prod(fp, o, 0), cnt, &k);
    flushes
}

fn flushes_deref() -> Flushes {
    let [pc, fp, o1, o2, o3, f_pc, f_fp, ptr] =
        cols(DEREF_COLUMNS, ["pc", "fp", "o1", "o2", "o3", "f_pc", "f_fp", "ptr"]);
    let [cnt_ptr, cnt_target, cnt_local, cnt_bc] =
        cols(DEREF_COLUMNS, ["cnt_ptr", "cnt_target", "cnt_local", "cnt_bc"]);
    let v3 = cols(DEREF_COLUMNS, ["v3_0", "v3_1", "v3_2"]);

    let gated = |lane: usize| [col(lane, 0), prod(f_pc, lane, 0), prod(f_fp, lane, 0)];

    // v2 = (1 + f_pc + f_fp)*v3 + f_pc*(g^2*pc) + f_fp*fp, lane-wise: only the low lane takes the two K-valued sources.
    let store = [
        Form::sum(gated(v3[0]).into_iter().chain([prod(f_pc, pc, 2), prod(f_fp, fp, 0)])),
        Form::sum(gated(v3[1])),
        Form::sum(gated(v3[2])),
    ];
    let mut flushes = Flushes::default();
    flushes.state_step(pc, fp);
    let operands = vec![col(o1, 0), col(o2, 0), col(o3, 0), col(f_pc, 0), col(f_fp, 0)];
    flushes.bytecode(pc, cnt_bc, OP_DEREF, operands);
    flushes.memory_cols(prod(fp, o1, 0), cnt_ptr, &[ptr]);
    flushes.memory(prod(ptr, o2, 0), cnt_target, &store);
    flushes.memory_cols(prod(fp, o3, 0), cnt_local, &v3);
    flushes
}

fn flushes_jump() -> Flushes {
    let [pc, fp, o_c, o_d, o_f, cond, dest, frame, b] = cols(
        JUMP_COLUMNS,
        ["pc", "fp", "o_c", "o_d", "o_f", "v_cond", "v_pc", "v_fp", "b"],
    );
    let [cnt_c, cnt_d, cnt_f, cnt_bc] = cols(JUMP_COLUMNS, ["cnt_c", "cnt_d", "cnt_f", "cnt_bc"]);
    let mut flushes = Flushes::default();
    // next_pc = b*dest + (b+1)*g*pc, next_fp = b*frame + (b+1)*fp, both derived.
    flushes.state_derived(
        pc,
        fp,
        prod(b, dest, 0) + prod(b, pc, 1) + col(pc, 1),
        prod(b, frame, 0) + prod(b, fp, 0) + col(fp, 0),
    );
    let operands = vec![
        col(o_c, 0),
        col(o_d, 0),
        col(o_f, 0),
        constant(E::ZERO),
        constant(E::ZERO),
    ];
    flushes.bytecode(pc, cnt_bc, OP_JUMP, operands);
    flushes.memory_cols(prod(fp, o_c, 0), cnt_c, &[cond]);
    flushes.memory_cols(prod(fp, o_d, 0), cnt_d, &[dest]);
    flushes.memory_cols(prod(fp, o_f, 0), cnt_f, &[frame]);
    flushes
}

fn jump_constraints(columns: &[E]) -> Vec<E> {
    let [condition, inverse, flag] = cols(JUMP_COLUMNS, ["v_cond", "w", "b"]).map(|index| columns[index]);
    vec![flag + condition * inverse, condition * (flag + E::ONE)]
}

/// The lanes each of a state's thirteen cells holds, `(lo, hi)`, `None` marking a limb that holds no lane: the rate in
/// the even layout or the odd one, then the capacity, lanes 17..25 two to a cell. The even layout is lanes 0..16 two to
/// a cell then lane 16 in a low limb, the odd one lane 0 in a high limb then lanes 1..17 two to a cell. A `KECCAK`
/// reads its message cells and its capacity cells as such a state's, and writes one under `state`.
pub const fn keccak_cell_lanes(odd: bool) -> [(Option<usize>, Option<usize>); KECCAK_STATE_CELLS] {
    let mut lanes = [(None, None); KECCAK_STATE_CELLS];
    let mut cell = 0;
    while cell < KECCAK_STATE_CELLS {
        lanes[cell] = match (odd, cell) {
            (false, 0..8) => (Some(2 * cell), Some(2 * cell + 1)),
            (false, 8) => (Some(16), None),
            (_, 0) => (None, Some(0)),
            _ => (Some(2 * cell - 1), Some(2 * cell)),
        };
        cell += 1;
    }
    lanes
}

/// The local column holding input bytes `[from, to)` under `val` from its byte `at`: the input lane if it is the whole
/// lane, else a value word; `None` for an empty run.
const fn value_column(from: usize, to: usize, at: usize) -> Option<usize> {
    if from >= to {
        None
    } else if from.is_multiple_of(8) && to == from + 8 && at == 0 {
        Some(KECCAK_IN + from / 8)
    } else {
        Some(KECCAK_INW + value_word(from, to, at))
    }
}

/// What limb `high` of message cell `cell` adds under `val` to the lane its layout puts there: the column of the lane's
/// value bytes (`VALUE_AT`), which cancel, so memory holds zero there. `val` is only on even rows.
pub const fn keccak_limb_terms(cell: usize, high: bool) -> Option<usize> {
    let (lo, hi) = keccak_cell_lanes(false)[cell];
    let Some(lane) = (if high { hi } else { lo }) else {
        return None;
    };
    let (start, end) = (VALUE_AT[0], VALUE_AT[1] + VALUE_BYTES);
    let from = if 8 * lane > start { 8 * lane } else { start };
    let to = if 8 * lane + 8 < end { 8 * lane + 8 } else { end };
    value_column(from, to, from % 8)
}

/// The columns cell `k` of the two value slots holds under `val`, its two limbs, a missing one zero: slot `x_s` (cells
/// `2s`, `2s + 1`) input bytes `VALUE_AT[s]..` at its bytes `0..VALUE_BYTES`, zero from there to byte 32.
pub fn keccak_slot_limbs(k: usize) -> [Option<usize>; 2] {
    let (at, end) = (VALUE_AT[k / 2] + 16 * (k % 2), VALUE_AT[k / 2] + VALUE_BYTES);
    std::array::from_fn(|j| {
        let from = at + 8 * j;
        value_column(from, if from + 8 < end { from + 8 } else { end }, 0)
    })
}

/// The cells a placed write at byte `o` writes: those holding its bytes `o..o + VALUE_BYTES`.
pub const fn placed_cells(o: usize) -> usize {
    (o + VALUE_BYTES).div_ceil(16)
}

/// Under the placed write `place = 2c`, the local columns whose sum is limb `k` of the cells written, value byte `j` at
/// their byte `2c + j`: the output's window over the limb, and its other bytes: below the value `fill_b` (a whole
/// limb) or `part_b`'s low bytes, past it `part_a` less its low bytes or `fill_a` (a whole limb).
pub fn keccak_place_limb(c: usize, k: usize) -> impl Iterator<Item = usize> {
    let o = 2 * c;
    let (from, to) = (8 * k, 8 * k + 8);
    let lo = |part: usize, bytes: usize| (bytes > 0).then(|| KECCAK_INW + IW_PART_LO + 3 * part + bytes / 2 - 1);
    let terms = if to <= o {
        [Some(KECCAK_FILL_B_COL), None, None, None]
    } else if from >= o + VALUE_BYTES {
        [Some(KECCAK_FILL_A_COL), None, None, None]
    } else {
        let below = o.saturating_sub(from);
        let past = to.saturating_sub(o + VALUE_BYTES);
        [
            Some(KECCAK_OUT + window_word(from as isize - o as isize)),
            lo(0, below),
            (past > 0).then_some(KECCAK_PART_A_COL),
            lo(1, 8 - past).filter(|_| past > 0),
        ]
    };
    terms.into_iter().flatten()
}

/// A cell limb holding lane `even` in the even layout and `odd` in the odd one, as `flag` selects: `a + flag·(a + b)`,
/// a missing lane being the column `missing`, or zero.
fn layout_limb(even: Option<usize>, odd: Option<usize>, flag: usize, missing: Option<usize>) -> Form {
    let (a, b) = (even.or(missing), odd.or(missing));
    if a == b {
        return a.map_or(constant(E::ZERO), |a| col(a, 0));
    }
    Form::sum(
        [
            a.map(|a| col(a, 0)),
            a.map(|a| prod(flag, a, 0)),
            b.map(|b| prod(flag, b, 0)),
        ]
        .into_iter()
        .flatten(),
    )
}

fn flushes_keccak() -> Flushes {
    let [pc, fp, flag_word, fill] = cols(KECCAK_HEAD, ["pc", "fp", "F", "fill"]);
    let o_m = cols(KECCAK_HEAD, ["o_m0", "o_m1", "o_m2", "o_m3"]);
    let [o_tail, o_b8, o_cap, o_out] = cols(KECCAK_HEAD, ["o_tail", "o_b8", "o_cap", "o_out"]);
    let o_x = cols(KECCAK_HEAD, ["o_x0", "o_x1"]);
    let flag = |k: usize| KECCAK_INW + k;
    let [in_odd, out_odd, val, state] = [
        KECCAK_FLAG_IN_ODD,
        KECCAK_FLAG_OUT_ODD,
        KECCAK_FLAG_VAL,
        KECCAK_FLAG_STATE,
    ]
    .map(flag);
    let place: [usize; 8] = std::array::from_fn(|c| flag(KECCAK_FLAG_PLACE + c));
    let input = |lane: usize| KECCAK_IN + lane;
    let out = |w: usize| KECCAK_OUT + w;
    let mut flushes = Flushes::default();
    flushes.state_step(pc, fp);
    let offsets = o_m
        .into_iter()
        .chain([o_tail, o_b8, o_cap, o_out])
        .chain(o_x)
        .map(|i| col(i, 0));
    flushes.bytecode(
        pc,
        KECCAK_CNT_BC,
        OP_KECCAK,
        offsets.chain([col(flag_word, 0)]).collect(),
    );
    let address = |cell: usize| match cell {
        0..4 => prod(fp, o_m[cell], 0),
        4..8 => prod(fp, o_tail, cell as u64 - 4),
        8 => prod(fp, o_b8, 0),
        _ => prod(fp, o_cap, (cell - KECCAK_READS) as u64),
    };
    // The cells read: the nine message cells, each holding its lanes in the layout `in_odd` names (a limb with no lane
    // `fill`) plus `keccak_limb_terms`, then the four capacity cells, then the two value slots' four cells.
    let (even, odd) = (keccak_cell_lanes(false), keccak_cell_lanes(true));
    for cell in 0..KECCAK_STATE_CELLS {
        let limb = |e: Option<usize>, o: Option<usize>, high: bool| {
            let lane = |lane: Option<usize>| lane.map(input);
            let terms = keccak_limb_terms(cell, high).map(|c| prod(val, c, 0));
            layout_limb(lane(e), lane(o), in_odd, Some(fill)) + Form::sum(terms)
        };
        let values = [
            limb(even[cell].0, odd[cell].0, false),
            limb(even[cell].1, odd[cell].1, true),
            constant(E::ZERO),
        ];
        flushes.memory(address(cell), KECCAK_CNT + cell, &values);
    }
    for k in 0..KECCAK_SLOT_CELLS {
        let [lo, hi] = keccak_slot_limbs(k).map(|c| c.map_or(constant(E::ZERO), |c| prod(val, c, 0)));
        let address = prod(fp, o_x[k / 2], (k % 2) as u64);
        flushes.memory(
            address,
            KECCAK_CNT + KECCAK_STATE_CELLS + k,
            &[lo, hi, constant(E::ZERO)],
        );
    }
    // The writes, in one mode: under `state` all thirteen cells and under `two` the first two, in the layout `out_odd`
    // names, a limb with no lane zero; under a placed write `place = 2c` the output's 20 bytes at byte 2c and the
    // cells' other bytes from the fills, limb `k` trading its default, output lane `k`, for `keccak_place_limb`'s
    // terms, which assume the even layout (`keccak_flags_are_valid` allows `out_odd` only with `state`). Cells 0 and 1
    // always, cell 2 under `state` or a three-cell placed write, the rest under `state`.
    let placed = |base: Form, k: usize| {
        let mut form = base;
        for (c, &f) in place.iter().enumerate().filter(|&(c, _)| k < 2 * placed_cells(2 * c)) {
            form = form + prod(f, out(k), 0);
            form = form + Form::sum(keccak_place_limb(c, k).map(|column| prod(f, column, 0)));
        }
        form
    };
    let three: Vec<usize> = std::iter::once(state)
        .chain((0..8).filter(|&c| placed_cells(2 * c) == 3).map(|c| place[c]))
        .collect();
    let base = KECCAK_CNT + KECCAK_READ_CELLS;
    for cell in 0..KECCAK_STATE_CELLS {
        let lane = |l: Option<usize>| l.map(out);
        let lo = layout_limb(lane(even[cell].0), lane(odd[cell].0), out_odd, None);
        let hi = layout_limb(lane(even[cell].1), lane(odd[cell].1), out_odd, None);
        let address = prod(fp, o_out, cell as u64);
        let (lo, hi) = (placed(lo, 2 * cell), placed(hi, 2 * cell + 1));
        match cell {
            0 | 1 => flushes.memory(address, base + cell, &[lo, hi, constant(E::ZERO)]),
            2 => flushes.memory_if_any(&three, address, base + cell, &[lo, hi, constant(E::ZERO)]),
            _ => flushes.memory_if_any(&[state], address, base + cell, &[lo, hi, constant(E::ZERO)]),
        }
    }
    flushes
}

pub const OP_XOR: usize = 0;
pub const OP_MUL: usize = 1;
pub const OP_SET: usize = 2;
pub const OP_DEREF: usize = 3;
pub const OP_JUMP: usize = 4;
pub const OP_KECCAK: usize = 5;
pub const N_TABLES: usize = 6;

#[rustfmt::skip]
const ARITH_COLUMNS: &[&str] = &["pc", "fp", "o_a", "o_b", "o_c", "va_0", "va_1", "va_2", "vb_0", "vb_1", "vb_2", "cnt_a", "cnt_b", "cnt_c", "cnt_bc"];
const SET_COLUMNS: &[&str] = &["pc", "fp", "o", "k_0", "k_1", "k_2", "cnt", "cnt_bc"];
#[rustfmt::skip]
const DEREF_COLUMNS: &[&str] = &["pc", "fp", "o1", "o2", "o3", "f_pc", "f_fp", "ptr", "v3_0", "v3_1", "v3_2", "cnt_ptr", "cnt_target", "cnt_local", "cnt_bc"];
#[rustfmt::skip]
const JUMP_COLUMNS: &[&str] = &["pc", "fp", "o_c", "o_d", "o_f", "v_cond", "v_pc", "v_fp", "cnt_c", "cnt_d", "cnt_f", "cnt_bc", "w", "b"];
// KECCAK's columns: these, then the input lanes `in_l` (q_keccak's slots), the output words (`keccak::output_words`),
// the input words (`keccak::input_words`: the flags, bits of `F`, then words of the input lanes, `part_b` and
// `part_a`), a read count `cnt_c` for each cell read (the nine message cells, the four capacity cells, the two value
// slots' four) then each written, and `cnt_bc`. Only the head and the counts are committed: an input lane is a slot of
// q_keccak, and the output and input words' claims go to the Keccak reduction. The first 14 head columns ride
// q_keccak's spare slots, `F`, `part_b` and `part_a` at `keccak::FLAG_SLOT`, `keccak::PART_B_SLOT` and
// `keccak::PART_A_SLOT`. A placed write's other bytes: `fill_b` and `part_b` below the value, `part_a` and `fill_a`
// past it (`keccak_place_limb`); `fill` is a read's limb with no lane.
#[rustfmt::skip]
const KECCAK_HEAD: &[&str] = &[
    "pc", "fp", "F", "part_b", "part_a", "o_m0", "o_m1", "o_m2", "o_m3", "o_tail", "o_b8", "o_cap", "o_out", "o_x0",
    "o_x1", "fill", "fill_b", "fill_a",
];
/// The message cells a `KECCAK` reads: a block's nine.
pub const KECCAK_READS: usize = 9;
/// The capacity cells a `KECCAK` reads, lanes 17..25 two to a cell.
pub const KECCAK_CAP_CELLS: usize = 4;
/// The cells a state takes in memory, which a `KECCAK` under `state` writes: its rate in a layout, then its capacity.
pub const KECCAK_STATE_CELLS: usize = KECCAK_READS + KECCAK_CAP_CELLS;
/// The cells of a `KECCAK`'s two value slots, two each.
pub const KECCAK_SLOT_CELLS: usize = 4;
/// The cells a `KECCAK` reads: a state's, then the value slots'.
pub const KECCAK_READ_CELLS: usize = KECCAK_STATE_CELLS + KECCAK_SLOT_CELLS;
/// `KECCAK`'s flags, bit `k` of its flag word `F`: the message cells' layout, the written state's, the value slots
/// read, then the write mode, exactly one: the state, its first two cells (`two`), or one of the eight placed writes,
/// `place = 2c` at `KECCAK_FLAG_PLACE + c`.
pub const KECCAK_FLAG_IN_ODD: usize = 0;
pub const KECCAK_FLAG_OUT_ODD: usize = 1;
/// Input bytes 42 to 62 and 62 to 82 are the values in the slots `o_x0` and `o_x1`.
pub const KECCAK_FLAG_VAL: usize = 2;
pub const KECCAK_FLAG_STATE: usize = 3;
pub const KECCAK_FLAG_TWO: usize = 4;
pub const KECCAK_FLAG_PLACE: usize = 5;
pub const KECCAK_FLAGS: usize = 13;
/// The columns of the flag word and of a placed write's partial fills.
pub const KECCAK_FLAG_COL: usize = col_index(KECCAK_HEAD, "F");
pub const KECCAK_PART_B_COL: usize = col_index(KECCAK_HEAD, "part_b");
pub const KECCAK_PART_A_COL: usize = col_index(KECCAK_HEAD, "part_a");
/// The columns of the read limb with no lane and of a placed write's whole limbs below and past its value.
pub const KECCAK_FILL_COL: usize = col_index(KECCAK_HEAD, "fill");
pub const KECCAK_FILL_B_COL: usize = col_index(KECCAK_HEAD, "fill_b");
pub const KECCAK_FILL_A_COL: usize = col_index(KECCAK_HEAD, "fill_a");
pub const KECCAK_IN: usize = KECCAK_HEAD.len();
pub const KECCAK_OUT: usize = KECCAK_IN + STATE_LANES;
pub const KECCAK_INW: usize = KECCAK_OUT + OUTPUT_WORDS;
pub const KECCAK_CNT: usize = KECCAK_INW + INPUT_WORDS;
/// Read counts: the cells read (the message cells, the capacity cells, the value slots'), then a state's cells written.
pub const KECCAK_COUNTS: usize = KECCAK_READ_CELLS + KECCAK_STATE_CELLS;
const KECCAK_CNT_BC: usize = KECCAK_CNT + KECCAK_COUNTS;

/// The local KECCAK column riding spare slot `k` ([`keccak_column`]): its committed columns in
/// local order, the head's then the read counts.
pub const fn spare_local(k: usize) -> usize {
    if k < KECCAK_IN { k } else { KECCAK_CNT + (k - KECCAK_IN) }
}

/// Slots of the run the committed states occupy, and the ones they leave over.
pub const QKECCAK_SLOTS: usize = STATE_LANES * (crate::hash::ROUNDS / KECCAK_DEPTH);
pub const QKECCAK_SPARE: usize = (1 << log2_ceil(QKECCAK_SLOTS as u64)) - QKECCAK_SLOTS;
// Every spare slot needs a committed column of the table to put in it, distinct from the others
// and neither an input lane nor a word. It holds at this depth, not at every divisor of 24.
const _: () = {
    let mut k = 0;
    while k < QKECCAK_SPARE {
        let local = spare_local(k);
        assert!(k == 0 || spare_local(k - 1) < local);
        assert!(local < KECCAK_IN || (local >= KECCAK_CNT && local < TABLE_WIDTHS[OP_KECCAK]));
        k += 1;
    }
};
// The input-word claim weighs `F`, `part_b` and `part_a` at `keccak::FLAG_SLOT`, `keccak::PART_B_SLOT` and
// `keccak::PART_A_SLOT`: each must be the spare slot its column rides.
const _: () = {
    use crate::keccak::{FLAG_SLOT, PART_A_SLOT, PART_B_SLOT};
    let pairs = [
        (FLAG_SLOT, KECCAK_FLAG_COL),
        (PART_B_SLOT, KECCAK_PART_B_COL),
        (PART_A_SLOT, KECCAK_PART_A_COL),
    ];
    let mut i = 0;
    while i < pairs.len() {
        let (slot, col) = pairs[i];
        assert!(slot >= QKECCAK_SLOTS && slot - QKECCAK_SLOTS < QKECCAK_SPARE);
        assert!(spare_local(slot - QKECCAK_SLOTS) == col);
        i += 1;
    }
};

/// The slot of `q_keccak` the global column `column` IS, if it is one: an input lane (slot = lane), or one of the
/// KECCAK table's own columns riding a slot past the committed states. The layers weigh none of those spare slots, and
/// the input-word claim weighs only the three holding `F`, `part_b` and `part_a` (`keccak::FLAG_SLOT`,
/// `keccak::PART_B_SLOT`, `keccak::PART_A_SLOT`), each exactly its column. So the stack carries those columns there
/// rather than a block of zeros and a block of its own.
pub fn qkeccak_slot(column: usize) -> Option<usize> {
    let local = column.checked_sub(GLOBAL_COLUMN_BASES[OP_KECCAK])?;
    if let Some(k) = (0..QKECCAK_SPARE).find(|&k| spare_local(k) == local) {
        return Some(QKECCAK_SLOTS + k);
    }
    (KECCAK_IN..KECCAK_OUT).contains(&local).then(|| local - KECCAK_IN)
}

/// A KECCAK column with no block of its own in the stack.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KeccakColumn {
    /// A column whose words are `q_keccak`'s slot `s`, so a claim on it is a claim on that slot: an input lane
    /// (slot = lane), or one of the columns riding the spare slots ([`qkeccak_slot`]).
    Slot(usize),
    /// A column with no words in the commitment: an output word or an input word, whose claims the Keccak reduction
    /// takes on.
    Virtual,
}

impl KeccakColumn {
    pub fn is_virtual(self) -> bool {
        self == Self::Virtual
    }
}

/// The global column `column` as a KECCAK column with no block of its own in the stack, if it is one: the columns
/// `stacked_blocks` leaves out.
pub fn keccak_column(column: usize) -> Option<KeccakColumn> {
    if let Some(slot) = qkeccak_slot(column) {
        return Some(KeccakColumn::Slot(slot));
    }
    let local = column.checked_sub(GLOBAL_COLUMN_BASES[OP_KECCAK])?;
    (KECCAK_OUT..KECCAK_CNT)
        .contains(&local)
        .then_some(KeccakColumn::Virtual)
}

fn keccak_columns() -> Vec<String> {
    let lanes = |prefix: &'static str| (0..STATE_LANES).map(move |lane| format!("{prefix}_{lane}"));
    let counts = (0..KECCAK_COUNTS).map(|cell| format!("cnt_{cell}"));
    let head = KECCAK_HEAD.iter().map(|name| name.to_string());
    head.chain(lanes("in"))
        .chain((0..OUTPUT_WORDS).map(|w| format!("out_{w}")))
        .chain((0..INPUT_WORDS).map(|v| format!("inw_{v}")))
        .chain(counts)
        .chain(["cnt_bc".to_string()])
        .collect()
}

pub fn tables() -> Vec<Table> {
    let table = |opcode, columns: Vec<String>, flushes, constraints| Table {
        opcode,
        padding: vec![E::ZERO; columns.len()],
        columns,
        flushes,
        constraints,
    };
    let named = |columns: &[&str]| columns.iter().map(|name| name.to_string()).collect();
    let mut keccak = table(OP_KECCAK, keccak_columns(), flushes_keccak(), |_| vec![]);
    // A padding row is zero, but for KECCAK's output words: a padding row permutes zeros.
    let mut output = [0; STATE_LANES];
    keccak_f(&mut output);
    for (padding, word) in keccak.padding[KECCAK_OUT..KECCAK_INW]
        .iter_mut()
        .zip(output_words(&output))
    {
        *padding = E::new(word, 0, 0);
    }
    vec![
        table(OP_XOR, named(ARITH_COLUMNS), flushes_arith(OP_XOR, false), |_| vec![]),
        table(OP_MUL, named(ARITH_COLUMNS), flushes_arith(OP_MUL, true), |_| vec![]),
        table(OP_SET, named(SET_COLUMNS), flushes_set(), |_| vec![]),
        table(OP_DEREF, named(DEREF_COLUMNS), flushes_deref(), |_| vec![]),
        table(OP_JUMP, named(JUMP_COLUMNS), flushes_jump(), jump_constraints),
        keccak,
    ]
}

pub const TABLE_WIDTHS: [usize; N_TABLES] = [
    ARITH_COLUMNS.len(),
    ARITH_COLUMNS.len(),
    SET_COLUMNS.len(),
    DEREF_COLUMNS.len(),
    JUMP_COLUMNS.len(),
    KECCAK_CNT_BC + 1,
];
pub const GLOBAL_COLUMN_BASES: [usize; N_TABLES] = {
    let mut bases = [NUM_GLOBAL_COLUMNS; N_TABLES];
    let mut table = 1;
    while table < N_TABLES {
        bases[table] = bases[table - 1] + TABLE_WIDTHS[table - 1];
        table += 1;
    }
    bases
};

/// Every column, the shared ones then each table's, at `GLOBAL_COLUMN_BASES`.
pub const N_COLUMNS: usize = GLOBAL_COLUMN_BASES[N_TABLES - 1] + TABLE_WIDTHS[N_TABLES - 1];

/// Each table's least log height: 0, but the Keccak reduction's block of steps for KECCAK.
pub const TABLE_LOG_FLOORS: [usize; N_TABLES] = [0, 0, 0, 0, 0, KECCAK_MIN_STEPS_LOG];

fn keccak_shape(table_log_heights: &[usize]) -> KeccakShape {
    KeccakShape {
        log_steps: table_log_heights[OP_KECCAK],
        depth: KECCAK_DEPTH,
    }
}

/// A table's height is the least power of two holding its rows, floored at its minimum.
pub fn table_log_heights(table_rows: &[u64]) -> Vec<usize> {
    table_rows
        .iter()
        .zip(TABLE_LOG_FLOORS)
        .map(|(&rows, floor)| log2_ceil(rows).max(floor))
        .collect()
}

fn table_bus_blocks(tables: &[Table], table_log_heights: &[usize], table_rows: &[u64]) -> [Vec<BusBlock>; 3] {
    let mut push = Vec::new();
    let mut pull = Vec::new();
    let mut count = Vec::new();
    for ((table, &height), &rows) in tables.iter().zip(table_log_heights).zip(table_rows) {
        let block = |coordinates: &Vec<Form>| BusBlock {
            log_rows: height,
            rows,
            coordinates: coordinates.clone(),
            owner: table.opcode,
        };
        push.extend(table.flushes.push.iter().map(block));
        pull.extend(table.flushes.pull.iter().map(block));
        count.extend(table.count_columns().map(|local| block(&vec![col(local, 0)])));
    }
    [push, pull, count]
}

/// Every column's log size, in global order: the framework's, q_keccak's, then each table's block.
fn column_kappas(tables: &[Table], log_memory: usize, log_bytecode: usize, table_log_heights: &[usize]) -> Vec<usize> {
    let keccak = keccak_shape(table_log_heights);
    let mut kappas = vec![
        log_memory,
        log_memory,
        log_memory,
        log_memory,
        log_bytecode,
        keccak.log_steps + keccak.slot_bits(),
    ];
    for table in tables {
        kappas.extend(vec![table_log_heights[table.opcode]; table.width()]);
    }
    kappas
}

/// The columns with a block of their own in the stack, out of `columns`. A column q_keccak carries gets none: it is
/// one of its slots, 2^height words, whether an input lane or a KECCAK column riding a spare slot (`qkeccak_slot`). An
/// output word and an input word are not committed at all, nothing ever opening them.
fn stacked_blocks(columns: usize) -> Vec<usize> {
    let base = GLOBAL_COLUMN_BASES[OP_KECCAK];
    let outputs = base + KECCAK_OUT..base + KECCAK_CNT;
    (0..columns)
        .filter(|column| qkeccak_slot(*column).is_none() && !outputs.contains(column))
        .collect()
}

/// The stack of columns of these log sizes, the memory columns in the pieces of a memory of `memory_cells` cells and
/// each table column in the runs of its table's `table_rows` ([`dyadic_runs`]): each stacked block's offset, by
/// `(column, piece)`, a column with no pieces being piece 0, its log size, floored at the PCS minimum, and the lanes
/// its commitment encodes.
fn stack(kappas: &[usize], memory_cells: u64, table_rows: &[u64]) -> (BTreeMap<(usize, usize), u64>, usize, usize) {
    let pieces = memory_pieces(memory_cells);
    let mut blocks = Vec::new();
    let mut block_kappas = Vec::new();
    for column in stacked_blocks(kappas.len()) {
        let column_pieces = match table_of(column) {
            _ if column < MEMORY_COLUMNS => pieces.clone(),
            Some(table) => dyadic_runs(table_rows[table], kappas[column]),
            None => vec![(0, kappas[column])],
        };
        for (piece, (_, variables)) in column_pieces.into_iter().enumerate() {
            blocks.push((column, piece));
            block_kappas.push(variables);
        }
    }
    let (block_offsets, total_log) = stack_offsets(&block_kappas);
    let stack_log = MIN_STACKED_LOG.max(total_log);
    let placed = block_kappas.iter().map(|&kappa| 1 << kappa).sum();
    (
        blocks.into_iter().zip(block_offsets).collect(),
        stack_log,
        committed_lanes(placed, stack_log),
    )
}

/// The level-0 lanes a commitment to the first `placed` words of a `2^stack_log`-word stack encodes: lane `l` holds
/// words `l 2^(stack_log - INITIAL_FOLDING_FACTOR)` on, and the lanes past the placed words are zero.
pub fn committed_lanes(placed: u64, stack_log: usize) -> usize {
    placed.div_ceil(1 << (stack_log - INITIAL_FOLDING_FACTOR)) as usize
}

/// Each column's place in the stack at the announced sizes, `None` for a column with no block of its own
/// ([`keccak_column`]), with the stack's log size and the lanes its commitment encodes: `build_layout`'s stack.
pub fn stacked_placements(
    log_memory: usize,
    log_bytecode: usize,
    table_log_heights: &[usize],
) -> (Vec<Option<Placement>>, usize, usize) {
    let full_tables: Vec<u64> = table_log_heights.iter().map(|&height| 1 << height).collect();
    let kappas = column_kappas(&tables(), log_memory, log_bytecode, table_log_heights);
    let (mut placements, memory, _, stack_log, lanes) = placements_in_pieces(&kappas, 1 << log_memory, &full_tables);
    for (column, placement) in placements[..MEMORY_COLUMNS].iter_mut().enumerate() {
        *placement = Some(memory[0].placement(column));
    }
    (placements, stack_log, lanes)
}

/// Each column's place in the stack, `None` for a memory column, committed in the pieces returned, for a table column
/// stacked as runs, its runs returned, and for a column with no block of its own ([`keccak_column`]), with the stack's
/// log size and the lanes its commitment encodes.
pub type JaggedPlacements = (
    Vec<Option<Placement>>,
    Vec<MemoryPiece>,
    Vec<Option<Vec<(u64, Placement)>>>,
    usize,
    usize,
);

/// [`JaggedPlacements`] for a memory of `memory_cells` cells and tables of `table_rows` rows.
pub fn jagged_placements(memory_cells: u64, log_bytecode: usize, table_rows: &[u64]) -> JaggedPlacements {
    let kappas = column_kappas(
        &tables(),
        log2_ceil(memory_cells),
        log_bytecode,
        &table_log_heights(table_rows),
    );
    placements_in_pieces(&kappas, memory_cells, table_rows)
}

fn placements_in_pieces(kappas: &[usize], memory_cells: u64, table_rows: &[u64]) -> JaggedPlacements {
    let (offsets, stack_log, lanes) = stack(kappas, memory_cells, table_rows);
    // A stacked table column is whole when its one run is all its rows; an empty table's columns have no runs.
    let mut runs: Vec<Option<Vec<(u64, Placement)>>> = vec![None; kappas.len()];
    for column in stacked_blocks(kappas.len()) {
        let Some(table) = table_of(column) else { continue };
        let column_runs = dyadic_runs(table_rows[table], kappas[column]);
        if column_runs != [(0, kappas[column])] {
            let blocks = (column_runs.into_iter().enumerate()).map(|(piece, (first, variables))| {
                (
                    first,
                    Placement {
                        variables,
                        index: offsets[&(column, piece)],
                    },
                )
            });
            runs[column] = Some(blocks.collect());
        }
    }
    let placements = (kappas.iter().enumerate())
        .map(|(column, &variables)| {
            let index = *offsets
                .get(&(column, 0))
                .filter(|_| column >= MEMORY_COLUMNS && runs[column].is_none())?;
            Some(Placement { variables, index })
        })
        .collect();
    let memory = (memory_pieces(memory_cells).into_iter().enumerate())
        .map(|(piece, (first, variables))| MemoryPiece {
            first,
            variables,
            index: std::array::from_fn(|column| offsets[&(column, piece)]),
        })
        .collect();
    (placements, memory, runs, stack_log, lanes)
}

/// Each column's log size as a source and an offset, for the recursion guest's in-circuit certification of the
/// stack's size: `Some((source, adj))` is `kappa = value(source) + adj`, where source 0 is the constant 0 (the
/// bytecode's count column takes `adj = log_bytecode`), source 1 is `log_memory`, and source `2 + t` is table `t`'s
/// log height. `None` marks a column with no block of its own ([`keccak_column`]). It evaluates to `column_kappas` on
/// the stacked columns (`column_kappa_sources_are_the_stack`).
pub fn column_kappa_sources(log_bytecode: usize) -> Vec<Option<(usize, usize)>> {
    let mut sources = vec![Some((0, 0)); N_COLUMNS];
    sources[MEMORY_0] = Some((1, 0));
    sources[MEMORY_1] = Some((1, 0));
    sources[MEMORY_2] = Some((1, 0));
    sources[MEMORY_FINAL_COUNTERS] = Some((1, 0));
    sources[BYTECODE_FINAL_COUNTERS] = Some((0, log_bytecode));
    // `q_keccak` is a slot of `2^log_steps` words for each of its slots, and the KECCAK table is `2^log_steps` rows.
    sources[QKECCAK] = Some((2 + OP_KECCAK, log2_ceil(QKECCAK_SLOTS as u64)));
    for table in 0..N_TABLES {
        let base = GLOBAL_COLUMN_BASES[table];
        sources[base..base + TABLE_WIDTHS[table]].fill(Some((2 + table, 0)));
    }
    for (column, source) in sources.iter_mut().enumerate() {
        if keccak_column(column).is_some() {
            *source = None;
        }
    }
    sources
}

/// The bus blocks' kappa sources, as [`column_kappa_sources`] numbers them, flattened in side order (push, pull,
/// count), the framework's blocks (state, memory, bytecode) then each table's: for the recursion guest's in-circuit pin
/// of every hinted block kappa.
pub fn block_kappa_sources(log_bytecode: usize) -> Vec<(usize, usize)> {
    let mut push = vec![(0, 0), (1, 0), (0, log_bytecode)];
    let mut pull = push.clone();
    let mut count = Vec::new();
    for table in tables() {
        let source = (2 + table.opcode, 0);
        push.extend(std::iter::repeat_n(source, table.flushes.push.len()));
        pull.extend(std::iter::repeat_n(source, table.flushes.pull.len()));
        count.extend(std::iter::repeat_n(source, table.count_columns().count()));
    }
    [push, pull, count].concat()
}

/// The stack of the smallest execution of a bytecode of `2^log_bytecode` instructions: the least memory, every table at
/// its floor. A recursion guest, whose children are proofs of its own bytecode, need open no smaller one.
pub fn min_execution_stacked_log(log_bytecode: usize) -> usize {
    stack(
        &column_kappas(&tables(), MIN_LOG_MEMORY, log_bytecode, &TABLE_LOG_FLOORS),
        1 << MIN_LOG_MEMORY,
        &TABLE_LOG_FLOORS.map(|floor| 1 << floor),
    )
    .1
}

pub fn build_layout<'a>(
    bytecode: &'a Bytecode,
    memory_cells: u64,
    table_rows: &[u64],
) -> Result<Layout<'a>, VerifierError> {
    let log_bytecode = log2_strict(bytecode.len() as u64)?;
    require(
        memory_cells_valid(memory_cells)
            && table_rows.iter().all(|&rows| rows <= 1 << MAX_TABLE_LOG)
            && (BUS_BITS..=MAX_LOG_BYTECODE + BUS_BITS).contains(&log_bytecode),
        VerifierError::AnnouncedTableSizes,
    )?;
    let log_bytecode = log_bytecode - BUS_BITS;
    let log_memory = log2_ceil(memory_cells);
    let table_log_heights = table_log_heights(table_rows);

    let tables = tables();
    let [push, pull, count] = table_bus_blocks(&tables, &table_log_heights, table_rows);

    let keccak = keccak_shape(&table_log_heights);
    let kappas = column_kappas(&tables, log_memory, log_bytecode, &table_log_heights);
    let (mut placements, memory, runs, stack_log, stack_lanes) =
        placements_in_pieces(&kappas, memory_cells, table_rows);
    let qkeccak = placements[QKECCAK].expect("q_keccak is stacked");
    for (column, placement) in placements.iter_mut().enumerate() {
        if let Some(slot) = qkeccak_slot(column) {
            *placement = Some(Placement {
                variables: kappas[column],
                index: qkeccak.index + ((slot as u64) << kappas[column]),
            });
        }
    }
    Ok(Layout {
        memory_cells,
        log_memory,
        memory,
        log_bytecode,
        bytecode,
        tables,
        push,
        pull,
        count,
        placements,
        runs,
        stack_log,
        stack_lanes,
        table_log_heights,
        keccak,
    })
}

#[cfg(test)]
#[path = "../tests/support/keccak_model.rs"]
mod keccak_model;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bus::{bus_block_sizes, framework_log_rows};
    use crate::field::K;

    #[test]
    fn column_kappa_sources_are_the_stack() {
        // The guest's sources evaluate to the stack's log sizes on the stacked columns, and to `None` on the others.
        // The placements tile the stack from 0, the stack is the least power of two holding them, at least the PCS
        // minimum, and its commitment the fewest lanes that hold them.
        //
        // Fixture state: every table at its floor (the smallest stack), a mixed run, and every size at its limit.
        let mixed = table_log_heights(&[1 << 20, 3, 40, 1 << 12, 700, 1 << 11]);
        let limits = table_log_heights(&[1 << MAX_TABLE_LOG; N_TABLES]);
        let shapes = [
            (MIN_LOG_MEMORY, 0, TABLE_LOG_FLOORS.to_vec()),
            (21, 9, mixed),
            (MAX_LOG_MEMORY, MAX_LOG_BYTECODE, limits),
        ];
        for (log_memory, log_bytecode, heights) in shapes {
            let values = [&[0, log_memory], &heights[..]].concat();
            let (placements, stack_log, lanes) = stacked_placements(log_memory, log_bytecode, &heights);
            let sources = column_kappa_sources(log_bytecode);
            assert_eq!(placements.len(), N_COLUMNS);
            assert_eq!(sources.len(), N_COLUMNS);
            for (column, (placement, source)) in placements.iter().zip(&sources).enumerate() {
                let kappa = source.map(|(source, adj)| values[source] + adj);
                assert_eq!(placement.map(|p| p.variables), kappa, "column {column}");
                assert_eq!(placement.is_none(), keccak_column(column).is_some(), "column {column}");
            }
            let mut stacked: Vec<Placement> = placements.into_iter().flatten().collect();
            stacked.sort_by_key(|p| p.index);
            let placed = stacked.iter().fold(0, |end, p| {
                assert_eq!(p.index, end, "the stacked columns tile from 0");
                end + (1 << p.variables)
            });
            assert_eq!(stack_log, MIN_STACKED_LOG.max(log2_ceil(placed)));
            assert_eq!(lanes, committed_lanes(placed, stack_log));
        }
    }

    #[test]
    fn memory_cells_is_the_least_valid_cover() {
        // The memory a prover announces is valid, covers the cells used, and no valid memory between them does.
        //
        // Fixture state: every use up to 2^15 cells, and uses around large pieces.
        let large = [
            (1 << 21) + (1 << 18) + 1,
            (1 << 22) - 1,
            (1 << 20) + 3 * (1 << 17) + 5,
            1 << 30,
        ];
        for used in (0..1u64 << 15).chain(large) {
            let cells = memory_cells(used);
            assert!(memory_cells_valid(cells) && cells >= used, "{used} cells used");
            let below = (used.max(1)..cells).rev().take(1 << 12);
            assert!(below.into_iter().all(|c| !memory_cells_valid(c)), "{used} cells used");
            let pieces = memory_pieces(cells);
            assert_eq!(pieces.iter().map(|&(_, k)| 1u64 << k).sum::<u64>(), cells);
            assert!(
                pieces.iter().all(|&(first, k)| first.is_multiple_of(1 << k)),
                "{used} cells used"
            );
        }
    }

    #[test]
    fn dyadic_runs_cover_the_rows_in_at_most_three_aligned_runs() {
        // A table's runs are at most three, each aligned to its size and at least `2^MIN_RUN_LOG` rows unless the
        // table is one run, laid end to end from row 0 inside the table's height, and cover its rows.
        //
        // Fixture state: every row count of tables up to 2^12 rows, and counts around large runs.
        let large = [(1 << 21) + (1 << 18) + 1, (1 << 22) - 1, 377_340, 169_772, 1 << 30];
        for rows in (0..=1u64 << 12).chain(large) {
            let log_height = log2_ceil(rows).max(TABLE_LOG_FLOORS[OP_KECCAK]);
            let runs = dyadic_runs(rows, log_height);
            assert!(runs.len() <= 3, "{rows} rows");
            let end = runs.iter().fold(0, |end, &(first, log)| {
                assert_eq!(first, end, "{rows} rows");
                assert!(first.is_multiple_of(1 << log), "{rows} rows");
                assert!(runs.len() == 1 || log >= MIN_RUN_LOG, "{rows} rows");
                end + (1 << log)
            });
            assert!(rows <= end && end <= 1 << log_height, "{rows} rows");
        }
    }

    #[test]
    fn committed_lanes_are_the_fewest_holding_the_placed_words() {
        // A commitment encodes whole lanes: too few leaves a placed word outside it, one more is a lane of zeros.
        //
        // Fixture state: a power-of-two total, one word over and one under it, a stack at the PCS minimum far from
        // full, and one word.
        let cases = [
            (1 << 21, 21),
            ((1 << 21) + 1, 22),
            ((1 << 21) - 1, 21),
            (12, MIN_STACKED_LOG),
            (1, MIN_STACKED_LOG),
        ];
        for (placed, stack_log) in cases {
            let lanes = committed_lanes(placed, stack_log);
            let lane = 1u64 << (stack_log - INITIAL_FOLDING_FACTOR);
            assert!((1..=1 << INITIAL_FOLDING_FACTOR).contains(&lanes), "{placed} words");
            assert!(
                lanes as u64 * lane >= placed && (lanes as u64 - 1) * lane < placed,
                "{placed} words"
            );
        }
    }

    #[test]
    fn block_kappa_sources_follow_the_bus_blocks() {
        // Each bus block's source evaluates to its log height: the framework's at the memory and bytecode sizes (the
        // boundary block is one row), each table's at its log height.
        //
        // Fixture state: memory 2^21, bytecode 2^9, and distinct table heights, so a block attributed to the wrong
        // table changes its value.
        let (log_memory, log_bytecode) = (21, 9);
        let table_rows = [1 << 20, 3, 40, 1 << 12, 700, 1 << 11];
        let heights = table_log_heights(&table_rows);
        let values = [&[0, log_memory], &heights[..]].concat();
        let framework = [0, log_memory, log_bytecode];
        let [push, pull, count] = table_bus_blocks(&tables(), &heights, &table_rows);
        let expected: Vec<usize> = [&push, &pull]
            .into_iter()
            .flat_map(|side| framework.into_iter().chain(side.iter().map(|block| block.log_rows)))
            .chain(count.iter().map(|block| block.log_rows))
            .collect();

        let sources = block_kappa_sources(log_bytecode);
        let actual: Vec<usize> = sources.iter().map(|&(source, adj)| values[source] + adj).collect();
        assert_eq!(actual, expected);
    }

    /// Block sizes only grow with the size limits, so the limits are the worst case for `stack_offsets`.
    #[test]
    fn stack_offsets_fit_at_size_limits() {
        let check = |caller: &str, sizes: Vec<usize>| {
            assert!(sizes.len() >= 2, "{caller} must pass at least two blocks");
            let mut total = 0u64;
            for exponent in sizes {
                assert!(
                    exponent < u64::BITS as usize,
                    "{caller} block exponent {exponent} exceeds the shift range"
                );
                total = total
                    .checked_add(1u64 << exponent)
                    .unwrap_or_else(|| panic!("{caller} block sizes exceed u64"));
            }
        };

        let tables = tables();
        let table_rows = [1u64 << MAX_TABLE_LOG; N_TABLES];
        let table_log_heights = table_log_heights(&table_rows);
        let kappas = column_kappas(&tables, MAX_LOG_MEMORY, MAX_LOG_BYTECODE, &table_log_heights);
        check(
            "layout",
            stacked_blocks(kappas.len())
                .into_iter()
                .map(|column| kappas[column])
                .collect(),
        );

        let framework_log_rows = framework_log_rows(MAX_LOG_MEMORY, MAX_LOG_BYTECODE);
        let [push, pull, count] = table_bus_blocks(&tables, &table_log_heights, &table_rows);
        check("bus push", bus_block_sizes(&framework_log_rows, &push));
        check("bus pull", bus_block_sizes(&framework_log_rows, &pull));
        check("bus count", bus_block_sizes(&[], &count));
    }

    // The KECCAK table's flushes on rows built from the row model (`keccak_model`) independently of `flushes_keccak`:
    // the expected accesses, and that the reads pin every input bit.
    use super::keccak_model::{Flags, Rng, cell_lanes, le, message_limb, placed_cells, slot_cells, writes};

    /// Every valid flag word, of the `2^13`.
    fn valid_words() -> Vec<u64> {
        (0..1u64 << KECCAK_FLAGS)
            .filter(|&w| crate::keccak_flags_are_valid(w))
            .collect()
    }

    /// `keccak_flags_are_valid` is the description's rule on every word below `2^16`, and on words with a high bit.
    #[test]
    fn keccak_flag_validity_is_the_models() {
        let high = [1u64 << 20, 1 << 40, 1 << 63];
        for word in (0..1u64 << 16).chain(high.iter().flat_map(|&h| [h, h | 1, h | 1 << KECCAK_FLAG_VAL])) {
            assert_eq!(
                crate::keccak_flags_are_valid(word),
                Flags::valid(word),
                "word {word:#x}"
            );
        }
    }

    /// A KECCAK row as the description has it, and what it reads and writes.
    struct Row {
        cols: Vec<E>,
        /// The memory accesses, `(address, value)`.
        accesses: Vec<(E, [E; 3])>,
    }

    fn head(name: &str) -> usize {
        col_index(KECCAK_HEAD, name)
    }

    /// The input lanes and the input words of a row of flag word `word`.
    fn set_input(cols: &mut [E], a: &[u64; 25], word: u64, parts: [u64; 2]) {
        for (l, &lane) in a.iter().enumerate() {
            cols[KECCAK_IN + l] = E::from(K(lane));
        }
        for (v, x) in crate::keccak::input_words(a, word, parts[0], parts[1])
            .into_iter()
            .enumerate()
        {
            cols[KECCAK_INW + v] = E::from(K(x));
        }
    }

    /// A random row of flag word `word`, every count `g^7`.
    fn row(rng: &mut Rng, word: u64, columns: &[String]) -> Row {
        let fl = Flags::of(word);
        let a: [u64; 25] = std::array::from_fn(|_| rng.next());
        let fill = rng.next();
        // A placed write's other bytes: whole limbs below and past the value, and partial ones.
        let [fill_b, fill_a, part_b, part_a] = std::array::from_fn(|_| if fl.place.is_some() { rng.next() } else { 0 });
        let fp = 1000;
        let addr = |offset: u64| gpow(fp + offset);
        let mut cols = vec![E::ZERO; columns.len()];
        for (name, v) in [("pc", gpow(5)), ("fp", gpow(fp)), ("F", E::from(K(word)))] {
            cols[head(name)] = v;
        }
        let named = [
            ("part_b", part_b),
            ("part_a", part_a),
            ("fill_b", fill_b),
            ("fill_a", fill_a),
            ("fill", fill),
        ];
        for (name, v) in named {
            cols[head(name)] = E::from(K(v));
        }
        for c in 0..4 {
            cols[head(&format!("o_m{c}"))] = gpow(10 + c as u64);
        }
        let operands = [
            ("o_tail", 20),
            ("o_b8", 30),
            ("o_cap", 40),
            ("o_out", 50),
            ("o_x0", 60),
            ("o_x1", 70),
        ];
        for (name, offset) in operands {
            cols[head(name)] = gpow(offset);
        }
        set_input(&mut cols, &a, word, [part_b, part_a]);
        let mut h = a;
        crate::hash::keccak_f(&mut h);
        for (w, x) in crate::keccak::output_words(&h).into_iter().enumerate() {
            cols[KECCAK_OUT + w] = E::from(K(x));
        }
        for (i, name) in columns.iter().enumerate() {
            if name.starts_with("cnt") {
                cols[i] = gpow(7);
            }
        }

        let cell = |[lo, hi]: [u64; 2]| [E::from(K(lo)), E::from(K(hi)), E::ZERO];
        let mut accesses = Vec::new();
        let cell_addr = |c: usize| match c {
            0..4 => addr(10 + c as u64),
            4..8 => addr(20 + c as u64 - 4),
            _ => addr(30),
        };
        for c in 0..KECCAK_READS {
            let limb = |lane| message_limb(fl, &a, lane, fill);
            let (lo, hi) = cell_lanes(fl.odd, c);
            accesses.push((cell_addr(c), cell([limb(lo), limb(hi)])));
        }
        for k in 0..4 {
            accesses.push((addr(40 + k as u64), cell([a[17 + 2 * k], a[18 + 2 * k]])));
        }
        for (k, value) in slot_cells(fl, &a).into_iter().enumerate() {
            accesses.push((addr(60 + 10 * (k as u64 / 2) + k as u64 % 2), cell(value)));
        }
        // A placed write's limbs wholly below its value are `fill_b`, wholly past it `fill_a`; a limb it covers in part
        // has `part_b`'s bytes below it and `part_a`'s past it, at their own byte positions.
        let prior = fl.place.map_or([0; 6], |o| {
            let (pb, pa) = (part_b.to_le_bytes(), part_a.to_le_bytes());
            std::array::from_fn(|k| {
                let (from, to) = (8 * k, 8 * k + 8);
                if k >= 2 * placed_cells(o) {
                    0
                } else if to <= o {
                    fill_b
                } else if from >= o + 20 {
                    fill_a
                } else {
                    let mut bytes = [0u8; 8];
                    for (j, byte) in bytes.iter_mut().enumerate() {
                        if from + j < o {
                            *byte = pb[j];
                        } else if from + j >= o + 20 {
                            *byte = pa[j];
                        }
                    }
                    le(&bytes)
                }
            })
        });
        for (k, v) in writes(fl, &h, prior) {
            accesses.push((addr(50 + k), cell(v)));
        }
        Row { cols, accesses }
    }

    /// The memory accesses a row's flushes make: the pairs whose push and pull differ, a cancelled one's being equal.
    fn accesses(t: &Table, cols: &[E]) -> Vec<(E, [E; 3])> {
        let eval = |forms: &[Form]| forms.iter().map(|f| f.evaluate(cols)).collect::<Vec<E>>();
        let pairs = t
            .flushes
            .push
            .iter()
            .zip(&t.flushes.pull)
            .map(|(p, q)| (eval(p), eval(q)));
        pairs
            .filter(|(p, q)| p[0] == SEP_MEM && p != q)
            .map(|(p, _)| (p[1], [p[3], p[4], p[5]]))
            .collect()
    }

    /// On rows of every valid flag word, the KECCAK table makes exactly the description's memory accesses.
    #[test]
    fn keccak_rows_make_the_models_accesses() {
        let t = &tables()[OP_KECCAK];
        let mut rng = Rng(0xdead_beef_1234_5678);
        let key = |x: &(E, [E; 3])| (x.0.c0, x.0.c1, x.0.c2);
        for word in valid_words() {
            for _ in 0..4 {
                let mut row = row(&mut rng, word, &t.columns);
                let mut got = accesses(t, &row.cols);
                got.sort_by_key(key);
                row.accesses.sort_by_key(key);
                assert_eq!(got, row.accesses, "word {word:#x} {:?}", Flags::of(word));
            }
        }
    }

    /// A slow check: in every configuration of a row's reads, the reads pin every input bit: the bit flips' effects on
    /// the cells read are linearly independent, so no input is the execution's to choose.
    #[test]
    fn keccak_reads_pin_every_input_bit() {
        let t = &tables()[OP_KECCAK];
        let mut words = valid_words();
        // The written cells' flags change no read.
        let writes =
            1u64 << KECCAK_FLAG_OUT_ODD | 1 << KECCAK_FLAG_STATE | 1 << KECCAK_FLAG_TWO | 0xff << KECCAK_FLAG_PLACE;
        words.sort_by_key(|w| w & !writes);
        words.dedup_by_key(|w| *w & !writes);
        let mut rng = Rng(0x0bad_cafe_f00d_1234);
        for word in words {
            let row = row(&mut rng, word, &t.columns);
            let parts = [row.cols[head("part_b")].c0, row.cols[head("part_a")].c0];
            let a: [u64; 25] = std::array::from_fn(|l| row.cols[KECCAK_IN + l].c0);
            // The cells read: the thirteen and the value slots' four.
            let reads = |cols: &[E]| -> Vec<u64> {
                let eval = |forms: &[Form]| forms.iter().map(|f| f.evaluate(cols)).collect::<Vec<E>>();
                let pairs = t.flushes.push.iter().zip(&t.flushes.pull).map(|(p, _)| eval(p));
                let memory = pairs.filter(|p| p[0] == SEP_MEM).take(KECCAK_READ_CELLS);
                memory
                    .flat_map(|p| [p[3], p[4]])
                    .flat_map(|e| [e.c0, e.c1, e.c2])
                    .collect()
            };
            let base = reads(&row.cols);
            let mut cols = row.cols.clone();
            // A row-reduced basis of the bit flips' effects, `(pivot, vector)`.
            let mut basis: Vec<(usize, Vec<u64>)> = Vec::new();
            for l in 0..25 {
                for b in 0..64 {
                    let mut flipped = a;
                    flipped[l] ^= 1 << b;
                    set_input(&mut cols, &flipped, word, parts);
                    let mut v: Vec<u64> = reads(&cols).iter().zip(&base).map(|(x, y)| x ^ y).collect();
                    let has = |v: &[u64], bit: usize| v[bit / 64] >> (bit % 64) & 1 == 1;
                    for (pivot, row) in &basis {
                        if has(&v, *pivot) {
                            v.iter_mut().zip(row).for_each(|(x, y)| *x ^= y);
                        }
                    }
                    let i = v.iter().position(|&x| x != 0);
                    assert!(i.is_some(), "word {word:#x}: input bit {b} of lane {l} is free");
                    let i = i.unwrap();
                    let pivot = 64 * i + v[i].trailing_zeros() as usize;
                    for (_, row) in &mut basis {
                        if has(row, pivot) {
                            row.iter_mut().zip(&v).for_each(|(x, y)| *x ^= y);
                        }
                    }
                    basis.push((pivot, v));
                }
            }
        }
    }
}

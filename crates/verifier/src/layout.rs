//! The instruction tables, their bus flushes, and where every committed column sits in the stack.

use crate::bytecode::Bytecode;
use crate::field::E;
use crate::hash::{STATE_LANES, keccak_f};
use crate::keccak::{
    INPUT_WORDS, IW_BSW_3, IW_BSW_4, IW_FILL_LO, IW_IMM, IW_LO16_7, IW_LO32_9, KeccakShape, OUTPUT_WORDS, output_words,
    window_word,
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
/// follows needs no length field of its own. Nothing derives it from the constants below: any change
/// to the constraint system bumps it by hand. Mirrored in `formal/Statement/Verifier/Lib.lean`.
pub const TAG: &[u8] = b"leanvm-v1";

// The columns no instruction table owns. They come first in the global column numbering, the tables after.
pub const NUM_GLOBAL_COLUMNS: usize = 5;
pub const MEMORY_0: usize = 0;
pub const MEMORY_1: usize = 1;
pub const MEMORY_FINAL_COUNTERS: usize = 2;
pub const BYTECODE_FINAL_COUNTERS: usize = 3;
pub const QKECCAK: usize = 4;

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
/// The largest bytecode, as a log of its instructions.
pub const MAX_LOG_BYTECODE: usize = 30;
/// The PCS's least stack, as a log.
pub const MIN_STACKED_LOG: usize = 16;
pub const MAX_STACKED_LOG: usize = 30;

pub struct Layout<'a> {
    pub log_memory: usize,
    pub log_bytecode: usize,
    pub bytecode: &'a Bytecode,
    pub tables: Vec<Table>,
    pub push: Vec<BusBlock>,
    pub pull: Vec<BusBlock>,
    pub count: Vec<BusBlock>,
    /// Where each column sits, `None` for a column nothing commits: the `KECCAK` output and input words.
    pub placements: Vec<Option<Placement>>,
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
pub const SEP_BYTECODE: E = E::new(4, 0);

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

    fn memory(&mut self, address: Form, count: usize, values: &[Form; 2]) {
        self.counted(&[constant(SEP_MEM), address], col(count, 1), count, values);
    }

    /// `memory` when one of the columns `flags`, at most one of which is 1, is: the push's counter is
    /// `count·(1 + flag·(g + 1))`, `g·count`, an access, or `count`, which cancels the pull and touches no cell.
    fn memory_if_any(&mut self, flags: &[usize], address: Form, count: usize, values: &[Form; 2]) {
        let toggles = flags
            .iter()
            .flat_map(|&flag| [prod(flag, count, 1), prod(flag, count, 0)]);
        let counter = Form::sum(std::iter::once(col(count, 0)).chain(toggles));
        self.counted(&[constant(SEP_MEM), address], counter, count, values);
    }

    /// The cell's limbs are the named columns, a missing high one zero.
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
    let va = cols(ARITH_COLUMNS, ["va_0", "va_1"]);
    let vb = cols(ARITH_COLUMNS, ["vb_0", "vb_1"]);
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
    // Each product lane's terms `g^e va_j vb_k`, as (j, k, e): y^2 = x y + 1, and x = g.
    const TOWER_LANES: [&[(usize, usize, u64)]; 2] = [&[(0, 0, 0), (1, 1, 0)], &[(0, 1, 0), (1, 0, 0), (1, 1, 1)]];
    let result = if multiply {
        TOWER_LANES.map(|lane| Form::sum(lane.iter().map(|&(j, k, e)| prod(va[j], vb[k], e))))
    } else {
        std::array::from_fn(|i| col(va[i], 0) + col(vb[i], 0))
    };
    flushes.memory(prod(fp, o_c, 0), cnt_c, &result);
    flushes
}

fn flushes_set() -> Flushes {
    let [pc, fp, o, cnt, cnt_bc] = cols(SET_COLUMNS, ["pc", "fp", "o", "cnt", "cnt_bc"]);
    let k = cols(SET_COLUMNS, ["k_0", "k_1"]);
    let mut flushes = Flushes::default();
    flushes.state_step(pc, fp);
    let operands = vec![
        col(o, 0),
        col(k[0], 0),
        col(k[1], 0),
        constant(E::ZERO),
        constant(E::ZERO),
    ];
    flushes.bytecode(pc, cnt_bc, OP_SET, operands);
    flushes.memory_cols(prod(fp, o, 0), cnt, &k);
    flushes
}

fn flushes_deref() -> Flushes {
    let [pc, fp, o1, o2, o3, f_pc, f_fp, ptr] =
        cols(DEREF_COLUMNS, ["pc", "fp", "o1", "o2", "o3", "f_pc", "f_fp", "ptr"]);
    let [cnt_ptr, cnt_target, cnt_local, cnt_bc] =
        cols(DEREF_COLUMNS, ["cnt_ptr", "cnt_target", "cnt_local", "cnt_bc"]);
    let v3 = cols(DEREF_COLUMNS, ["v3_0", "v3_1"]);

    let gated = |lane: usize| [col(lane, 0), prod(f_pc, lane, 0), prod(f_fp, lane, 0)];

    // v2 = (1 + f_pc + f_fp)*v3 + f_pc*(g^2*pc) + f_fp*fp, lane-wise: only the low lane takes the two K-valued sources.
    let store = [
        Form::sum(gated(v3[0]).into_iter().chain([prod(f_pc, pc, 2), prod(f_fp, fp, 0)])),
        Form::sum(gated(v3[1])),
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
/// reads its message cells and its capacity cells as such a state's, and writes one under `out_all`.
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

/// The split points of an odd row, byte `p` of the input, one flag each (`KECCAK_FLAG_SPLIT + k`): the message cell
/// whose low limb holds byte `p`, and the input word of that limb's bytes below `p`.
pub const KECCAK_SPLITS: [(usize, usize, usize); 2] = [(58, 4, IW_LO16_7), (76, 5, IW_LO32_9)];

/// What limb `high` of message cell `cell` adds to the lane its layout puts there, as terms `(flag, column, e)` over
/// local columns, each `g^e·flag·column`, or `g^e·column` with no flag: under a split the cell's bytes below the
/// split point are the low part's (their lane bits cancel), under `be` the address cell's lanes read byte-reversed, and
/// the immediate is added to cell 2's high limb.
pub fn keccak_limb_terms(cell: usize, high: bool) -> Vec<(Option<usize>, Option<usize>, u64)> {
    let iw = |v: usize| Some(KECCAK_INW + v);
    let input = |lane: usize| Some(KECCAK_IN + lane);
    let be = iw(KECCAK_FLAG_BE);
    let mut terms: Vec<_> = KECCAK_SPLITS
        .iter()
        .enumerate()
        .filter(|&(_, &(_, c, _))| c == cell && !high)
        .map(|(k, &(_, _, low))| (iw(KECCAK_FLAG_SPLIT + k), iw(low), 0))
        .collect();
    match (cell, high) {
        (2, false) => terms.extend([(be, input(3), 0), (be, iw(IW_BSW_3), 0)]),
        (2, true) => terms.extend([(be, input(4), 0), (be, iw(IW_BSW_4), 0), (None, iw(IW_IMM), 0)]),
        _ => {}
    }
    terms
}

/// The low limb of the cell `o_lo` reads, as `keccak_limb_terms`' terms: the split cell's bytes below the split point,
/// zero with no split. Its high limb is zero.
pub fn keccak_lo_terms() -> Vec<(Option<usize>, Option<usize>, u64)> {
    let iw = |v: usize| Some(KECCAK_INW + v);
    (KECCAK_SPLITS.iter().enumerate())
        .map(|(k, &(_, _, low))| (iw(KECCAK_FLAG_SPLIT + k), iw(low), 0))
        .collect()
}

/// Under the placed write `place = 2c`, the local columns whose sum is limb `k` of the two cells written: the output's
/// windows, `fill0`, and `fill1` and the input words holding its low bytes.
pub fn keccak_place_limb(c: usize, k: usize) -> Vec<usize> {
    let lo = |b: usize| {
        if b == 0 {
            vec![]
        } else {
            vec![KECCAK_INW + IW_FILL_LO + b / 2 - 1]
        }
    };
    let hi = |b: usize| {
        if b == 8 {
            vec![]
        } else {
            [vec![KECCAK_FILL1_COL], lo(b)].concat()
        }
    };
    let w = |s: isize| KECCAK_OUT + window_word(s);
    let o = 2 * (c % 4);
    let limbs = [
        [vec![w(-(o as isize))], lo(o)].concat(),
        vec![w(8 - o as isize)],
        [vec![w(16 - o as isize)], hi(o + 2)].concat(),
        vec![KECCAK_FILL0_COL],
    ];
    match (c < 4, k) {
        (true, _) => limbs[k].clone(),
        (false, 0) => vec![KECCAK_FILL0_COL],
        (false, _) => limbs[k - 1].clone(),
    }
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
    let o_m = cols(KECCAK_HEAD, ["o_m0", "o_m1", "o_m2", "o_m3", "o_m4", "o_m5"]);
    let [o_run, o_b8, o_cap, o_out, o_lo] = cols(KECCAK_HEAD, ["o_run", "o_b8", "o_cap", "o_out", "o_lo"]);
    let flag = |k: usize| KECCAK_INW + k;
    let [in_odd, out_odd, out_two, out_all] = [
        KECCAK_FLAG_IN_ODD,
        KECCAK_FLAG_OUT_ODD,
        KECCAK_FLAG_OUT_TWO,
        KECCAK_FLAG_OUT_ALL,
    ]
    .map(flag);
    let place: [usize; 8] = std::array::from_fn(|c| flag(KECCAK_FLAG_PLACE + c));
    let input = |lane: usize| KECCAK_IN + lane;
    let out = |w: usize| KECCAK_OUT + w;
    let mut flushes = Flushes::default();
    flushes.state_step(pc, fp);
    let offsets = o_m
        .into_iter()
        .chain([o_run, o_b8, o_cap, o_out, o_lo])
        .map(|i| col(i, 0));
    flushes.bytecode(
        pc,
        KECCAK_CNT_BC,
        OP_KECCAK,
        offsets.chain([col(flag_word, 0)]).collect(),
    );
    let address = |cell: usize| match cell {
        0..6 => prod(fp, o_m[cell], 0),
        6..8 => prod(fp, o_run, cell as u64 - 6),
        8 => prod(fp, o_b8, 0),
        _ => prod(fp, o_cap, (cell - KECCAK_READS) as u64),
    };
    let terms = |terms: Vec<(Option<usize>, Option<usize>, u64)>| {
        Form::sum(terms.into_iter().map(|(flag, column, k)| match (flag, column) {
            (Some(flag), Some(column)) => prod(flag, column, k),
            (Some(only), None) | (None, Some(only)) => col(only, k),
            (None, None) => constant(gpow(k)),
        }))
    };
    // The cells read: the nine message cells, each holding its lanes in the layout `in_odd` names (a limb with no lane
    // `fill`) plus `keccak_limb_terms`, then the four capacity cells, then the split cell's low part at `o_lo`.
    let (even, odd) = (keccak_cell_lanes(false), keccak_cell_lanes(true));
    for cell in 0..KECCAK_STATE_CELLS {
        let limb = |e: Option<usize>, o: Option<usize>, high: bool| {
            let lane = |lane: Option<usize>| lane.map(input);
            layout_limb(lane(e), lane(o), in_odd, Some(fill)) + terms(keccak_limb_terms(cell, high))
        };
        let values = [
            limb(even[cell].0, odd[cell].0, false),
            limb(even[cell].1, odd[cell].1, true),
        ];
        flushes.memory(address(cell), KECCAK_CNT + cell, &values);
    }
    flushes.memory(
        prod(fp, o_lo, 0),
        KECCAK_CNT + KECCAK_STATE_CELLS,
        &[terms(keccak_lo_terms()), constant(E::ZERO)],
    );
    // The writes: the output state's cells in the layout `out_odd` names, a limb with no lane zero: cell 0 always, cell
    // 1 under `out_two` or `out_all`, the rest under `out_all`. A placed write `place = 2c`, a two-cell write in the
    // even layout, writes the output's 18 bytes at byte 2c and the cells' other bytes, `fill0` and `fill1`'s: limb `k`
    // leaves its default, output lane `k`, for `keccak_place_limb`'s.
    let placed = |base: Form, k: usize| {
        let mut form = base;
        for (c, &f) in place.iter().enumerate() {
            form = form + prod(f, out(k), 0);
            form = form + Form::sum(keccak_place_limb(c, k).into_iter().map(|column| prod(f, column, 0)));
        }
        form
    };
    let base = KECCAK_CNT + KECCAK_STATE_CELLS + 1;
    for cell in 0..KECCAK_STATE_CELLS {
        let lane = |l: Option<usize>| l.map(out);
        let lo = layout_limb(lane(even[cell].0), lane(odd[cell].0), out_odd, None);
        let hi = layout_limb(lane(even[cell].1), lane(odd[cell].1), out_odd, None);
        let address = prod(fp, o_out, cell as u64);
        match cell {
            0 => flushes.memory(address, base + cell, &[placed(lo, 0), placed(hi, 1)]),
            1 => flushes.memory_if_any(
                &[out_two, out_all],
                address,
                base + cell,
                &[placed(lo, 2), placed(hi, 3)],
            ),
            _ => flushes.memory_if_any(&[out_all], address, base + cell, &[lo, hi]),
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
const ARITH_COLUMNS: &[&str] = &["pc", "fp", "o_a", "o_b", "o_c", "va_0", "va_1", "vb_0", "vb_1", "cnt_a", "cnt_b", "cnt_c", "cnt_bc"];
const SET_COLUMNS: &[&str] = &["pc", "fp", "o", "k_0", "k_1", "cnt", "cnt_bc"];
#[rustfmt::skip]
const DEREF_COLUMNS: &[&str] = &["pc", "fp", "o1", "o2", "o3", "f_pc", "f_fp", "ptr", "v3_0", "v3_1", "cnt_ptr", "cnt_target", "cnt_local", "cnt_bc"];
#[rustfmt::skip]
const JUMP_COLUMNS: &[&str] = &["pc", "fp", "o_c", "o_d", "o_f", "v_cond", "v_pc", "v_fp", "cnt_c", "cnt_d", "cnt_f", "cnt_bc", "w", "b"];
// KECCAK's columns: these, then the input lanes `in_l` (q_keccak's slots), the output words (`keccak::output_words`),
// the input words (`keccak::input_words`: the flags, bits of `F`, then words of the input lanes and `fill1`), a
// read count `cnt_c` for each cell read (the nine message cells, the four capacity cells, the low part) then each
// written, and `cnt_bc`. Only the head and the counts are committed: an input lane is a slot of q_keccak, and the output
// and input words' claims go to the Keccak reduction. The first 14 head columns ride q_keccak's spare slots, `F` and
// `fill1` at `keccak::FLAG_SLOT` and `keccak::FILL_SLOT`.
#[rustfmt::skip]
const KECCAK_HEAD: &[&str] = &[
    "pc", "fp", "F", "fill1", "o_m0", "o_m1", "o_m2", "o_m3", "o_m4", "o_m5", "o_run", "o_b8", "o_cap", "o_out", "o_lo",
    "fill", "fill0",
];
/// The message cells a `KECCAK` reads: a block's nine.
pub const KECCAK_READS: usize = 9;
/// The capacity cells a `KECCAK` reads, lanes 17..25 two to a cell.
pub const KECCAK_CAP_CELLS: usize = 4;
/// The cells a state takes in memory, which a `KECCAK` under `out_all` writes: its rate in a layout, then its capacity.
pub const KECCAK_STATE_CELLS: usize = KECCAK_READS + KECCAK_CAP_CELLS;
/// The rate lanes, 0 to 16: a message block's.
pub const RATE_LANES: usize = crate::hash::RATE / 8;
/// `KECCAK`'s flags, bit `k` of its flag word `F`: the message cells' layout, the written state's, its cells 0 and 1
/// written, all thirteen written.
pub const KECCAK_FLAG_IN_ODD: usize = 0;
pub const KECCAK_FLAG_OUT_ODD: usize = 1;
pub const KECCAK_FLAG_OUT_TWO: usize = 2;
pub const KECCAK_FLAG_OUT_ALL: usize = 3;
/// The address cell, odd cell 2, read with each limb byte-reversed.
pub const KECCAK_FLAG_BE: usize = 4;
/// The eight placed writes, `place = 2c` at `KECCAK_FLAG_PLACE + c`.
pub const KECCAK_FLAG_PLACE: usize = 5;
/// The two splits, `KECCAK_SPLITS[k]` at `KECCAK_FLAG_SPLIT + k`.
pub const KECCAK_FLAG_SPLIT: usize = 13;
pub const KECCAK_FLAGS: usize = 15;
/// The immediate, an integer below `2^40`: the flag word's bits from this one on, added to cell 2's high limb.
pub const KECCAK_IMM_SHIFT: usize = 24;
/// The columns of the flag word and of `fill1`.
pub const KECCAK_FLAG_COL: usize = col_index(KECCAK_HEAD, "F");
pub const KECCAK_FILL1_COL: usize = col_index(KECCAK_HEAD, "fill1");
/// The columns of the read limb with no lane and of a placed write's untouched limb.
pub const KECCAK_FILL_COL: usize = col_index(KECCAK_HEAD, "fill");
pub const KECCAK_FILL0_COL: usize = col_index(KECCAK_HEAD, "fill0");
pub const KECCAK_IN: usize = KECCAK_HEAD.len();
pub const KECCAK_OUT: usize = KECCAK_IN + STATE_LANES;
pub const KECCAK_INW: usize = KECCAK_OUT + OUTPUT_WORDS;
pub const KECCAK_CNT: usize = KECCAK_INW + INPUT_WORDS;
/// Read counts: a state's cells read (the message cells, then the capacity cells), the low part, then a state's cells
/// written.
pub const KECCAK_COUNTS: usize = 2 * KECCAK_STATE_CELLS + 1;
const KECCAK_CNT_BC: usize = KECCAK_CNT + KECCAK_COUNTS;

/// The local KECCAK column riding spare slot `k` (`cpu::keccak_value` in the prover): its
/// committed columns in local order, the head's then the read counts.
pub const fn spare_local(k: usize) -> usize {
    if k < KECCAK_IN { k } else { KECCAK_CNT + (k - KECCAK_IN) }
}

/// Slots of the run the committed states occupy, and the ones they leave over.
pub const QKECCAK_SLOTS: usize = STATE_LANES * (crate::hash::ROUNDS / KECCAK_DEPTH);
pub const QKECCAK_SPARE: usize = (1 << log2_ceil(QKECCAK_SLOTS as u64)) - QKECCAK_SLOTS;
// The same guard the prover carries (`cpu::layout`): every spare slot needs a committed column
// of the table to put in it, distinct from the others and neither an input lane nor a word. It holds
// at this depth, not at every divisor of 24, and the two sides must refuse together.
const _: () = {
    let mut k = 0;
    while k < QKECCAK_SPARE {
        let local = spare_local(k);
        assert!(k == 0 || spare_local(k - 1) < local);
        assert!(local < KECCAK_IN || (local >= KECCAK_CNT && local < TABLE_WIDTHS[OP_KECCAK]));
        k += 1;
    }
};

/// The slot of `q_keccak` the global column `column` IS, if it is one: an input lane (slot =
/// lane), or one of the KECCAK table's own columns riding a slot past the committed states.
/// The layers weigh none of those spare slots, and the input-word claim weighs only the two
/// holding `F` and `fill1` (`keccak::FLAG_SLOT`, `keccak::FILL_SLOT`), each exactly its column.
/// So the stack carries those columns there rather than a block of zeros and a block of its own.
pub fn qkeccak_slot(column: usize) -> Option<usize> {
    let local = column.checked_sub(GLOBAL_COLUMN_BASES[OP_KECCAK])?;
    if let Some(k) = (0..QKECCAK_SPARE).find(|&k| spare_local(k) == local) {
        return Some(QKECCAK_SLOTS + k);
    }
    (KECCAK_IN..KECCAK_OUT).contains(&local).then(|| local - KECCAK_IN)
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
        *padding = E::new(word, 0);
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

/// Each table's least log height: 0, but the Keccak reduction's block of steps for KECCAK.
pub const TABLE_LOG_FLOORS: [usize; N_TABLES] = [0, 0, 0, 0, 0, KECCAK_MIN_STEPS_LOG];

fn keccak_shape(table_log_heights: &[usize]) -> KeccakShape {
    KeccakShape {
        log_steps: table_log_heights[OP_KECCAK],
        depth: KECCAK_DEPTH,
    }
}

/// A table's height is the least power of two holding its rows, floored at its minimum.
fn table_log_heights(table_rows: &[u64]) -> Vec<usize> {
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

/// The stack of columns of these log sizes: each stacked column's offset, its log size, floored at the PCS minimum,
/// and the lanes its commitment encodes.
fn stack(kappas: &[usize]) -> (BTreeMap<usize, u64>, usize, usize) {
    let blocks = stacked_blocks(kappas.len());
    let block_kappas: Vec<usize> = blocks.iter().map(|&column| kappas[column]).collect();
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

/// The stack of the smallest execution of a bytecode of `2^log_bytecode` instructions: the least memory, every table at
/// its floor. A recursion guest, whose children are proofs of its own bytecode, need open no smaller one.
pub fn min_execution_stacked_log(log_bytecode: usize) -> usize {
    stack(&column_kappas(
        &tables(),
        MIN_LOG_MEMORY,
        log_bytecode,
        &TABLE_LOG_FLOORS,
    ))
    .1
}

pub fn build_layout<'a>(
    bytecode: &'a Bytecode,
    log_memory: u64,
    table_rows: &[u64],
) -> Result<Layout<'a>, VerifierError> {
    let log_bytecode = log2_strict(bytecode.len() as u64)?;
    require(
        (MIN_LOG_MEMORY as u64..=MAX_LOG_MEMORY as u64).contains(&log_memory)
            && table_rows.iter().all(|&rows| rows <= 1 << MAX_TABLE_LOG)
            && (BUS_BITS..=MAX_LOG_BYTECODE + BUS_BITS).contains(&log_bytecode),
        VerifierError::AnnouncedTableSizes,
    )?;
    let log_bytecode = log_bytecode - BUS_BITS;
    let log_memory = log_memory as usize;
    let table_log_heights = table_log_heights(table_rows);

    let tables = tables();
    let [push, pull, count] = table_bus_blocks(&tables, &table_log_heights, table_rows);

    let keccak = keccak_shape(&table_log_heights);
    let kappas = column_kappas(&tables, log_memory, log_bytecode, &table_log_heights);
    let (offsets, stack_log, stack_lanes) = stack(&kappas);
    let placement = |(column, &kappa): (usize, &usize)| {
        let index = match qkeccak_slot(column) {
            Some(slot) => offsets[&QKECCAK] + ((slot as u64) << kappa),
            None => *offsets.get(&column)?,
        };
        Some(Placement {
            variables: kappa,
            index,
        })
    };
    let placements = kappas.iter().enumerate().map(placement).collect();
    Ok(Layout {
        log_memory,
        log_bytecode,
        bytecode,
        tables,
        push,
        pull,
        count,
        placements,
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
    use super::keccak_model::{Flags, Rng, cell_lanes, le, lo_cell, message_limb, writes};

    /// Every valid flag word, of the `2^15`.
    fn valid_words() -> Vec<u64> {
        (0..1u64 << KECCAK_FLAGS)
            .filter(|&w| crate::keccak_flags_are_valid(w))
            .collect()
    }

    /// `keccak_flags_are_valid` is the description's rule on every word below `2^24`, and on words with an immediate,
    /// valid only under `be`.
    #[test]
    fn keccak_flag_validity_is_the_models() {
        for word in 0..1u64 << KECCAK_IMM_SHIFT {
            assert_eq!(
                crate::keccak_flags_are_valid(word),
                Flags::valid(word),
                "word {word:#x}"
            );
        }
        for imm in [1u64, 1 << 20, (1 << 40) - 1] {
            for word in [0, 1, 1 << KECCAK_FLAG_BE | 1, 1 << KECCAK_FLAG_BE] {
                let with = word | imm << KECCAK_IMM_SHIFT;
                assert_eq!(
                    crate::keccak_flags_are_valid(with),
                    Flags::valid(with),
                    "word {with:#x}"
                );
            }
            assert!(crate::keccak_flags_are_valid(
                1 << KECCAK_FLAG_BE | 1 | imm << KECCAK_IMM_SHIFT
            ));
            assert!(!crate::keccak_flags_are_valid(1 | imm << KECCAK_IMM_SHIFT));
        }
    }

    /// A KECCAK row as the description has it, and what it reads and writes.
    struct Row {
        cols: Vec<E>,
        /// The memory accesses, `(address, value)`.
        accesses: Vec<(E, [E; 2])>,
    }

    fn head(name: &str) -> usize {
        col_index(KECCAK_HEAD, name)
    }

    /// The input lanes and the input words of a row of flag word `word`.
    fn set_input(cols: &mut [E], a: &[u64; 25], word: u64, fill1: u64) {
        for (l, &lane) in a.iter().enumerate() {
            cols[KECCAK_IN + l] = E::from(K(lane));
        }
        for (v, x) in crate::keccak::input_words(a, word, fill1).into_iter().enumerate() {
            cols[KECCAK_INW + v] = E::from(K(x));
        }
    }

    /// A random row of flag word `word`, every count `g^7`.
    fn row(rng: &mut Rng, word: u64, columns: &[String]) -> Row {
        let fl = Flags::of(word);
        let a: [u64; 25] = std::array::from_fn(|_| rng.next());
        let (fill, fill0) = (rng.next(), rng.next());
        let fill1 = if fl.place.is_some() { rng.next() } else { 0 };
        let fp = 1000;
        let addr = |offset: u64| gpow(fp + offset);
        let mut cols = vec![E::ZERO; columns.len()];
        for (name, v) in [("pc", gpow(5)), ("fp", gpow(fp)), ("F", E::from(K(word)))] {
            cols[head(name)] = v;
        }
        for (name, v) in [("fill1", fill1), ("fill0", fill0), ("fill", fill)] {
            cols[head(name)] = E::from(K(v));
        }
        for c in 0..6 {
            cols[head(&format!("o_m{c}"))] = gpow(10 + c as u64);
        }
        for (name, offset) in [("o_run", 20), ("o_b8", 30), ("o_cap", 40), ("o_out", 50), ("o_lo", 60)] {
            cols[head(name)] = gpow(offset);
        }
        set_input(&mut cols, &a, word, fill1);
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

        let cell = |[lo, hi]: [u64; 2]| [E::from(K(lo)), E::from(K(hi))];
        let mut accesses = Vec::new();
        let cell_addr = |c: usize| match c {
            0..6 => addr(10 + c as u64),
            6 | 7 => addr(20 + c as u64 - 6),
            _ => addr(30),
        };
        for c in 0..KECCAK_READS {
            let limb = |lane, high| message_limb(fl, &a, c, lane, high, fill);
            let (lo, hi) = cell_lanes(fl.odd, c);
            accesses.push((cell_addr(c), cell([limb(lo, false), limb(hi, true)])));
        }
        for k in 0..4 {
            accesses.push((addr(40 + k as u64), cell([a[17 + 2 * k], a[18 + 2 * k]])));
        }
        accesses.push((addr(60), cell(lo_cell(fl, &a))));
        // A placed write's untouched limb is `fill0`, its partial limbs' other bytes `fill1`'s.
        let prior = fl.place.map_or([0; 4], |o| {
            let (first, o) = (o / 8, o % 8);
            let mut limbs = [0; 4];
            limbs[if first == 1 { 0 } else { 3 }] = fill0;
            let f1 = fill1.to_le_bytes();
            limbs[first] = le(&f1[..o]);
            limbs[first + 2] = le(&[&[0u8; 8][..o + 2], &f1[o + 2..]].concat());
            limbs
        });
        for (k, v) in writes(fl, &h, prior) {
            accesses.push((addr(50 + k), cell(v)));
        }
        Row { cols, accesses }
    }

    /// The memory accesses a row's flushes make: the pairs whose push and pull differ, a cancelled one's being equal.
    fn accesses(t: &Table, cols: &[E]) -> Vec<(E, [E; 2])> {
        let eval = |forms: &[Form]| forms.iter().map(|f| f.evaluate(cols)).collect::<Vec<E>>();
        let pairs = t
            .flushes
            .push
            .iter()
            .zip(&t.flushes.pull)
            .map(|(p, q)| (eval(p), eval(q)));
        pairs
            .filter(|(p, q)| p[0] == SEP_MEM && p != q)
            .map(|(p, _)| (p[1], [p[3], p[4]]))
            .collect()
    }

    /// On rows of every valid flag word, the KECCAK table makes exactly the description's memory accesses.
    #[test]
    fn keccak_rows_make_the_models_accesses() {
        let t = &tables()[OP_KECCAK];
        let mut rng = Rng(0xdead_beef_1234_5678);
        let key = |x: &(E, [E; 2])| (x.0.c0, x.0.c1);
        for word in valid_words() {
            for _ in 0..4 {
                let imm = if Flags::of(word).be {
                    rng.next() >> KECCAK_IMM_SHIFT
                } else {
                    0
                };
                let word = word | imm << KECCAK_IMM_SHIFT;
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
    #[ignore]
    fn keccak_reads_pin_every_input_bit() {
        let t = &tables()[OP_KECCAK];
        let mut words = valid_words();
        // The written cells' flags change no read.
        let writes = (1u64 << KECCAK_FLAG_OUT_ODD | 1 << KECCAK_FLAG_OUT_TWO | 1 << KECCAK_FLAG_OUT_ALL)
            | 0xff << KECCAK_FLAG_PLACE;
        words.sort_by_key(|w| w & !writes);
        words.dedup_by_key(|w| *w & !writes);
        let mut rng = Rng(0x0bad_cafe_f00d_1234);
        for word in words {
            let row = row(&mut rng, word, &t.columns);
            let fill1 = row.cols[head("fill1")].c0;
            let a: [u64; 25] = std::array::from_fn(|l| row.cols[KECCAK_IN + l].c0);
            // The cells read: the thirteen and the low part.
            let reads = |cols: &[E]| -> Vec<u64> {
                let eval = |forms: &[Form]| forms.iter().map(|f| f.evaluate(cols)).collect::<Vec<E>>();
                let pairs = t.flushes.push.iter().zip(&t.flushes.pull).map(|(p, _)| eval(p));
                let memory = pairs.filter(|p| p[0] == SEP_MEM).take(KECCAK_STATE_CELLS + 1);
                memory.flat_map(|p| [p[3], p[4]]).flat_map(|e| [e.c0, e.c1]).collect()
            };
            let base = reads(&row.cols);
            let mut cols = row.cols.clone();
            // A row-reduced basis of the bit flips' effects, `(pivot, vector)`.
            let mut basis: Vec<(usize, Vec<u64>)> = Vec::new();
            for l in 0..25 {
                for b in 0..64 {
                    let mut flipped = a;
                    flipped[l] ^= 1 << b;
                    set_input(&mut cols, &flipped, word, fill1);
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

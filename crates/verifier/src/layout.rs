//! The instruction tables, their bus flushes, and where every committed column sits in the stack.

use crate::bytecode::Bytecode;
use crate::field::E;
use crate::hash::{STATE_LANES, keccak_f};
use crate::keccak::{
    INPUT_WORDS, IW_FILL_LO, IW_LO16_2, IW_LO16_7, IW_LO32_9, IW_MID_7, IW_USW_3, IW_VSW_4, KeccakShape, OUTPUT_WORDS,
    PIECE_LANE, PREV_WORDS, output_words, prev_word, window_word,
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
    /// Where each column sits, `None` for a column nothing commits: the `KECCAK` output words, previous words, `idx`
    /// and input words.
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

    /// `memory` when one of the columns `flags`, at most one of which is 1, is.
    fn memory_if_any(&mut self, flags: &[usize], address: Form, count: usize, values: &[Form; 2]) {
        self.memory_toggled(0, flags, address, count, values);
    }

    /// `memory` unless one of the columns `gates`, at most one of which is 1, is.
    fn memory_unless(&mut self, gates: &[usize], address: Form, count: usize, values: &[Form; 2]) {
        self.memory_toggled(1, gates, address, count, values);
    }

    /// The push's counter is `count·(g^on + flag·(g + 1))`: `g·count`, an access, or `count`, which cancels the pull
    /// and touches no cell.
    fn memory_toggled(&mut self, on: u64, flags: &[usize], address: Form, count: usize, values: &[Form; 2]) {
        let toggles = flags
            .iter()
            .flat_map(|&flag| [prod(flag, count, 1), prod(flag, count, 0)]);
        let counter = Form::sum(std::iter::once(col(count, on)).chain(toggles));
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

/// The rate lanes each of a `KECCAK`'s nine message cells holds, `(lo, hi)`, in the even layout or the odd one, `None`
/// marking a limb that holds no lane: lanes 0..16 two to a cell then lane 16 in a low limb (even), or lane 0 in a high
/// limb then lanes 1..17 two to a cell (odd).
pub const fn keccak_cell_lanes(odd: bool) -> [(Option<usize>, Option<usize>); KECCAK_READS] {
    let mut lanes = [(None, None); KECCAK_READS];
    let mut cell = 0;
    while cell < KECCAK_READS {
        lanes[cell] = match (odd, cell) {
            (true, 1..) => (Some(2 * cell - 1), Some(2 * cell)),
            (true, _) => (None, Some(0)),
            (false, 8) => (Some(16), None),
            (false, _) => (Some(2 * cell), Some(2 * cell + 1)),
        };
        cell += 1;
    }
    lanes
}

/// The flags under which a row reads the token the row before it wrote: its state continues that row's.
pub const KECCAK_LINK_FLAGS: [usize; 5] = [
    KECCAK_FLAG_CONT_EVEN,
    KECCAK_FLAG_CONT_ODD,
    KECCAK_FLAG_CHAIN,
    KECCAK_FLAG_NODE_L,
    KECCAK_FLAG_NODE_R,
];
/// The flags under which a row takes a hinted value.
pub const KECCAK_FREE_FLAGS: [usize; 5] = [
    KECCAK_FLAG_START,
    KECCAK_FLAG_NODE_L,
    KECCAK_FLAG_NODE_R,
    KECCAK_FLAG_DIG,
    KECCAK_FLAG_ENC,
];
/// Per message cell, the flags under which a row leaves it unread.
pub const KECCAK_PORT_GATES: [&[usize]; KECCAK_READS] = [
    &[KECCAK_FLAG_DIG],
    &[],
    &[],
    &[KECCAK_FLAG_START, KECCAK_FLAG_NODE_R],
    &[KECCAK_FLAG_NODE_L],
    &[],
    &[],
    &[],
    &[],
];

/// What limb `high` of message cell `cell` adds to the lane its layout puts there, as terms `(flag, column, e)` over
/// local columns, each `g^e·flag·column`, or `g^e·column` with no flag: a continued block's previous output lane, then
/// the flags' changes.
pub fn keccak_limb_terms(cell: usize, high: bool) -> Vec<(Option<usize>, usize, u64)> {
    let flag = |k: usize| Some(KECCAK_INW + k);
    let iw = |v: usize| KECCAK_INW + v;
    let input = |lane: usize| KECCAK_IN + lane;
    let prev = |p: usize| KECCAK_PREV + p;
    // The previous row's words past its lanes: the piece, W_-2, W_6, W_14.
    let [prev_piece, prev_wm2, prev_w6, prev_w14] =
        [STATE_LANES, window_word(-2), window_word(6), window_word(14)].map(|w| prev(prev_word(w)));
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
    let lane = |odd: bool| {
        let (lo, hi) = keccak_cell_lanes(odd)[cell];
        if high { hi } else { lo }
    };
    let mut terms = Vec::new();
    terms.extend(lane(false).map(|e| (flag(KECCAK_FLAG_CONT_EVEN), prev(e), 0)));
    terms.extend(lane(true).map(|o| (flag(KECCAK_FLAG_CONT_ODD), prev(o), 0)));
    match (cell, high) {
        (0, false) => terms.extend((0..8).map(|c| (flag(KECCAK_FLAG_SW + c), KECCAK_FILL0_COL, 0))),
        (1, false) => terms.push((dig, iw(IW_LO16_2), 0)),
        (2, false) => terms.extend([(kp, input(3), 0), (kp, iw(IW_USW_3), 0)]),
        (2, true) => {
            terms.push((None, KECCAK_IMM_COL, 0));
            for s in 0..8 {
                let sh = flag(KECCAK_FLAG_SH + s);
                terms.extend([(sh, input(4), 0), (sh, iw(IW_VSW_4), 8 - s as u64)]);
            }
        }
        (3, false) => terms.extend([(chain, prev(0), 0), (node_l, prev(0), 0)]),
        (3, true) => terms.extend([(chain, prev(1), 0), (node_l, prev(1), 0)]),
        (4, false) => terms.extend([
            (start, iw(IW_LO16_7), 0),
            (chain, prev_piece, 0),
            (node_r, iw(IW_LO16_7), 0),
            (node_r, prev_wm2, 0),
            (enc, iw(IW_MID_7), 0),
        ]),
        (4, true) => terms.push((node_r, prev_w6, 0)),
        (5, false) => terms.extend([(node_l, iw(IW_LO32_9), 0), (node_r, prev_w14, 0)]),
        _ => {}
    }
    terms
}

/// Under the stream write `sw_c`, the local columns whose sum is limb `k` of the two cells written: the output's
/// windows, `fill0`, and `fill1` and the input words holding its low bytes.
pub fn keccak_stream_limb(c: usize, k: usize) -> Vec<usize> {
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
    let [pc, fp, flag_word, imm, fill0] = cols(KECCAK_HEAD, ["pc", "fp", "F", "imm", "fill0"]);
    let idx = KECCAK_IDX;
    let o_m = cols(KECCAK_HEAD, ["o_m0", "o_m1", "o_m2", "o_m3", "o_m4", "o_m5"]);
    let [o_run, o_b8, o_tok, o_out] = cols(KECCAK_HEAD, ["o_run", "o_b8", "o_tok", "o_out"]);
    let flag = |k: usize| KECCAK_INW + k;
    let [in_odd, w0, w1, trunc, more] = [
        KECCAK_FLAG_IN_ODD,
        KECCAK_FLAG_W0,
        KECCAK_FLAG_W1,
        KECCAK_FLAG_TRUNC,
        KECCAK_FLAG_MORE,
    ]
    .map(flag);
    let sw: [usize; 8] = std::array::from_fn(|c| flag(KECCAK_FLAG_SW + c));
    let input = |lane: usize| KECCAK_IN + lane;
    let out = |w: usize| KECCAK_OUT + w;
    let mut flushes = Flushes::default();
    flushes.state_step(pc, fp);
    let offsets = o_m.into_iter().chain([o_run, o_b8, o_tok, o_out]).map(|i| col(i, 0));
    flushes.bytecode(
        pc,
        KECCAK_CNT_BC,
        OP_KECCAK,
        offsets.chain([col(flag_word, 0), col(imm, 0)]).collect(),
    );
    let address = |cell: usize| match cell {
        0..6 => prod(fp, o_m[cell], 0),
        6..8 => prod(fp, o_run, cell as u64 - 6),
        _ => prod(fp, o_b8, 0),
    };
    // The nine message cells, each holding its lanes in the layout `odd` names (`keccak_limb_terms` adds the rest). A
    // limb with no lane is `fill0`, but on a stream write's odd row (port 0's low limb), where it is zero.
    let (even, odd) = (keccak_cell_lanes(false), keccak_cell_lanes(true));
    for cell in 0..KECCAK_READS {
        let limb = |e: Option<usize>, o: Option<usize>, high: bool| {
            let lane = |lane: Option<usize>| lane.map(input);
            let terms = keccak_limb_terms(cell, high)
                .into_iter()
                .map(|(flag, column, k)| match flag {
                    Some(flag) => prod(flag, column, k),
                    None => col(column, k),
                });
            layout_limb(lane(e), lane(o), in_odd, Some(fill0)) + Form::sum(terms)
        };
        let values = [
            limb(even[cell].0, odd[cell].0, false),
            limb(even[cell].1, odd[cell].1, true),
        ];
        let gates = KECCAK_PORT_GATES[cell].iter().map(|&k| flag(k)).collect::<Vec<_>>();
        flushes.memory_unless(&gates, address(cell), KECCAK_CNT + cell, &values);
    }
    // The token a linked row reads, `idx`, written by the row before it as `g idx`.
    let link = KECCAK_LINK_FLAGS.map(flag);
    let token = Form::sum(link.map(|flag| prod(flag, idx, 0)));
    flushes.memory_if_any(
        &link,
        prod(fp, o_tok, 0),
        KECCAK_CNT + KECCAK_READS,
        &[token, constant(E::ZERO)],
    );
    // The writes: the digest's first cell under `w0`, its second under `w1` (under `trunc` the output's piece of bytes
    // 16 and 17, then zeros), the token under `more`; under a stream write `sw_c` the output's 18 bytes at byte 2c of
    // `out` and `out + 1`, the other bytes `fill0` and `fill1`'s. Under a stream write, limb `k` leaves its default,
    // output lane `k`, for the window's.
    let gated = |base: Form, k: usize| {
        let mut form = base;
        for (c, &f) in sw.iter().enumerate() {
            form = form + prod(f, out(k), 0);
            form = form + Form::sum(keccak_stream_limb(c, k).into_iter().map(|column| prod(f, column, 0)));
        }
        form
    };
    let first = [gated(col(out(0), 0), 0), gated(col(out(1), 0), 1)];
    let piece = out(STATE_LANES);
    let second = [
        gated(
            col(out(PIECE_LANE), 0) + prod(trunc, out(PIECE_LANE), 0) + prod(trunc, piece, 0),
            2,
        ),
        gated(col(out(PIECE_LANE + 1), 0) + prod(trunc, out(PIECE_LANE + 1), 0), 3),
    ];
    let base = KECCAK_CNT + KECCAK_READS + 1;
    flushes.memory_if_any(&[w0], prod(fp, o_out, 0), base, &first);
    flushes.memory_if_any(&[w1], prod(fp, o_out, 1), base + 1, &second);
    flushes.memory_if_any(
        &[more],
        prod(fp, o_out, 2),
        base + 2,
        &[prod(more, idx, 1), constant(E::ZERO)],
    );
    flushes
}

/// A fresh row's capacity is zero, a continued one's the previous row's. A left node's current child carries its last
/// two bytes into lane 7 (`nodeL`).
fn keccak_constraints(columns: &[E]) -> Vec<E> {
    let flag = |k: usize| columns[KECCAK_INW + k];
    let link = flag(KECCAK_FLAG_CONT_EVEN) + flag(KECCAK_FLAG_CONT_ODD);
    let capacity = (RATE_LANES..STATE_LANES).map(|lane| columns[KECCAK_IN + lane] + link * columns[KECCAK_PREV + lane]);
    let node =
        flag(KECCAK_FLAG_NODE_L) * (columns[KECCAK_INW + IW_LO16_7] + columns[KECCAK_PREV + prev_word(STATE_LANES)]);
    capacity.chain([node]).collect()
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
// the previous row's words (`keccak::PREV_WORDS`, zero in row 0), the row's index `idx = g^row`, the input words
// (`keccak::input_words`: the flags, bits of `F`, then words of the input lanes and `fill1`), a read count `cnt_c` for
// each cell read (the nine message cells, then the token) then each written, and `cnt_bc`. Only the head and the
// counts are committed: an input lane is a slot of q_keccak, the output, previous and input words' claims go to the
// shift sumcheck, and the verifier evaluates `idx` itself. The first 14 head columns ride q_keccak's spare slots, `F`
// and `fill1` at `keccak::FLAG_SLOT` and `keccak::FILL_SLOT`.
#[rustfmt::skip]
const KECCAK_HEAD: &[&str] = &[
    "pc", "fp", "F", "fill1", "o_m0", "o_m1", "o_m2", "o_m3", "o_m4", "o_m5", "o_run", "o_b8", "o_tok", "o_out", "imm",
    "fill0",
];
/// The message cells a `KECCAK` reads: a block's nine.
pub const KECCAK_READS: usize = 9;
/// The rate lanes, 0 to 16: a message block's.
pub const RATE_LANES: usize = crate::hash::RATE / 8;
/// `KECCAK`'s flags, bit `k` of its flag word `F`.
pub const KECCAK_FLAG_IN_ODD: usize = 0;
pub const KECCAK_FLAG_W0: usize = 1;
pub const KECCAK_FLAG_W1: usize = 2;
pub const KECCAK_FLAG_TRUNC: usize = 3;
pub const KECCAK_FLAG_MORE: usize = 4;
pub const KECCAK_FLAG_CONT_EVEN: usize = 5;
pub const KECCAK_FLAG_CONT_ODD: usize = 6;
pub const KECCAK_FLAG_KP: usize = 7;
pub const KECCAK_FLAG_START: usize = 8;
pub const KECCAK_FLAG_CHAIN: usize = 9;
pub const KECCAK_FLAG_NODE_L: usize = 10;
pub const KECCAK_FLAG_NODE_R: usize = 11;
/// The eight node-address shifts, `sh_s` at `KECCAK_FLAG_SH + s`.
pub const KECCAK_FLAG_SH: usize = 12;
pub const KECCAK_FLAG_DIG: usize = 20;
/// The eight stream writes, `sw_c` at `KECCAK_FLAG_SW + c`.
pub const KECCAK_FLAG_SW: usize = 21;
/// An encoding: bits 16..48 of lane 7 are the hinted counter.
pub const KECCAK_FLAG_ENC: usize = 29;
pub const KECCAK_FLAGS: usize = 30;
/// The columns of the flag word and of `fill1`.
pub const KECCAK_FLAG_COL: usize = col_index(KECCAK_HEAD, "F");
pub const KECCAK_FILL1_COL: usize = col_index(KECCAK_HEAD, "fill1");
/// The columns of the immediate and of `fill0`.
pub const KECCAK_IMM_COL: usize = col_index(KECCAK_HEAD, "imm");
pub const KECCAK_FILL0_COL: usize = col_index(KECCAK_HEAD, "fill0");
pub const KECCAK_IN: usize = KECCAK_HEAD.len();
pub const KECCAK_OUT: usize = KECCAK_IN + STATE_LANES;
pub const KECCAK_PREV: usize = KECCAK_OUT + OUTPUT_WORDS;
pub const KECCAK_IDX: usize = KECCAK_PREV + PREV_WORDS.len();
pub const KECCAK_INW: usize = KECCAK_IDX + 1;
pub const KECCAK_CNT: usize = KECCAK_INW + INPUT_WORDS;
/// Read counts: the message cells, the token read, the three writes.
pub const KECCAK_COUNTS: usize = KECCAK_READS + 1 + 3;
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
        .chain((0..PREV_WORDS.len()).map(|w| format!("prev_{w}")))
        .chain(["idx".to_string()])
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
    let mut keccak = table(OP_KECCAK, keccak_columns(), flushes_keccak(), keccak_constraints);
    // A padding row is zero, but for KECCAK's output words: a padding row permutes zeros.
    let mut output = [0; STATE_LANES];
    keccak_f(&mut output);
    for (padding, word) in keccak.padding[KECCAK_OUT..KECCAK_PREV]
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

/// Whether the prover sends the evaluation of table `table`'s local column `local` at the table sumcheck's point: every
/// one but KECCAK's `idx`, which the verifier evaluates itself.
pub const fn sent(table: usize, local: usize) -> bool {
    table != OP_KECCAK || local != KECCAK_IDX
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
/// output word, a previous word, `idx` and an input word are not committed at all, nothing ever opening them.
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

    // The KECCAK table's flushes and constraints on rows built from `doc/leanvm/body/02-vm-specification.tex` read
    // independently of `flushes_keccak` and `keccak_constraints`: the expected accesses, and the input bits a row
    // leaves free.

    /// A xorshift generator, the crate having no dependencies.
    struct Rng(u64);

    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
        }
    }

    /// A state's value: its first 18 bytes.
    fn value(h: &[u64; 25]) -> [u8; 18] {
        let mut v = [0u8; 18];
        v[..8].copy_from_slice(&h[0].to_le_bytes());
        v[8..16].copy_from_slice(&h[1].to_le_bytes());
        v[16..].copy_from_slice(&h[2].to_le_bytes()[..2]);
        v
    }

    /// The value window `W_s`: byte `b` is the value's byte `s + b`, zero outside the value.
    fn window(v: &[u8; 18], s: isize) -> u64 {
        (0..8isize)
            .filter(|b| (0..18).contains(&(s + b)))
            .fold(0, |w, b| w | u64::from(v[(s + b) as usize]) << (8 * b))
    }

    /// Up to eight bytes, little endian.
    fn le(b: &[u8]) -> u64 {
        let mut x = [0u8; 8];
        x[..b.len()].copy_from_slice(b);
        u64::from_le_bytes(x)
    }

    /// The lanes of message cell `cell`'s low and high limbs: in the even layout cell `c < 8` holds lanes `2c` and
    /// `2c + 1` and cell 8 lane 16, in the odd one cell 0's high limb lane 0 and cell `c >= 1` lanes `2c - 1` and `2c`.
    fn cell_lanes(odd: bool, cell: usize) -> (Option<usize>, Option<usize>) {
        match (odd, cell) {
            (true, 0) => (None, Some(0)),
            (true, c) => (Some(2 * c - 1), Some(2 * c)),
            (false, 8) => (Some(16), None),
            (false, c) => (Some(2 * c), Some(2 * c + 1)),
        }
    }

    /// A flag word, read by name.
    #[derive(Clone, Copy, Debug)]
    struct Flags {
        odd: bool,
        w0: bool,
        w1: bool,
        trunc: bool,
        more: bool,
        cont_even: bool,
        cont_odd: bool,
        kp: bool,
        start: bool,
        chain: bool,
        node_l: bool,
        node_r: bool,
        shift: Option<usize>,
        dig: bool,
        sw: Option<usize>,
        enc: bool,
    }

    impl Flags {
        fn of(word: u64) -> Self {
            let f = |k: usize| word >> k & 1 == 1;
            let one = |base: usize| (0..8).find(|&s| f(base + s));
            Self {
                odd: f(0),
                w0: f(1),
                w1: f(2),
                trunc: f(3),
                more: f(4),
                cont_even: f(5),
                cont_odd: f(6),
                kp: f(7),
                start: f(8),
                chain: f(9),
                node_l: f(10),
                node_r: f(11),
                shift: one(12),
                dig: f(20),
                sw: one(21),
                enc: f(29),
            }
        }

        fn cont(self) -> bool {
            self.cont_even || self.cont_odd
        }

        fn linked(self) -> bool {
            self.cont() || self.chain || self.node_l || self.node_r
        }

        /// The specification's "Valid flags".
        fn valid(word: u64) -> bool {
            let x = Self::of(word);
            let sources = [x.start, x.chain, x.node_l, x.node_r].iter().filter(|&&b| b).count();
            let shifts = (word >> 12 & 0xff).count_ones();
            let writes = (word >> 21 & 0xff).count_ones();
            word >> 30 == 0
                && (!x.cont_even || !x.odd)
                && (!x.cont_odd || x.odd)
                && (!x.trunc || x.w1)
                && sources <= 1
                && (sources == 0 || (x.odd && !x.cont()))
                && shifts <= 1
                && (shifts == 0 || x.node_l || x.node_r || x.start)
                && writes <= 1
                && (writes == 0 || (x.w0 && x.w1 && x.odd && !x.trunc && !x.more && !x.cont()))
                && (!x.kp || (x.odd && !x.cont()))
                && (!x.enc || x.chain)
                && (!x.dig || (!x.odd && !x.linked()))
        }
    }

    /// Every valid flag word: no word with two shifts or two stream writes is.
    fn valid_words() -> Vec<u64> {
        let one_hot = |base: u64| std::iter::once(0).chain((0..8).map(move |s| 1 << (base + s)));
        let mut words = Vec::new();
        for low in 0u64..1 << 12 {
            for shift in one_hot(12) {
                for sw in one_hot(21) {
                    for rest in [0, 1 << 20, 1 << 29, 1 << 20 | 1 << 29] {
                        let word = low | shift | sw | rest;
                        if crate::keccak_flags_are_valid(word) {
                            words.push(word);
                        }
                    }
                }
            }
        }
        words
    }

    /// A slow check: `keccak_flags_are_valid` is the specification's list on all `2^30` words and above.
    #[test]
    #[ignore]
    fn keccak_flag_validity_is_the_specs_on_every_word() {
        for word in 0..1u64 << 30 {
            assert_eq!(
                crate::keccak_flags_are_valid(word),
                Flags::valid(word),
                "word {word:#x}"
            );
        }
        for word in [1u64 << 30, 1 << 31, 1 << 40, 1 << 63] {
            assert!(!crate::keccak_flags_are_valid(word));
        }
    }

    /// A KECCAK row as the specification describes it, and what it reads and writes.
    struct Row {
        cols: Vec<E>,
        /// The memory accesses, `(address, value)`.
        accesses: Vec<(E, [E; 2])>,
        /// The input bits, `(lane, bit)`, a hinted value rides.
        free: Vec<(usize, usize)>,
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

    /// A random row of flag word `word`, at row `r > 0` after a random state, every count `g^7`.
    fn row(rng: &mut Rng, word: u64, columns: &[String]) -> Row {
        let fl = Flags::of(word);
        let prev: [u64; 25] = std::array::from_fn(|_| rng.next());
        let pv = value(&prev);
        let mut hinted = [0u8; 18];
        let hinted_len = if fl.enc { 4 } else { 18 };
        for b in &mut hinted[..hinted_len] {
            *b = rng.next() as u8;
        }
        let mut a: [u64; 25] = std::array::from_fn(|l| match l {
            0..17 => rng.next(),
            _ if fl.cont() => prev[l],
            _ => 0,
        });
        let lo16 = |x: u64| x & 0xffff;
        let lo32 = |x: u64| x & 0xffff_ffff;
        let mid = |x: u64| x & 0x0000_ffff_ffff_0000;
        let mut free = Vec::new();
        let mut ride = |bits: &[(usize, std::ops::Range<usize>)]| {
            free.extend(bits.iter().flat_map(|(lane, bits)| bits.clone().map(|b| (*lane, b))))
        };
        if fl.start || fl.node_r {
            (a[5], a[6], a[7]) = (le(&hinted[..8]), le(&hinted[8..16]), a[7] & !0xffff | le(&hinted[16..]));
            ride(&[(5, 0..64), (6, 0..64), (7, 0..16)]);
        }
        if fl.node_l {
            a[7] = le(&pv[16..]) | le(&hinted[..6]) << 16;
            (a[8], a[9]) = (le(&hinted[6..14]), a[9] & !0xffff_ffff | le(&hinted[14..]));
            ride(&[(7, 16..64), (8, 0..64), (9, 0..32)]);
        }
        if fl.enc {
            a[7] = a[7] & !mid(u64::MAX) | le(&hinted[..4]) << 16;
            ride(&[(7, 16..48)]);
        }
        if fl.dig {
            (a[0], a[1], a[2]) = (le(&hinted[..8]), le(&hinted[8..16]), a[2] & !0xffff | le(&hinted[16..]));
            ride(&[(0, 0..64), (1, 0..64), (2, 0..16)]);
        }
        let (imm, fill0) = (rng.next(), rng.next());
        let fill1 = if fl.sw.is_some() { rng.next() } else { 0 };
        let r = 1 + rng.next() % 1000;
        let fp = 1000;
        let addr = |offset: u64| gpow(fp + offset);
        let mut cols = vec![E::ZERO; columns.len()];
        for (name, v) in [("pc", gpow(5)), ("fp", gpow(fp)), ("F", E::from(K(word)))] {
            cols[head(name)] = v;
        }
        for (name, v) in [("fill1", fill1), ("fill0", fill0), ("imm", imm)] {
            cols[head(name)] = E::from(K(v));
        }
        for c in 0..6 {
            cols[head(&format!("o_m{c}"))] = gpow(10 + c as u64);
        }
        for (name, offset) in [("o_run", 20), ("o_b8", 30), ("o_tok", 40), ("o_out", 50)] {
            cols[head(name)] = gpow(offset);
        }
        set_input(&mut cols, &a, word, fill1);
        let mut h = a;
        crate::hash::keccak_f(&mut h);
        for (w, x) in crate::keccak::output_words(&h).into_iter().enumerate() {
            cols[KECCAK_OUT + w] = E::from(K(x));
        }
        let prev_words = crate::keccak::output_words(&prev);
        for (p, &w) in crate::keccak::PREV_WORDS.iter().enumerate() {
            cols[KECCAK_PREV + p] = E::from(K(prev_words[w]));
        }
        cols[KECCAK_IDX] = gpow(r);
        for (i, name) in columns.iter().enumerate() {
            if name.starts_with("cnt") {
                cols[i] = gpow(7);
            }
        }

        let mut accesses = Vec::new();
        let cell_addr = |c: usize| match c {
            0..6 => addr(10 + c as u64),
            6 | 7 => addr(20 + c as u64 - 6),
            _ => addr(30),
        };
        // Under `sh_s`, cell 2's high limb is `x^(8 - s)` times lane 4 read big endian.
        let shifted = fl.shift.map(|s| (K(1 << (8 - s)) * K(a[4].swap_bytes())).0);
        let unread = |c: usize| (c == 0 && fl.dig) || (c == 3 && (fl.start || fl.node_r)) || (c == 4 && fl.node_l);
        for c in (0..KECCAK_READS).filter(|&c| !unread(c)) {
            let limb = |lane: Option<usize>, high: bool| -> u64 {
                let Some(l) = lane else {
                    return if fl.sw.is_some() { 0 } else { fill0 };
                };
                let term = match (c, high) {
                    (2, false) if fl.kp => a[3].swap_bytes(),
                    (2, true) => shifted.unwrap_or(a[l]),
                    (4, false) if fl.start => a[7] ^ lo16(a[7]),
                    (3, _) if fl.chain || fl.node_l => a[l] ^ if high { prev[1] } else { prev[0] },
                    (4, false) if fl.chain => a[7] ^ lo16(prev[2]) ^ if fl.enc { mid(a[7]) } else { 0 },
                    (5, false) if fl.node_l => a[9] ^ lo32(a[9]),
                    (4, false) if fl.node_r => a[7] ^ lo16(a[7]) ^ window(&pv, -2),
                    (4, true) if fl.node_r => a[8] ^ window(&pv, 6),
                    (5, false) if fl.node_r => a[9] ^ window(&pv, 14),
                    (1, false) if fl.dig => a[2] ^ lo16(a[2]),
                    _ => a[l],
                };
                let cont = if fl.cont() { prev[l] } else { 0 };
                term ^ cont ^ if c == 2 && high { imm } else { 0 }
            };
            let (lo, hi) = cell_lanes(fl.odd, c);
            accesses.push((cell_addr(c), [E::from(K(limb(lo, false))), E::from(K(limb(hi, true)))]));
        }
        if fl.linked() {
            accesses.push((addr(40), [gpow(r), E::ZERO]));
        }
        let v = value(&h);
        let cell = |lo: u64, hi: u64| [E::from(K(lo)), E::from(K(hi))];
        if let Some(c) = fl.sw {
            // The value at bytes `2c..2c + 18`, the untouched limb `fill0`, the partial limbs' other bytes `fill1`'s.
            let (o, first) = (2 * (c % 4), usize::from(c >= 4));
            let mut bytes = [0u8; 32];
            bytes[2 * c..2 * c + 18].copy_from_slice(&v);
            let untouched = if c >= 4 { 0 } else { 3 };
            bytes[8 * untouched..8 * untouched + 8].copy_from_slice(&fill0.to_le_bytes());
            let f1 = fill1.to_le_bytes();
            bytes[8 * first..8 * first + o].copy_from_slice(&f1[..o]);
            bytes[8 * (first + 2) + o + 2..8 * (first + 3)].copy_from_slice(&f1[o + 2..]);
            accesses.push((addr(50), cell(le(&bytes[..8]), le(&bytes[8..16]))));
            accesses.push((addr(51), cell(le(&bytes[16..24]), le(&bytes[24..]))));
        } else {
            if fl.w0 {
                accesses.push((addr(50), cell(h[0], h[1])));
            }
            if fl.w1 {
                accesses.push((
                    addr(51),
                    if fl.trunc {
                        cell(lo16(h[2]), 0)
                    } else {
                        cell(h[2], h[3])
                    },
                ));
            }
        }
        if fl.more {
            accesses.push((addr(52), [gpow(r + 1), E::ZERO]));
        }
        Row { cols, accesses, free }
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

    /// On rows of every valid flag word, the KECCAK table makes exactly the specification's memory accesses, and every
    /// constraint holds.
    #[test]
    fn keccak_rows_make_the_specs_accesses() {
        let t = &tables()[OP_KECCAK];
        let mut rng = Rng(0xdead_beef_1234_5678);
        let key = |x: &(E, [E; 2])| (x.0.c0, x.0.c1);
        for word in valid_words() {
            for _ in 0..4 {
                let mut row = row(&mut rng, word, &t.columns);
                let mut got = accesses(t, &row.cols);
                got.sort_by_key(key);
                row.accesses.sort_by_key(key);
                assert_eq!(got, row.accesses, "word {word:#x} {:?}", Flags::of(word));
                let constraints = (t.constraints)(&row.cols);
                assert!(
                    constraints.iter().all(|c| *c == E::ZERO),
                    "word {word:#x}: {constraints:?}"
                );
            }
        }
    }

    /// A slow check: in every configuration of a row's reads, the input bits that change neither a read nor a
    /// constraint are exactly the bits a hinted value rides, and no combination of other bits is free either.
    #[test]
    #[ignore]
    fn keccak_rows_leave_free_exactly_the_specs_bits() {
        let t = &tables()[OP_KECCAK];
        let mut words = valid_words();
        // The written cells' flags change no read.
        let writes = 1u64 << KECCAK_FLAG_W0 | 1 << KECCAK_FLAG_W1 | 1 << KECCAK_FLAG_TRUNC | 1 << KECCAK_FLAG_MORE;
        words.sort_by_key(|w| w & !writes);
        words.dedup_by_key(|w| *w & !writes);
        let mut rng = Rng(0x0bad_cafe_f00d_1234);
        for word in words {
            let row = row(&mut rng, word, &t.columns);
            let fill1 = row.cols[head("fill1")].c0;
            let a: [u64; 25] = std::array::from_fn(|l| row.cols[KECCAK_IN + l].c0);
            // The message cells' and the token's values as read, zero when cancelled, then the constraints.
            let reads = |cols: &[E]| -> Vec<u64> {
                let eval = |forms: &[Form]| forms.iter().map(|f| f.evaluate(cols)).collect::<Vec<E>>();
                let pairs = t
                    .flushes
                    .push
                    .iter()
                    .zip(&t.flushes.pull)
                    .map(|(p, q)| (eval(p), eval(q)));
                let memory = pairs.filter(|(p, _)| p[0] == SEP_MEM).take(KECCAK_READS + 1);
                let read = memory.flat_map(|(p, q)| if p == q { [E::ZERO; 2] } else { [p[3], p[4]] });
                read.chain((t.constraints)(cols)).flat_map(|e| [e.c0, e.c1]).collect()
            };
            let base = reads(&row.cols);
            let mut cols = row.cols.clone();
            // A row-reduced basis of the bit flips' effects, `(pivot, vector)`, and the flips with none.
            let mut basis: Vec<(usize, Vec<u64>)> = Vec::new();
            let mut unseen = Vec::new();
            for l in 0..25 {
                for b in 0..64 {
                    let mut flipped = a;
                    flipped[l] ^= 1 << b;
                    set_input(&mut cols, &flipped, word, fill1);
                    let mut v: Vec<u64> = reads(&cols).iter().zip(&base).map(|(x, y)| x ^ y).collect();
                    if v.iter().all(|&x| x == 0) {
                        unseen.push((l, b));
                    }
                    let has = |v: &[u64], bit: usize| v[bit / 64] >> (bit % 64) & 1 == 1;
                    for (pivot, row) in &basis {
                        if has(&v, *pivot) {
                            v.iter_mut().zip(row).for_each(|(x, y)| *x ^= y);
                        }
                    }
                    if let Some(i) = v.iter().position(|&x| x != 0) {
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
            let mut free = row.free;
            free.sort();
            free.dedup();
            let fl = Flags::of(word);
            assert_eq!(unseen, free, "word {word:#x} {fl:?}: the bits no read sees");
            assert_eq!(
                25 * 64 - basis.len(),
                free.len(),
                "word {word:#x} {fl:?}: the free dimension"
            );
        }
    }
}

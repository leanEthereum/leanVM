//! The instruction tables, their bus flushes, and where every committed column sits in the stack.

use crate::bytecode::Bytecode;
use crate::field::{E, GEN, ONE, ZERO};
use crate::hash::{STATE_LANES, keccak_f};
use crate::keccak::KeccakShape;
use crate::multilinear::{Placement, log2_ceil, log2_strict, stack_offsets};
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

    pub fn evaluate(&self, column: &[E]) -> E {
        E::sum(
            self.terms
                .iter()
                .map(|(monomial, &c)| monomial.iter().fold(c, |acc, &index| acc * column[index])),
        )
    }
}

impl Add for Form {
    type Output = Form;
    fn add(mut self, other: Form) -> Form {
        self.add_scaled(&other, ONE);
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
    /// Where each column sits, `None` for a column nothing commits: the `KECCAK` output lanes.
    pub placements: Vec<Option<Placement>>,
    pub stack_log: usize,
    pub table_log_heights: Vec<usize>,
    pub keccak: KeccakShape,
}

fn cols<const N: usize>(columns: &[&str], names: [&str; N]) -> [usize; N] {
    names.map(|name| {
        columns
            .iter()
            .position(|&column| column == name)
            .expect("unknown column")
    })
}

pub fn gpow(index: u64) -> E {
    GEN.pow(index)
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

pub const SEP_STATE: E = ONE;
pub const SEP_MEM: E = GEN;
pub const SEP_BYTECODE: E = E::new(4, 0); // GEN^2

#[derive(Clone, Debug, Default)]
pub struct Flushes {
    push: Vec<Vec<Form>>,
    pull: Vec<Vec<Form>>,
}

impl Flushes {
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

    /// `memory` when the column `flag` is 1. The push's counter is `count·(1 + flag·(g + 1))`: `g·count` at 1, and
    /// the pull's `count` at 0, so the pair cancels and touches no cell.
    fn memory_if(&mut self, flag: usize, address: Form, count: usize, values: &[Form; 2]) {
        let counter = col(count, 0) + prod(flag, count, 1) + prod(flag, count, 0);
        self.counted(&[constant(SEP_MEM), address], counter, count, values);
    }

    /// The cell's limbs are the named columns, a missing high one zero.
    fn memory_cols(&mut self, address: Form, count: usize, columns: &[usize]) {
        let values = std::array::from_fn(|limb| columns.get(limb).map_or(constant(ZERO), |&column| col(column, 0)));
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
        (self.constraints)(&vec![ZERO; self.width()]).len()
    }

    pub fn width(&self) -> usize {
        self.columns.len()
    }

    fn count_columns(&self) -> impl Iterator<Item = usize> {
        (0..self.width()).filter(|&i| self.columns[i].starts_with("cnt"))
    }
}

#[cfg_attr(leanvm_fv, inline(never))]
fn flushes_arith(opcode: usize, multiply: bool) -> Flushes {
    let [pc, fp, o_a, o_b, o_c, cnt_a, cnt_b, cnt_c, cnt_bc] = cols(
        ARITH_COLUMNS,
        ["pc", "fp", "o_a", "o_b", "o_c", "cnt_a", "cnt_b", "cnt_c", "cnt_bc"],
    );
    let va = cols(ARITH_COLUMNS, ["va_0", "va_1"]);
    let vb = cols(ARITH_COLUMNS, ["vb_0", "vb_1"]);
    let mut flushes = Flushes::default();
    flushes.state_step(pc, fp);
    let operands = vec![col(o_a, 0), col(o_b, 0), col(o_c, 0), constant(ZERO), constant(ZERO)];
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
    let operands = vec![col(o, 0), col(k[0], 0), col(k[1], 0), constant(ZERO), constant(ZERO)];
    flushes.bytecode(pc, cnt_bc, OP_SET, operands);
    flushes.memory_cols(prod(fp, o, 0), cnt, &k);
    flushes
}

#[cfg_attr(leanvm_fv, inline(never))]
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

#[cfg_attr(leanvm_fv, inline(never))]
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
    let operands = vec![col(o_c, 0), col(o_d, 0), col(o_f, 0), constant(ZERO), constant(ZERO)];
    flushes.bytecode(pc, cnt_bc, OP_JUMP, operands);
    flushes.memory_cols(prod(fp, o_c, 0), cnt_c, &[cond]);
    flushes.memory_cols(prod(fp, o_d, 0), cnt_d, &[dest]);
    flushes.memory_cols(prod(fp, o_f, 0), cnt_f, &[frame]);
    flushes
}

fn jump_constraints(columns: &[E]) -> Vec<E> {
    let [condition, inverse, flag] = cols(JUMP_COLUMNS, ["v_cond", "w", "b"]).map(|index| columns[index]);
    vec![flag + condition * inverse, condition * (flag + ONE)]
}

/// The lanes each of a sponge state's thirteen cells holds, `(lo, hi)`, in the even layout or the odd one, `None`
/// marking a limb that holds no lane: nine rate cells, lanes 0..16 two to a cell then lane 16 in a low limb (even), or
/// lane 0 in a high limb then lanes 1..17 two to a cell (odd), then the capacity lanes 17..25.
pub const fn keccak_cell_lanes(odd: bool) -> [(Option<usize>, Option<usize>); KECCAK_CELLS] {
    let mut lanes = [(None, None); KECCAK_CELLS];
    let mut cell = 0;
    while cell < KECCAK_CELLS {
        lanes[cell] = match (odd, cell) {
            (_, 9..) | (true, 1..) => (Some(2 * cell - 1), Some(2 * cell)),
            (true, _) => (None, Some(0)),
            (false, 8) => (Some(16), None),
            (false, _) => (Some(2 * cell), Some(2 * cell + 1)),
        };
        cell += 1;
    }
    lanes
}

/// A cell limb holding lane `even` in the even layout and `odd` in the odd one, as `flag` selects: `a + flag·(a + b)`,
/// a missing lane being the column `missing`, or zero.
#[cfg_attr(leanvm_fv, inline(never))]
fn layout_limb(even: Option<usize>, odd: Option<usize>, flag: usize, missing: Option<usize>) -> Form {
    let (a, b) = (even.or(missing), odd.or(missing));
    if a == b {
        return a.map_or(constant(ZERO), |a| col(a, 0));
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

#[cfg_attr(leanvm_fv, inline(never))]
fn flushes_keccak() -> Flushes {
    let [pc, fp, free] = cols(KECCAK_HEAD, ["pc", "fp", "free"]);
    let o_m = cols(KECCAK_HEAD, ["o_m0", "o_m1", "o_m2", "o_m3"]);
    let [o_tail, o_b8, o_cap, o_out] = cols(KECCAK_HEAD, ["o_tail", "o_b8", "o_cap", "o_out"]);
    let [in_odd, out_odd, out_two, out_all] = cols(KECCAK_HEAD, ["odd_in", "odd_out", "out_two", "out_all"]);
    let mut flushes = Flushes::default();
    flushes.state_step(pc, fp);
    let operands = o_m
        .into_iter()
        .chain([o_tail, o_b8, o_cap, o_out, in_odd, out_odd, out_two, out_all]);
    flushes.bytecode(pc, KECCAK_CNT_BC, OP_KECCAK, operands.map(|i| col(i, 0)).collect());
    // The thirteen cells read (four addressed ones, the tail run, b8, the cap run), then the thirteen written, each
    // holding its lanes in the layout its flag names: a read cell's free lane is the column `free`, a written one's zero.
    // Output cell 0 is always written, cell 1 when `out_two` is 1, and cells 2..13 when `out_all` is 1.
    let address = |cell: usize| match cell {
        0..4 => prod(fp, o_m[cell], 0),
        4..8 => prod(fp, o_tail, cell as u64 - 4),
        8 => prod(fp, o_b8, 0),
        _ => prod(fp, o_cap, cell as u64 - 9),
    };
    let (even, odd) = (keccak_cell_lanes(false), keccak_cell_lanes(true));
    for (side, lanes, flag, missing) in [(0, KECCAK_IN, in_odd, Some(free)), (1, KECCAK_OUT, out_odd, None)] {
        let lane = |lane: Option<usize>| lane.map(|lane| lanes + lane);
        for cell in 0..KECCAK_CELLS {
            let limb = |e: Option<usize>, o: Option<usize>| layout_limb(lane(e), lane(o), flag, missing);
            let values = [limb(even[cell].0, odd[cell].0), limb(even[cell].1, odd[cell].1)];
            let count = KECCAK_CNT + KECCAK_CELLS * side + cell;
            match (side, cell) {
                (0, _) => flushes.memory(address(cell), count, &values),
                (_, 0) => flushes.memory(prod(fp, o_out, 0), count, &values),
                _ => {
                    let flag = if cell == 1 { out_two } else { out_all };
                    flushes.memory_if(flag, prod(fp, o_out, cell as u64), count, &values);
                }
            }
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
// KECCAK's columns: these, then the input lanes `in_l`, the output lanes `out_l`, a read count `cnt_c` for each cell
// read then each written, and `cnt_bc`. The fifty value lanes are not committed in the table: an input lane is one of
// q_keccak's slots, and the output lanes' claims are the Keccak reduction's claim on the output.
#[rustfmt::skip]
const KECCAK_HEAD: &[&str] = &["pc", "fp", "o_m0", "o_m1", "o_m2", "o_m3", "o_tail", "o_b8", "o_cap", "o_out", "odd_in", "odd_out", "out_two", "out_all", "free"];
const KECCAK_CELLS: usize = 13; // a sponge state, read then written
pub const KECCAK_IN: usize = KECCAK_HEAD.len();
pub const KECCAK_OUT: usize = KECCAK_IN + STATE_LANES;
pub const KECCAK_CNT: usize = KECCAK_OUT + STATE_LANES;
const KECCAK_CNT_BC: usize = KECCAK_CNT + 2 * KECCAK_CELLS;

/// The local KECCAK column riding spare slot `k` (`cpu::keccak_value` in the prover): its
/// committed columns in local order, the ones before the value lanes then the read counts
/// after them.
pub const fn spare_local(k: usize) -> usize {
    if k < KECCAK_IN { k } else { KECCAK_CNT + (k - KECCAK_IN) }
}

/// Slots of the run the committed states occupy, and the ones they leave over.
pub const QKECCAK_SLOTS: usize = STATE_LANES * (crate::hash::ROUNDS / KECCAK_DEPTH);
pub const QKECCAK_SPARE: usize = (1 << log2_ceil(QKECCAK_SLOTS as u64)) - QKECCAK_SLOTS;
// The same guard the prover carries (`cpu::layout`): every spare slot needs a committed column
// of the table to put in it, distinct from the others and not one of the value lanes. It holds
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
/// The reduction weighs nothing on those spare slots, so the stack carries those columns
/// there rather than a block of zeros and a block of its own.
pub fn qkeccak_slot(column: usize) -> Option<usize> {
    let local = column.checked_sub(GLOBAL_COLUMN_BASES[OP_KECCAK])?;
    if let Some(k) = (0..QKECCAK_SPARE).find(|&k| spare_local(k) == local) {
        return Some(QKECCAK_SLOTS + k);
    }
    (KECCAK_IN..KECCAK_OUT).contains(&local).then(|| local - KECCAK_IN)
}

/// `"{prefix}_{index}"` for an index below 100, written without `format!`, which the replay of a proof would otherwise
/// carry into a prover.
fn indexed(prefix: &str, index: usize) -> String {
    assert!(index < 100, "a column index has two digits");
    let mut name = String::from(prefix);
    name.push('_');
    if index >= 10 {
        name.push(char::from(b'0' + (index / 10) as u8));
    }
    name.push(char::from(b'0' + (index % 10) as u8));
    name
}

fn keccak_columns() -> Vec<String> {
    let lanes = |prefix: &'static str| (0..STATE_LANES).map(move |lane| indexed(prefix, lane));
    let counts = (0..2 * KECCAK_CELLS).map(|cell| indexed("cnt", cell));
    let head = KECCAK_HEAD.iter().map(|name| name.to_string());
    head.chain(lanes("in"))
        .chain(lanes("out"))
        .chain(counts)
        .chain(["cnt_bc".to_string()])
        .collect()
}

#[cfg_attr(leanvm_fv, inline(never))]
pub fn tables() -> Vec<Table> {
    let table = |opcode, columns: Vec<String>, flushes, constraints| Table {
        opcode,
        padding: vec![ZERO; columns.len()],
        columns,
        flushes,
        constraints,
    };
    let named = |columns: &[&str]| columns.iter().map(|name| name.to_string()).collect();
    let mut keccak = table(OP_KECCAK, keccak_columns(), flushes_keccak(), |_| vec![]);
    // A padding row is zero, but for KECCAK's output lanes: a padding row permutes zeros.
    let mut output = [0; STATE_LANES];
    keccak_f(&mut output);
    for (padding, lane) in keccak.padding[KECCAK_OUT..].iter_mut().zip(output) {
        *padding = E::new(lane, 0);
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

#[cfg_attr(leanvm_fv, inline(never))]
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
#[cfg_attr(leanvm_fv, inline(never))]
fn column_kappas(log_memory: usize, log_bytecode: usize, table_log_heights: &[usize]) -> Vec<usize> {
    let keccak = keccak_shape(table_log_heights);
    let mut kappas = vec![
        log_memory,
        log_memory,
        log_memory,
        log_bytecode,
        keccak.log_steps + keccak.slot_bits(),
    ];
    for (&height, &width) in table_log_heights.iter().zip(&TABLE_WIDTHS) {
        kappas.extend(vec![height; width]);
    }
    kappas
}

/// The columns with a block of their own in the stack, out of `columns`. A column q_keccak carries gets none: it is
/// one of its slots, 2^height words, whether an input lane or a KECCAK column riding a spare slot (`qkeccak_slot`). An
/// output lane is not committed at all, nothing ever opening it.
fn stacked_blocks(columns: usize) -> Vec<usize> {
    let base = GLOBAL_COLUMN_BASES[OP_KECCAK];
    let outputs = base + KECCAK_OUT..base + KECCAK_OUT + STATE_LANES;
    (0..columns)
        .filter(|column| qkeccak_slot(*column).is_none() && !outputs.contains(column))
        .collect()
}

/// The stack of columns of these log sizes: each stacked column, in column order, with its offset, and the stack's log
/// size, floored at the PCS minimum.
fn stack(kappas: &[usize]) -> (Vec<(usize, u64)>, usize) {
    let blocks = stacked_blocks(kappas.len());
    let block_kappas: Vec<usize> = blocks.iter().map(|&column| kappas[column]).collect();
    let (block_offsets, total_log) = stack_offsets(&block_kappas);
    (
        blocks.into_iter().zip(block_offsets).collect(),
        MIN_STACKED_LOG.max(total_log),
    )
}

/// Every column's placement in the [`stack`] of these log sizes: none for a Keccak output lane.
#[cfg_attr(leanvm_fv, inline(never))]
fn placements(kappas: &[usize], offsets: &[(usize, u64)]) -> Vec<Option<Placement>> {
    let offset = |column: usize| {
        let at = offsets.binary_search_by_key(&column, |&(column, _)| column).ok()?;
        Some(offsets[at].1)
    };
    let placement = |(column, &kappa): (usize, &usize)| {
        let index = match qkeccak_slot(column) {
            Some(slot) => offset(QKECCAK)? + ((slot as u64) << kappa),
            None => offset(column)?,
        };
        Some(Placement {
            variables: kappa,
            index,
        })
    };
    kappas.iter().enumerate().map(placement).collect()
}

/// The stack of the smallest execution of a bytecode of `2^log_bytecode` instructions: the least memory, every table at
/// its floor. A recursion guest, whose children are proofs of its own bytecode, need open no smaller one.
pub fn min_execution_stacked_log(log_bytecode: usize) -> usize {
    stack(&column_kappas(MIN_LOG_MEMORY, log_bytecode, &TABLE_LOG_FLOORS)).1
}

/// The push side's blocks of each table, and the constraints of every table: what a replay, which builds no
/// [`tables`], needs of them (`the_constants_match_the_tables`).
pub(crate) const PUSH_BLOCKS: [usize; N_TABLES] = [5, 5, 3, 5, 5, 28];
pub(crate) const N_CONSTRAINTS: usize = 2;

/// Each table's columns with a block of their own in the stack ([`stacked_blocks`]): the KECCAK table's but the input
/// lanes and the spare slots' columns, which q_keccak carries, and the output lanes, which are not committed.
const STACKED_WIDTHS: [usize; N_TABLES] = {
    let mut widths = TABLE_WIDTHS;
    widths[OP_KECCAK] -= 2 * STATE_LANES + QKECCAK_SPARE;
    widths
};

/// The layout's sizes alone, with [`build_layout`]'s checks of the announced ones: all a replay needs.
pub(crate) struct Sizes {
    pub log_memory: usize,
    pub log_bytecode: usize,
    pub stack_log: usize,
    pub table_log_heights: Vec<usize>,
    pub keccak: KeccakShape,
}

#[cfg_attr(leanvm_fv, inline(never))]
pub(crate) fn sizes(bytecode_len: usize, log_memory: u64, table_rows: &[u64]) -> Result<Sizes, VerifierError> {
    let log_bytecode = log2_strict(bytecode_len as u64)?;
    require(
        (MIN_LOG_MEMORY as u64..=MAX_LOG_MEMORY as u64).contains(&log_memory)
            && table_rows.iter().all(|&rows| rows <= 1 << MAX_TABLE_LOG)
            && (BUS_BITS..=MAX_LOG_BYTECODE + BUS_BITS).contains(&log_bytecode),
        VerifierError::AnnouncedTableSizes,
    )?;
    let log_bytecode = log_bytecode - BUS_BITS;
    let log_memory = log_memory as usize;
    let table_log_heights = table_log_heights(table_rows);
    let keccak = keccak_shape(&table_log_heights);
    // The stack's words, a block per stacked column: memory's three, the bytecode's and q_keccak's, then each table's.
    let q_keccak = keccak.log_steps + keccak.slot_bits();
    let mut words = (3 << log_memory) + (1 << log_bytecode) + (1 << q_keccak);
    for (&columns, &height) in STACKED_WIDTHS.iter().zip(&table_log_heights) {
        words += (columns as u64) << height;
    }
    let stack_log = MIN_STACKED_LOG.max(log2_ceil(words));
    Ok(Sizes {
        log_memory,
        log_bytecode,
        stack_log,
        table_log_heights,
        keccak,
    })
}

#[cfg_attr(leanvm_fv, inline(never))]
pub fn build_layout<'a>(
    bytecode: &'a Bytecode,
    log_memory: u64,
    table_rows: &[u64],
) -> Result<Layout<'a>, VerifierError> {
    let sizes = sizes(bytecode.len(), log_memory, table_rows)?;
    let kappas = column_kappas(sizes.log_memory, sizes.log_bytecode, &sizes.table_log_heights);
    let placements = placements(&kappas, &stack(&kappas).0);
    let tables = tables();
    let [push, pull, count] = table_bus_blocks(&tables, &sizes.table_log_heights, table_rows);
    Ok(Layout {
        log_memory: sizes.log_memory,
        log_bytecode: sizes.log_bytecode,
        bytecode,
        tables,
        push,
        pull,
        count,
        placements,
        stack_log: sizes.stack_log,
        table_log_heights: sizes.table_log_heights,
        keccak: sizes.keccak,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bus::{bus_block_sizes, framework_log_rows};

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
        let kappas = column_kappas(MAX_LOG_MEMORY, MAX_LOG_BYTECODE, &table_log_heights);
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

    /// The stacked claims a replay bounds at compile time are the walk's, at the smallest and the largest sizes.
    #[test]
    fn execution_stacked_claims_counts_the_walks_claims() {
        for (log_memory, log_bytecode, rows) in [
            (MIN_LOG_MEMORY, 1, TABLE_LOG_FLOORS.map(|_| 1)),
            (MAX_LOG_MEMORY, MAX_LOG_BYTECODE, [1 << MAX_TABLE_LOG; N_TABLES]),
        ] {
            let heights = table_log_heights(&rows);
            let kappas = column_kappas(log_memory, log_bytecode, &heights);
            let placements = placements(&kappas, &stack(&kappas).0);
            let tables = GLOBAL_COLUMN_BASES
                .into_iter()
                .zip(TABLE_WIDTHS)
                .flat_map(|(base, width)| base..base + width);
            let output = (keccak_shape(&heights).segments() > 1).then_some(QKECCAK);
            let columns = [MEMORY_0, MEMORY_1, MEMORY_FINAL_COUNTERS, BYTECODE_FINAL_COUNTERS]
                .into_iter()
                .chain(tables)
                .chain([MEMORY_0, MEMORY_1])
                .chain(output)
                .filter(|&column| placements[column].is_some());
            assert_eq!(columns.count() + 2, crate::EXECUTION_STACKED_CLAIMS);
        }
    }

    /// The stack's log size [`sizes`] sums is the one [`stack`] lays out.
    #[test]
    fn sizes_stack_log_is_the_stacks() {
        let bytecode_len = |log: usize| 1 << (log + BUS_BITS);
        for (log_memory, log_bytecode, rows) in [
            (MIN_LOG_MEMORY, 1, [1; N_TABLES]),
            (20, 14, [3 << 16, 1, 5000, 1 << 18, 7, 1 << 12]),
            (MAX_LOG_MEMORY, MAX_LOG_BYTECODE, [1 << MAX_TABLE_LOG; N_TABLES]),
        ] {
            let sizes = sizes(bytecode_len(log_bytecode), log_memory as u64, &rows).expect("sizes in range");
            let kappas = column_kappas(log_memory, log_bytecode, &table_log_heights(&rows));
            assert_eq!(sizes.stack_log, stack(&kappas).1);
        }
    }

    #[test]
    fn the_constants_match_the_tables() {
        let tables = tables();
        for (index, table) in tables.iter().enumerate() {
            assert_eq!(table.opcode, index);
            assert_eq!(table.width(), TABLE_WIDTHS[index]);
            assert_eq!(table.flushes.push.len(), PUSH_BLOCKS[index]);
        }
        assert_eq!(tables.iter().map(Table::n_constraints).sum::<usize>(), N_CONSTRAINTS);
    }
}

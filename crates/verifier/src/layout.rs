//! The instruction tables, their links, and where every committed column sits in the stack.

use crate::bytecode::{Bytecode, KECCAK_BYTECODE_FLAG_SLOT};
use crate::field::E;
use crate::hash::{STATE_LANES, keccak_f};
use crate::keccak::{
    INPUT_WORDS, IW_FILL_LO, KeccakShape, OUTPUT_WORDS, VALUE_AT, VALUE_BYTES, output_words, value_word, window_word,
};
use crate::multilinear::{Placement, log2_ceil, log2_strict, stack_offsets};
use crate::whir::INITIAL_FOLDING_FACTOR;
use crate::{VerifierError, require};
use std::collections::BTreeMap;
use std::ops::Add;

/// The stacked program has `2^BYTECODE_SLOT_BITS` slots per instruction.
pub const BYTECODE_SLOT_BITS: usize = 4;

/// The opcode's slot: the link reads slots 1 and 2 as the program's address and presence columns, slot 0 unused, and
/// the operands follow (§sec:link-targets, §sec:e2e-bc).
pub const OPCODE_SLOT: usize = 3;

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

    /// The monomials and their coefficients: `[]` is 1, `[i]` is `x_i`, `[i, j]` is `x_i·x_j`.
    pub fn terms(&self) -> impl Iterator<Item = (&[usize], E)> {
        self.terms.iter().map(|(monomial, &c)| (monomial.as_slice(), c))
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

/// The proof system's version, leading the Fiat-Shamir IV's preimage so that no two versions share a
/// transcript. Its length is fixed and Keccak's padding binds the preimage's, so the bytecode that
/// follows needs no length field of its own. Nothing derives it from the constants below: any change
/// to the constraint system bumps it by hand. Mirrored in `formal/Statement/Verifier/Lib.lean`.
pub const TAG: &[u8] = b"leanvm-v1";

// The columns no instruction table owns. They come first in the global column numbering, the tables after.
pub const NUM_GLOBAL_COLUMNS: usize = 4;
pub const MEMORY_0: usize = 0;
pub const MEMORY_1: usize = 1;
pub const MEMORY_2: usize = 2;
pub const QKECCAK: usize = 3;

pub const K_BITS: usize = 64;

/// The Keccak reduction commits a step's state every `KECCAK_DEPTH` rounds but the output, a lane per slot of
/// `q_keccak` and a word per step: lane `l` of the state after `KECCAK_DEPTH·m` rounds is slot `25m + l`.
pub const KECCAK_DEPTH: usize = 12;
pub const KECCAK_MIN_STEPS_LOG: usize = 9; // the reduction is sized for at least one block of 512 steps

/// The bounds the announced sizes are first checked against, as logs: a table's rows, the memory and the bytecode. The
/// link's pointer width (`pointer_width`, at most `MAX_POINTER_WIDTH = 24` bits) then binds tighter: an execution
/// verifies only with at most `2^24` cells of memory and `2^24` instructions, and fewer than `2^24` cycles in all.
pub const MAX_TABLE_LOG: usize = 30;
/// The least memory a proof announces, as a log: the public input's two cells.
pub const MIN_LOG_MEMORY: usize = 1;
pub const MAX_LOG_MEMORY: usize = 30;
/// The largest bytecode, as a log of its instructions.
pub const MAX_LOG_BYTECODE: usize = 30;
/// The PCS's least and largest stacks, as logs.
pub const MIN_STACKED_LOG: usize = 16;
pub const MAX_STACKED_LOG: usize = 30;

pub struct Layout<'a> {
    pub log_memory: usize,
    pub log_bytecode: usize,
    pub bytecode: &'a Bytecode,
    pub tables: Vec<Table>,
    pub table_rows: Vec<u64>,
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

/// A row's step of the state chain: its cycle pointer, its `(pc, fp)`, and the successor state it derives.
#[derive(Clone, Debug)]
pub struct StateLink {
    pub cycle: usize,
    pub pc: usize,
    pub fp: usize,
    pub next: [Form; 2],
}

/// A row's read of the program: its pointer, its `pc`, its opcode, and each operand equation `Σ_{s ∈ slots} BC_s = form`
/// it checks against its instruction, weighed by the first slot's challenge. A slot no equation names is read only
/// through the accesses' [`Read`]s.
#[derive(Clone, Debug)]
pub struct BytecodeLink {
    pub pointer: usize,
    pub pc: usize,
    pub opcode: usize,
    pub operands: Vec<(Vec<usize>, Form)>,
}

/// A term of an access's value that the row reads where one of its pointers points, rather than from its columns.
#[derive(Clone, Debug)]
pub enum Read {
    /// `scale·word(σ)`, the word in the cell the row's pointer column `pointer` names; `scale` has degree at most one.
    Word { pointer: usize, scale: Form },
    /// `scale·BC_slot(σ_bc)`, a slot of the row's instruction.
    Slot { slot: usize, scale: E },
    /// `scale·fp·BC_slot(σ_bc)`.
    Frame { slot: usize, scale: E },
    /// `scale·pc·BC_slot(σ_bc)`, where `pc = g^{σ_bc}`.
    Pc { slot: usize, scale: E },
}

/// A row's memory access: its pointer and how far past the pointer's cell it reads, the column gating it if any, the
/// address, and the word `c_0 + y·c_1 + y^2·c_2`. The address is `address + g^e·fp·BC_slot(σ_bc)` for `frame = Some((slot, e))`,
/// and the word is `value + Σ reads`.
#[derive(Clone, Debug)]
pub struct Access {
    pub pointer: usize,
    pub shift: usize,
    pub gate: Option<usize>,
    pub address: Form,
    pub frame: Option<(usize, u64)>,
    pub value: Form,
    pub reads: Vec<Read>,
}

/// Everything a table links, over its own local column indices.
#[derive(Clone, Debug, Default)]
pub struct Links {
    state: Option<StateLink>,
    bytecode: Option<BytecodeLink>,
    pub memory: Vec<Access>,
}

/// `y`, the generator of `E` over `K`: a word is `c_0 + y·c_1 + y^2·c_2`.
pub const Y: E = E::new(0, 1, 0);
/// `y^2`.
pub const Y2: E = E::new(0, 0, 1);

impl Links {
    fn state_derived(&mut self, cycle: usize, pc: usize, fp: usize, npc: Form, nfp: Form) {
        self.state = Some(StateLink {
            cycle,
            pc,
            fp,
            next: [npc, nfp],
        });
    }

    fn state_step(&mut self, cycle: usize, pc: usize, fp: usize) {
        self.state_derived(cycle, pc, fp, col(pc, 1), col(fp, 0));
    }

    fn bytecode(&mut self, pc: usize, pointer: usize, opcode: usize, operands: Vec<(Vec<usize>, Form)>) {
        self.bytecode = Some(BytecodeLink {
            pointer,
            pc,
            opcode,
            operands,
        });
    }

    /// The access to the cell `shift` past the one `pointer` names, when the column `gate` is 1 if there is one; at
    /// 0 the access takes part in no link. A gated access reads nothing: its coefficients already hold the gate.
    #[allow(clippy::too_many_arguments)]
    fn access(
        &mut self,
        pointer: usize,
        shift: usize,
        gate: Option<usize>,
        address: Form,
        frame: Option<(usize, u64)>,
        value: Form,
        reads: Vec<Read>,
    ) {
        assert!(gate.is_none() || (frame.is_none() && reads.is_empty()));
        self.memory.push(Access {
            pointer,
            shift,
            gate,
            address,
            frame,
            value,
            reads,
        });
    }

    /// An ungated access to the cell at `fp·BC_slot(σ_bc)`.
    fn framed(&mut self, pointer: usize, slot: usize, value: Form, reads: Vec<Read>) {
        self.access(pointer, 0, None, Form::default(), Some((slot, 0)), value, reads);
    }

    pub fn state(&self) -> &StateLink {
        self.state.as_ref().expect("every table steps the state")
    }

    pub fn bytecode_link(&self) -> &BytecodeLink {
        self.bytecode.as_ref().expect("every table reads the program")
    }

    /// The pointer columns, in the order Hotwire numbers them: the cycle, the bytecode, then each access's pointer
    /// in order of first use.
    pub fn pointers(&self) -> Vec<usize> {
        let mut out = vec![self.state().cycle, self.bytecode_link().pointer];
        for access in &self.memory {
            if !out[2..].contains(&access.pointer) {
                out.push(access.pointer);
            }
        }
        out
    }

    /// The largest shift any access takes.
    pub fn max_shift(&self) -> usize {
        self.memory.iter().map(|a| a.shift).max().unwrap_or(0)
    }
}

/// One instruction's table: its columns, its links, its constraints.
pub struct Table {
    /// Also its index in the table list, so `g^opcode` is its bytecode tag.
    pub opcode: usize,
    pub columns: Vec<String>,
    /// The row a padding row holds.
    pub padding: Vec<E>,
    pub links: Links,
    pub constraints: fn(&[E]) -> Vec<E>,
}

impl Table {
    pub fn n_constraints(&self) -> usize {
        (self.constraints)(&vec![E::ZERO; self.width()]).len()
    }

    pub fn width(&self) -> usize {
        self.columns.len()
    }
}

fn word(pointer: usize) -> Read {
    Read::Word {
        pointer,
        scale: constant(E::ONE),
    }
}

// The operands of XOR, MUL, SET, DEREF and JUMP sit in bytecode slots 4 to 8, in the order the ISA lists them.

fn links_arith(opcode: usize, multiply: bool) -> Links {
    let columns = if multiply { MUL_COLUMNS } else { XOR_COLUMNS };
    let [pc, fp, ix_a, ix_b, ix_c, ix_bc, ix_cycle] =
        cols(columns, ["pc", "fp", "ix_a", "ix_b", "ix_c", "ix_bc", "ix_cycle"]);
    let mut links = Links::default();
    links.state_step(ix_cycle, pc, fp);
    links.bytecode(pc, ix_bc, opcode, vec![]);
    if multiply {
        // `a` is committed, `b` is read where its pointer points, and `c = a·b` is linear in that read.
        let [a0, a1, a2] = cols(columns, ["a_0", "a_1", "a_2"]);
        let a = col(a0, 0) + Form::term(vec![a1], Y) + Form::term(vec![a2], Y2);
        links.framed(ix_a, 4, a.clone(), vec![]);
        links.framed(ix_b, 5, Form::default(), vec![word(ix_b)]);
        links.framed(
            ix_c,
            6,
            Form::default(),
            vec![Read::Word {
                pointer: ix_b,
                scale: a,
            }],
        );
    } else {
        links.framed(ix_a, 4, Form::default(), vec![word(ix_a)]);
        links.framed(ix_b, 5, Form::default(), vec![word(ix_b)]);
        links.framed(ix_c, 6, Form::default(), vec![word(ix_a), word(ix_b)]);
    }
    links
}

fn links_set() -> Links {
    let [pc, fp, ix, ix_bc, ix_cycle] = cols(SET_COLUMNS, ["pc", "fp", "ix", "ix_bc", "ix_cycle"]);
    let mut links = Links::default();
    links.state_step(ix_cycle, pc, fp);
    links.bytecode(pc, ix_bc, OP_SET, vec![]);
    // The stored immediate's three limbs are slots 5, 6 and 7 of the instruction.
    let immediate = vec![
        Read::Slot { slot: 5, scale: E::ONE },
        Read::Slot { slot: 6, scale: Y },
        Read::Slot { slot: 7, scale: Y2 },
    ];
    links.framed(ix, 4, Form::default(), immediate);
    links
}

fn links_deref() -> Links {
    let [pc, fp, ptr, o2, s] = cols(DEREF_COLUMNS, ["pc", "fp", "ptr", "o2", "s"]);
    let [ix_ptr, ix_target, ix_local, ix_bc, ix_cycle] =
        cols(DEREF_COLUMNS, ["ix_ptr", "ix_target", "ix_local", "ix_bc", "ix_cycle"]);
    let mut links = Links::default();
    links.state_step(ix_cycle, pc, fp);
    // `s = f_pc + f_fp`, which is 1 exactly when a flag is set.
    links.bytecode(
        pc,
        ix_bc,
        OP_DEREF,
        vec![(vec![5], col(o2, 0)), (vec![7, 8], col(s, 0))],
    );
    links.framed(ix_ptr, 4, col(ptr, 0), vec![]);
    // v2 = (1 + s)*v3 + f_pc*(g^2*pc) + f_fp*fp: only the low limb takes the two K-valued sources.
    let store = vec![
        Read::Word {
            pointer: ix_local,
            scale: constant(E::ONE) + col(s, 0),
        },
        Read::Pc {
            slot: 7,
            scale: gpow(2),
        },
        Read::Frame { slot: 8, scale: E::ONE },
    ];
    links.access(ix_target, 0, None, prod(ptr, o2, 0), None, Form::default(), store);
    links.framed(ix_local, 6, Form::default(), vec![word(ix_local)]);
    links
}

fn links_jump() -> Links {
    let [pc, fp, cond, dest, frame, pc_next, fp_next] = cols(
        JUMP_COLUMNS,
        ["pc", "fp", "v_cond", "v_pc", "v_fp", "pc_next", "fp_next"],
    );
    let [ix_c, ix_d, ix_f, ix_bc, ix_cycle] = cols(JUMP_COLUMNS, ["ix_c", "ix_d", "ix_f", "ix_bc", "ix_cycle"]);
    let mut links = Links::default();
    // The successor is committed, so the state link stays affine; the identities tie it to the jump.
    links.state_derived(ix_cycle, pc, fp, col(pc_next, 0), col(fp_next, 0));
    links.bytecode(pc, ix_bc, OP_JUMP, vec![]);
    // The three words are K-valued on every row, taken or not: committed as one limb, the others zero.
    links.framed(ix_c, 4, col(cond, 0), vec![]);
    links.framed(ix_d, 5, col(dest, 0), vec![]);
    links.framed(ix_f, 6, col(frame, 0), vec![]);
    links
}

/// `b = [cond ≠ 0]` by its inverse `w`, and the successor `b·(v_pc, v_fp) + (1 + b)·(g·pc, fp)` (§sec:tab-jump).
fn jump_constraints(columns: &[E]) -> Vec<E> {
    let [pc, fp, condition, dest, frame, pc_next, fp_next, inverse, flag] = cols(
        JUMP_COLUMNS,
        ["pc", "fp", "v_cond", "v_pc", "v_fp", "pc_next", "fp_next", "w", "b"],
    )
    .map(|index| columns[index]);
    let untaken = flag + E::ONE;
    vec![
        flag + condition * inverse,
        condition * untaken,
        pc_next + flag * dest + untaken * gpow(1) * pc,
        fp_next + flag * frame + untaken * fp,
    ]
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

/// The local column holding input bytes `[from, to)` under `val`, a run within one lane: the input lane if it is the
/// whole lane, else a value word; `None` for an empty run.
const fn value_column(from: usize, to: usize) -> Option<usize> {
    if from >= to {
        None
    } else if from.is_multiple_of(8) && to == from + 8 {
        Some(KECCAK_IN + from / 8)
    } else {
        Some(KECCAK_INW + value_word(from, to))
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
    value_column(from, to)
}

/// The columns cell `k` of the two value slots holds under `val`, its two limbs, a missing one zero: slot `x_s` (cells
/// `2s`, `2s + 1`) input bytes `VALUE_AT[s]..` at its bytes `0..VALUE_BYTES`, zero from there to byte 32.
pub fn keccak_slot_limbs(k: usize) -> [Option<usize>; 2] {
    let (at, end) = (VALUE_AT[k / 2] + 16 * (k % 2), VALUE_AT[k / 2] + VALUE_BYTES);
    let limb = |j: usize| {
        let from = at + 8 * j;
        value_column(from, if from + 8 < end { from + 8 } else { end })
    };
    [limb(0), limb(1)]
}

/// Under the placed write `place = 2c`, the local columns whose sum is limb `k` of the two cells written: the output's
/// windows, `fill0`, and `fill1` and the input words holding its low bytes.
pub fn keccak_place_limb(c: usize, k: usize) -> impl Iterator<Item = usize> {
    let o = 2 * (c % 4);
    let fill_lo = |b: usize| (b > 0 && b < 8).then(|| KECCAK_INW + IW_FILL_LO + b / 2 - 1);
    let fill1 = (o + 2 < 8).then_some(KECCAK_FILL1_COL);
    let w = |s: isize| Some(KECCAK_OUT + window_word(s));
    let limbs = [
        [w(-(o as isize)), fill_lo(o), None],
        [w(8 - o as isize), None, None],
        [w(16 - o as isize), fill1, fill_lo(o + 2)],
        [Some(KECCAK_FILL0_COL), None, None],
    ];
    // From byte 8 the write moves a limb up, and limb 0 is the one it leaves.
    let limb = match (c < 4, k) {
        (true, _) => limbs[k],
        (false, 0) => limbs[3],
        (false, _) => limbs[k - 1],
    };
    limb.into_iter().flatten()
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

/// The bytecode slot of KECCAK's offset operand `i`, in the order `m0..m3, tail, b8, cap, out, x0, x1`.
pub const fn keccak_offset_slot(i: usize) -> usize {
    OPCODE_SLOT + 1 + i
}

/// The offset operand of the output run, an index into the order of [`keccak_offset_slot`].
pub const KECCAK_OPERAND_OUT: usize = 7;

/// Per cell a `KECCAK` reads, the nine message cells, the four capacity cells, then the two value slots' four cells,
/// its offset operand (in the order of [`keccak_offset_slot`]) and the step past the operand's cell.
#[rustfmt::skip]
pub const KECCAK_READ_PARTS: [(usize, usize); KECCAK_READ_CELLS] = [
    (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (4, 1), (4, 2), (4, 3), (5, 0), (6, 0), (6, 1), (6, 2), (6, 3),
    (8, 0), (8, 1), (9, 0), (9, 1),
];

fn links_keccak() -> Links {
    let [pc, fp, flag_word, fill, o_out] = cols(KECCAK_HEAD, ["pc", "fp", "F", "fill", "o_out"]);
    let flag = |k: usize| KECCAK_INW + k;
    let [in_odd, out_odd, out_two, out_all, val] = [
        KECCAK_FLAG_IN_ODD,
        KECCAK_FLAG_OUT_ODD,
        KECCAK_FLAG_OUT_TWO,
        KECCAK_FLAG_OUT_ALL,
        KECCAK_FLAG_VAL,
    ]
    .map(flag);
    let place: [usize; 8] = std::array::from_fn(|c| flag(KECCAK_FLAG_PLACE + c));
    let input = |lane: usize| KECCAK_IN + lane;
    let out = |w: usize| KECCAK_OUT + w;
    let mut links = Links::default();
    links.state_step(KECCAK_CYCLE, pc, fp);
    // The read offsets ride the instruction alone; `out` and the flag word are committed.
    let operands = vec![
        (vec![keccak_offset_slot(KECCAK_OPERAND_OUT)], col(o_out, 0)),
        (vec![KECCAK_BYTECODE_FLAG_SLOT], col(flag_word, 0)),
    ];
    links.bytecode(pc, KECCAK_IX_BC, OP_KECCAK, operands);
    // The cells read: the nine message cells, each holding its lanes in the layout `in_odd` names (a limb with no lane
    // `fill`) plus `keccak_limb_terms`, then the four capacity cells, then the two value slots' four cells. A cell's
    // pointer is its operand's, `KECCAK_IX + operand`, read `step` cells further.
    let (even, odd) = (keccak_cell_lanes(false), keccak_cell_lanes(true));
    let read = |links: &mut Links, cell: usize, value: Form| {
        let (operand, step) = KECCAK_READ_PARTS[cell];
        let frame = Some((keccak_offset_slot(operand), step as u64));
        links.access(KECCAK_IX + operand, step, None, Form::default(), frame, value, vec![]);
    };
    let word = |lo: Form, hi: Form| {
        let mut value = lo;
        value.add_scaled(&hi, Y);
        value
    };
    for cell in 0..KECCAK_STATE_CELLS {
        let limb = |e: Option<usize>, o: Option<usize>, high: bool| {
            let lane = |lane: Option<usize>| lane.map(input);
            let terms = keccak_limb_terms(cell, high).map(|c| prod(val, c, 0));
            layout_limb(lane(e), lane(o), in_odd, Some(fill)) + Form::sum(terms)
        };
        let value = word(
            limb(even[cell].0, odd[cell].0, false),
            limb(even[cell].1, odd[cell].1, true),
        );
        read(&mut links, cell, value);
    }
    for k in 0..KECCAK_SLOT_CELLS {
        let [lo, hi] = keccak_slot_limbs(k).map(|c| c.map_or(constant(E::ZERO), |c| prod(val, c, 0)));
        read(&mut links, KECCAK_STATE_CELLS + k, word(lo, hi));
    }
    // The writes, at the output run's pointer `cell` cells further: the output state's cells in the layout `out_odd`
    // names, a limb with no lane zero: cell 0 always, cell 1 under `out_two` or `out_all` (one access gated by each,
    // which never both hold), the rest under `out_all`. A placed write `place = 2c`, a two-cell write in the even
    // layout, writes the output's 18 bytes at byte 2c and the cells' other bytes, `fill0` and `fill1`'s: limb `k`
    // leaves its default, output lane `k`, for `keccak_place_limb`'s.
    let placed = |base: Form, k: usize| {
        let mut form = base;
        for (c, &f) in place.iter().enumerate() {
            form = form + prod(f, out(k), 0);
            form = form + Form::sum(keccak_place_limb(c, k).map(|column| prod(f, column, 0)));
        }
        form
    };
    let pointer = KECCAK_IX + KECCAK_OPERAND_OUT;
    for cell in 0..KECCAK_STATE_CELLS {
        let lane = |l: Option<usize>| l.map(out);
        let lo = layout_limb(lane(even[cell].0), lane(odd[cell].0), out_odd, None);
        let hi = layout_limb(lane(even[cell].1), lane(odd[cell].1), out_odd, None);
        let address = prod(fp, o_out, cell as u64);
        match cell {
            0 => links.access(
                pointer,
                cell,
                None,
                address,
                None,
                word(placed(lo, 0), placed(hi, 1)),
                vec![],
            ),
            1 => {
                for gate in [out_two, out_all] {
                    let value = word(placed(lo.clone(), 2), placed(hi.clone(), 3));
                    links.access(pointer, cell, Some(gate), address.clone(), None, value, vec![]);
                }
            }
            _ => links.access(pointer, cell, Some(out_all), address, None, word(lo, hi), vec![]),
        }
    }
    links
}

pub const OP_XOR: usize = 0;
pub const OP_MUL: usize = 1;
pub const OP_SET: usize = 2;
pub const OP_DEREF: usize = 3;
pub const OP_JUMP: usize = 4;
pub const OP_KECCAK: usize = 5;
pub const N_TABLES: usize = 6;

const XOR_COLUMNS: &[&str] = &["pc", "fp", "ix_a", "ix_b", "ix_c", "ix_bc", "ix_cycle"];
const MUL_COLUMNS: &[&str] = &[
    "pc", "fp", "a_0", "a_1", "a_2", "ix_a", "ix_b", "ix_c", "ix_bc", "ix_cycle",
];
const SET_COLUMNS: &[&str] = &["pc", "fp", "ix", "ix_bc", "ix_cycle"];
#[rustfmt::skip]
const DEREF_COLUMNS: &[&str] = &["pc", "fp", "ptr", "o2", "s", "ix_ptr", "ix_target", "ix_local", "ix_bc", "ix_cycle"];
#[rustfmt::skip]
const JUMP_COLUMNS: &[&str] = &["pc", "fp", "v_cond", "v_pc", "v_fp", "pc_next", "fp_next", "w", "b", "ix_c", "ix_d", "ix_f", "ix_bc", "ix_cycle"];
// KECCAK's columns: these, then the input lanes `in_l` (q_keccak's slots), the output words (`keccak::output_words`),
// the input words (`keccak::input_words`: the flags, bits of `F`, then words of the input lanes and `fill1`), the ten
// operand pointers (`KECCAK_IX..KECCAK_IX + 10`, in the order of `keccak_offset_slot`), `ix_bc` and `ix_cycle`. The
// output and input words are not committed: their claims go to the Keccak reduction. The head and the first pointers
// ride q_keccak's spare slots (`spare_local`), `F` and `fill1` at `keccak::FLAG_SLOT` and `keccak::FILL_SLOT`.
const KECCAK_HEAD: &[&str] = &["pc", "fp", "F", "fill1", "o_out", "fill", "fill0"];
/// The message cells a `KECCAK` reads: a block's nine.
pub const KECCAK_READS: usize = 9;
/// The capacity cells a `KECCAK` reads, lanes 17..25 two to a cell.
pub const KECCAK_CAP_CELLS: usize = 4;
/// The cells a state takes in memory, which a `KECCAK` under `out_all` writes: its rate in a layout, then its capacity.
pub const KECCAK_STATE_CELLS: usize = KECCAK_READS + KECCAK_CAP_CELLS;
/// The cells of a `KECCAK`'s two value slots, two each.
pub const KECCAK_SLOT_CELLS: usize = 4;
/// The cells a `KECCAK` reads: a state's, then the value slots'.
pub const KECCAK_READ_CELLS: usize = KECCAK_STATE_CELLS + KECCAK_SLOT_CELLS;
/// `KECCAK`'s flags, bit `k` of its flag word `F`: the message cells' layout, the written state's, its cells 0 and 1
/// written, all thirteen written.
pub const KECCAK_FLAG_IN_ODD: usize = 0;
pub const KECCAK_FLAG_OUT_ODD: usize = 1;
pub const KECCAK_FLAG_OUT_TWO: usize = 2;
pub const KECCAK_FLAG_OUT_ALL: usize = 3;
/// Input bytes 40 to 58 and 58 to 76 are the values in the slots `o_x0` and `o_x1`.
pub const KECCAK_FLAG_VAL: usize = 4;
/// The eight placed writes, `place = 2c` at `KECCAK_FLAG_PLACE + c`.
pub const KECCAK_FLAG_PLACE: usize = 5;
pub const KECCAK_FLAGS: usize = 13;
/// The columns of the flag word and of `fill1`.
pub const KECCAK_FLAG_COL: usize = col_index(KECCAK_HEAD, "F");
pub const KECCAK_FILL1_COL: usize = col_index(KECCAK_HEAD, "fill1");
/// The columns of the read limb with no lane and of a placed write's untouched limb.
pub const KECCAK_FILL_COL: usize = col_index(KECCAK_HEAD, "fill");
pub const KECCAK_FILL0_COL: usize = col_index(KECCAK_HEAD, "fill0");
pub const KECCAK_IN: usize = KECCAK_HEAD.len();
pub const KECCAK_OUT: usize = KECCAK_IN + STATE_LANES;
pub const KECCAK_INW: usize = KECCAK_OUT + OUTPUT_WORDS;
/// The operand pointers, `ix_m0` to `ix_x1`.
pub const KECCAK_IX: usize = KECCAK_INW + INPUT_WORDS;
/// A `KECCAK`'s offset operands, each a pointer.
pub const KECCAK_OPERANDS: usize = 10;
const _: () = assert!(keccak_offset_slot(KECCAK_OPERANDS) == KECCAK_BYTECODE_FLAG_SLOT);
const KECCAK_IX_BC: usize = KECCAK_IX + KECCAK_OPERANDS;
const KECCAK_CYCLE: usize = KECCAK_IX_BC + 1;

/// The local KECCAK column riding spare slot `k` ([`keccak_column`]): its committed columns in local order, the head's
/// then the pointers.
pub const fn spare_local(k: usize) -> usize {
    if k < KECCAK_IN { k } else { KECCAK_IX + (k - KECCAK_IN) }
}

/// Slots of the run the committed states occupy, and the ones they leave over.
pub const QKECCAK_SLOTS: usize = STATE_LANES * (crate::hash::ROUNDS / KECCAK_DEPTH);
pub const QKECCAK_SPARE: usize = (1 << log2_ceil(QKECCAK_SLOTS as u64)) - QKECCAK_SLOTS;
// Every spare slot needs a committed column of the table to put in it, distinct from the others and neither an input
// lane nor a word. It holds at this depth, not at every divisor of 24, and the provers carry the same guard.
const _: () = {
    let mut k = 0;
    while k < QKECCAK_SPARE {
        let local = spare_local(k);
        assert!(k == 0 || spare_local(k - 1) < local);
        assert!(local < KECCAK_IN || (local >= KECCAK_IX && local < TABLE_WIDTHS[OP_KECCAK]));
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
/// `stack_blocks` leaves out.
pub fn keccak_column(column: usize) -> Option<KeccakColumn> {
    if let Some(slot) = qkeccak_slot(column) {
        return Some(KeccakColumn::Slot(slot));
    }
    let local = column.checked_sub(GLOBAL_COLUMN_BASES[OP_KECCAK])?;
    (KECCAK_OUT..KECCAK_IX)
        .contains(&local)
        .then_some(KeccakColumn::Virtual)
}

fn keccak_columns() -> Vec<String> {
    let lanes = (0..STATE_LANES).map(|lane| format!("in_{lane}"));
    let pointers =
        ["m0", "m1", "m2", "m3", "tail", "b8", "cap", "out", "x0", "x1"].map(|operand| format!("ix_{operand}"));
    let head = KECCAK_HEAD.iter().map(|name| name.to_string());
    head.chain(lanes)
        .chain((0..OUTPUT_WORDS).map(|w| format!("out_{w}")))
        .chain((0..INPUT_WORDS).map(|v| format!("inw_{v}")))
        .chain(pointers)
        .chain(["ix_bc".to_string(), "ix_cycle".to_string()])
        .collect()
}

pub fn tables() -> Vec<Table> {
    let table = |opcode, columns: Vec<String>, links, constraints| Table {
        opcode,
        padding: vec![E::ZERO; columns.len()],
        columns,
        links,
        constraints,
    };
    let named = |columns: &[&str]| columns.iter().map(|name| name.to_string()).collect();
    let mut keccak = table(OP_KECCAK, keccak_columns(), links_keccak(), |_| vec![]);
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
        table(OP_XOR, named(XOR_COLUMNS), links_arith(OP_XOR, false), |_| vec![]),
        table(OP_MUL, named(MUL_COLUMNS), links_arith(OP_MUL, true), |_| vec![]),
        table(OP_SET, named(SET_COLUMNS), links_set(), |_| vec![]),
        table(OP_DEREF, named(DEREF_COLUMNS), links_deref(), |_| vec![]),
        table(OP_JUMP, named(JUMP_COLUMNS), links_jump(), jump_constraints),
        keccak,
    ]
}

pub const TABLE_WIDTHS: [usize; N_TABLES] = [
    XOR_COLUMNS.len(),
    MUL_COLUMNS.len(),
    SET_COLUMNS.len(),
    DEREF_COLUMNS.len(),
    JUMP_COLUMNS.len(),
    KECCAK_CYCLE + 1,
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

/// Every column's log size, in global order: the memory's, q_keccak's, then each table's block.
fn column_kappas(tables: &[Table], log_memory: usize, table_log_heights: &[usize]) -> Vec<usize> {
    let keccak = keccak_shape(table_log_heights);
    let mut kappas = vec![
        log_memory,
        log_memory,
        log_memory,
        keccak.log_steps + keccak.slot_bits(),
    ];
    for table in tables {
        kappas.extend(vec![table_log_heights[table.opcode]; table.width()]);
    }
    kappas
}

/// What a stack block's log size is, in terms of the announced sizes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SizeSource {
    Memory,
    Table(usize),
}

/// A column with a block of its own in the stack: its log size is its source's plus `adj`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StackBlock {
    pub column: usize,
    pub source: SizeSource,
    pub adj: usize,
}

/// The stack's blocks, in global column order. A column q_keccak carries gets none: it is one of its slots, 2^height
/// words, whether an input lane or a KECCAK column riding a spare slot (`qkeccak_slot`). An output word and an input
/// word are not committed at all, nothing ever opening them ([`keccak_column`]).
pub fn stack_blocks() -> Vec<StackBlock> {
    let memory = |column| StackBlock {
        column,
        source: SizeSource::Memory,
        adj: 0,
    };
    let mut blocks = vec![
        memory(MEMORY_0),
        memory(MEMORY_1),
        memory(MEMORY_2),
        StackBlock {
            column: QKECCAK,
            source: SizeSource::Table(OP_KECCAK),
            adj: log2_ceil(QKECCAK_SLOTS as u64),
        },
    ];
    for table in tables() {
        let base = GLOBAL_COLUMN_BASES[table.opcode];
        blocks.extend(
            (base..base + table.width())
                .filter(|&column| keccak_column(column).is_none())
                .map(|column| StackBlock {
                    column,
                    source: SizeSource::Table(table.opcode),
                    adj: 0,
                }),
        );
    }
    blocks
}

/// The stack of columns of these log sizes: each stacked column's offset, its log size, floored at the PCS minimum,
/// and the lanes its commitment encodes.
fn stack(kappas: &[usize]) -> (BTreeMap<usize, u64>, usize, usize) {
    let blocks = stack_blocks();
    let block_kappas: Vec<usize> = blocks.iter().map(|block| kappas[block.column]).collect();
    let (block_offsets, total_log) = stack_offsets(&block_kappas);
    let stack_log = MIN_STACKED_LOG.max(total_log);
    let placed = block_kappas.iter().map(|&kappa| 1 << kappa).sum();
    (
        blocks.iter().map(|block| block.column).zip(block_offsets).collect(),
        stack_log,
        committed_lanes(placed, stack_log),
    )
}

/// The level-0 lanes a commitment to the first `placed` words of a `2^stack_log`-word stack encodes: lane `l` holds
/// words `l 2^(stack_log - INITIAL_FOLDING_FACTOR)` on, and the lanes past the placed words are zero.
pub fn committed_lanes(placed: u64, stack_log: usize) -> usize {
    placed.div_ceil(1 << (stack_log - INITIAL_FOLDING_FACTOR)) as usize
}

/// Each column's place in the stack at the announced sizes, `None` for a column nothing commits, with the stack's log
/// size and the lanes its commitment encodes: `build_layout`'s stack. A column riding a slot of q_keccak
/// ([`qkeccak_slot`]) is placed at that slot.
pub fn stacked_placements(log_memory: usize, table_log_heights: &[usize]) -> (Vec<Option<Placement>>, usize, usize) {
    let kappas = column_kappas(&tables(), log_memory, table_log_heights);
    let (offsets, stack_log, lanes) = stack(&kappas);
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
    (kappas.iter().enumerate().map(placement).collect(), stack_log, lanes)
}

/// The stack of the smallest execution of a bytecode of `2^log_bytecode` instructions: the least memory, every table at
/// its floor. A recursion guest, whose children are proofs of its own bytecode, need open no smaller one. The program
/// is public and has no committed column, so the stack does not depend on its size.
pub fn min_execution_stacked_log(_log_bytecode: usize) -> usize {
    stack(&column_kappas(&tables(), MIN_LOG_MEMORY, &TABLE_LOG_FLOORS)).1
}

/// Each table's log height: the least power of two holding its rows, at least its floor.
pub fn table_log_heights(table_rows: &[u64]) -> Vec<usize> {
    table_rows
        .iter()
        .zip(TABLE_LOG_FLOORS)
        .map(|(&rows, floor)| log2_ceil(rows).max(floor))
        .collect()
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
            && (BYTECODE_SLOT_BITS..=MAX_LOG_BYTECODE + BYTECODE_SLOT_BITS).contains(&log_bytecode),
        VerifierError::AnnouncedTableSizes,
    )?;
    let log_bytecode = log_bytecode - BYTECODE_SLOT_BITS;
    let log_memory = log_memory as usize;
    let table_log_heights = table_log_heights(table_rows);
    let (placements, stack_log, stack_lanes) = stacked_placements(log_memory, &table_log_heights);
    Ok(Layout {
        log_memory,
        log_bytecode,
        bytecode,
        tables: tables(),
        table_rows: table_rows.to_vec(),
        placements,
        stack_log,
        stack_lanes,
        keccak: keccak_shape(&table_log_heights),
        table_log_heights,
    })
}

#[cfg(test)]
#[path = "../tests/support/keccak_model.rs"]
mod keccak_model;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::K;

    /// Block sizes only grow with the size limits, so the limits are the worst case for `stack_offsets`.
    #[test]
    fn stack_offsets_fit_at_size_limits() {
        let table_log_heights = table_log_heights(&[1u64 << MAX_TABLE_LOG; N_TABLES]);
        let kappas = column_kappas(&tables(), MAX_LOG_MEMORY, &table_log_heights);
        let sizes: Vec<usize> = stack_blocks().iter().map(|block| kappas[block.column]).collect();
        assert!(sizes.len() >= 2, "the stack must have at least two blocks");
        let mut total = 0u64;
        for exponent in sizes {
            assert!(
                exponent < u64::BITS as usize,
                "block exponent {exponent} exceeds the shift range"
            );
            total = total.checked_add(1u64 << exponent).expect("block sizes exceed u64");
        }
    }

    #[test]
    fn stack_blocks_are_the_placements() {
        // The blocks' sources evaluate to the stack's log sizes on the stacked columns, every other column is nothing
        // committed or a slot of q_keccak, the placements tile the stack from 0, the stack is the least power of two
        // holding them, at least the PCS minimum, and its commitment the fewest lanes that hold them.
        //
        // Fixture state: every table at its floor (the smallest stack), a mixed run, and every size at its limit.
        let mixed = table_log_heights(&[1 << 20, 3, 40, 1 << 12, 700, 1 << 11]);
        let limits = table_log_heights(&[1 << MAX_TABLE_LOG; N_TABLES]);
        let shapes = [
            (MIN_LOG_MEMORY, TABLE_LOG_FLOORS.to_vec()),
            (21, mixed),
            (MAX_LOG_MEMORY, limits),
        ];
        for (log_memory, heights) in shapes {
            let (placements, stack_log, lanes) = stacked_placements(log_memory, &heights);
            assert_eq!(placements.len(), N_COLUMNS);
            let blocks = stack_blocks();
            for (column, placement) in placements.iter().enumerate() {
                match blocks.iter().find(|block| block.column == column) {
                    Some(block) => {
                        let source = match block.source {
                            SizeSource::Memory => log_memory,
                            SizeSource::Table(t) => heights[t],
                        };
                        assert_eq!(
                            placement.map(|p| p.variables),
                            Some(source + block.adj),
                            "column {column}"
                        );
                    }
                    None => assert_eq!(
                        placement.is_none(),
                        keccak_column(column) == Some(KeccakColumn::Virtual),
                        "column {column}"
                    ),
                }
            }
            let mut stacked: Vec<Placement> = blocks.iter().map(|b| placements[b.column].unwrap()).collect();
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

    // The KECCAK table's links on rows built from the row model (`keccak_model`) independently of `links_keccak`: the
    // expected accesses, and that the reads pin every input bit.
    use super::keccak_model::{Flags, Rng, cell_lanes, le, message_limb, slot_cells, writes};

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

    /// A KECCAK row as the description has it, its instruction's slots, and what it reads and writes.
    struct Row {
        cols: Vec<E>,
        slots: [E; 1 << BYTECODE_SLOT_BITS],
        /// The memory accesses, `(address, word)`.
        accesses: Vec<(E, E)>,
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

    /// A random row of flag word `word`.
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
        cols[head("o_out")] = gpow(50);
        let mut slots = [E::ZERO; 1 << BYTECODE_SLOT_BITS];
        let offsets = [10, 11, 12, 13, 20, 30, 40, 50, 60, 70];
        for (operand, offset) in offsets.into_iter().enumerate() {
            slots[keccak_offset_slot(operand)] = gpow(offset);
        }
        set_input(&mut cols, &a, word, fill1);
        let mut h = a;
        crate::hash::keccak_f(&mut h);
        for (w, x) in crate::keccak::output_words(&h).into_iter().enumerate() {
            cols[KECCAK_OUT + w] = E::from(K(x));
        }

        let cell = |[lo, hi]: [u64; 2]| E::new(lo, hi, 0);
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
        Row { cols, slots, accesses }
    }

    /// The memory accesses a row's links make, `(address, word)`: each access whose gate holds, at its address, with
    /// its word, a KECCAK access reading no pointer.
    fn accesses(t: &Table, row: &Row) -> Vec<(E, E)> {
        let fp = row.cols[t.links.state().fp];
        (t.links.memory.iter())
            .filter(|a| a.gate.is_none_or(|g| row.cols[g] == E::ONE))
            .map(|a| {
                assert!(a.reads.is_empty());
                let frame = a.frame.map_or(E::ZERO, |(s, e)| gpow(e) * fp * row.slots[s]);
                (a.address.evaluate(&row.cols) + frame, a.value.evaluate(&row.cols))
            })
            .collect()
    }

    /// On rows of every valid flag word, the KECCAK table makes exactly the description's memory accesses, each at
    /// its pointer's cell `shift` cells further.
    #[test]
    fn keccak_rows_make_the_models_accesses() {
        let t = &tables()[OP_KECCAK];
        for a in &t.links.memory {
            let operand = a.pointer - KECCAK_IX;
            assert!(operand < KECCAK_OPERANDS && a.shift < 1 << crate::link::WINDOW_BITS);
            assert!(
                a.frame
                    .is_none_or(|(s, e)| s == keccak_offset_slot(operand) && e == a.shift as u64)
            );
        }
        let mut rng = Rng(0xdead_beef_1234_5678);
        let key = |x: &(E, E)| (x.0.c0, x.0.c1, x.0.c2);
        for word in valid_words() {
            for _ in 0..4 {
                let mut row = row(&mut rng, word, &t.columns);
                let mut got = accesses(t, &row);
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
        let writes = (1u64 << KECCAK_FLAG_OUT_ODD | 1 << KECCAK_FLAG_OUT_TWO | 1 << KECCAK_FLAG_OUT_ALL)
            | 0xff << KECCAK_FLAG_PLACE;
        words.sort_by_key(|w| w & !writes);
        words.dedup_by_key(|w| *w & !writes);
        let mut rng = Rng(0x0bad_cafe_f00d_1234);
        for word in words {
            let row = row(&mut rng, word, &t.columns);
            let fill1 = row.cols[head("fill1")].c0;
            let a: [u64; 25] = std::array::from_fn(|l| row.cols[KECCAK_IN + l].c0);
            // The cells read: the thirteen and the value slots' four.
            let reads = |cols: &[E]| -> Vec<u64> {
                (t.links.memory[..KECCAK_READ_CELLS].iter())
                    .map(|a| a.value.evaluate(cols))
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

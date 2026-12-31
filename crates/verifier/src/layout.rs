//! The instruction tables, their bus flushes, and where every committed column sits in the stack.

use crate::bytecode::Bytecode;
use crate::field::{E, K};
use crate::hash::{STATE_LANES, keccak_f};
use crate::keccak::{
    INPUT_RUNS, INPUT_WORDS, KeccakShape, OUTPUT_RUNS, OUTPUT_WORDS, RATE_BYTES, RUN_WORDS, VALUE_BYTES, output_words,
};
use crate::multilinear::{Placement, log2_ceil, log2_strict, stack_offsets};
use crate::whir::INITIAL_FOLDING_FACTOR;
use crate::{VerifierError, require};
use std::collections::BTreeMap;
use std::ops::Add;

pub const BUS_BITS: usize = 4; // bus communicates tuples of 2^BUS_BITS field elements

/// A monomial of degree at most 2 in a table's columns: `1`, `x_i`, or `x_i x_j` with `i <= j`. Ordered as the list of
/// its columns.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Monomial {
    columns: [usize; 2],
    degree: usize,
}

impl Monomial {
    fn of(columns: &[usize]) -> Self {
        let mut monomial = Self {
            columns: [0; 2],
            degree: columns.len(),
        };
        monomial.columns[..columns.len()].copy_from_slice(columns);
        monomial
    }

    fn columns(&self) -> &[usize] {
        &self.columns[..self.degree]
    }
}

impl Ord for Monomial {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.columns().cmp(other.columns())
    }
}

impl PartialOrd for Monomial {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

/// A polynomial of degree at most 2 in a table's columns.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Form {
    terms: BTreeMap<Monomial, E>, // monomial -> coefficient
}

impl Form {
    fn term(monomial: &[usize], coefficient: E) -> Self {
        Self {
            terms: BTreeMap::from([(Monomial::of(monomial), coefficient)]),
        }
    }

    pub fn add_scaled(&mut self, other: &Form, weight: E) {
        for (&monomial, &coefficient) in &other.terms {
            *self.terms.entry(monomial).or_default() += weight * coefficient;
        }
    }

    /// `Σ forms`, the empty sum being the zero polynomial.
    fn sum(forms: impl IntoIterator<Item = Form>) -> Form {
        forms.into_iter().fold(Form::default(), |acc, form| acc + form)
    }

    /// Its monomials, each the list of its columns, and their coefficients.
    pub fn terms(&self) -> impl Iterator<Item = (&[usize], E)> {
        self.terms.iter().map(|(monomial, &c)| (monomial.columns(), c))
    }

    /// Its value on a row. The products sharing their first column are summed before it multiplies them, and a
    /// coefficient in `K` scales as one.
    pub fn evaluate(&self, column: &[E]) -> E {
        let scaled = |value: E, c: E| match (c.c1, c.c2) {
            (0, 0) if c.c0 == 1 => value,
            (0, 0) => value * K(c.c0),
            _ => value * c,
        };
        let mut total = E::ZERO;
        // The first column of the products being summed, and the sum of their second columns, scaled.
        let (mut first, mut partners) = (usize::MAX, E::ZERO);
        for (monomial, &c) in &self.terms {
            match *monomial.columns() {
                [] => total += c,
                [i] => total += scaled(column[i], c),
                [i, j] => {
                    if i != first {
                        if first != usize::MAX {
                            total += column[first] * partners;
                        }
                        (first, partners) = (i, E::ZERO);
                    }
                    // A zero column, as a padding row mostly holds, takes its products with it.
                    if column[i] != E::ZERO && column[j] != E::ZERO {
                        partners += scaled(column[j], c);
                    }
                }
                _ => unreachable!("a monomial has degree at most 2"),
            }
        }
        if first != usize::MAX {
            total += column[first] * partners;
        }
        total
    }
}

impl Add for Form {
    type Output = Form;
    fn add(mut self, other: Form) -> Form {
        self.add_scaled(&other, E::ONE);
        self
    }
}

/// One block of a bus side, always owned by a table. The four blocks no table owns are the framework, on `BusLayout`.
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

/// Every size a proof announces is at most `2^30`: a table's rows, the memory and the bytecode. The stack it commits
/// is at most `2^MAX_STACKED_LOG`.
pub const MAX_TABLE_LOG: usize = 30;
/// The least memory a proof announces, as a log: the public input's two cells.
pub const MIN_LOG_MEMORY: usize = 1;
pub const MAX_LOG_MEMORY: usize = 30;
/// The largest bytecode, as a log of its instructions.
pub const MAX_LOG_BYTECODE: usize = 30;
/// The PCS's least stack, as a log.
pub const MIN_STACKED_LOG: usize = 16;
pub const MAX_STACKED_LOG: usize = 32;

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
    Form::term(&[], value)
}

fn col(index: usize, exponent: u64) -> Form {
    Form::term(&[index], gpow(exponent))
}

fn prod(a: usize, b: usize, exponent: u64) -> Form {
    Form::term(&[a.min(b), a.max(b)], gpow(exponent))
}

/// The VM state's domain separator, the first coordinate of its bus tuples: `g^0` (§sec:arith).
pub const SEP_STATE: E = E::ONE;
/// Memory's domain separator, the first coordinate of its bus tuples: `g^1` (§sec:arith).
pub const SEP_MEM: E = E::GEN;
/// Bytecode's domain separator, the first coordinate of its bus tuples: `g^2` (§sec:arith).
pub const SEP_BYTECODE: E = E::new(4, 0, 0);
/// The constraints' domain separator: `g^3` (§sec:m3).
pub const SEP_CONSTRAINT: E = E::new(8, 0, 0);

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

    /// A push of `constraints` and a pull of as many zeros, under their own separator: the bus balances only if every
    /// constraint vanishes on every executed row (§sec:constraints).
    fn constraints(&mut self, constraints: Vec<Form>) {
        let zeros = vec![constant(E::ZERO); constraints.len()];
        self.pair(
            [vec![constant(SEP_CONSTRAINT)], constraints].concat(),
            [vec![constant(SEP_CONSTRAINT)], zeros].concat(),
        );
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

/// One instruction's table: its columns and its bus flushes.
pub struct Table {
    pub opcode: usize, // also its index in the table list, so g^opcode is its bytecode tag
    pub columns: Vec<String>,
    pub padding: Vec<E>, // the row a padding row holds
    pub flushes: Flushes,
}

impl Table {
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
    let [pc, fp, o1, o2, o3, ptr] = cols(DEREF_COLUMNS, ["pc", "fp", "o1", "o2", "o3", "ptr"]);
    let [cnt_ptr, cnt_target, cnt_local, cnt_bc] =
        cols(DEREF_COLUMNS, ["cnt_ptr", "cnt_target", "cnt_local", "cnt_bc"]);
    let v3 = cols(DEREF_COLUMNS, ["v3_0", "v3_1", "v3_2"]);
    let mut flushes = Flushes::default();
    flushes.state_step(pc, fp);
    let operands = vec![col(o1, 0), col(o2, 0), col(o3, 0), constant(E::ZERO), constant(E::ZERO)];
    flushes.bytecode(pc, cnt_bc, OP_DEREF, operands);
    flushes.memory_cols(prod(fp, o1, 0), cnt_ptr, &[ptr]);
    flushes.memory_cols(prod(ptr, o2, 0), cnt_target, &v3);
    flushes.memory_cols(prod(fp, o3, 0), cnt_local, &v3);
    flushes
}

fn flushes_jump() -> Flushes {
    let [pc, fp, o_c, o_d, o_f, cond, dest, frame, b] = cols(
        JUMP_COLUMNS,
        ["pc", "fp", "o_c", "o_d", "o_f", "v_cond", "v_pc", "v_fp", "b"],
    );
    let [cnt_c, cnt_d, cnt_f, cnt_bc, w] = cols(JUMP_COLUMNS, ["cnt_c", "cnt_d", "cnt_f", "cnt_bc", "w"]);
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
    // b + cond*w and cond*(b+1) force b = [cond != 0]: cond != 0 gives b = 1 by the second, cond = 0 gives b = 0 by the
    // first.
    flushes.constraints(vec![col(b, 0) + prod(cond, w, 0), prod(cond, b, 0) + col(cond, 0)]);
    flushes
}

/// How the thirteen words a `KECCAK` reads hold the input's bytes, each a run of them from its byte 0 and zero beyond:
/// nine words hold the 136 bytes of the rate, in one of these layouts, then four the capacity's 64.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RateLayout {
    /// Sixteen bytes a word, the last word the eight left, lane 16.
    Even,
    /// The first eight bytes, lane 0, then sixteen a word.
    Odd,
    /// A signature hash's first block: a 42-byte header in words of 16, 18 and 8 bytes, four 20-byte values, a word of
    /// the last 14 bytes and an empty one.
    Head,
    /// A later block of a stream of 20-byte values: the `s` bytes ending a value, then a value a word, the last one cut
    /// at the rate's end.
    Packed(usize),
}

impl RateLayout {
    /// The bytes `[a, b)` of the state that word `c < 13` holds.
    #[inline]
    pub fn range(self, c: usize) -> (usize, usize) {
        let value_at = |a: usize| (a.min(RATE_BYTES), (a + VALUE_BYTES).min(RATE_BYTES));
        match (self, c) {
            (_, KECCAK_READS..) | (Self::Odd, 1..) => (16 * c - 8, 16 * c + 8),
            (Self::Odd, 0) => (0, 8),
            (Self::Even, _) => (16 * c, (16 * c + 16).min(RATE_BYTES)),
            (Self::Head, 0) => (0, 16),
            (Self::Head, 1) => (16, 34),
            (Self::Head, 2) => (34, 42),
            (Self::Head, _) => value_at(42 + VALUE_BYTES * (c - 3)),
            (Self::Packed(s), 0) => (0, s),
            (Self::Packed(s), _) => value_at(s + VALUE_BYTES * (c - 1)),
        }
    }
}

/// What a `KECCAK` writes from `out` on, each word a run of the output's bytes from its byte 0 and zero beyond.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WriteMode {
    /// The state's thirteen words, its rate in a layout.
    State(RateLayout),
    /// The first 32 bytes, two words.
    Two,
    /// The first 20 bytes, one word.
    Value,
    /// The first 20 bytes cut at byte `t`, two words.
    Cut(usize),
}

impl WriteMode {
    /// The words written.
    #[inline]
    pub fn words(self) -> usize {
        match self {
            Self::State(_) => KECCAK_STATE_CELLS,
            Self::Two | Self::Cut(_) => 2,
            Self::Value => 1,
        }
    }

    /// The bytes `[a, b)` of the output that word `k <` [`Self::words`] holds.
    #[inline]
    pub fn range(self, k: usize) -> (usize, usize) {
        match (self, k) {
            (Self::State(layout), _) => layout.range(k),
            (Self::Two, _) => (16 * k, 16 * k + 16),
            (Self::Value, _) => (0, VALUE_BYTES),
            (Self::Cut(t), 0) => (0, t),
            (Self::Cut(t), _) => (t, VALUE_BYTES),
        }
    }
}

/// The layouts a `KECCAK` can read. A value starts at a byte of its hash's input that is 2 modulo 4, so the block after
/// one that ends inside a value starts with 2, 6, 10, 14 or 18 bytes of it.
#[rustfmt::skip]
pub const KECCAK_READ_LAYOUTS: [RateLayout; 8] = {
    use RateLayout::*;
    [Even, Odd, Head, Packed(2), Packed(6), Packed(10), Packed(14), Packed(18)]
};
/// What a `KECCAK` can write: a state in each layout, in their order, or some of its first bytes.
#[rustfmt::skip]
pub const KECCAK_WRITE_MODES: [WriteMode; 15] = {
    use {RateLayout::*, WriteMode::*};
    [
        State(Even), State(Odd), State(Head),
        State(Packed(2)), State(Packed(6)), State(Packed(10)), State(Packed(14)), State(Packed(18)),
        Two, Value, Cut(2), Cut(6), Cut(10), Cut(14), Cut(18),
    ]
};
/// `KECCAK`'s flags, the bits of its flag word `F`: exactly one of [`KECCAK_READ_LAYOUTS`], in order from bit 0, and
/// exactly one of [`KECCAK_WRITE_MODES`], in order from bit [`KECCAK_FLAG_WRITE`].
pub const KECCAK_FLAGS: usize = KECCAK_FLAG_WRITE + KECCAK_WRITE_MODES.len();
pub const KECCAK_FLAG_WRITE: usize = KECCAK_READ_LAYOUTS.len();

/// The flag word of a `KECCAK` reading its message in `read` and writing `write`, `None` if one has no flag.
pub fn keccak_flag_word(read: RateLayout, write: WriteMode) -> Option<u64> {
    let read = KECCAK_READ_LAYOUTS.iter().position(|&layout| layout == read)?;
    let write = KECCAK_WRITE_MODES.iter().position(|&mode| mode == write)?;
    Some(1 << read | 1 << (KECCAK_FLAG_WRITE + write))
}

/// The read layout and the write mode a flag word names, `None` for an invalid word.
pub fn keccak_modes(word: u64) -> Option<(RateLayout, WriteMode)> {
    let (read, write) = (word & ((1 << KECCAK_FLAG_WRITE) - 1), word >> KECCAK_FLAG_WRITE);
    if !read.is_power_of_two() || !write.is_power_of_two() {
        return None;
    }
    let write = KECCAK_WRITE_MODES.get(write.trailing_zeros() as usize)?;
    Some((KECCAK_READ_LAYOUTS[read.trailing_zeros() as usize], *write))
}

/// The columns whose sum, each times `x^shift`, is limb `i` of the word holding the state's bytes `[a, b)`, as pairs
/// `(column, shift)`: the lane it is, the lanes' columns starting at `lanes_at`, else from each byte on the first of
/// `runs`, whose columns start at `runs_at`, that fits. It is the longest: of two runs from one byte, `runs` lists the
/// longer first.
fn limb_columns(
    lanes_at: usize,
    runs_at: usize,
    runs: &[(usize, usize)],
    (a, b): (usize, usize),
    i: usize,
) -> Vec<(usize, usize)> {
    let from = a + 8 * i;
    let to = b.min(from + 8);
    if from.is_multiple_of(8) && to == from + 8 {
        return vec![(lanes_at + from / 8, 0)];
    }
    let (mut columns, mut at) = (Vec::new(), from);
    while at < to {
        let fits = |&(start, end): &(usize, usize)| start == at && end <= to;
        let run = runs.iter().position(fits).expect("a limb's bytes are runs");
        columns.push((runs_at + run, 8 * (at - from)));
        at = runs[run].1;
    }
    columns
}

/// `Σ flag·limb` over `limbs`, each a flag's column and the columns of the limb under it ([`limb_columns`]): with
/// exactly one flag set, that flag's limb.
fn selected_limb(limbs: impl Iterator<Item = (usize, Vec<(usize, usize)>)>) -> Form {
    Form::sum(
        limbs.flat_map(|(flag, limb)| (limb.into_iter()).map(move |(column, shift)| prod(flag, column, shift as u64))),
    )
}

fn flushes_keccak() -> Flushes {
    let [pc, fp, flag_word, o_cap, o_out] = ["pc", "fp", "F", "o_cap", "o_out"].map(keccak_head);
    let mut flushes = Flushes::default();
    flushes.state_step(pc, fp);
    let o_m = KECCAK_O0_COL..KECCAK_O0_COL + KECCAK_READS;
    let operands = o_m.chain([o_cap, o_out, flag_word]).map(|i| col(i, 0));
    flushes.bytecode(pc, KECCAK_CNT_BC, OP_KECCAK, operands.collect());
    let flag = |k: usize| KECCAK_INW + k;
    let input = |range, i| limb_columns(KECCAK_IN, KECCAK_INW + KECCAK_FLAGS, &INPUT_RUNS, range, i);
    let output = |range, i| limb_columns(KECCAK_OUT, KECCAK_OUT + STATE_LANES, &OUTPUT_RUNS, range, i);
    // Capacity word `k`, read or written: its two lanes, whatever the flags.
    let capacity = |lanes_at: usize, k: usize| {
        let lane = lanes_at + RATE_BYTES / 8 + 2 * k;
        [col(lane, 0), col(lane + 1, 0), Form::default()]
    };
    // The words read, each limb of a message word what the layout whose flag is set puts there.
    for c in 0..KECCAK_READS {
        let layouts = || KECCAK_READ_LAYOUTS.iter().enumerate();
        let values =
            std::array::from_fn(|i| selected_limb(layouts().map(|(k, layout)| (flag(k), input(layout.range(c), i)))));
        flushes.memory(prod(fp, KECCAK_O0_COL + c, 0), KECCAK_CNT + c, &values);
    }
    for k in 0..KECCAK_CAP_CELLS {
        let count = KECCAK_CNT + KECCAK_READS + k;
        flushes.memory(prod(fp, o_cap, k as u64), count, &capacity(KECCAK_IN, k));
    }
    // The words written, each limb what the write mode whose flag is set puts there. Every mode writes word 0, and a
    // word past the mode's is cancelled.
    for k in 0..KECCAK_STATE_CELLS {
        let modes: Vec<_> = ((KECCAK_FLAG_WRITE..).map(flag).zip(KECCAK_WRITE_MODES))
            .filter(|(_, mode)| k < mode.words())
            .collect();
        let values = match k.checked_sub(KECCAK_READS) {
            Some(k) => capacity(KECCAK_OUT, k),
            None => {
                std::array::from_fn(|i| selected_limb(modes.iter().map(|&(f, mode)| (f, output(mode.range(k), i)))))
            }
        };
        let (address, count) = (prod(fp, o_out, k as u64), KECCAK_CNT + KECCAK_STATE_CELLS + k);
        if k == 0 {
            flushes.memory(address, count, &values);
        } else {
            let flags: Vec<usize> = modes.iter().map(|&(f, _)| f).collect();
            flushes.memory_if_any(&flags, address, count, &values);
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
const DEREF_COLUMNS: &[&str] = &["pc", "fp", "o1", "o2", "o3", "ptr", "v3_0", "v3_1", "v3_2", "cnt_ptr", "cnt_target", "cnt_local", "cnt_bc"];
#[rustfmt::skip]
const JUMP_COLUMNS: &[&str] = &["pc", "fp", "o_c", "o_d", "o_f", "v_cond", "v_pc", "v_fp", "cnt_c", "cnt_d", "cnt_f", "cnt_bc", "w", "b"];
// KECCAK's columns: the output words (`keccak::output_words`), the input words (`keccak::INPUT_WORDS`: the run words
// `inw_v`, then the input lanes `in_l` and the head, each a whole slot of q_keccak), a read count `cnt_c` for each word
// read (the nine message words, the four capacity cells) then each written, and `cnt_bc`. The output and input words
// are virtual: their claims go to the Keccak reduction, and only the counts are committed. The head's 14 columns ride
// q_keccak's spare slots, `F` at `keccak::FLAG_SLOT`.
#[rustfmt::skip]
const KECCAK_HEAD: &[&str] = &[
    "pc", "fp", "F", "o_0", "o_1", "o_2", "o_3", "o_4", "o_5", "o_6", "o_7", "o_8", "o_cap", "o_out",
];
/// The message words a `KECCAK` reads: a block's nine.
pub const KECCAK_READS: usize = 9;
/// The capacity cells a `KECCAK` reads, lanes 17..25 two to a cell.
pub const KECCAK_CAP_CELLS: usize = 4;
/// The words a state takes in memory: its rate in a layout, then its capacity.
pub const KECCAK_STATE_CELLS: usize = KECCAK_READS + KECCAK_CAP_CELLS;
pub const KECCAK_OUT: usize = 0;
pub const KECCAK_INW: usize = KECCAK_OUT + OUTPUT_WORDS;
pub const KECCAK_IN: usize = KECCAK_INW + RUN_WORDS;
pub const KECCAK_HEAD_AT: usize = KECCAK_IN + STATE_LANES;
/// The first committed column: those before it are virtual.
pub const KECCAK_CNT: usize = KECCAK_HEAD_AT + KECCAK_HEAD.len();
/// The local column of the head's column `name`.
const fn keccak_head(name: &str) -> usize {
    KECCAK_HEAD_AT + col_index(KECCAK_HEAD, name)
}
/// The columns of the flag word and of the first message word's offset.
pub const KECCAK_FLAG_COL: usize = keccak_head("F");
pub const KECCAK_O0_COL: usize = keccak_head("o_0");
/// Read counts: the words read (the message words, the capacity cells), then a state's words written.
pub const KECCAK_COUNTS: usize = 2 * KECCAK_STATE_CELLS;
const KECCAK_CNT_BC: usize = KECCAK_CNT + KECCAK_COUNTS;

/// Slots of the run the committed states occupy, and the ones they leave over.
pub const QKECCAK_SLOTS: usize = STATE_LANES * (crate::hash::ROUNDS / KECCAK_DEPTH);
pub const QKECCAK_SPARE: usize = (1 << log2_ceil(QKECCAK_SLOTS as u64)) - QKECCAK_SLOTS;
// The input words are the run words, then the whole slots: the input lanes, then the head, whose columns ride the
// spare slots and are as many. It holds at this depth, not at every divisor of 24.
const _: () = assert!(KECCAK_CNT == KECCAK_INW + INPUT_WORDS);

/// Whether the global column `column` is one of KECCAK's virtual columns, committed nowhere: an output word or an
/// input word, whose claims the Keccak reduction takes on. An input word that is a whole slot has its words in
/// q_keccak, and the input-word claim opens them there.
pub fn keccak_virtual(column: usize) -> bool {
    let base = GLOBAL_COLUMN_BASES[OP_KECCAK];
    (base + KECCAK_OUT..base + KECCAK_CNT).contains(&column)
}

fn keccak_columns() -> Vec<String> {
    let lanes = (0..STATE_LANES).map(|lane| format!("in_{lane}"));
    let counts = (0..KECCAK_COUNTS).map(|cell| format!("cnt_{cell}"));
    let head = KECCAK_HEAD.iter().map(|name| name.to_string());
    (0..OUTPUT_WORDS)
        .map(|w| format!("out_{w}"))
        .chain((0..RUN_WORDS).map(|v| format!("inw_{v}")))
        .chain(lanes)
        .chain(head)
        .chain(counts)
        .chain(["cnt_bc".to_string()])
        .collect()
}

pub fn tables() -> Vec<Table> {
    let table = |opcode, columns: Vec<String>, flushes| Table {
        opcode,
        padding: vec![E::ZERO; columns.len()],
        columns,
        flushes,
    };
    let named = |columns: &[&str]| columns.iter().map(|name| name.to_string()).collect();
    let mut keccak = table(OP_KECCAK, keccak_columns(), flushes_keccak());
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
        table(OP_XOR, named(ARITH_COLUMNS), flushes_arith(OP_XOR, false)),
        table(OP_MUL, named(ARITH_COLUMNS), flushes_arith(OP_MUL, true)),
        table(OP_SET, named(SET_COLUMNS), flushes_set()),
        table(OP_DEREF, named(DEREF_COLUMNS), flushes_deref()),
        table(OP_JUMP, named(JUMP_COLUMNS), flushes_jump()),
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

/// The columns with a block of their own in the stack, out of `columns`: all but KECCAK's virtual ones
/// ([`keccak_virtual`]).
fn stacked_blocks(columns: usize) -> Vec<usize> {
    (0..columns).filter(|&column| !keccak_virtual(column)).collect()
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

/// Each column's place in the stack at the announced sizes, `None` for a virtual column ([`keccak_virtual`]), with
/// the stack's log size and the lanes its commitment encodes: `build_layout`'s stack.
pub fn stacked_placements(
    log_memory: usize,
    log_bytecode: usize,
    table_log_heights: &[usize],
) -> (Vec<Option<Placement>>, usize, usize) {
    placements_of(&column_kappas(&tables(), log_memory, log_bytecode, table_log_heights))
}

/// Each column's place in the stack of columns of log sizes `kappas` ([`stacked_placements`]).
fn placements_of(kappas: &[usize]) -> (Vec<Option<Placement>>, usize, usize) {
    let (offsets, stack_log, lanes) = stack(kappas);
    let placements = (kappas.iter().enumerate())
        .map(|(column, &variables)| offsets.get(&column).map(|&index| Placement { variables, index }))
        .collect();
    (placements, stack_log, lanes)
}

/// Each column's log size as a source and an offset, for the recursion guest's in-circuit certification of the
/// stack's size: `Some((source, adj))` is `kappa = value(source) + adj`, where source 0 is the constant 0 (the
/// bytecode's count column takes `adj = log_bytecode`), source 1 is `log_memory`, and source `2 + t` is table `t`'s
/// log height. `None` marks a virtual column ([`keccak_virtual`]). It evaluates to `column_kappas` on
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
        if keccak_virtual(column) {
            *source = None;
        }
    }
    sources
}

/// The bus blocks' kappa sources, as [`column_kappa_sources`] numbers them, flattened in side order (push, pull,
/// count), the framework's blocks (state, public input, memory, bytecode) then each table's: for the recursion guest's
/// in-circuit pin of every hinted block kappa.
pub fn block_kappa_sources(log_bytecode: usize) -> Vec<(usize, usize)> {
    let mut push = vec![(0, 0), (0, 1), (1, 0), (0, log_bytecode)];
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
    let (placements, stack_log, stack_lanes) = placements_of(&kappas);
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

    /// `JUMP`'s constraints, its last flush, vanish exactly on the rows whose indicator is `[cond != 0]`, with
    /// `w = cond^-1` when `cond != 0`, and their pull is zero.
    #[test]
    fn jump_constraints_pin_the_indicator() {
        let t = &tables()[OP_JUMP];
        let [cond, w, b] = cols(JUMP_COLUMNS, ["v_cond", "w", "b"]);
        let (push, pull) = (t.flushes.push().last().unwrap(), t.flushes.pull().last().unwrap());
        assert_eq!(
            (push[0].evaluate(&[]), pull[0].evaluate(&[])),
            (SEP_CONSTRAINT, SEP_CONSTRAINT)
        );
        let c = E::new(0x9e37_79b9_7f4a_7c15, 0, 0);
        for v_cond in [E::ZERO, c] {
            for v_w in [E::ZERO, c.inv(), E::GEN] {
                for v_b in [E::ZERO, E::ONE, E::GEN] {
                    let mut row = vec![E::ZERO; JUMP_COLUMNS.len()];
                    (row[cond], row[w], row[b]) = (v_cond, v_w, v_b);
                    let indicator = if v_cond == E::ZERO { E::ZERO } else { E::ONE };
                    let honest = v_b == indicator && (v_cond == E::ZERO || v_w == v_cond.inv());
                    assert!(pull[1..].iter().all(|form| form.evaluate(&row) == E::ZERO));
                    let matches = push[1..].iter().all(|form| form.evaluate(&row) == E::ZERO);
                    assert_eq!(matches, honest, "cond {v_cond:?}, w {v_w:?}, b {v_b:?}");
                }
            }
        }
    }

    /// Slot 0 of every table's pushed and pulled tuple is the same constant, a separator: the bus's padding leaves are
    /// nonzero only because of it (Proposition prop:pad).
    #[test]
    fn slot_zero_is_a_separator() {
        for (table, t) in tables().iter().enumerate() {
            for (push, pull) in t.flushes.push().iter().zip(t.flushes.pull()) {
                let separator = |form: &Form| {
                    assert!(
                        form.terms.keys().all(|monomial| monomial.degree == 0),
                        "table {table}: slot 0 reads a column"
                    );
                    form.evaluate(&[])
                };
                assert_eq!(separator(&push[0]), separator(&pull[0]), "table {table}");
            }
        }
    }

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
                assert_eq!(placement.is_none(), keccak_virtual(column), "column {column}");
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
        // boundary block is one row, the public input's two), each table's at its log height.
        //
        // Fixture state: memory 2^21, bytecode 2^9, and distinct table heights, so a block attributed to the wrong
        // table changes its value.
        let (log_memory, log_bytecode) = (21, 9);
        let table_rows = [1 << 20, 3, 40, 1 << 12, 700, 1 << 11];
        let heights = table_log_heights(&table_rows);
        let values = [&[0, log_memory], &heights[..]].concat();
        let framework = framework_log_rows(log_memory, log_bytecode);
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
    use super::keccak_model::{Rng, capacity_cells, message_words, state_bytes, writes};

    /// Every read layout with every write mode.
    fn all_modes() -> impl Iterator<Item = (RateLayout, WriteMode)> {
        (KECCAK_READ_LAYOUTS.into_iter()).flat_map(|read| KECCAK_WRITE_MODES.map(|write| (read, write)))
    }

    /// The description's rule for a flag word: bit 0 `even`, 1 `odd`, 2 `head`, 3 to 7 `packed_s`, one of them, then 8
    /// `state_even`, 9 `state_odd`, 10 `state_head`, 11 to 15 `state_packed_s`, 16 `two`, 17 `value`, 18 to 22 `cut_t`, one
    /// of them.
    fn described_modes(word: u64) -> Option<(RateLayout, WriteMode)> {
        let mut bits = (0..64).filter(|&k| word >> k & 1 == 1);
        let (read, write) = (bits.next()?, bits.next()?);
        if bits.next().is_some() {
            return None;
        }
        let read = match read {
            0 => RateLayout::Even,
            1 => RateLayout::Odd,
            2 => RateLayout::Head,
            3..=7 => RateLayout::Packed(4 * (read - 3) + 2),
            _ => return None,
        };
        let write = match write {
            8 => WriteMode::State(RateLayout::Even),
            9 => WriteMode::State(RateLayout::Odd),
            10 => WriteMode::State(RateLayout::Head),
            11..=15 => WriteMode::State(RateLayout::Packed(4 * (write - 11) + 2)),
            16 => WriteMode::Two,
            17 => WriteMode::Value,
            18..=22 => WriteMode::Cut(4 * (write - 18) + 2),
            _ => return None,
        };
        Some((read, write))
    }

    /// `keccak_modes` is the description's rule on every word below `2^24`, and on words with a high bit, and
    /// `keccak_flag_word` its inverse.
    #[test]
    fn keccak_modes_are_the_descriptions() {
        let state = 1 << KECCAK_FLAG_WRITE;
        let high = [1u64 << 24, 1 << 40, 1 << 63].map(|h| [h, h | 1, h | state, h | state | 1]);
        for word in (0..1u64 << 24).chain(high.into_iter().flatten()) {
            assert_eq!(keccak_modes(word), described_modes(word), "word {word:#x}");
        }
        for (read, write) in all_modes() {
            let word = keccak_flag_word(read, write).unwrap();
            assert_eq!(keccak_modes(word), Some((read, write)));
        }
    }

    /// A KECCAK row as the description has it, and what it reads and writes.
    struct Row {
        cols: Vec<E>,
        /// The memory accesses, `(address, value)`.
        accesses: Vec<(E, [E; 3])>,
    }

    fn head(name: &str) -> usize {
        KECCAK_HEAD_AT + col_index(KECCAK_HEAD, name)
    }

    /// The input lanes and the input words of a row of flag word `word`.
    fn set_input(cols: &mut [E], a: &[u64; 25], word: u64) {
        for (l, &lane) in a.iter().enumerate() {
            cols[KECCAK_IN + l] = E::from(K(lane));
        }
        for (v, x) in crate::keccak::run_words(a, word).into_iter().enumerate() {
            cols[KECCAK_INW + v] = E::from(K(x));
        }
    }

    /// The offsets of a test row's operands: message word `c` at `10 + 3 c`, the capacity run at 40, the output run at
    /// 50.
    const O_CAP: u64 = 40;
    const O_OUT: u64 = 50;

    /// A random row reading in `read` and writing `write`, every count `g^7`.
    fn row(rng: &mut Rng, (read, write): (RateLayout, WriteMode), columns: &[String]) -> Row {
        let word = keccak_flag_word(read, write).unwrap();
        let a: [u64; 25] = std::array::from_fn(|_| rng.next());
        let fp = 1000;
        let addr = |offset: u64| gpow(fp + offset);
        let mut cols = vec![E::ZERO; columns.len()];
        let named = [
            ("pc", gpow(5)),
            ("fp", gpow(fp)),
            ("F", E::from(K(word))),
            ("o_cap", gpow(O_CAP)),
            ("o_out", gpow(O_OUT)),
        ];
        for (name, v) in named {
            cols[head(name)] = v;
        }
        for c in 0..KECCAK_READS {
            cols[head(&format!("o_{c}"))] = gpow(10 + 3 * c as u64);
        }
        set_input(&mut cols, &a, word);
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

        let value = |word: [u64; 3]| word.map(|limb| E::from(K(limb)));
        let mut accesses = Vec::new();
        let input = state_bytes(&a);
        for (c, word) in message_words(read, &input).into_iter().enumerate() {
            accesses.push((addr(10 + 3 * c as u64), value(word)));
        }
        for (k, word) in capacity_cells(&input).into_iter().enumerate() {
            accesses.push((addr(O_CAP + k as u64), value(word)));
        }
        for (k, word) in writes(write, &state_bytes(&h)).into_iter().enumerate() {
            accesses.push((addr(O_OUT + k as u64), value(word)));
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

    /// On rows of every flag word, the KECCAK table makes exactly the description's memory accesses.
    #[test]
    fn keccak_rows_make_the_models_accesses() {
        let t = &tables()[OP_KECCAK];
        let mut rng = Rng(0xdead_beef_1234_5678);
        let key = |x: &(E, [E; 3])| (x.0.c0, x.0.c1, x.0.c2);
        for modes in all_modes() {
            for _ in 0..4 {
                let mut row = row(&mut rng, modes, &t.columns);
                let mut got = accesses(t, &row.cols);
                got.sort_by_key(key);
                row.accesses.sort_by_key(key);
                assert_eq!(got, row.accesses, "{modes:?}");
            }
        }
    }

    /// The bytecode tuple is the opcode, the eleven offsets in the order of their slots, then the flag word, and a
    /// flush's coefficients lie in `K`.
    #[test]
    fn keccak_bytecode_tuple_fills_the_bus() {
        let t = &tables()[OP_KECCAK];
        let mut rng = Rng(0x1234_5678_9abc_def1);
        let row = row(&mut rng, (RateLayout::Head, WriteMode::Value), &t.columns);
        let tuple: Vec<E> = t.flushes.push[1].iter().map(|f| f.evaluate(&row.cols)).collect();
        assert_eq!(tuple.len(), 1 << BUS_BITS);
        let offsets = (0..KECCAK_READS as u64)
            .map(|c| gpow(10 + 3 * c))
            .chain([gpow(O_CAP), gpow(O_OUT)]);
        let operands: Vec<E> = [gpow(OP_KECCAK as u64)]
            .into_iter()
            .chain(offsets)
            .chain([row.cols[head("F")]])
            .collect();
        assert_eq!((tuple[0], tuple[1]), (SEP_BYTECODE, gpow(5)));
        assert_eq!(tuple[3..], operands);
        assert_eq!(crate::KECCAK_BYTECODE_FLAG_SLOT, tuple.len() - 1);
        for tuple in t.flushes.push.iter().chain(&t.flushes.pull) {
            assert!(
                tuple
                    .iter()
                    .flat_map(|f| f.terms())
                    .all(|(_, c)| c.c1 == 0 && c.c2 == 0)
            );
        }
    }

    /// A slow check: in every layout of a row's reads, the reads pin every input bit: the bit flips' effects on the
    /// words read are linearly independent, so no input is the execution's to choose.
    #[test]
    fn keccak_reads_pin_every_input_bit() {
        let t = &tables()[OP_KECCAK];
        let mut rng = Rng(0x0bad_cafe_f00d_1234);
        for read in KECCAK_READ_LAYOUTS {
            // The write mode changes no read.
            let row = row(&mut rng, (read, WriteMode::Two), &t.columns);
            let word = row.cols[KECCAK_FLAG_COL].c0;
            let a: [u64; 25] = std::array::from_fn(|l| row.cols[KECCAK_IN + l].c0);
            // The words read: the nine message words and the four capacity cells.
            let reads = |cols: &[E]| -> Vec<u64> {
                let eval = |forms: &[Form]| forms.iter().map(|f| f.evaluate(cols)).collect::<Vec<E>>();
                let pairs = t.flushes.push.iter().zip(&t.flushes.pull).map(|(p, _)| eval(p));
                let memory = pairs.filter(|p| p[0] == SEP_MEM).take(KECCAK_STATE_CELLS);
                memory
                    .flat_map(|p| [p[3], p[4], p[5]])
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
                    set_input(&mut cols, &flipped, word);
                    let mut v: Vec<u64> = reads(&cols).iter().zip(&base).map(|(x, y)| x ^ y).collect();
                    let has = |v: &[u64], bit: usize| v[bit / 64] >> (bit % 64) & 1 == 1;
                    for (pivot, row) in &basis {
                        if has(&v, *pivot) {
                            v.iter_mut().zip(row).for_each(|(x, y)| *x ^= y);
                        }
                    }
                    let i = v.iter().position(|&x| x != 0);
                    assert!(i.is_some(), "{read:?}: input bit {b} of lane {l} is free");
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

    /// The table's widths: the virtual words, and the columns committed in blocks of their own.
    #[test]
    fn keccak_table_widths() {
        let base = GLOBAL_COLUMN_BASES[OP_KECCAK];
        let words = (base..N_COLUMNS).filter(|&c| keccak_virtual(c)).count();
        assert_eq!(words, OUTPUT_WORDS + INPUT_WORDS);
        assert_eq!(N_COLUMNS - base - words, KECCAK_COUNTS + 1);
        assert_eq!(INPUT_WORDS, RUN_WORDS + STATE_LANES + QKECCAK_SPARE);
        assert_eq!((OUTPUT_WORDS, RUN_WORDS, KECCAK_FLAGS, KECCAK_COUNTS), (64, 61, 23, 26));
    }
}

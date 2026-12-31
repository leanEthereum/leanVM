//! The instruction tables, their bus flushes, and where every committed column sits in the stack.

use crate::bytecode::Bytecode;
use crate::field::{E, K};
use crate::hash::{STATE_LANES, keccak_f};
use crate::keccak::{INPUT_WORDS, KeccakShape, OUTPUT_WORDS, RATE_BYTES, VALUE_BYTES, bytes_word, output_words};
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

/// What a limb of a word a `KECCAK` reads or writes holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Limb {
    /// The state's bytes `[from, to)`, at most eight, from the limb's byte 0, zero beyond.
    Bytes(usize, usize),
    /// Anything, on a read: the limb beside the rate's odd lane, which no lane fills. Zero on a write.
    Fill,
    Zero,
}

/// Limb `i` of a word holding the state's bytes `[a, b)`: its bytes `[a + 8 i, a + 8 i + 8)` below `b`.
const fn run_limb(a: usize, b: usize, i: usize) -> Limb {
    let from = a + 8 * i;
    if from >= b {
        Limb::Zero
    } else if from + 8 < b {
        Limb::Bytes(from, from + 8)
    } else {
        Limb::Bytes(from, b)
    }
}

/// What limb `i < 3` of capacity cell `k < 4` holds, read or written: lanes `17 + 2 k` and `18 + 2 k`, then zero.
pub const fn keccak_capacity_limb(k: usize, i: usize) -> Limb {
    run_limb(RATE_BYTES + 16 * k, RATE_BYTES + 16 * k + 16, i)
}

/// The offsets `s` of the packed layouts and `t` of the cut writes: a value's 20 bytes start at a byte that is 2
/// modulo 4, so a block of a stream of values from byte 42 starts one at a byte here, modulo 20.
pub const KECCAK_PACKED: [usize; 5] = [2, 6, 10, 14, 18];

/// The index of `s` in [`KECCAK_PACKED`].
const fn packed_index(s: usize) -> Option<usize> {
    if s % 4 == 2 && s < VALUE_BYTES {
        Some((s - 2) / 4)
    } else {
        None
    }
}

/// How nine words hold the rate's 136 bytes, each a run `[a, b)` of them, limb `i` its bytes `[a + 8 i, a + 8 i + 8)`
/// below `b`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RateLayout {
    /// Word `c < 8` holds bytes `[16 c, 16 c + 16)`, word 8 lane 16 then a fill limb.
    Even,
    /// Word 0 holds a fill limb then lane 0, word `c >= 1` bytes `[16 c - 8, 16 c + 8)`.
    Odd,
    /// A signature hash's first block: a 42-byte header in words 0, 1 and 2, of 16, 18 and 8 bytes, four 20-byte values
    /// in words 3 to 6, the last 14 bytes in word 7.
    Head,
    /// A later block of a stream of 20-byte values: word 0 the `s` bytes ending a value, then a value a word, the last
    /// one cut at the rate's end.
    Packed(usize),
}

impl RateLayout {
    /// The bytes `[a, b)` of word `c`, but for the two words with a fill limb.
    const fn range(self, c: usize) -> (usize, usize) {
        match (self, c) {
            (Self::Even, _) => (16 * c, 16 * c + 16),
            (Self::Odd, _) => (16 * c - 8, 16 * c + 8),
            (Self::Head, 0) => (0, 16),
            (Self::Head, 1) => (16, 34),
            (Self::Head, 2) => (34, 42),
            (Self::Head, 3..=6) => (42 + VALUE_BYTES * (c - 3), 42 + VALUE_BYTES * (c - 2)),
            (Self::Head, 7) => (42 + 4 * VALUE_BYTES, RATE_BYTES),
            (Self::Head, _) => (0, 0),
            (Self::Packed(s), 0) => (0, s),
            (Self::Packed(s), _) => {
                let a = s + VALUE_BYTES * (c - 1);
                if a >= RATE_BYTES {
                    (0, 0)
                } else if a + VALUE_BYTES < RATE_BYTES {
                    (a, a + VALUE_BYTES)
                } else {
                    (a, RATE_BYTES)
                }
            }
        }
    }

    /// What limb `i < 3` of message word `c < 9` holds.
    pub const fn limb(self, c: usize, i: usize) -> Limb {
        match (self, c, i) {
            (Self::Even, 8, 0) => Limb::Bytes(RATE_BYTES - 8, RATE_BYTES),
            (Self::Even, 8, 1) | (Self::Odd, 0, 0) => Limb::Fill,
            (Self::Odd, 0, 1) => Limb::Bytes(0, 8),
            (Self::Even, 8, _) | (Self::Odd, 0, _) => Limb::Zero,
            _ => {
                let (a, b) = self.range(c);
                run_limb(a, b, i)
            }
        }
    }

    /// The flag naming it as the layout of the words read, none for the even one.
    pub const fn read_flag(self) -> Option<usize> {
        match self {
            Self::Even => None,
            Self::Odd => Some(KECCAK_FLAG_ODD),
            Self::Head => Some(KECCAK_FLAG_HEAD),
            Self::Packed(s) => match packed_index(s) {
                Some(k) => Some(KECCAK_FLAG_PACKED + k),
                None => panic!("no such packed layout"),
            },
        }
    }

    /// The flag naming it as the layout of a state written, none for the even one. `Head` is no output layout.
    pub const fn out_flag(self) -> Option<usize> {
        match self {
            Self::Even => None,
            Self::Odd => Some(KECCAK_FLAG_OUT_ODD),
            Self::Head => panic!("the head layout is a read layout only"),
            Self::Packed(s) => match packed_index(s) {
                Some(k) => Some(KECCAK_FLAG_OUT_PACKED + k),
                None => panic!("no such packed layout"),
            },
        }
    }
}

/// What a `KECCAK` writes from `out` on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WriteMode {
    /// The output state's thirteen words: its rate in a layout, a fill limb zero, then its capacity.
    State(RateLayout),
    /// The output's first 32 bytes, two words.
    Two,
    /// The output's first 20 bytes, one word.
    Value,
    /// The output's first 20 bytes cut at byte `t`: `[0, t)` then `[t, 20)`, two words.
    Cut(usize),
}

impl WriteMode {
    /// The words written.
    pub const fn words(self) -> usize {
        match self {
            Self::State(_) => KECCAK_STATE_CELLS,
            Self::Two | Self::Cut(_) => 2,
            Self::Value => 1,
        }
    }

    /// What limb `i < 3` of written word `k < 13` holds, of the output. A word past [`Self::words`] is as the even
    /// state's.
    pub const fn limb(self, k: usize, i: usize) -> Limb {
        match (self, k) {
            (Self::Value, 0) => run_limb(0, VALUE_BYTES, i),
            (Self::Cut(t), 0) => run_limb(0, t, i),
            (Self::Cut(t), 1) => run_limb(t, VALUE_BYTES, i),
            (_, KECCAK_READS..) => keccak_capacity_limb(k - KECCAK_READS, i),
            (Self::State(layout), _) => match layout.limb(k, i) {
                Limb::Fill => Limb::Zero,
                limb => limb,
            },
            _ => Self::State(RateLayout::Even).limb(k, i),
        }
    }

    /// The flags naming it: its mode's, and a written state's layout's.
    const fn flags(self) -> u64 {
        match self {
            Self::State(layout) => {
                1 << KECCAK_FLAG_STATE
                    | match layout.out_flag() {
                        Some(f) => 1 << f,
                        None => 0,
                    }
            }
            Self::Two => 1 << KECCAK_FLAG_TWO,
            Self::Value => 1 << KECCAK_FLAG_VALUE,
            Self::Cut(t) => match packed_index(t) {
                Some(k) => 1 << (KECCAK_FLAG_CUT + k),
                None => panic!("no such cut"),
            },
        }
    }
}

/// Whether a `KECCAK` may read its message in `read` and write `write`: a packed layout or a cut at an offset of
/// [`KECCAK_PACKED`], and no state written in the head layout.
pub const fn keccak_modes_are_valid(read: RateLayout, write: WriteMode) -> bool {
    const fn packed(layout: RateLayout) -> bool {
        match layout {
            RateLayout::Packed(s) => packed_index(s).is_some(),
            _ => true,
        }
    }
    packed(read)
        && match write {
            WriteMode::State(RateLayout::Head) => false,
            WriteMode::State(layout) => packed(layout),
            WriteMode::Cut(t) => packed_index(t).is_some(),
            WriteMode::Two | WriteMode::Value => true,
        }
}

/// The flag word of a `KECCAK` reading its message in `read` and writing `write`.
///
/// # Panics
///
/// If they are not valid ([`keccak_modes_are_valid`]).
pub const fn keccak_flag_word(read: RateLayout, write: WriteMode) -> u64 {
    assert!(keccak_modes_are_valid(read, write));
    write.flags()
        | match read.read_flag() {
            Some(f) => 1 << f,
            None => 0,
        }
}

/// The read layout and the write mode a valid flag word names (`keccak_flags_are_valid`), `None` for another word.
pub const fn keccak_modes(word: u64) -> Option<(RateLayout, WriteMode)> {
    // The layout of the bits of `word` from `odd` on: `odd`, the `second` flag if any, then the packed ones.
    const fn layout(word: u64, odd: usize, second: bool) -> RateLayout {
        let bits = word >> odd;
        if bits & 1 == 1 {
            return RateLayout::Odd;
        }
        if second && bits >> 1 & 1 == 1 {
            return RateLayout::Head;
        }
        let packed = bits >> (1 + second as usize) & 0x1f;
        if packed == 0 {
            RateLayout::Even
        } else {
            RateLayout::Packed(KECCAK_PACKED[packed.trailing_zeros() as usize])
        }
    }
    let read = layout(word, KECCAK_FLAG_ODD, true);
    let cut = word >> KECCAK_FLAG_CUT & 0x1f;
    let write = if word >> KECCAK_FLAG_STATE & 1 == 1 {
        WriteMode::State(layout(word, KECCAK_FLAG_OUT_ODD, false))
    } else if word >> KECCAK_FLAG_TWO & 1 == 1 {
        WriteMode::Two
    } else if word >> KECCAK_FLAG_VALUE & 1 == 1 {
        WriteMode::Value
    } else if cut != 0 {
        WriteMode::Cut(KECCAK_PACKED[cut.trailing_zeros() as usize])
    } else {
        return None;
    };
    if keccak_flag_word(read, write) == word {
        Some((read, write))
    } else {
        None
    }
}

/// The local columns whose weighted sum is the bytes `[from, to)`, at most eight, of the input or of the output
/// (`output`), from byte 0 of a limb: each column and the bit its word starts at. A lane when the run is one, else
/// chunks, heads and the tail ([`bytes_word`]).
pub fn keccak_limb_columns(output: bool, from: usize, to: usize) -> Vec<(usize, usize)> {
    let (lanes, words) = if output {
        (KECCAK_OUT, KECCAK_OUT)
    } else {
        (KECCAK_IN, KECCAK_INW)
    };
    if from.is_multiple_of(8) && to == from + 8 {
        return vec![(lanes + from / 8, 0)];
    }
    let mut columns = Vec::new();
    let mut at = from;
    while at < to {
        // The longer word starting here that the run holds whole: a chunk, else two bytes.
        let (word, end) = [4, 2]
            .into_iter()
            .map(|n| (at + n).min(RATE_BYTES))
            .filter(|&end| end <= to)
            .find_map(|end| Some((bytes_word(output, at, end)?, end)))
            .expect("a limb's bytes are words");
        columns.push((words + word, 8 * (at - from)));
        at = end;
    }
    columns
}

/// A limb as a linear form over the local columns, `x^shift` on each of its words: the input's limbs (`fill` the
/// column of a fill limb) or the output's (a fill limb zero).
fn limb_form(limb: Limb, fill: Option<usize>) -> BTreeMap<usize, E> {
    match limb {
        Limb::Bytes(from, to) => keccak_limb_columns(fill.is_none(), from, to)
            .into_iter()
            .map(|(column, shift)| (column, E::from(K(1 << shift))))
            .collect(),
        Limb::Fill => fill.into_iter().map(|column| (column, E::ONE)).collect(),
        Limb::Zero => BTreeMap::new(),
    }
}

/// `base + Σ flag·(other + base)` over `others`, each a flag and what the limb holds under it, at most one flag set:
/// the limb `base`, or the limb of the flag that is set.
fn selected_limb(base: &BTreeMap<usize, E>, others: &[(usize, BTreeMap<usize, E>)]) -> Form {
    let mut form = Form::sum(base.iter().map(|(&column, &c)| Form::term(&[column], c)));
    for (flag, other) in others {
        let mut delta = base.clone();
        for (&column, &c) in other {
            *delta.entry(column).or_default() += c;
        }
        for (column, c) in delta.into_iter().filter(|&(_, c)| c != E::ZERO) {
            form = form + Form::term(&[column.min(*flag), column.max(*flag)], c);
        }
    }
    form
}

fn flushes_keccak() -> Flushes {
    let [pc, fp, flag_word, o_cap, o_out, fill] = cols(KECCAK_HEAD, ["pc", "fp", "F", "o_cap", "o_out", "fill"]);
    let o_m: [usize; KECCAK_READS] = std::array::from_fn(|c| KECCAK_O0_COL + c);
    let flag = |k: usize| KECCAK_INW + k;
    let state = flag(KECCAK_FLAG_STATE);
    let packed = KECCAK_PACKED.map(RateLayout::Packed);
    let mut flushes = Flushes::default();
    flushes.state_step(pc, fp);
    let operands = o_m.into_iter().chain([o_cap, o_out, flag_word]).map(|i| col(i, 0));
    flushes.bytecode(pc, KECCAK_CNT_BC, OP_KECCAK, operands.collect());
    // The words read: the nine message words, each limb what the layout the flags name puts there, the even one with
    // no flag, then the four capacity cells.
    let read_layouts: Vec<RateLayout> = [RateLayout::Odd, RateLayout::Head].into_iter().chain(packed).collect();
    for c in 0..KECCAK_STATE_CELLS {
        let values = std::array::from_fn(|i| {
            if c >= KECCAK_READS {
                return selected_limb(&limb_form(keccak_capacity_limb(c - KECCAK_READS, i), Some(fill)), &[]);
            }
            let others: Vec<_> = (read_layouts.iter())
                .map(|l| (flag(l.read_flag().unwrap()), limb_form(l.limb(c, i), Some(fill))))
                .collect();
            selected_limb(&limb_form(RateLayout::Even.limb(c, i), Some(fill)), &others)
        });
        let address = match c {
            0..KECCAK_READS => prod(fp, o_m[c], 0),
            _ => prod(fp, o_cap, (c - KECCAK_READS) as u64),
        };
        flushes.memory(address, KECCAK_CNT + c, &values);
    }
    // The words written, in one mode: each limb the even state's, or what the flag that is set puts there, a written
    // state's layout, `value` or a cut. Word 0 always, word 1 but under `value`, the rest under `state`.
    let out_layouts = [RateLayout::Odd].into_iter().chain(packed);
    let cuts = KECCAK_PACKED.iter().enumerate();
    let modes: Vec<(usize, WriteMode)> = out_layouts
        .map(|layout| (layout.out_flag().unwrap(), WriteMode::State(layout)))
        .chain([(KECCAK_FLAG_VALUE, WriteMode::Value)])
        .chain(cuts.map(|(k, &t)| (KECCAK_FLAG_CUT + k, WriteMode::Cut(t))))
        .map(|(f, mode)| (flag(f), mode))
        .collect();
    let two_words: Vec<usize> = [state, flag(KECCAK_FLAG_TWO)]
        .into_iter()
        .chain((0..KECCAK_PACKED.len()).map(|k| flag(KECCAK_FLAG_CUT + k)))
        .collect();
    for k in 0..KECCAK_STATE_CELLS {
        let values = std::array::from_fn(|i| {
            let others: Vec<_> = (modes.iter())
                .filter(|(_, mode)| k < mode.words())
                .map(|&(f, mode)| (f, limb_form(mode.limb(k, i), None)))
                .collect();
            selected_limb(&limb_form(WriteMode::Two.limb(k, i), None), &others)
        });
        let (address, count) = (prod(fp, o_out, k as u64), KECCAK_CNT + KECCAK_STATE_CELLS + k);
        match k {
            0 => flushes.memory(address, count, &values),
            1 => flushes.memory_if_any(&two_words, address, count, &values),
            _ => flushes.memory_if_any(&[state], address, count, &values),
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
// KECCAK's columns: these, then the input lanes `in_l` (q_keccak's slots), the output words (`keccak::output_words`),
// the input words (`keccak::input_words`: the flags, bits of `F`, then words of the input lanes), a read count `cnt_c`
// for each word read (the nine message words, the four capacity cells) then each written, and `cnt_bc`. Only `fill`
// and the counts are committed in blocks of their own: an input lane is a slot of q_keccak, the output and input
// words' claims go to the Keccak reduction, and the 14 head columns before `fill` ride q_keccak's spare slots, `F` at
// `keccak::FLAG_SLOT`. `fill` is a read's limb with no lane.
#[rustfmt::skip]
const KECCAK_HEAD: &[&str] = &[
    "pc", "fp", "F", "o_0", "o_1", "o_2", "o_3", "o_4", "o_5", "o_6", "o_7", "o_8", "o_cap", "o_out", "fill",
];
/// The message words a `KECCAK` reads: a block's nine.
pub const KECCAK_READS: usize = 9;
/// The capacity cells a `KECCAK` reads, lanes 17..25 two to a cell.
pub const KECCAK_CAP_CELLS: usize = 4;
/// The words a `KECCAK` reads, and the words a state takes in memory, which a `KECCAK` under `state` writes: its rate
/// in a layout, then its capacity.
pub const KECCAK_STATE_CELLS: usize = KECCAK_READS + KECCAK_CAP_CELLS;
/// `KECCAK`'s flags, bit `k` of its flag word `F`. The layout of the message words, at most one: `odd`, `head`, or
/// `packed_s` at `KECCAK_FLAG_PACKED + (s - 2) / 4`. The layout of a written state, at most one and only under `state`:
/// `out_odd`, or `out_packed_s` at `KECCAK_FLAG_OUT_PACKED + (s - 2) / 4`. The write mode, exactly one: `state`, `two`,
/// `value`, or `cut_t` at `KECCAK_FLAG_CUT + (t - 2) / 4`.
pub const KECCAK_FLAG_ODD: usize = 0;
pub const KECCAK_FLAG_HEAD: usize = 1;
pub const KECCAK_FLAG_PACKED: usize = 2;
pub const KECCAK_FLAG_OUT_ODD: usize = 7;
pub const KECCAK_FLAG_OUT_PACKED: usize = 8;
pub const KECCAK_FLAG_STATE: usize = 13;
pub const KECCAK_FLAG_TWO: usize = 14;
pub const KECCAK_FLAG_VALUE: usize = 15;
pub const KECCAK_FLAG_CUT: usize = 16;
pub const KECCAK_FLAGS: usize = 21;
/// The columns of the flag word, of the first message word's offset and of the read limb with no lane.
pub const KECCAK_FLAG_COL: usize = col_index(KECCAK_HEAD, "F");
pub const KECCAK_O0_COL: usize = col_index(KECCAK_HEAD, "o_0");
pub const KECCAK_FILL_COL: usize = col_index(KECCAK_HEAD, "fill");
pub const KECCAK_IN: usize = KECCAK_HEAD.len();
pub const KECCAK_OUT: usize = KECCAK_IN + STATE_LANES;
pub const KECCAK_INW: usize = KECCAK_OUT + OUTPUT_WORDS;
pub const KECCAK_CNT: usize = KECCAK_INW + INPUT_WORDS;
/// Read counts: the words read (the message words, the capacity cells), then a state's words written.
pub const KECCAK_COUNTS: usize = 2 * KECCAK_STATE_CELLS;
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
// The input-word claim weighs `F` at `keccak::FLAG_SLOT`: it must be the spare slot its column rides.
const _: () = {
    let slot = crate::keccak::FLAG_SLOT;
    assert!(slot >= QKECCAK_SLOTS && slot - QKECCAK_SLOTS < QKECCAK_SPARE);
    assert!(spare_local(slot - QKECCAK_SLOTS) == KECCAK_FLAG_COL);
};

/// The slot of `q_keccak` the global column `column` IS, if it is one: an input lane (slot = lane), or one of the
/// KECCAK table's own columns riding a slot past the committed states. The layers weigh none of those spare slots, and
/// the input-word claim weighs only the one holding `F` (`keccak::FLAG_SLOT`), exactly its column. So the stack
/// carries those columns there rather than a block of zeros and a block of its own.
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

/// Each column's place in the stack at the announced sizes, `None` for a column with no block of its own
/// ([`keccak_column`]), with the stack's log size and the lanes its commitment encodes: `build_layout`'s stack.
pub fn stacked_placements(
    log_memory: usize,
    log_bytecode: usize,
    table_log_heights: &[usize],
) -> (Vec<Option<Placement>>, usize, usize) {
    let kappas = column_kappas(&tables(), log_memory, log_bytecode, table_log_heights);
    let (offsets, stack_log, lanes) = stack(&kappas);
    let placements = (kappas.iter().enumerate())
        .map(|(column, &variables)| offsets.get(&column).map(|&index| Placement { variables, index }))
        .collect();
    (placements, stack_log, lanes)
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
    use super::keccak_model::{Flags, Rng, capacity_cells, message_words, state_bytes, writes};

    /// Every valid flag word, of the `2^21`.
    fn valid_words() -> Vec<u64> {
        (0..1u64 << KECCAK_FLAGS)
            .filter(|&w| crate::keccak_flags_are_valid(w))
            .collect()
    }

    /// `keccak_flags_are_valid` is the description's rule on every word below `2^22`, and on words with a high bit; a
    /// valid word is the word of the modes it names, and no other word names modes.
    #[test]
    fn keccak_flag_validity_is_the_models() {
        let high = [1u64 << 22, 1 << 40, 1 << 63];
        let state = 1 << KECCAK_FLAG_STATE;
        for word in (0..1u64 << 22).chain(high.iter().flat_map(|&h| [h, h | state, h | state | 1])) {
            let valid = Flags::valid(word);
            assert_eq!(crate::keccak_flags_are_valid(word), valid, "word {word:#x}");
            assert_eq!(keccak_modes(word).is_some(), valid, "word {word:#x}");
        }
        assert_eq!(valid_words().len(), 8 * (7 + 1 + 1 + 5));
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
    fn set_input(cols: &mut [E], a: &[u64; 25], word: u64) {
        for (l, &lane) in a.iter().enumerate() {
            cols[KECCAK_IN + l] = E::from(K(lane));
        }
        for (v, x) in crate::keccak::input_words(a, word).into_iter().enumerate() {
            cols[KECCAK_INW + v] = E::from(K(x));
        }
    }

    /// The offsets of a test row's operands: message word `c` at `10 + 3 c`, the capacity run at 40, the output run at
    /// 50.
    const O_CAP: u64 = 40;
    const O_OUT: u64 = 50;

    /// A random row of flag word `word`, every count `g^7`.
    fn row(rng: &mut Rng, word: u64, columns: &[String]) -> Row {
        let fl = Flags::of(word);
        let a: [u64; 25] = std::array::from_fn(|_| rng.next());
        let fill = rng.next();
        let fp = 1000;
        let addr = |offset: u64| gpow(fp + offset);
        let mut cols = vec![E::ZERO; columns.len()];
        let named = [
            ("pc", gpow(5)),
            ("fp", gpow(fp)),
            ("F", E::from(K(word))),
            ("fill", E::from(K(fill))),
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
        for (c, word) in message_words(fl.read, &input, fill).into_iter().enumerate() {
            accesses.push((addr(10 + 3 * c as u64), value(word)));
        }
        for (k, word) in capacity_cells(&input).into_iter().enumerate() {
            accesses.push((addr(O_CAP + k as u64), value(word)));
        }
        for (k, word) in writes(fl.mode, &state_bytes(&h)).into_iter().enumerate() {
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

    /// The bytecode tuple is the opcode, the eleven offsets in the order of their slots, then the flag word, and a
    /// flush's coefficients lie in `K`.
    #[test]
    fn keccak_bytecode_tuple_fills_the_bus() {
        let t = &tables()[OP_KECCAK];
        let mut rng = Rng(0x1234_5678_9abc_def1);
        let row = row(&mut rng, 1 << KECCAK_FLAG_VALUE | 1 << KECCAK_FLAG_HEAD, &t.columns);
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
        // The write mode changes no read.
        let words: Vec<u64> = valid_words()
            .into_iter()
            .filter(|w| w >> KECCAK_FLAG_OUT_ODD == 1 << (KECCAK_FLAG_TWO - KECCAK_FLAG_OUT_ODD))
            .collect();
        assert_eq!(words.len(), 8);
        let mut rng = Rng(0x0bad_cafe_f00d_1234);
        for word in words {
            let row = row(&mut rng, word, &t.columns);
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

    /// The table's widths: the columns in blocks of their own, those riding q_keccak's spare slots, and the virtual
    /// words.
    #[test]
    fn keccak_table_widths() {
        let base = GLOBAL_COLUMN_BASES[OP_KECCAK];
        let kinds = |f: fn(Option<KeccakColumn>) -> bool| (base..N_COLUMNS).filter(|&c| f(keccak_column(c))).count();
        let own = kinds(|k| k.is_none());
        let riding = kinds(|k| matches!(k, Some(KeccakColumn::Slot(s)) if s >= QKECCAK_SLOTS));
        let lanes = kinds(|k| matches!(k, Some(KeccakColumn::Slot(s)) if s < QKECCAK_SLOTS));
        let words = kinds(|k| k == Some(KeccakColumn::Virtual));
        assert_eq!(
            (own, riding, lanes, words),
            (
                1 + KECCAK_COUNTS + 1,
                QKECCAK_SPARE,
                STATE_LANES,
                OUTPUT_WORDS + INPUT_WORDS
            )
        );
        assert_eq!(
            (OUTPUT_WORDS, INPUT_WORDS, KECCAK_FLAGS, KECCAK_COUNTS),
            (63, 59, 21, 26)
        );
    }
}

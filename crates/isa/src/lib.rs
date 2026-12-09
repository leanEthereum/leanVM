//! The leanVM instruction set, shared by the zkDSL compiler, which emits it, and both provers, which execute and prove
//! it: the opcodes ([`Op`]), the hints a compiled program carries for its prover ([`RHint`]), the program as the
//! compiler hands it over ([`CompiledProgram`]) and as the provers prove it ([`Program`]). Machine words are the
//! verifier's field elements; [`g_pow`] is the g-power a bytecode operand or index holds. Each prover tree implements [`Prover`]. [`pretty_integer`] and [`pretty_f64`] format the
//! counts the compiler, provers and benchmarks print.

mod export_hints;
mod pretty;
mod program;
mod prover;

pub use pretty::{pretty_f64, pretty_integer};
pub use program::{Program, g_pow};
pub use prover::{Prover, Stats};
use std::collections::HashMap;
use verifier::{E, K};

/// Cells a `KECCAK` reads: a message block's nine, the rate lanes 0..17 in a layout.
pub const RATE_CELLS: usize = verifier::layout::KECCAK_READS;
/// Cells a continued hash's state takes in memory: the digest's two cells, then the token
/// ([`Op::Keccak`]'s `out`), of which a row writes those its flags name.
pub const STATE_CELLS: usize = 3;

/// Frame-relative offset operand.
pub type Off = u32;

/// A compiled program: the bytecode, a power of two long, and what its prover needs besides.
#[derive(Clone, Debug)]
pub struct CompiledProgram {
    pub prog: Vec<Op>,
    /// Allocation and advice hints, keyed by global pc: the nondeterminism an execution needs.
    pub hints: HashMap<u32, Vec<RHint>>,
    /// The size of `main`'s frame.
    pub main_frame: u32,
    /// Function pc-ranges `(name, entry, len)`, for profiles and failure reports.
    pub fn_ranges: Vec<(String, u32, u32)>,
    /// Source line of the statement that emitted each pc, shorter than `prog`, which is padded.
    pub src_lines: Vec<u32>,
}

impl CompiledProgram {
    /// Instructions before the pad to a power of two: the compiled functions, or the whole bytecode of a
    /// hand-assembled program.
    pub fn code_len(&self) -> usize {
        match self.fn_ranges.as_slice() {
            [] => self.prog.len(),
            ranges => ranges.iter().map(|&(_, _, len)| len as usize).sum(),
        }
    }

    /// Where `pc` came from: `"verify_sub (line 2204)"` when the compiler left a line for it, the function name alone
    /// otherwise (a hand-assembled program, or padding). A run-time failure reports it.
    pub fn site_at(&self, pc: u32) -> String {
        match self.src_lines.get(pc as usize) {
            Some(&line) if line != 0 => format!("{} (line {line})", self.fn_at(pc)),
            _ => self.fn_at(pc).to_string(),
        }
    }

    /// The compiled function containing `pc`.
    fn fn_at(&self, pc: u32) -> &str {
        self.fn_ranges
            .iter()
            .find(|(_, entry, len)| pc >= *entry && pc < *entry + *len)
            .map_or("<unknown fn>", |(name, _, _)| name.as_str())
    }
}

#[derive(Clone, Copy, Debug)]
pub enum Op {
    Xor {
        a: u32,
        b: u32,
        c: u32,
    },
    Mul {
        a: u32,
        b: u32,
        c: u32,
    },
    Set {
        o: u32,
        /// The immediate stored into `mem[fp·o]`. A full 128-bit machine word
        /// (`E`); K-valued constants (addresses, small ints) ride the
        /// low lane with `c1 = 0`.
        k: E,
    },
    Deref {
        o1: u32,
        o2: u32,
        o3: u32,
        mode: DerefMode,
    },
    Jump {
        oc: u32,
        od: u32,
        of: u32,
    },
    /// `KECCAK`: the Keccak-f\[1600\] permutation of a state whose rate lanes 0..17 nine message cells give, in the
    /// layout `flags.in_odd` names (`verifier::layout::keccak_cell_lanes`): six independently addressed cells `m`,
    /// two consecutive cells from `run`, and the cell `b8`. `imm` is added to cell 2's high limb.
    ///
    /// The input state is the message, the capacity zero, unless the row continues a state under `cont`: the one the
    /// token in cell `tok` names, a token being what a row with `more` wrote, with the message added to its rate lanes
    /// (a sponge block). A token is continued at most once.
    ///
    /// The output: the digest's first cell at `out` under `w0`, its second at `out + 1` under `w1` (under `trunc` the
    /// output's bytes 16 and 17, then zeros), a token at `out + 2` under `more`. Each prover proves the relation by
    /// its Keccak reduction.
    Keccak {
        m: [u32; 6],
        run: u32,
        b8: u32,
        tok: u32,
        out: u32,
        imm: u64,
        flags: KeccakFlags,
    },
}

/// A `KECCAK`'s flags, the bits of one bytecode word (`verifier::layout::KECCAK_FLAG_*`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct KeccakFlags {
    pub in_odd: bool,
    pub w0: bool,
    pub w1: bool,
    pub trunc: bool,
    pub more: bool,
    pub cont: bool,
    /// Lane 3 is read big endian (an address word).
    pub kp: bool,
    /// Lanes 5, 6 and bits 0..15 of lane 7 are a hinted value (`RHint::KeccakFree`).
    pub start: bool,
    /// The value at byte 40 is the previous row's output (through the token).
    pub chain: bool,
    /// A Merkle parent whose current child, the previous row's output, is the left one; the sibling is hinted.
    pub node_l: bool,
    /// The same, the current child the right one.
    pub node_r: bool,
    /// A node address at shift `s`: port 2's high limb reads `x^(8 - s)` times lane 4 read big endian.
    pub shift: Option<u8>,
    /// The message digest: lanes 0, 1 and bits 0..15 of lane 2 are hinted.
    pub dig: bool,
    /// A stream write at byte offset `2 c` (`c < 8`): `out` and `out + 1` take the output's 18 bytes there.
    pub sw: Option<u8>,
    /// An encoding: bits 16..48 of lane 7 are the hinted counter (`RHint::KeccakFree`, its first four bytes).
    pub enc: bool,
}

impl KeccakFlags {
    /// The bytecode word, `cont` the even layout's or the odd one's continuation as `in_odd` says, or `None` if
    /// `shift` or `sw` is 8 or more or the flags combine as no word may ([`verifier::keccak_flags_are_valid`]).
    pub fn word(&self) -> Option<u64> {
        if self.shift.is_some_and(|s| s >= 8) || self.sw.is_some_and(|c| c >= 8) {
            return None;
        }
        let word = self.bits();
        verifier::keccak_flags_are_valid(word).then_some(word)
    }

    /// The flags' bits, valid or not, a `shift` or `sw` of 8 or more setting none.
    fn bits(&self) -> u64 {
        use verifier::layout::*;
        let bits = [
            (self.in_odd, KECCAK_FLAG_IN_ODD),
            (self.w0, KECCAK_FLAG_W0),
            (self.w1, KECCAK_FLAG_W1),
            (self.trunc, KECCAK_FLAG_TRUNC),
            (self.more, KECCAK_FLAG_MORE),
            (self.cont && !self.in_odd, KECCAK_FLAG_CONT_EVEN),
            (self.cont && self.in_odd, KECCAK_FLAG_CONT_ODD),
            (self.kp, KECCAK_FLAG_KP),
            (self.start, KECCAK_FLAG_START),
            (self.chain, KECCAK_FLAG_CHAIN),
            (self.node_l, KECCAK_FLAG_NODE_L),
            (self.node_r, KECCAK_FLAG_NODE_R),
            (self.dig, KECCAK_FLAG_DIG),
            (self.enc, KECCAK_FLAG_ENC),
        ];
        let word = bits.iter().fold(0, |w, &(f, k)| w | u64::from(f) << k);
        let one_of = |base: usize, s: Option<u8>| s.filter(|&s| s < 8).map_or(0, |s| 1 << (base + s as usize));
        word | one_of(KECCAK_FLAG_SH, self.shift) | one_of(KECCAK_FLAG_SW, self.sw)
    }

    /// Whether one of the flags `flags` (bits of the word) is set in `bits`.
    fn any(bits: u64, flags: &[usize]) -> bool {
        flags.iter().any(|&k| bits >> k & 1 == 1)
    }

    /// Whether the row reads the previous row's output through a token (`verifier::layout::KECCAK_LINK_FLAGS`).
    pub fn linked(&self) -> bool {
        Self::any(self.bits(), &verifier::layout::KECCAK_LINK_FLAGS)
    }

    /// Whether the row takes a hinted value, `RHint::KeccakFree` (`verifier::layout::KECCAK_FREE_FLAGS`).
    pub fn free(&self) -> bool {
        Self::any(self.bits(), &verifier::layout::KECCAK_FREE_FLAGS)
    }

    /// Per message cell, whether the row leaves it unread (`verifier::layout::KECCAK_PORT_GATES`).
    pub fn unread(&self) -> [bool; RATE_CELLS] {
        let bits = self.bits();
        verifier::layout::KECCAK_PORT_GATES.map(|gates| Self::any(bits, gates))
    }
}

/// The source `DEREF` stores at `mem[loc_o1·o2]`: a local cell, the return
/// address `g²·pc`, or the frame pointer. Encoded as two boolean flags `(f_pc,
/// f_fp)`: `Cell=(0,0)`, `Pc=(1,0)`, `Fp=(0,1)`, keeping the store constraint degree 2.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DerefMode {
    Cell,
    Pc,
    Fp,
}

impl DerefMode {
    /// The `f_pc` flag.
    pub const fn f_pc(self) -> bool {
        matches!(self, Self::Pc)
    }

    /// The `f_fp` flag.
    pub const fn f_fp(self) -> bool {
        matches!(self, Self::Fp)
    }
}

/// Where a computed-advice bit buffer lives. Frame cells are ordinary memory, so
/// a run of them serves as well as a heap region and costs no `DEREF` to index at
/// a compile-time offset; the heap form stays for a buffer indexed at run time.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BitsDest {
    /// Frame cells `fp+base+k`.
    Stack(Off),
    /// Heap cells `m[fp+ptr]·g^k`, the pointer read at run time.
    Heap(Off),
}

/// A hint resolved to concrete offsets/sizes, keyed by global program counter.
#[derive(Clone, Debug)]
pub enum RHint {
    /// Announce a pointer into a reserved run of frames.
    FrameAddress { offset: Off },
    /// Reserve `log_g(m[end] * start_inverse)` consecutive frames of `size` cells, then `tail`
    /// cells more, the final, untaken call's frame, of which the call writes only those.
    AllocFrames {
        ptr: Off,
        size: u32,
        end: Off,
        start_inverse: K,
        tail: u32,
    },
    /// Allocate a fresh region of `size` cells and write `g^{base}` to the cell.
    Alloc { ptr: Off, size: u32 },
    /// `Alloc` with the cell count read at runtime as the g-power exponent of
    /// `m[fp+size]`.
    AllocDyn { ptr: Off, size: Off },
    /// `Alloc` of `sizes[k]` cells, where `m[fp+sel] = g^k`: a dispatched call's frame, sized
    /// by the arm it selects.
    AllocArm { ptr: Off, sel: Off, sizes: Vec<u32> },
    /// Write the address of frame cell `cell`, `g^{fp+cell}`, to `fp+ptr`.
    CellAddress { ptr: Off, cell: Off },
    /// Pop stream `name`'s next entry (`len` values) into frame cells `fp+base+k`.
    WitnessStack { name: String, base: Off, len: u32 },
    /// Pop stream `name`'s next entry (`len` values) into heap cells `m[fp+ptr]·g^{lo+k}`.
    WitnessHeap { name: String, ptr: Off, lo: u32, len: u32 },
    /// Write `g^max(log2_ceil(value), floor)` into `fp+dst`, where `value` is the
    /// integer reconstructed from the `nbits` bits at `bits`.
    Log2Ceil {
        bits: BitsDest,
        dst: Off,
        nbits: u32,
        floor: u32,
    },
    /// Write the low `nbits` bits of `m[fp+value]` into `bits`.
    BitDecompose { value: Off, bits: BitsDest, nbits: u32 },
    /// Write the `nbits` bits of `n`, where `m[fp+value] = g^n` (a bounded
    /// discrete log at witness generation), into `bits`.
    BitDecomposeExp { value: Off, bits: BitsDest, nbits: u32 },
    /// Write `g^d_j` for the `ndigits` base-`2^digit_bits` digits `d_j` of `n >> s` into
    /// `dst`, where `m[fp+value] = g^n` with `n < 2^nbits` and `s` is `start` or, given
    /// `start_cell`, the exponent of `m[fp+start_cell]`.
    DigitDecomposeExp {
        value: Off,
        dst: BitsDest,
        nbits: u32,
        ndigits: u32,
        digit_bits: u32,
        start: u32,
        start_cell: Option<Off>,
    },
    /// Write `count` windows of `width` bits of `m[fp+value]`, from bit `start` on, into
    /// `dest` from cell `at` on, as g-powers: window `i` is `g^n` for `n` its bits read as an integer.
    WindowsExp {
        value: Off,
        dest: BitsDest,
        at: u32,
        start: u32,
        width: u32,
        count: u32,
    },
    /// Write the first `len` K-coordinate limbs of `m[fp+value]` to
    /// `m[fp+base..]`. Computed advice; callers constrain the result.
    FieldLimbs { value: Off, base: Off, len: u32 },
    /// The next `KECCAK`'s hinted value: stream `name`'s next entry, two cells (an 18-byte value as its first 16
    /// bytes, then its last two and zeros).
    KeccakFree { name: String },
    /// Write `m[fp+value]⁻¹` to `m[fp+dst]`, or `0` when the value is zero.
    /// Untrusted: `assert a != b` multiplies the two back together and asserts
    /// `1`, which a zero value cannot satisfy (`FnLower::lower_assert_ne`).
    Inverse { value: Off, dst: Off },
    /// Prover-side debug print (`print(...)` in the zkDSL): display the value
    /// of `m[fp+cell]` at this program point. Witness generation only.
    Print { label: String, cell: Off },
}

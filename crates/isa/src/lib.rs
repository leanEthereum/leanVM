//! The leanVM instruction set, shared by the zkDSL compiler, which emits it, and both provers, which execute and prove
//! it: the opcodes ([`Op`]), the hints a compiled program carries for its prover ([`RHint`]), the program as the
//! compiler hands it over ([`CompiledProgram`]) and as the provers prove it ([`Program`]). Machine words are the
//! verifier's field elements; [`g_pow`] is the g-power a bytecode operand or index holds. Each prover tree implements [`Prover`]. [`pretty_integer`] and [`pretty_f64`] format the
//! counts the compiler, provers and benchmarks print. [`keccak_input`] and [`place_value`] are `KECCAK`'s semantics on
//! memory words, which both executors run.

mod export_hints;
mod keccak;
mod pretty;
mod program;
mod prover;

pub use keccak::{
    KECCAK_OPERAND_OUT, KeccakOp, Limbs, cells_of_state, keccak_cell, keccak_input, place_value, state_of_cells,
};
pub use pretty::{pretty_f64, pretty_integer};
pub use program::{Program, g_pow};
pub use prover::{Iteration, Prover, Split, Stats};
use std::collections::HashMap;
use verifier::{E, K};

/// Message cells a `KECCAK` reads: a block's nine, the rate lanes 0..17 in a layout.
pub const RATE_CELLS: usize = verifier::layout::KECCAK_READS;
/// Capacity cells a `KECCAK` reads, lanes 17..25 two to a cell ([`Op::Keccak`]'s `cap`).
pub const CAP_CELLS: usize = verifier::layout::KECCAK_CAP_CELLS;
/// Cells a state takes in memory: its nine rate cells in a layout, then its four capacity cells. A `KECCAK` under
/// `out_all` writes them at `out`.
pub const STATE_CELLS: usize = verifier::layout::KECCAK_STATE_CELLS;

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
    /// The `mul_range` loops whose every iteration runs to the self-call, one helper call each: an executor may run
    /// their iterations in parallel. Not part of the proof.
    pub loops: Vec<Loop>,
}

/// A `mul_range` loop's helper: an iteration is one call of it, in a frame of its own among frames reserved
/// together.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Loop {
    /// The helper's first pc.
    pub entry: u32,
    /// Its frame's size, the distance between two iterations' frames.
    pub frame: u32,
    /// Its iterations, when a constant; otherwise the frame holds the counter `g^i` at offset 2 and the stop bound
    /// `g^stop` at offset 3.
    pub count: Option<u32>,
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
        /// The immediate stored into `mem[fp·o]`. A full 192-bit machine word
        /// (`E`); K-valued constants (addresses, small ints) ride the
        /// low lane with `c1 = c2 = 0`.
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
    /// layout `flags.in_odd` names (`verifier::layout::keccak_cell_lanes`): four independently addressed cells `m`,
    /// four consecutive cells from `tail`, and the cell `b8`; and whose capacity lanes 17..25 the four cells from `cap`
    /// give. Under `val` (an even row) input bytes 40..58 and 58..76 are the values of the slots `x[0]` and `x[1]`,
    /// each two cells holding an 18-byte value at their bytes 0..18 and zero at 18..32, and the message cells hold
    /// zero there; without, both slots hold zero.
    ///
    /// The output: the state's first cell from `out`, its first two under `out_two`, all thirteen under `out_all`, in
    /// the layout `out_odd` names; under `place = o` the two cells hold the output's first 18 bytes at their byte `o`,
    /// their other bytes the cells' own. Each prover proves the relation by its Keccak reduction.
    Keccak {
        m: [u32; 4],
        tail: u32,
        b8: u32,
        cap: u32,
        out: u32,
        x: [u32; 2],
        flags: KeccakFlags,
    },
}

/// A `KECCAK`'s flags, the bits of one bytecode word (`verifier::layout::KECCAK_FLAG_*`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct KeccakFlags {
    pub in_odd: bool,
    /// The written state's rate is in the odd layout.
    pub out_odd: bool,
    /// The output's cells 0 and 1 are written.
    pub out_two: bool,
    /// The whole output state is written, thirteen cells.
    pub out_all: bool,
    /// Input bytes 40..76 are the value slots' (`verifier::layout::KECCAK_FLAG_VAL`).
    pub val: bool,
    /// A placed write at byte offset `o`, even and below 16: the two cells written hold the output's 18 bytes there.
    pub place: Option<u8>,
}

impl KeccakFlags {
    /// The bytecode word, or `None` if `place` names no flag or the flags combine as no word may
    /// ([`verifier::keccak_flags_are_valid`]).
    pub fn word(&self) -> Option<u64> {
        use verifier::layout::*;
        let place = match self.place {
            None => 0,
            Some(o) if o % 2 == 0 && o < 16 => 1 << (KECCAK_FLAG_PLACE + o as usize / 2),
            Some(_) => return None,
        };
        let bits = [
            (self.in_odd, KECCAK_FLAG_IN_ODD),
            (self.out_odd, KECCAK_FLAG_OUT_ODD),
            (self.out_two, KECCAK_FLAG_OUT_TWO),
            (self.out_all, KECCAK_FLAG_OUT_ALL),
            (self.val, KECCAK_FLAG_VAL),
        ];
        let word = bits.iter().fold(place, |w, &(f, k)| w | u64::from(f) << k);
        verifier::keccak_flags_are_valid(word).then_some(word)
    }

    /// The cells written from `out`: 13, 2 or 1.
    pub fn written(&self) -> usize {
        if self.out_all {
            STATE_CELLS
        } else if self.out_two {
            2
        } else {
            1
        }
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
    /// Write `m[fp+value]⁻¹` to `m[fp+dst]`, or `0` when the value is zero.
    /// Untrusted: `assert a != b` multiplies the two back together and asserts
    /// `1`, which a zero value cannot satisfy (`FnLower::lower_assert_ne`).
    Inverse { value: Off, dst: Off },
    /// Prover-side debug print (`print(...)` in the zkDSL): display the value
    /// of `m[fp+cell]` at this program point. Witness generation only.
    Print { label: String, cell: Off },
}

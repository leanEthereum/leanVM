//! The leanVM instruction set, which the guest's compiler, written in Lean, emits and the prover executes and
//! proves: the opcodes ([`Op`]), the hints a compiled program carries for its prover ([`RHint`]), the program as the
//! compiler hands it over ([`CompiledProgram`]) and as the prover proves it ([`Program`]). Machine words are the
//! verifier's field elements; [`g_pow`] is the g-power a bytecode operand or index holds. A proof returns its
//! [`Stats`].
//! [`disassemble`] renders bytecode.
//! [`pretty_integer`] and [`pretty_f64`] format the counts the compiler, prover and benchmarks print.
//! [`keccak_input`] and [`place_value`] are `KECCAK`'s semantics on memory words, which the executor runs.

mod disassemble;
mod export_hints;
mod keccak;
mod pretty;
mod program;
mod stats;
mod text;

pub use disassemble::disassemble;
pub use keccak::{
    KECCAK_OPERAND_OUT, KeccakOp, Limbs, cells_of_state, keccak_cell, keccak_input, place_value, state_of_cells,
};
pub use pretty::{pretty_f64, pretty_integer};
pub use program::{Program, g_pow};
pub use stats::Stats;
use std::collections::HashMap;
use verifier::{E, K};

/// Message cells a `KECCAK` reads: a block's nine, the rate lanes 0..17 in a layout.
pub const RATE_CELLS: usize = verifier::layout::KECCAK_READS;
/// Capacity cells a `KECCAK` reads, lanes 17..25 two to a cell ([`Op::Keccak`]'s `cap`).
pub const CAP_CELLS: usize = verifier::layout::KECCAK_CAP_CELLS;
/// Cells a state takes in memory: its nine rate cells in a layout, then its four capacity cells. A `KECCAK` under
/// `state` writes them at `out`.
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
    /// Source position of the statement that emitted each pc, `(line, file)`, shorter than `prog`, which is padded:
    /// `file` is `k` for `src_files[k - 1]`, `0` for none, and `line` is `0` for none.
    pub src_lines: Vec<(u32, u32)>,
    /// The source files `src_lines` names.
    pub src_files: Vec<String>,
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

    /// Where `pc` came from: `"verify_sub (formal/Proofs/lean_vm/LeanVM/Guest/Program/LeanXmss.lean:42)"` when the
    /// compiler left a file and line for it, `"main (line 5)"` for a line in no file, the function name alone otherwise
    /// (a hand-assembled program, or padding). A run-time failure reports it.
    pub fn site_at(&self, pc: u32) -> String {
        let name = self.fn_at(pc);
        match self.src_lines.get(pc as usize) {
            Some(&(line, file)) if line != 0 => {
                match file.checked_sub(1).and_then(|k| self.src_files.get(k as usize)) {
                    Some(path) => format!("{name} ({path}:{line})"),
                    None => format!("{name} (line {line})"),
                }
            }
            _ => name.to_string(),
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
    /// `KECCAK`: the Keccak-f\[1600\] permutation of a state whose rate lanes 0..17 nine message cells give, from their
    /// byte 0, or from byte 8 under `in_odd` (`verifier::layout::keccak_cell_lanes`): four independently addressed
    /// cells `m`, four consecutive cells from `tail`, and the cell `b8`; and whose capacity lanes 17..25 the four cells
    /// from `cap` give. Under `val` (an even row) input bytes 42..62 and 62..82 are the values of the slots `x[0]` and
    /// `x[1]`, each two cells holding a 20-byte value at their bytes 0..20 and zero at 20..32, and the message cells
    /// hold zero there; without, both slots hold zero.
    ///
    /// The output, in one mode: under `state` the state's thirteen cells from `out`, its rate from byte 0 or, under
    /// `out_odd`, byte 8; under `two` its first two cells, 32 bytes; under `place = o` its first 20 bytes at byte `o`
    /// of the cells from `out`, two, or three when `o = 14`; the executor keeps the cells' other bytes, which the proof
    /// does not pin. The prover proves the relation by its Keccak reduction.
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
///
/// The `Default` value sets no flag, so it names no write mode and [`Self::word`] rejects it: it is a base for struct
/// update syntax (`KeccakFlags { state: true, ..KeccakFlags::default() }`), not a `KECCAK`'s flags.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct KeccakFlags {
    /// The message's rate starts at byte 8 of its cells.
    pub in_odd: bool,
    /// The written state's rate starts at byte 8 of its cells.
    pub out_odd: bool,
    /// Input bytes 42..82 are the value slots' (`verifier::layout::KECCAK_FLAG_VAL`).
    pub val: bool,
    /// The whole output state is written, thirteen cells.
    pub state: bool,
    /// The output's first two cells are written, 32 bytes.
    pub two: bool,
    /// A placed write at byte offset `o`, even and below 16: the cells written, two or three
    /// (`verifier::layout::placed_cells`), hold the output's 20 bytes there.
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
            (self.val, KECCAK_FLAG_VAL),
            (self.state, KECCAK_FLAG_STATE),
            (self.two, KECCAK_FLAG_TWO),
        ];
        let word = bits.iter().fold(place, |w, &(f, k)| w | u64::from(f) << k);
        verifier::keccak_flags_are_valid(word).then_some(word)
    }

    /// The cells written from `out`: the state's 13, its first 2, or a placed write's two or three. Flags with no
    /// write mode, which no valid word has, give 13.
    pub fn written(&self) -> usize {
        match self.place {
            Some(o) => verifier::layout::placed_cells(o.into()),
            None if self.two => 2,
            None => STATE_CELLS,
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
    /// `1`, which a zero value cannot satisfy.
    Inverse { value: Off, dst: Off },
    /// Prover-side debug print: display the value of `m[fp+cell]` at this program point. Witness generation only.
    Print { label: String, cell: Off },
}

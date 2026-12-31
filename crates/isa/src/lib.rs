//! The leanVM instruction set, which the guest's compiler, written in Lean, emits and the prover executes and
//! proves: the opcodes ([`Op`]), the hints a compiled program carries for its prover ([`RHint`]), the program as the
//! compiler hands it over ([`CompiledProgram`]) and as the prover proves it ([`Program`]). Machine words are the
//! verifier's field elements; [`g_pow`] is the g-power a bytecode operand or index holds. A proof returns its
//! [`Stats`].
//! [`disassemble`] renders bytecode.
//! [`pretty_integer`] and [`pretty_f64`] format the counts the prover and the benchmarks print.
//! [`keccak_input`] and [`keccak_writes`] are `KECCAK`'s semantics on memory words, which the executor runs.

mod disassemble;
mod export_hints;
mod keccak;
mod pretty;
mod program;
mod stats;
mod text;

pub use disassemble::disassemble;
pub use keccak::{
    KECCAK_OPERAND_CAP, KECCAK_OPERAND_OUT, KeccakOp, Limbs, cells_of_state, keccak_input, keccak_writes,
    state_of_cells,
};
pub use pretty::{pretty_f64, pretty_integer};
pub use program::{Program, g_pow};
pub use stats::Stats;
use std::collections::HashMap;
pub use verifier::layout::{KECCAK_PACKED, Limb, RateLayout, WriteMode};
use verifier::{E, K};

/// Message words a `KECCAK` reads: a block's nine, the rate's 136 bytes in a layout.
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
    /// `DEREF`: the word `fp[o1]` (at `fp·g^o1`) is in `K`, and the word at `fp[o1]·g^o2` equals `fp[o3]`.
    Deref {
        o1: u32,
        o2: u32,
        o3: u32,
    },
    Jump {
        oc: u32,
        od: u32,
        of: u32,
    },
    /// `KECCAK`: the Keccak-f\[1600\] permutation of a state whose rate, its bytes 0..136, the nine message words at
    /// the offsets `m` give in the layout `flags.read` (`verifier::layout::RateLayout`), each word holding a run of the
    /// rate's bytes from its byte 0 and zero beyond, and whose capacity lanes 17..25 the four cells from `cap` give.
    ///
    /// The output, in the mode `flags.write` (`verifier::layout::WriteMode`), from `out` on: the state's thirteen
    /// words, its rate in a layout; its first 32 bytes in two words; its first 20 bytes in one word; or those 20 bytes
    /// cut in two words. Every write pins the whole of its words. The prover proves the relation by its Keccak
    /// reduction.
    Keccak {
        m: [u32; RATE_CELLS],
        cap: u32,
        out: u32,
        flags: KeccakFlags,
    },
}

/// A `KECCAK`'s flags, the bits of one bytecode word (`verifier::layout::KECCAK_FLAG_*`): the layout of the message
/// words it reads and what it writes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KeccakFlags {
    pub read: RateLayout,
    pub write: WriteMode,
}

impl KeccakFlags {
    /// The flags reading the even layout and writing `write`.
    pub const fn even(write: WriteMode) -> Self {
        Self {
            read: RateLayout::Even,
            write,
        }
    }

    /// The bytecode word, or `None` if the flags name no word: a packed layout or a cut at an offset that is none of
    /// `verifier::layout::KECCAK_PACKED`, or a state written in the head layout.
    pub fn word(&self) -> Option<u64> {
        verifier::layout::keccak_modes_are_valid(self.read, self.write)
            .then(|| verifier::layout::keccak_flag_word(self.read, self.write))
    }

    /// The flags a flag word names, or `None` for a word the verifier refuses (`verifier::keccak_flags_are_valid`).
    pub fn of_word(word: u64) -> Option<Self> {
        verifier::layout::keccak_modes(word).map(|(read, write)| Self { read, write })
    }

    /// The words written from `out`: the state's 13, 2, or a value's 1.
    pub fn written(&self) -> usize {
        self.write.words()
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

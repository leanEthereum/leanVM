//! The `x86v3clmul` tier of the prover, behind two C entry points: what `../build.sh` compiles to the pinned assembly.
//!
//! Both entries take the same flat input ([`Input`]), words in the caller's memory that spell an `isa::Program`, its
//! hints, the witness streams and the public input, and write into a buffer the caller provides ([`Output`]).
//! [`decode`] turns the words into the Rust values [`cpu::prove`] and [`cpu::execute`] take, checking every length,
//! pointer, tag and field width, so that a malformed input is a status and not a panic. Unused words must be zero.
//! Every value the prover takes has an encoding but for a `pc` mapped to an empty hint list, which runs as no list
//! at all; the decoded program has no function ranges or source lines, which only name a fault's site.
//! `../README.md` lists the layout as C.
//!
//! The decoding's own allocations are fallible ([`status::ALLOC_FAILED`]). The prover's are not: an allocation
//! failure inside [`cpu::prove`] or [`cpu::execute`], or in `Program::new`, aborts as Rust's allocation error
//! handler does.

use isa::{BitsDest, CompiledProgram, DerefMode, KeccakFlags, Op, Program, RHint};
use lean_vm_core::cpu::{self, ExecError, Fault, ProveError};
use primitives::field::F192;
use std::collections::HashMap;
use verifier::layout::{
    KECCAK_FLAG_IN_ODD, KECCAK_FLAG_OUT_ODD, KECCAK_FLAG_PLACE, KECCAK_FLAG_STATE, KECCAK_FLAG_TWO, KECCAK_FLAG_VAL,
};
use verifier::{E, K};

/// The input both entries read, 24 words. Every area is a pointer and a count; a count must be below `2^32`, and an
/// area of nonzero count needs a nonzero pointer, 8-byte aligned for an area of words. A pointer with a zero count
/// is not read.
#[repr(C)]
pub struct Input {
    /// `instruction_count` records of [`INSTRUCTION_WORDS`] words: the program, `pc` by `pc` ([`decode_op`]).
    pub instructions: u64,
    pub instruction_count: u64,
    /// `hint_count` records of [`HINT_WORDS`] words, by `pc` ascending, a `pc`'s hints in their order
    /// ([`decode_hint`]).
    pub hints: u64,
    pub hint_count: u64,
    /// The sizes of the `AllocArm` hints, one word each, the hints' lists one after another in hint order.
    pub arm_sizes: u64,
    pub arm_size_count: u64,
    /// The names, UTF-8, one after another: a hint's stream or label, a stream's name. A name's index is its place in
    /// `name_lengths`.
    pub name_bytes: u64,
    pub name_byte_count: u64,
    /// Each name's byte count, one word each; they sum to `name_byte_count`.
    pub name_lengths: u64,
    pub name_count: u64,
    /// `stream_count` records of two words: the stream's name index and its entry count. The streams' entries are
    /// `entries` one after another in stream order.
    pub streams: u64,
    pub stream_count: u64,
    /// Each entry's value count, one word each, in stream order; they sum to `value_count`. The entries' values are
    /// `values` one after another in entry order.
    pub entries: u64,
    pub entry_count: u64,
    /// `value_count` values of three words: `c0`, `c1`, `c2`.
    pub values: u64,
    pub value_count: u64,
    /// `main`'s frame size, below `2^32`.
    pub main_frame: u64,
    /// The public input's two words, `c0`, `c1`, `c2` each.
    pub public_input: [u64; 6],
    /// The PCS rate's log, below `2^32`; [`leanvm_prover_execute`] does not read it.
    pub log_inv_rate: u64,
}

/// The output both entries write, 4 words. The entries read `buffer` and `capacity` and write `length` and
/// `fault_pc`.
#[repr(C)]
pub struct Output {
    /// The result's area: bytes for [`leanvm_prover_prove`], 8-byte aligned words for [`leanvm_prover_execute`];
    /// nonzero when `capacity` is.
    pub buffer: u64,
    /// The area's size, in its units; below `2^32` words for [`leanvm_prover_execute`].
    pub capacity: u64,
    /// The result's size, in the area's units: under [`status::OK`] what was written, under
    /// [`status::BUFFER_TOO_SMALL`] what is needed, else `0`.
    pub length: u64,
    /// Under a fault status (`FAULT_*`), the `pc` the run failed at or in whose hints it failed, else `0`.
    pub fault_pc: u64,
}

/// The entries' return values.
pub mod status {
    pub const OK: u32 = 0;
    /// The input or output is malformed: a null or misaligned pointer, a count of `2^32` or more, an unknown tag, a
    /// field too wide or a nonzero unused word, names that are no UTF-8 or counts that do not sum, a hint at a `pc`
    /// outside the program or out of `pc` order, or a hint of a shape the executor refuses by panicking (a
    /// `BitDecompose` of more than 192 bits, a `WindowsExp` past bit 192, a `FieldLimbs` of other than one to three
    /// limbs).
    pub const BAD_INPUT: u32 = 1;
    /// `isa::Program::new` refuses the program: no bytecode the verifier accepts.
    pub const BAD_PROGRAM: u32 = 2;
    /// The result does not fit the buffer; `Output::length` holds its size.
    pub const BUFFER_TOO_SMALL: u32 = 3;
    /// An allocation of the decoding failed.
    pub const ALLOC_FAILED: u32 = 4;
    /// `ProveError::InvalidRate`.
    pub const INVALID_RATE: u32 = 16;
    /// `ProveError::UnconstrainedReads`.
    pub const UNCONSTRAINED_READS: u32 = 17;
    /// `ProveError::WitnessOutOfRange`.
    pub const WITNESS_OUT_OF_RANGE: u32 = 18;
    /// `ProveError::GrindFailed`.
    pub const GRIND_FAILED: u32 = 19;
    /// An `ExecError`, by its `Fault`, in the enum's order, from either entry.
    pub const FAULT_CONFLICT: u32 = 32;
    pub const FAULT_WILD_POINTER: u32 = 33;
    pub const FAULT_NOT_IN_K: u32 = 34;
    pub const FAULT_NOT_A_G_POWER: u32 = 35;
    pub const FAULT_BACK_SOLVE_THROUGH_ZERO: u32 = 36;
    pub const FAULT_WITNESS: u32 = 37;
    pub const FAULT_OUT_OF_MEMORY: u32 = 38;
    pub const FAULT_HALT_OUTSIDE_MAIN: u32 = 39;
    pub const FAULT_STEP_LIMIT: u32 = 40;
    pub const FAULT_KECCAK_INPUT: u32 = 41;
}

/// Words of an instruction record.
pub const INSTRUCTION_WORDS: usize = 12;
/// Words of a hint record.
pub const HINT_WORDS: usize = 11;
/// Words [`leanvm_prover_execute`] writes before the memory.
pub const EXECUTION_HEADER_WORDS: usize = 3;

/// Instruction tags, word 0 of a record, in `isa::Op`'s order.
pub mod op {
    pub const XOR: u64 = 0;
    pub const MUL: u64 = 1;
    pub const SET: u64 = 2;
    pub const DEREF: u64 = 3;
    pub const JUMP: u64 = 4;
    pub const KECCAK: u64 = 5;
}

/// Hint kinds, word 1 of a record, in `isa::RHint`'s order.
pub mod hint {
    pub const FRAME_ADDRESS: u64 = 0;
    pub const ALLOC_FRAMES: u64 = 1;
    pub const ALLOC: u64 = 2;
    pub const ALLOC_DYN: u64 = 3;
    pub const ALLOC_ARM: u64 = 4;
    pub const CELL_ADDRESS: u64 = 5;
    pub const WITNESS_STACK: u64 = 6;
    pub const WITNESS_HEAP: u64 = 7;
    pub const LOG2_CEIL: u64 = 8;
    pub const BIT_DECOMPOSE: u64 = 9;
    pub const BIT_DECOMPOSE_EXP: u64 = 10;
    pub const DIGIT_DECOMPOSE_EXP: u64 = 11;
    pub const WINDOWS_EXP: u64 = 12;
    pub const FIELD_LIMBS: u64 = 13;
    pub const INVERSE: u64 = 14;
    pub const PRINT: u64 = 15;
}

/// The values the input spells.
pub struct Decoded {
    pub program: CompiledProgram,
    pub witness: Vec<(String, Vec<Vec<F192>>)>,
    pub public_input: [F192; 2],
}

type Status<T> = Result<T, u32>;

/// `count` elements at `ptr`: bytes, words or records of words.
///
/// # Safety
/// As [`leanvm_prover_prove`]'s.
unsafe fn area<'a, T>(ptr: u64, count: u64) -> Status<&'a [T]> {
    if count >> 32 != 0 {
        return Err(status::BAD_INPUT);
    }
    if count == 0 {
        return Ok(&[]);
    }
    if ptr == 0 || !ptr.is_multiple_of(align_of::<T>() as u64) {
        return Err(status::BAD_INPUT);
    }
    // SAFETY: the caller's area, of the count checked above, aligned.
    Ok(unsafe { std::slice::from_raw_parts(ptr as *const T, count as usize) })
}

/// A word that must fit 32 bits.
fn u32_of(w: u64) -> Status<u32> {
    u32::try_from(w).map_err(|_| status::BAD_INPUT)
}

/// A vector with room for `n` elements.
fn vec_with<T>(n: usize) -> Status<Vec<T>> {
    let mut v = Vec::new();
    v.try_reserve_exact(n).map_err(|_| status::ALLOC_FAILED)?;
    Ok(v)
}

/// An owned copy of `s`.
fn string_of(s: &str) -> Status<String> {
    let mut out = String::new();
    out.try_reserve_exact(s.len()).map_err(|_| status::ALLOC_FAILED)?;
    out.push_str(s);
    Ok(out)
}

/// Whether the words from `from` on are zero.
fn unused(rec: &[u64], from: usize) -> Status<()> {
    if rec[from..].iter().all(|&w| w == 0) {
        Ok(())
    } else {
        Err(status::BAD_INPUT)
    }
}

/// An instruction record: the tag ([`op`]), then the operands as words 1 on. `XOR`, `MUL`: `a`, `b`, `c`. `JUMP`:
/// `oc`, `od`, `of`. `SET`: `o`, then `k`'s `c0`, `c1`, `c2`. `DEREF`: `o1`, `o2`, `o3`, then the mode (`0` cell, `1`
/// pc, `2` fp). `KECCAK`: `m[0..4]`, `tail`, `b8`, `cap`, `out`, `x[0..2]`, then the flags' bytecode word
/// (`KeccakFlags::word`, which must give it back). Offsets fit 32 bits; the words after the operands are zero.
pub fn decode_op(rec: &[u64; INSTRUCTION_WORDS]) -> Status<Op> {
    let o = |i: usize| u32_of(rec[i]);
    let (op, used) = match rec[0] {
        op::XOR => (
            Op::Xor {
                a: o(1)?,
                b: o(2)?,
                c: o(3)?,
            },
            4,
        ),
        op::MUL => (
            Op::Mul {
                a: o(1)?,
                b: o(2)?,
                c: o(3)?,
            },
            4,
        ),
        op::JUMP => (
            Op::Jump {
                oc: o(1)?,
                od: o(2)?,
                of: o(3)?,
            },
            4,
        ),
        op::SET => {
            let k = E {
                c0: rec[2],
                c1: rec[3],
                c2: rec[4],
            };
            (Op::Set { o: o(1)?, k }, 5)
        }
        op::DEREF => {
            let mode = match rec[4] {
                0 => DerefMode::Cell,
                1 => DerefMode::Pc,
                2 => DerefMode::Fp,
                _ => return Err(status::BAD_INPUT),
            };
            (
                Op::Deref {
                    o1: o(1)?,
                    o2: o(2)?,
                    o3: o(3)?,
                    mode,
                },
                5,
            )
        }
        op::KECCAK => {
            let word = rec[11];
            let flag = |k: usize| word >> k & 1 == 1;
            let place = match word >> KECCAK_FLAG_PLACE & 0xff {
                0 => None,
                p if p.is_power_of_two() => Some(2 * p.trailing_zeros() as u8),
                _ => return Err(status::BAD_INPUT),
            };
            let flags = KeccakFlags {
                in_odd: flag(KECCAK_FLAG_IN_ODD),
                out_odd: flag(KECCAK_FLAG_OUT_ODD),
                val: flag(KECCAK_FLAG_VAL),
                state: flag(KECCAK_FLAG_STATE),
                two: flag(KECCAK_FLAG_TWO),
                place,
            };
            if flags.word() != Some(word) {
                return Err(status::BAD_INPUT);
            }
            let op = Op::Keccak {
                m: [o(1)?, o(2)?, o(3)?, o(4)?],
                tail: o(5)?,
                b8: o(6)?,
                cap: o(7)?,
                out: o(8)?,
                x: [o(9)?, o(10)?],
                flags,
            };
            (op, 12)
        }
        _ => return Err(status::BAD_INPUT),
    };
    unused(rec, used)?;
    Ok(op)
}

/// A `BitsDest` from its kind (`0` stack, `1` heap) and offset.
fn bits_dest(kind: u64, off: u64) -> Status<BitsDest> {
    match kind {
        0 => Ok(BitsDest::Stack(u32_of(off)?)),
        1 => Ok(BitsDest::Heap(u32_of(off)?)),
        _ => Err(status::BAD_INPUT),
    }
}

/// A hint record's payload, words 2 on (word 0 the `pc`, word 1 the kind, [`hint`]), its fields in `isa::RHint`'s
/// order, each a word: a `BitsDest` two (kind, offset; [`bits_dest`]), a name its index, `AllocFrames`'
/// `start_inverse` the whole word, `AllocArm`'s `sizes` their count (the sizes are the next of `arm_sizes`),
/// `DigitDecomposeExp`'s `start_cell` two (`0` or `1` for none or some, then the cell, `0` for none). Every other
/// field fits 32 bits; the words after the fields are zero.
pub fn decode_hint(rec: &[u64; HINT_WORDS], names: &[&str], arm_sizes: &mut &[u64]) -> Status<RHint> {
    let p = |i: usize| u32_of(rec[2 + i]);
    let name = |i: usize| string_of(names.get(rec[2 + i] as usize).ok_or(status::BAD_INPUT)?);
    let dest = |i: usize| bits_dest(rec[2 + i], rec[3 + i]);
    let (h, used) = match rec[1] {
        hint::FRAME_ADDRESS => (RHint::FrameAddress { offset: p(0)? }, 1),
        hint::ALLOC_FRAMES => (
            RHint::AllocFrames {
                ptr: p(0)?,
                size: p(1)?,
                end: p(2)?,
                start_inverse: K(rec[5]),
                tail: p(4)?,
            },
            5,
        ),
        hint::ALLOC => (
            RHint::Alloc {
                ptr: p(0)?,
                size: p(1)?,
            },
            2,
        ),
        hint::ALLOC_DYN => (
            RHint::AllocDyn {
                ptr: p(0)?,
                size: p(1)?,
            },
            2,
        ),
        hint::ALLOC_ARM => {
            let n = p(2)? as usize;
            let (these, rest) = arm_sizes.split_at_checked(n).ok_or(status::BAD_INPUT)?;
            *arm_sizes = rest;
            let mut sizes = vec_with(n)?;
            for &s in these {
                sizes.push(u32_of(s)?);
            }
            (
                RHint::AllocArm {
                    ptr: p(0)?,
                    sel: p(1)?,
                    sizes,
                },
                3,
            )
        }
        hint::CELL_ADDRESS => (
            RHint::CellAddress {
                ptr: p(0)?,
                cell: p(1)?,
            },
            2,
        ),
        hint::WITNESS_STACK => (
            RHint::WitnessStack {
                name: name(0)?,
                base: p(1)?,
                len: p(2)?,
            },
            3,
        ),
        hint::WITNESS_HEAP => (
            RHint::WitnessHeap {
                name: name(0)?,
                ptr: p(1)?,
                lo: p(2)?,
                len: p(3)?,
            },
            4,
        ),
        hint::LOG2_CEIL => (
            RHint::Log2Ceil {
                bits: dest(0)?,
                dst: p(2)?,
                nbits: p(3)?,
                floor: p(4)?,
            },
            5,
        ),
        hint::BIT_DECOMPOSE => {
            let nbits = p(3)?;
            if nbits > 192 {
                return Err(status::BAD_INPUT);
            }
            (
                RHint::BitDecompose {
                    value: p(0)?,
                    bits: dest(1)?,
                    nbits,
                },
                4,
            )
        }
        hint::BIT_DECOMPOSE_EXP => (
            RHint::BitDecomposeExp {
                value: p(0)?,
                bits: dest(1)?,
                nbits: p(3)?,
            },
            4,
        ),
        hint::DIGIT_DECOMPOSE_EXP => {
            let start_cell = match (rec[9], rec[10]) {
                (0, 0) => None,
                (1, c) => Some(u32_of(c)?),
                _ => return Err(status::BAD_INPUT),
            };
            let h = RHint::DigitDecomposeExp {
                value: p(0)?,
                dst: dest(1)?,
                nbits: p(3)?,
                ndigits: p(4)?,
                digit_bits: p(5)?,
                start: p(6)?,
                start_cell,
            };
            (h, 9)
        }
        hint::WINDOWS_EXP => {
            let (start, width, count) = (p(4)?, p(5)?, p(6)?);
            if u64::from(start) + u64::from(width) * u64::from(count) > 192 {
                return Err(status::BAD_INPUT);
            }
            (
                RHint::WindowsExp {
                    value: p(0)?,
                    dest: dest(1)?,
                    at: p(3)?,
                    start,
                    width,
                    count,
                },
                7,
            )
        }
        hint::FIELD_LIMBS => {
            let len = p(2)?;
            if !(1..=3).contains(&len) {
                return Err(status::BAD_INPUT);
            }
            (
                RHint::FieldLimbs {
                    value: p(0)?,
                    base: p(1)?,
                    len,
                },
                3,
            )
        }
        hint::INVERSE => (
            RHint::Inverse {
                value: p(0)?,
                dst: p(1)?,
            },
            2,
        ),
        hint::PRINT => (
            RHint::Print {
                label: name(0)?,
                cell: p(1)?,
            },
            2,
        ),
        _ => return Err(status::BAD_INPUT),
    };
    unused(rec, 2 + used)?;
    Ok(h)
}

/// The values `input` spells: the program (with no function ranges or source lines, which only name a fault's site),
/// the witness and the public input.
///
/// # Safety
/// As [`leanvm_prover_prove`]'s.
pub unsafe fn decode(input: &Input) -> Status<Decoded> {
    // SAFETY: the caller's areas, as `leanvm_prover_prove` asks.
    let (instructions, hints, mut arm_sizes, name_bytes, name_lengths, streams, entries, values) = unsafe {
        (
            area::<[u64; INSTRUCTION_WORDS]>(input.instructions, input.instruction_count)?,
            area::<[u64; HINT_WORDS]>(input.hints, input.hint_count)?,
            area::<u64>(input.arm_sizes, input.arm_size_count)?,
            area::<u8>(input.name_bytes, input.name_byte_count)?,
            area::<u64>(input.name_lengths, input.name_count)?,
            area::<[u64; 2]>(input.streams, input.stream_count)?,
            area::<u64>(input.entries, input.entry_count)?,
            area::<[u64; 3]>(input.values, input.value_count)?,
        )
    };

    let mut names = vec_with(name_lengths.len())?;
    let mut rest = name_bytes;
    for &n in name_lengths {
        let n = usize::try_from(n).map_err(|_| status::BAD_INPUT)?;
        let (name, tail) = rest.split_at_checked(n).ok_or(status::BAD_INPUT)?;
        rest = tail;
        names.push(std::str::from_utf8(name).map_err(|_| status::BAD_INPUT)?);
    }
    if !rest.is_empty() {
        return Err(status::BAD_INPUT);
    }

    let mut prog = vec_with(instructions.len())?;
    for rec in instructions {
        prog.push(decode_op(rec)?);
    }

    // The hints, a list per `pc`: the records' `pc`s ascend, each below the program's length.
    let mut last = None;
    let mut lists = 0;
    for rec in hints {
        let pc = rec[0];
        if pc >= prog.len() as u64 || last.is_some_and(|l| pc < l) {
            return Err(status::BAD_INPUT);
        }
        lists += usize::from(last != Some(pc));
        last = Some(pc);
    }
    let mut by_pc: HashMap<u32, Vec<RHint>> = HashMap::new();
    by_pc.try_reserve(lists).map_err(|_| status::ALLOC_FAILED)?;
    let mut rest = hints;
    while let Some(first) = rest.first() {
        let pc = first[0];
        let n = rest.iter().take_while(|rec| rec[0] == pc).count();
        let (these, tail) = rest.split_at(n);
        rest = tail;
        let mut list = vec_with(n)?;
        for rec in these {
            list.push(decode_hint(rec, &names, &mut arm_sizes)?);
        }
        by_pc.insert(pc as u32, list);
    }
    if !arm_sizes.is_empty() {
        return Err(status::BAD_INPUT);
    }

    // The streams: each takes the next of `entries`, each entry the next of `values`.
    let mut witness = vec_with(streams.len())?;
    let (mut entries, mut values) = (entries, values);
    for &[name, n] in streams {
        let name = string_of(names.get(name as usize).ok_or(status::BAD_INPUT)?)?;
        let n = usize::try_from(n).map_err(|_| status::BAD_INPUT)?;
        let (these, tail) = entries.split_at_checked(n).ok_or(status::BAD_INPUT)?;
        entries = tail;
        let mut stream = vec_with(n)?;
        for &len in these {
            let len = usize::try_from(len).map_err(|_| status::BAD_INPUT)?;
            let (these, tail) = values.split_at_checked(len).ok_or(status::BAD_INPUT)?;
            values = tail;
            let mut entry = vec_with(len)?;
            entry.extend(these.iter().map(|&v| F192::from_limbs(v)));
            stream.push(entry);
        }
        witness.push((name, stream));
    }
    if !entries.is_empty() || !values.is_empty() {
        return Err(status::BAD_INPUT);
    }

    let program = CompiledProgram {
        prog,
        hints: by_pc,
        main_frame: u32_of(input.main_frame)?,
        fn_ranges: Vec::new(),
        src_lines: Vec::new(),
    };
    let [a0, a1, a2, b0, b1, b2] = input.public_input;
    Ok(Decoded {
        program,
        witness,
        public_input: [F192::new(a0, a1, a2), F192::new(b0, b1, b2)],
    })
}

/// A fault's status.
fn fault_status(f: &Fault) -> u32 {
    match f {
        Fault::Conflict { .. } => status::FAULT_CONFLICT,
        Fault::WildPointer { .. } => status::FAULT_WILD_POINTER,
        Fault::NotInK { .. } => status::FAULT_NOT_IN_K,
        Fault::NotAGPower { .. } => status::FAULT_NOT_A_G_POWER,
        Fault::BackSolveThroughZero => status::FAULT_BACK_SOLVE_THROUGH_ZERO,
        Fault::Witness(_) => status::FAULT_WITNESS,
        Fault::OutOfMemory => status::FAULT_OUT_OF_MEMORY,
        Fault::HaltOutsideMain { .. } => status::FAULT_HALT_OUTSIDE_MAIN,
        Fault::StepLimit => status::FAULT_STEP_LIMIT,
        Fault::KeccakInput { .. } => status::FAULT_KECCAK_INPUT,
    }
}

/// An `ExecError`'s status, its `pc` in `out`.
fn exec_status(e: &ExecError, out: &mut Output) -> u32 {
    out.fault_pc = e.pc.into();
    fault_status(&e.fault)
}

/// The arguments of [`cpu::prove`] and [`cpu::execute`] but the rate, with the output.
type Started<'a> = (&'a mut Output, Program, Vec<(String, Vec<Vec<F192>>)>, [F192; 2]);

/// The output's fields reset, the input decoded into a program: the common start of both entries.
///
/// # Safety
/// As [`leanvm_prover_prove`]'s.
unsafe fn start<'a>(input: *const Input, output: *mut Output) -> Status<Started<'a>> {
    let aligned = |p: usize| p != 0 && p.is_multiple_of(8);
    if !aligned(input as usize) || !aligned(output as usize) {
        return Err(status::BAD_INPUT);
    }
    // SAFETY: the caller's input and output, non-null and aligned.
    let (input, out) = unsafe { (&*input, &mut *output) };
    out.length = 0;
    out.fault_pc = 0;
    // SAFETY: the caller's areas.
    let Decoded {
        program,
        witness,
        public_input,
    } = unsafe { decode(input) }?;
    let program = Program::new(program).map_err(|_| status::BAD_PROGRAM)?;
    Ok((out, program, witness, public_input))
}

/// [`cpu::prove`] on the input: its status, the proof's bytes in the output's buffer.
///
/// # Safety
/// `input` points to an [`Input`] and `output` to an [`Output`], both 8-byte aligned, readable, and `output`
/// writable. Every area they name is readable over its count (writable for the output's buffer), with no
/// address-space wrapping, and the output's buffer overlaps neither the input's areas nor the two structs.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn leanvm_prover_prove(input: *const Input, output: *mut Output) -> u32 {
    // SAFETY: the caller's contract.
    let (out, program, witness, public_input) = match unsafe { start(input, output) } {
        Ok(s) => s,
        Err(s) => return s,
    };
    // SAFETY: the caller's input, aligned (`start`).
    let rate = match u32_of(unsafe { (*input).log_inv_rate }) {
        Ok(r) => r as usize,
        Err(s) => return s,
    };
    if out.capacity != 0 && out.buffer == 0 {
        return status::BAD_INPUT;
    }
    let proof = match cpu::prove(&program, &witness, public_input, rate) {
        Ok((proof, _)) => proof,
        Err(ProveError::InvalidRate { .. }) => return status::INVALID_RATE,
        Err(ProveError::Execution(e)) => return exec_status(&e, out),
        Err(ProveError::UnconstrainedReads(_)) => return status::UNCONSTRAINED_READS,
        Err(ProveError::WitnessOutOfRange { .. }) => return status::WITNESS_OUT_OF_RANGE,
        Err(ProveError::GrindFailed) => return status::GRIND_FAILED,
    };
    out.length = proof.len() as u64;
    if proof.len() as u64 > out.capacity {
        return status::BUFFER_TOO_SMALL;
    }
    // SAFETY: the caller's buffer, of `capacity >= proof.len()` bytes, apart from the proof.
    unsafe { std::ptr::copy_nonoverlapping(proof.as_ptr(), out.buffer as *mut u8, proof.len()) };
    status::OK
}

/// [`cpu::execute`] on the input: its status, the execution in the output's buffer as words: the step count
/// (`cycles`), the memory's cell count `n` (a power of two), the unconstrained reads' count `r`, then the memory's
/// `n` cells, three words each (`c0`, `c1`, `c2`), then the `r` unconstrained reads' cells, a word each, in the
/// run's order.
///
/// # Safety
/// As [`leanvm_prover_prove`]'s, the buffer 8-byte aligned.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn leanvm_prover_execute(input: *const Input, output: *mut Output) -> u32 {
    // SAFETY: the caller's contract.
    let (out, program, witness, public_input) = match unsafe { start(input, output) } {
        Ok(s) => s,
        Err(s) => return s,
    };
    if out.capacity >> 32 != 0 || (out.capacity != 0 && (out.buffer == 0 || out.buffer % 8 != 0)) {
        return status::BAD_INPUT;
    }
    let exec = match cpu::execute(&program, &witness, public_input) {
        Ok(e) => e,
        Err(e) => return exec_status(&e, out),
    };
    drop(witness);
    let (cells, reads) = (exec.mem.len(), &exec.unconstrained_reads);
    let length = (EXECUTION_HEADER_WORDS + 3 * cells + reads.len()) as u64;
    out.length = length;
    if length > out.capacity {
        return status::BUFFER_TOO_SMALL;
    }
    // SAFETY: the caller's buffer, of `capacity >= length` aligned words, apart from the input.
    let buf = unsafe { std::slice::from_raw_parts_mut(out.buffer as *mut u64, length as usize) };
    let (header, rest) = buf.split_at_mut(EXECUTION_HEADER_WORDS);
    header.copy_from_slice(&[exec.cycles as u64, cells as u64, reads.len() as u64]);
    let (mem, rest) = rest.split_at_mut(3 * cells);
    for (i, w) in mem.as_chunks_mut::<3>().0.iter_mut().enumerate() {
        *w = exec.mem.word(i).to_limbs();
    }
    for (w, &c) in rest.iter_mut().zip(reads) {
        *w = c.into();
    }
    status::OK
}

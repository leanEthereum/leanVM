//! A compiled program with its stacked bytecode, as the prover proves it.

use crate::{CompiledProgram, Op, RHint};
use std::ops::Deref;
use std::sync::OnceLock;
use verifier::K;
use verifier::layout::{BUS_BITS, OP_DEREF, OP_JUMP, OP_KECCAK, OP_MUL, OP_SET, OP_XOR};

/// The bus tuple coordinate of the opcode: a bytecode tuple leads with its tag, pc and read count.
const OPCODE_SLOT: usize = 3;

/// A compiled program and its stacked bytecode.
#[derive(Debug)]
pub struct Program {
    compiled: CompiledProgram,
    /// Bus coordinate `s` of every instruction at `s * prog.len()`, for `s < 2^BUS_BITS`.
    stacked_bytecode: Vec<u64>,
    /// `stacked_bytecode` prepared for the verifier.
    bytecode: verifier::Bytecode,
}

/// Why a compiled program is no [`Program`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProgramError {
    /// The verifier refuses its bytecode.
    Bytecode(verifier::VerifierError),
    /// A hint at this pc, the least such, is past the bytecode or has parameters the executor cannot compute with.
    Hint(u32),
}

impl std::fmt::Display for ProgramError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Bytecode(e) => write!(f, "the verifier refuses the bytecode: {e}"),
            Self::Hint(pc) => write!(
                f,
                "a hint at pc {pc} is past the bytecode or the executor cannot compute it"
            ),
        }
    }
}

impl std::error::Error for ProgramError {}

/// # Panics
///
/// If the compiled program is no [`Program`] ([`Program::new`]).
impl From<CompiledProgram> for Program {
    fn from(compiled: CompiledProgram) -> Self {
        Self::new(compiled).expect("a program")
    }
}

impl Deref for Program {
    type Target = CompiledProgram;

    fn deref(&self) -> &CompiledProgram {
        &self.compiled
    }
}

impl Program {
    /// The program, or why it is none: the verifier would refuse its bytecode (one not a power of two long, longer
    /// than `2^MAX_LOG_BYTECODE`, or a `KECCAK` whose flags name no bytecode word), or a hint asks what the executor
    /// cannot compute ([`ProgramError::Hint`]): one past the bytecode, bits past a word's 192, a window or an integer
    /// of more than 64 bits, an exponent of more than 40 bits, other than one to three limbs, or digits of 128 bits or
    /// more.
    pub fn new(compiled: CompiledProgram) -> Result<Self, ProgramError> {
        let n = compiled.prog.len();
        let unfit = (compiled.hints.iter()).filter(|(pc, hints)| **pc as usize >= n || !hints.iter().all(hint_fits));
        if let Some(pc) = unfit.map(|(&pc, _)| pc).min() {
            return Err(ProgramError::Hint(pc));
        }
        let mut stacked = vec![0; n << BUS_BITS];
        for (pc, op) in compiled.prog.iter().enumerate() {
            let tuple = encode(op).ok_or(ProgramError::Bytecode(verifier::VerifierError::BytecodeShape))?;
            for (i, word) in tuple.into_iter().enumerate() {
                stacked[(OPCODE_SLOT + i) * n + pc] = word;
            }
        }
        Ok(Self {
            compiled,
            bytecode: verifier::Bytecode::new(&stacked).map_err(ProgramError::Bytecode)?,
            stacked_bytecode: stacked,
        })
    }

    /// The stacked bytecode (§sec:e2e-bc).
    pub fn stacked_bytecode(&self) -> &[u64] {
        &self.stacked_bytecode
    }

    /// [`Self::stacked_bytecode`] prepared for the verifier, with its Fiat-Shamir IV.
    pub fn bytecode(&self) -> &verifier::Bytecode {
        &self.bytecode
    }
}

/// The most bits of an exponent hint (`BitDecomposeExp`, `DigitDecomposeExp`): the executor finds the exponent by up
/// to `2^(bits - 17)` steps. An exponent is an address, a size or a digit of one: the guest's widest, the digits of a
/// difference of sizes (`assert_small_g_power`), has `4·⌈(MAX_STACKED_LOG + 2) / 4⌉` bits, and a guest past the bound
/// fails to load, in every aggregation test.
const MAX_EXPONENT_BITS: u32 = 40;
const _: () = assert!(4 * (verifier::MAX_STACKED_LOG + 2).div_ceil(4) <= MAX_EXPONENT_BITS as usize);

/// Whether the executor computes `hint`: bits of one word (at most 192), windows and integers of at most 64 bits (an
/// exponent is below `2^64 - 1`, the order of `g`), exponents of at most [`MAX_EXPONENT_BITS`], one to three limbs,
/// and digits narrower than the `u128` they are cut from.
fn hint_fits(hint: &RHint) -> bool {
    match *hint {
        RHint::BitDecompose { nbits, .. } => nbits <= 192,
        RHint::BitDecomposeExp { nbits, .. } => nbits <= MAX_EXPONENT_BITS,
        RHint::Log2Ceil { nbits, .. } => nbits <= 64,
        RHint::WindowsExp {
            start, width, count, ..
        } => width <= 64 && u64::from(start) + u64::from(width) * u64::from(count) <= 192,
        RHint::FieldLimbs { len, .. } => (1..=3).contains(&len),
        RHint::DigitDecomposeExp { nbits, digit_bits, .. } => nbits <= MAX_EXPONENT_BITS && digit_bits < 128,
        _ => true,
    }
}

/// An instruction's bytecode tuple after its pc: the opcode `g^op`, then the operand slots, offsets as g-powers, a
/// `SET` immediate as its three limbs and a `KECCAK`'s flags as the bits of one word
/// (`verifier::layout::KECCAK_FLAGS`). Unused slots are zero. `None` for flags no word encodes.
fn encode(op: &Op) -> Option<[u64; (1 << BUS_BITS) - OPCODE_SLOT]> {
    let mut tuple = [0; (1 << BUS_BITS) - OPCODE_SLOT];
    let mut put = |opcode: usize, offsets: &[u32], words: &[u64]| {
        let operands = std::iter::once(opcode as u32).chain(offsets.iter().copied()).map(g_pow);
        for (slot, word) in tuple.iter_mut().zip(operands.chain(words.iter().copied())) {
            *slot = word;
        }
    };
    match *op {
        Op::Xor { a, b, c } => put(OP_XOR, &[a, b, c], &[]),
        Op::Mul { a, b, c } => put(OP_MUL, &[a, b, c], &[]),
        Op::Set { o, k } => put(OP_SET, &[o], &[k.c0, k.c1, k.c2]),
        Op::Deref { o1, o2, o3 } => put(OP_DEREF, &[o1, o2, o3], &[]),
        Op::Jump { oc, od, of } => put(OP_JUMP, &[oc, od, of], &[]),
        Op::Keccak { o, out, flags } => put(OP_KECCAK, &[&o[..], &[out]].concat(), &[flags.word()?]),
    }
    Some(tuple)
}

/// `g^e`, the word of `K`, from two tables of `2^16` powers built once, `e = hi 2^16 + lo`: one load, or two and a
/// product.
pub fn g_pow(e: u32) -> u64 {
    static TABLES: OnceLock<[Vec<K>; 2]> = OnceLock::new();
    let [low, high] = TABLES.get_or_init(|| {
        let powers = |step: K| -> Vec<K> {
            std::iter::successors(Some(K(1)), |&power| Some(power * step))
                .take(1 << 16)
                .collect()
        };
        let low = powers(K(2));
        let high = powers(low[(1 << 16) - 1] * K(2));
        [low, high]
    });
    match e >> 16 {
        0 => low[e as usize].0,
        hi => (low[e as usize & 0xFFFF] * high[hi as usize]).0,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::BitsDest;
    use verifier::E;
    use verifier::layout::gpow;

    /// A program of two `SET`s with `hint` at `pc`.
    fn with_hint(pc: u32, hint: RHint) -> Result<Program, ProgramError> {
        Program::new(CompiledProgram {
            prog: vec![Op::Set { o: 0, k: E::ZERO }; 2],
            hints: [(pc, vec![hint])].into(),
            main_frame: 2,
            fn_ranges: Vec::new(),
            src_lines: Vec::new(),
            src_files: Vec::new(),
        })
    }

    /// Each hint the executor cannot compute with is refused, and the same hint at its bound loads.
    #[test]
    fn hints_past_their_bounds_are_refused() {
        let bits = BitsDest::Stack(0);
        let windows = |start, width, count| RHint::WindowsExp {
            value: 0,
            dest: bits,
            at: 0,
            start,
            width,
            count,
        };
        let digits = |nbits, digit_bits| RHint::DigitDecomposeExp {
            value: 0,
            dst: bits,
            nbits,
            ndigits: 1,
            digit_bits,
            start: 0,
            start_cell: None,
        };
        let limbs = |len| RHint::FieldLimbs { value: 0, base: 0, len };
        let decompose = |nbits| RHint::BitDecompose { value: 0, bits, nbits };
        let decompose_exp = |nbits| RHint::BitDecomposeExp { value: 0, bits, nbits };
        let log2 = |nbits| RHint::Log2Ceil {
            bits,
            dst: 0,
            nbits,
            floor: 0,
        };
        let cases = [
            (decompose(192), decompose(193)),
            (decompose_exp(40), decompose_exp(41)),
            (log2(64), log2(65)),
            (windows(64, 64, 2), windows(64, 64, 3)),
            (windows(0, 64, 3), windows(0, 65, 1)),
            (windows(0, 1, 192), windows(1, u32::MAX, u32::MAX)),
            (limbs(1), limbs(0)),
            (limbs(3), limbs(4)),
            (digits(40, 127), digits(40, 128)),
            (digits(40, 1), digits(41, 1)),
        ];
        for (fits, past) in cases {
            assert!(with_hint(1, fits.clone()).is_ok(), "{fits:?}");
            assert_eq!(
                with_hint(1, past.clone()).err(),
                Some(ProgramError::Hint(1)),
                "{past:?}"
            );
        }
        assert_eq!(with_hint(2, limbs(1)).err(), Some(ProgramError::Hint(2)));
    }

    /// The split tables against square-and-multiply, on both sides of the `2^16` boundary and at the ends of the range.
    #[test]
    fn g_pow_matches_square_and_multiply() {
        for e in [0, 1, 63, 64, (1 << 16) - 1, 1 << 16, (1 << 16) + 1, 1 << 28, u32::MAX] {
            assert_eq!(E::from(K(g_pow(e))), gpow(u64::from(e)), "g^{e}");
        }
    }
}

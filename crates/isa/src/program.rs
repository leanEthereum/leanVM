//! A compiled program with its stacked bytecode, shared by both provers.

use crate::{CompiledProgram, Op};
use std::ops::Deref;
use std::sync::OnceLock;
use verifier::K;
use verifier::layout::{BUS_BITS, OP_DEREF, OP_JUMP, OP_KECCAK, OP_MUL, OP_SET, OP_XOR};

/// Operand slots of a bytecode tuple, after the opcode.
const BYTECODE_OPERANDS: usize = 12;

/// The bus tuple coordinate of the opcode: a bytecode tuple leads with its tag, pc and read count.
const OPCODE_SLOT: usize = 3;
const _: () = assert!(OPCODE_SLOT + 1 + BYTECODE_OPERANDS <= 1 << BUS_BITS);

/// A compiled program and its stacked bytecode.
#[derive(Debug)]
pub struct Program {
    compiled: CompiledProgram,
    /// Bus coordinate `s` of every instruction at `s * prog.len()`, for `s < 2^BUS_BITS`.
    stacked_bytecode: Vec<u64>,
    /// `stacked_bytecode` prepared for the verifier.
    bytecode: verifier::Bytecode,
}

/// # Panics
///
/// If the program is no program the verifier accepts ([`Program::new`]).
impl From<CompiledProgram> for Program {
    fn from(compiled: CompiledProgram) -> Self {
        Self::new(compiled).expect("a program the verifier accepts")
    }
}

impl Deref for Program {
    type Target = CompiledProgram;

    fn deref(&self) -> &CompiledProgram {
        &self.compiled
    }
}

impl Program {
    /// The program, or why the verifier would refuse its bytecode: one not a power of two long, longer than
    /// `2^MAX_LOG_BYTECODE`, or a `KECCAK` whose flags combine as no bytecode word may.
    pub fn new(compiled: CompiledProgram) -> Result<Self, verifier::VerifierError> {
        let n = compiled.prog.len();
        let mut stacked = vec![0; n << BUS_BITS];
        for (pc, op) in compiled.prog.iter().enumerate() {
            let tuple = encode(op).ok_or(verifier::VerifierError::BytecodeShape)?;
            for (i, word) in tuple.into_iter().enumerate() {
                stacked[(OPCODE_SLOT + i) * n + pc] = word;
            }
        }
        Ok(Self {
            compiled,
            bytecode: verifier::Bytecode::new(&stacked)?,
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

/// An instruction's bytecode tuple after its pc: the opcode `g^op`, then the operand slots, offsets as g-powers, a
/// `SET` immediate as its two limbs, a `DEREF`'s flags as 0 or 1 and a `KECCAK`'s as the bits of one word
/// (`verifier::layout::KECCAK_FLAG_*`). Unused slots are zero. `None` for flags no word encodes.
fn encode(op: &Op) -> Option<[u64; 1 + BYTECODE_OPERANDS]> {
    let flag = u64::from;
    let mut tuple = [0; 1 + BYTECODE_OPERANDS];
    let mut put = |opcode: usize, offsets: &[u32], words: &[u64]| {
        let operands = std::iter::once(opcode as u32).chain(offsets.iter().copied()).map(g_pow);
        for (slot, word) in tuple.iter_mut().zip(operands.chain(words.iter().copied())) {
            *slot = word;
        }
    };
    match *op {
        Op::Xor { a, b, c } => put(OP_XOR, &[a, b, c], &[]),
        Op::Mul { a, b, c } => put(OP_MUL, &[a, b, c], &[]),
        Op::Set { o, k } => put(OP_SET, &[o], &[k.c0, k.c1]),
        Op::Deref { o1, o2, o3, mode } => put(OP_DEREF, &[o1, o2, o3], &[flag(mode.f_pc()), flag(mode.f_fp())]),
        Op::Jump { oc, od, of } => put(OP_JUMP, &[oc, od, of], &[]),
        Op::Keccak {
            m: [m0, m1, m2, m3, m4, m5],
            run,
            b8,
            cap,
            out,
            lo,
            flags,
        } => put(
            OP_KECCAK,
            &[m0, m1, m2, m3, m4, m5, run, b8, cap, out, lo],
            &[flags.word()?],
        ),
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
    use verifier::E;
    use verifier::layout::gpow;

    /// The split tables against square-and-multiply, on both sides of the `2^16` boundary and at the ends of the range.
    #[test]
    fn g_pow_matches_square_and_multiply() {
        for e in [0, 1, 63, 64, (1 << 16) - 1, 1 << 16, (1 << 16) + 1, 1 << 28, u32::MAX] {
            assert_eq!(E::from(K(g_pow(e))), gpow(u64::from(e)), "g^{e}");
        }
    }

    /// A placed write that is no flag, a placed write without the two-cell write, a split at no split point, and `be`
    /// on an even row encode no word.
    #[test]
    fn invalid_keccak_flags_have_no_word() {
        use crate::KeccakFlags;
        let odd = KeccakFlags {
            in_odd: true,
            ..KeccakFlags::default()
        };
        let be = KeccakFlags { be: true, ..odd };
        assert_eq!(be.word(), Some(0x11));
        assert_eq!(KeccakFlags { in_odd: false, ..be }.word(), None);
        let two = KeccakFlags { out_two: true, ..odd };
        assert!(KeccakFlags { place: Some(14), ..two }.word().is_some());
        assert_eq!(KeccakFlags { place: Some(16), ..two }.word(), None);
        assert_eq!(KeccakFlags { place: Some(3), ..two }.word(), None);
        assert_eq!(KeccakFlags { place: Some(0), ..odd }.word(), None);
        assert!(KeccakFlags { split: Some(76), ..odd }.word().is_some());
        assert_eq!(KeccakFlags { split: Some(62), ..odd }.word(), None);
        assert_eq!(KeccakFlags { imm: 3, ..be }.word(), Some(0x11 | 3 << 24));
        assert_eq!(KeccakFlags { imm: 1 << 40, ..be }.word(), None);
        assert_eq!(KeccakFlags { imm: 3, ..odd }.word(), None);
        assert_eq!(
            KeccakFlags {
                split: Some(58),
                ..KeccakFlags::default()
            }
            .word(),
            None
        );
    }
}

//! The program a proof is about, prepared once so that verifying many proofs of it hashes its bytecode once.

use crate::field::{E, K};
use crate::hash::{Digest, keccak_hash};
use crate::layout::*;
use crate::multilinear::eq_kernel;
use crate::{VerifierError, require};
use std::collections::BTreeMap;

/// The stacked bytecode multilinear, prepared to be evaluated, and the Fiat-Shamir IV it gives every transcript.
///
/// The multilinear is fixed while the points vary, so its values on the hypercube are grouped once (`blocks`).
#[derive(Clone, Debug)]
pub struct Bytecode {
    len: usize,
    pub(crate) fiat_shamir_iv: Digest,
    /// The values cut into blocks of `2^BLOCK_LOG` consecutive ones: a block's index is the high coordinates, a
    /// position within it the low ones. For each block, every distinct nonzero value, with the positions where it
    /// occurs; zeros are left out.
    blocks: Vec<Vec<(K, Vec<u16>)>>,
}

/// How many low coordinates one block of [`Bytecode::evaluate`] spans: their eq table stays in cache.
const BLOCK_LOG: usize = 14;
const _: () = assert!(BLOCK_LOG <= u16::BITS as usize, "a position within a block is a u16");

impl Bytecode {
    /// The Fiat-Shamir IV every transcript of this program starts from.
    pub fn fiat_shamir_iv(&self) -> [u8; 32] {
        self.fiat_shamir_iv.0
    }

    /// From the multilinear's values on the hypercube, LSB-first: what `isa::Program::stacked_bytecode` returns.
    /// Rejects a bytecode that is not the encoding of a program (`is_valid_encoding_of_a_leanisa_program`).
    pub fn new(stacked_bytecode: &[u64]) -> Result<Self, VerifierError> {
        require(
            is_valid_encoding_of_a_leanisa_program(stacked_bytecode),
            VerifierError::BytecodeShape,
        )?;
        let fiat_shamir_iv = {
            let iv_preimage: Vec<u8> = TAG
                .iter()
                .copied()
                .chain(stacked_bytecode.iter().flat_map(|word| word.to_le_bytes()))
                .collect();
            keccak_hash(&iv_preimage)
        };
        let blocks = stacked_bytecode
            .chunks(1 << BLOCK_LOG)
            .map(|block| {
                let mut members = BTreeMap::<u64, Vec<u16>>::new();
                for (position, &word) in block.iter().enumerate().filter(|&(_, &word)| word != 0) {
                    members.entry(word).or_default().push(position as u16);
                }
                // Fewest positions first: the sum over a value's positions then runs one length many times over, so
                // its loop exit is predicted.
                let mut members: Vec<(K, Vec<u16>)> = members.into_iter().map(|(word, at)| (K(word), at)).collect();
                members.sort_by_key(|(_, at)| at.len());
                members
            })
            .collect();
        Ok(Self {
            len: stacked_bytecode.len(),
            fiat_shamir_iv,
            blocks,
        })
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// The multilinear at an LSB-first `point`, equal to `multilinear_eval` of its values.
    ///
    /// The low coordinates' eq table weighs the values of a block, and the high coordinates' weighs the blocks. Within
    /// a block, the weights of a value's positions are summed before it multiplies them, once per distinct value.
    pub fn evaluate(&self, point: &[E]) -> Result<E, VerifierError> {
        require(
            point.len() < 64 && self.len == 1 << point.len(),
            VerifierError::MultilinearSize,
        )?;
        let (low, high) = point.split_at(point.len().min(BLOCK_LOG));
        let (low_weights, high_weights) = (eq_kernel(low), eq_kernel(high));
        let block_value = |block: &Vec<(K, Vec<u16>)>| {
            block
                .iter()
                .map(|(word, at)| at.iter().map(|&i| low_weights[i as usize]).sum::<E>() * *word)
                .sum::<E>()
        };
        Ok(self
            .blocks
            .iter()
            .zip(&high_weights)
            .map(|(block, &weight)| weight * block_value(block))
            .sum())
    }
}

fn is_valid_encoding_of_a_leanisa_program(stacked_bytecode: &[u64]) -> bool {
    let n = stacked_bytecode.len() >> BUS_BITS;
    let instruction = |pc: usize| {
        let slot = |s: usize| stacked_bytecode[s * n + pc];
        let zero_from = |first: usize| (first..1 << BUS_BITS).all(|s| slot(s) == 0);
        (0..3).all(|s| slot(s) == 0)
            && match (0..N_TABLES).find(|&op| slot(3) == 1 << op) {
                Some(OP_DEREF) => matches!((slot(7), slot(8)), (0, 0) | (1, 0) | (0, 1)) && zero_from(9),
                Some(OP_KECCAK) => {
                    keccak_flags_are_valid(slot(KECCAK_BYTECODE_FLAG_SLOT)) && zero_from(KECCAK_BYTECODE_FLAG_SLOT + 1)
                }
                Some(OP_SET) => zero_from(8),
                Some(_) => zero_from(7),
                None => false,
            }
    };
    n.is_power_of_two()
        && stacked_bytecode.len() == n << BUS_BITS
        && n <= 1 << MAX_LOG_BYTECODE
        && (0..n).all(instruction)
}

/// The bytecode slot of a `KECCAK`'s flag word: after the opcode and the ten offsets.
pub const KECCAK_BYTECODE_FLAG_SLOT: usize = 14;

/// A `KECCAK`'s flag operand, bit `k` its flag `k` (`g = x`): no bit from `KECCAK_FLAGS` on; exactly one write mode,
/// the state, its first two cells or a placed write; the odd output layout only for the state; the value slots read
/// on an even row.
pub fn keccak_flags_are_valid(word: u64) -> bool {
    let flag = |k: usize| word >> k & 1 == 1;
    let modes = (word >> KECCAK_FLAG_PLACE).count_ones()
        + u32::from(flag(KECCAK_FLAG_STATE))
        + u32::from(flag(KECCAK_FLAG_TWO));
    word >> KECCAK_FLAGS == 0
        && modes == 1
        && !(flag(KECCAK_FLAG_OUT_ODD) && !flag(KECCAK_FLAG_STATE))
        && !(flag(KECCAK_FLAG_VAL) && flag(KECCAK_FLAG_IN_ODD))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::xorshift;
    use crate::layout::OP_XOR;
    use crate::multilinear::multilinear_eval;

    /// A two-instruction program, an `XOR` at pc 0 and `slots` at pc 1, stacked: slot `s` of pc `p` at `2 s + p`.
    fn second_instruction(slots: [u64; 1 << BUS_BITS]) -> Vec<u64> {
        let mut stacked_bytecode = vec![0u64; 2 << BUS_BITS];
        for (slot, word) in [(3, 1 << OP_XOR), (4, 1), (5, 2), (6, 3)] {
            stacked_bytecode[2 * slot] = word;
        }
        for (slot, word) in slots.into_iter().enumerate() {
            stacked_bytecode[2 * slot + 1] = word;
        }
        stacked_bytecode
    }

    /// `new` takes each opcode with its operands and rejects every word the encoding leaves out: the three zero slots
    /// before the opcode, an opcode word that is not one opcode's bit, an operand past the opcode's last, a `DEREF`
    /// flag pair other than `(0, 0)`, `(1, 0)` and `(0, 1)`, an invalid `KECCAK` flag word, and a size that is not
    /// `2^BUS_BITS` slots of a power of two of instructions.
    #[test]
    fn new_rejects_what_no_program_encodes() {
        let instruction = |op: usize, operands: &[(usize, u64)]| {
            let mut slots = [0u64; 1 << BUS_BITS];
            slots[3] = 1 << op;
            for &(slot, word) in operands {
                slots[slot] = word;
            }
            slots
        };
        let state = 1 << KECCAK_FLAG_STATE;
        let programs = [
            instruction(OP_XOR, &[(4, 5), (5, 6), (6, 7)]),
            instruction(OP_SET, &[(4, 5), (7, 9)]),
            instruction(OP_DEREF, &[(4, 5), (7, 1)]),
            instruction(OP_DEREF, &[(4, 5), (8, 1)]),
            instruction(OP_KECCAK, &[(4, 5), (KECCAK_BYTECODE_FLAG_SLOT, state)]),
        ];
        for slots in programs {
            assert!(Bytecode::new(&second_instruction(slots)).is_ok(), "{slots:?}");
        }
        let rejected = [
            instruction(OP_XOR, &[(0, 1)]),
            instruction(OP_XOR, &[(2, 1)]),
            instruction(OP_XOR, &[(3, 0)]),
            instruction(OP_XOR, &[(3, 1 << N_TABLES)]),
            instruction(OP_XOR, &[(3, 1 << OP_XOR | 1 << OP_MUL)]),
            instruction(OP_XOR, &[(7, 1)]),
            instruction(OP_JUMP, &[(15, 1)]),
            instruction(OP_SET, &[(8, 1)]),
            instruction(OP_DEREF, &[(7, 1), (8, 1)]),
            instruction(OP_DEREF, &[(7, 2)]),
            instruction(OP_DEREF, &[(9, 1)]),
            instruction(OP_KECCAK, &[]),
            instruction(
                OP_KECCAK,
                &[(KECCAK_BYTECODE_FLAG_SLOT, state), (KECCAK_BYTECODE_FLAG_SLOT + 1, 1)],
            ),
        ];
        for slots in rejected {
            assert_eq!(
                Bytecode::new(&second_instruction(slots)).map(|_| ()),
                Err(VerifierError::BytecodeShape),
                "{slots:?}"
            );
        }
        // `n` XORs, slot `s` of pc `p` at `n s + p`.
        let xors = |n: usize| {
            let mut stacked_bytecode = vec![0u64; n << BUS_BITS];
            stacked_bytecode[3 * n..4 * n].fill(1 << OP_XOR);
            stacked_bytecode
        };
        assert!(Bytecode::new(&xors(4)).is_ok());
        // A nonzero slot 0 in the first instruction of two.
        let mut first = xors(2);
        first[0] = 1;
        for stacked_bytecode in [&[][..], &[xors(1), vec![0]].concat(), &xors(3), &first] {
            assert_eq!(
                Bytecode::new(stacked_bytecode).map(|_| ()),
                Err(VerifierError::BytecodeShape),
                "{} words",
                stacked_bytecode.len()
            );
        }
    }

    #[test]
    fn evaluate_matches_the_fold() {
        // Programs of XORs with random operands: distinct words, a repeated one (the opcode), zero slots, at the
        // largest size zero blocks (slots 7 to 15), and points on both sides of the block split.
        let mut next = xorshift(0x9E37_79B9_7F4A_7C15);
        for variables in [BUS_BITS, BUS_BITS + 3, BLOCK_LOG, BLOCK_LOG + 2] {
            let n = 1 << (variables - BUS_BITS);
            let mut stacked_bytecode = vec![0u64; 1 << variables];
            stacked_bytecode[3 * n..4 * n].fill(1 << OP_XOR);
            stacked_bytecode[4 * n..7 * n].fill_with(&mut next);
            let point: Vec<E> = (0..variables).map(|_| E::new(next(), next(), next())).collect();
            let words: Vec<K> = stacked_bytecode.iter().map(|&word| K(word)).collect();
            let bytecode = Bytecode::new(&stacked_bytecode).expect("a program");
            assert_eq!(bytecode.evaluate(&point), multilinear_eval(&words, &point));
        }
    }
}

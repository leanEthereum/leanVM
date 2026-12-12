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

    /// The prepared form: the IV and the grouped values, which [`Bytecode::from_prepared`] reads back without
    /// hashing the bytecode or regrouping its values. Little-endian: `len` (u64), the IV (32 bytes), the block count
    /// (u32), then per block its value count (u32) and per value the word (u64), its position count (u32) and the
    /// positions (u16 each).
    pub fn to_prepared(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&(self.len as u64).to_le_bytes());
        out.extend_from_slice(&self.fiat_shamir_iv.0);
        out.extend_from_slice(&(self.blocks.len() as u32).to_le_bytes());
        for block in &self.blocks {
            out.extend_from_slice(&(block.len() as u32).to_le_bytes());
            for (word, at) in block {
                out.extend_from_slice(&word.0.to_le_bytes());
                out.extend_from_slice(&(at.len() as u32).to_le_bytes());
                at.iter().for_each(|i| out.extend_from_slice(&i.to_le_bytes()));
            }
        }
        out
    }

    /// A bytecode from its prepared form ([`Bytecode::to_prepared`]), for a verifier that ships its programs: it
    /// skips hashing the bytecode for the IV and grouping its values, most of a small program's verification cost.
    ///
    /// Only the form's shape is checked (sizes, positions in range, no zero value, no bytes left over), NOT that the
    /// IV is the hash of these values nor that they encode a program. The caller vouches for the form, e.g. by
    /// pinning a hash of it computed when it was made from [`Bytecode::new`].
    pub fn from_prepared(bytes: &[u8]) -> Result<Self, VerifierError> {
        let mut rest = bytes;
        let mut take = |n: usize| -> Result<&[u8], VerifierError> {
            require(rest.len() >= n, VerifierError::BytecodeShape)?;
            let (head, tail) = rest.split_at(n);
            rest = tail;
            Ok(head)
        };
        let u32_at = |b: &[u8]| u32::from_le_bytes(b.try_into().expect("4 bytes")) as usize;
        let len = u64::from_le_bytes(take(8)?.try_into().expect("8 bytes"));
        require(
            len.is_power_of_two() && len >> BUS_BITS <= 1 << MAX_LOG_BYTECODE && len >> BUS_BITS > 0,
            VerifierError::BytecodeShape,
        )?;
        let len = len as usize;
        let fiat_shamir_iv = Digest(take(32)?.try_into().expect("32 bytes"));
        let block_len = len.min(1 << BLOCK_LOG);
        let n_blocks = u32_at(take(4)?);
        require(n_blocks == len / block_len, VerifierError::BytecodeShape)?;
        let mut blocks = Vec::with_capacity(n_blocks);
        for _ in 0..n_blocks {
            let n_values = u32_at(take(4)?);
            require(n_values <= block_len, VerifierError::BytecodeShape)?;
            let mut members = Vec::with_capacity(n_values);
            for _ in 0..n_values {
                let word = u64::from_le_bytes(take(8)?.try_into().expect("8 bytes"));
                let n_at = u32_at(take(4)?);
                require(word != 0 && n_at > 0 && n_at <= block_len, VerifierError::BytecodeShape)?;
                let at: Vec<u16> = take(2 * n_at)?
                    .as_chunks::<2>()
                    .0
                    .iter()
                    .map(|&b| u16::from_le_bytes(b))
                    .collect();
                require(
                    at.iter().all(|&i| (i as usize) < block_len),
                    VerifierError::BytecodeShape,
                )?;
                members.push((K(word), at));
            }
            blocks.push(members);
        }
        require(rest.is_empty(), VerifierError::BytecodeShape)?;
        Ok(Self {
            len,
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

/// A `KECCAK`'s flag operand, bit `k` its flag `k` (`g = x`): no bit from `KECCAK_FLAGS` on; not both the two-cell write
/// and the whole state; at most one placed write, a mode of the two-cell write in the even output layout; the value
/// slots read on an even row.
pub fn keccak_flags_are_valid(word: u64) -> bool {
    let flag = |k: usize| word >> k & 1 == 1;
    let places = (word >> KECCAK_FLAG_PLACE & 0xff).count_ones();
    word >> KECCAK_FLAGS == 0
        && !(flag(KECCAK_FLAG_OUT_TWO) && flag(KECCAK_FLAG_OUT_ALL))
        && places <= 1
        && (places == 0 || (flag(KECCAK_FLAG_OUT_TWO) && !flag(KECCAK_FLAG_OUT_ODD)))
        && !(flag(KECCAK_FLAG_VAL) && flag(KECCAK_FLAG_IN_ODD))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::layout::OP_XOR;
    use crate::multilinear::multilinear_eval;

    #[test]
    fn evaluate_matches_the_fold() {
        // Programs of XORs with random operands: distinct words, a repeated one (the opcode), zero slots, at the
        // largest size zero blocks (slots 7 to 15), and points on both sides of the block split.
        let mut state = 0x9E37_79B9_7F4A_7C15u64;
        let mut next = move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        for variables in [BUS_BITS, BUS_BITS + 3, BLOCK_LOG, BLOCK_LOG + 2] {
            let n = 1 << (variables - BUS_BITS);
            let mut stacked_bytecode = vec![0u64; 1 << variables];
            stacked_bytecode[3 * n..4 * n].fill(1 << OP_XOR);
            stacked_bytecode[4 * n..7 * n].fill_with(&mut next);
            let point: Vec<E> = (0..variables).map(|_| E::new(next(), next())).collect();
            let words: Vec<K> = stacked_bytecode.iter().map(|&word| K(word)).collect();
            let bytecode = Bytecode::new(&stacked_bytecode).expect("a program");
            assert_eq!(bytecode.evaluate(&point), multilinear_eval(&words, &point));
            // The prepared form reads back to the same bytecode, and a cut or extended one is refused.
            let prepared = bytecode.to_prepared();
            let back = Bytecode::from_prepared(&prepared).expect("a prepared form");
            assert_eq!(
                (back.len(), back.fiat_shamir_iv()),
                (bytecode.len(), bytecode.fiat_shamir_iv())
            );
            assert_eq!(back.evaluate(&point), bytecode.evaluate(&point));
            assert!(Bytecode::from_prepared(&prepared[..prepared.len() - 1]).is_err());
            assert!(Bytecode::from_prepared(&[prepared.as_slice(), &[0]].concat()).is_err());
        }
    }

    #[test]
    fn value_slots_only_on_an_even_row() {
        assert!(keccak_flags_are_valid(1 << KECCAK_FLAG_VAL));
        assert!(!keccak_flags_are_valid(1 << KECCAK_FLAG_VAL | 1 << KECCAK_FLAG_IN_ODD));
        assert!(!keccak_flags_are_valid(1 << KECCAK_FLAGS));
    }
}

//! The program a proof is about, prepared once so that verifying many proofs of it hashes its bytecode once.

use crate::field::{E, K, reduce};
use crate::hash::{Digest, keccak_hash};
use crate::layout::{
    BYTECODE_SLOT_BITS, KECCAK_FLAG_IN_ODD, KECCAK_FLAG_OUT_ALL, KECCAK_FLAG_OUT_ODD, KECCAK_FLAG_OUT_TWO,
    KECCAK_FLAG_PLACE, KECCAK_FLAG_VAL, KECCAK_FLAGS, MAX_LOG_BYTECODE, N_TABLES, OP_DEREF, OP_KECCAK, OP_SET,
    OPCODE_SLOT, TAG,
};
use crate::multilinear::eq_kernel;
use crate::{VerifierError, require};
use std::collections::{BTreeMap, HashMap};
use std::sync::OnceLock;

/// The program, prepared to be split by opcode at the link's points, and the Fiat-Shamir IV it gives every transcript.
///
/// The program is fixed while the points vary, so its instructions are grouped once (`blocks`).
#[derive(Clone, Debug)]
pub struct Bytecode {
    len: usize,
    pub(crate) fiat_shamir_iv: Digest,
    /// The instructions cut into blocks of `2^BLOCK_LOG` consecutive ones.
    blocks: Vec<Block>,
}

/// One block of instructions: every distinct `(opcode, slot, word)` with the positions where it occurs, slot 3 with
/// word 1 for the opcode itself and each nonzero operand slot, but not the block's most frequent opcode itself.
///
/// An opcode's slot's offsets `g^o`, `o < 2^16`, come by decreasing `o`. Horner's rule in `g = x` then passes from one
/// offset to the next, usually close, by a shift, and only its other words take a product each.
#[derive(Clone, Debug)]
struct Block {
    groups: Vec<Group>,
    /// The groups' positions, one group after the other.
    at: Vec<u16>,
    /// The most frequent opcode: its count is the rest of the block's, the block's eq weights summing to one.
    common: u8,
}

/// One distinct `(opcode, slot, word)` of a block, its positions `at[start..end]` of its [`Block`].
#[derive(Clone, Debug)]
struct Group {
    op: u8,
    slot: u8,
    word: Word,
    end: u32,
}

/// A group's word: an offset `g^o`, `o < 2^16`, or any other.
#[derive(Clone, Copy, Debug)]
enum Word {
    Offset(u16),
    Other(K),
}

/// `g^o` for `o < 2^16`: the offsets a [`Word::Offset`] holds, most of a program's operands.
fn powers() -> &'static [K] {
    static POWERS: OnceLock<Vec<K>> = OnceLock::new();
    POWERS.get_or_init(|| {
        std::iter::successors(Some(K(1)), |&power| Some(power * K(2)))
            .take(1 << 16)
            .collect()
    })
}

/// `value·g^d`: one or two shifts and reductions below `d = 128`, a product otherwise.
fn times_g_pow(value: E, d: u16, powers: &[K]) -> E {
    let shift = |v: E, d: u16| {
        E::new(
            reduce((v.c0 as u128) << d),
            reduce((v.c1 as u128) << d),
            reduce((v.c2 as u128) << d),
        )
    };
    match d {
        0..64 => shift(value, d),
        64..128 => shift(shift(value, 64), d - 64),
        _ => value * powers[d as usize],
    }
}

/// How many low coordinates one block of [`Bytecode::split`] spans: their eq table stays in cache.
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
        let n = stacked_bytecode.len() >> BYTECODE_SLOT_BITS;
        let logs: HashMap<u64, u16> = (powers().iter().enumerate())
            .map(|(o, power)| (power.0, o as u16))
            .collect();
        let blocks = (0..n)
            .step_by(n.min(1 << BLOCK_LOG))
            .map(|start| {
                let mut members = BTreeMap::<(u8, u8, u64), Vec<u16>>::new();
                for pc in start..n.min(start + (1 << BLOCK_LOG)) {
                    let slot = |s: usize| stacked_bytecode[s * n + pc];
                    let (op, position) = (slot(OPCODE_SLOT).trailing_zeros() as u8, (pc - start) as u16);
                    members.entry((op, OPCODE_SLOT as u8, 1)).or_default().push(position);
                    for s in (OPCODE_SLOT + 1..1 << BYTECODE_SLOT_BITS).filter(|&s| slot(s) != 0) {
                        members.entry((op, s as u8, slot(s))).or_default().push(position);
                    }
                }
                let common = (members.iter())
                    .filter(|((_, slot, _), _)| *slot as usize == OPCODE_SLOT)
                    .max_by_key(|(_, at)| at.len())
                    .map_or(0, |((op, _, _), _)| *op);
                members.remove(&(common, OPCODE_SLOT as u8, 1));
                let mut members: Vec<_> = (members.into_iter())
                    .map(|((op, slot, word), positions)| {
                        let word = match logs.get(&word) {
                            Some(&o) if slot as usize != OPCODE_SLOT => Word::Offset(o),
                            _ => Word::Other(K(word)),
                        };
                        (op, slot, word, positions)
                    })
                    .collect();
                // An opcode's slot's offsets by decreasing `o`, for Horner's rule; its other words after them.
                members.sort_by_key(|&(op, slot, word, _)| match word {
                    Word::Offset(o) => (op, slot, 0, std::cmp::Reverse(o)),
                    Word::Other(_) => (op, slot, 1, std::cmp::Reverse(0)),
                });
                let mut at = Vec::new();
                let groups = (members.into_iter())
                    .map(|(op, slot, word, positions)| {
                        at.extend(positions);
                        Group {
                            op,
                            slot,
                            word,
                            end: at.len() as u32,
                        }
                    })
                    .collect();
                Block { groups, at, common }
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
}

/// The program's slots split by opcode at a point: what [`Bytecode::split`] returns.
pub struct Split {
    /// `count[F] = Σ_k eq(point, k)·[op_k = F]`.
    pub count: Vec<E>,
    /// `slots[F][s] = Σ_k eq(point, k)·[op_k = F]·BC_s(k)`, for the operand slots `s ≥ 4`.
    pub slots: Vec<[E; 1 << BYTECODE_SLOT_BITS]>,
    /// `pc[F][s] = Σ_k eq(point, k)·[op_k = F]·g^k·BC_s(k)`, for the `(F, s)` asked for, zero elsewhere.
    pub pc: Vec<[E; 1 << BYTECODE_SLOT_BITS]>,
}

impl Bytecode {
    /// Each instruction's slots, split by its opcode, at `point` over the instructions (§sec:link-split): a link that
    /// reads a slot only for some opcodes weighs it per opcode. `pc` names the `(opcode, slot)` read times `pc`.
    ///
    /// The low coordinates' eq table weighs the positions of a block and the high coordinates' weighs the blocks. A
    /// group's word multiplies the sum of its positions' weights once, by Horner's rule for an offset (`Block`).
    pub fn split(&self, point: &[E], pc: &[(usize, usize)]) -> Result<Split, VerifierError> {
        require(
            point.len() < 64 && self.len >> BYTECODE_SLOT_BITS == 1 << point.len(),
            VerifierError::MultilinearSize,
        )?;
        let ops = N_TABLES;
        let mut split = Split {
            count: vec![E::ZERO; ops],
            slots: vec![[E::ZERO; 1 << BYTECODE_SLOT_BITS]; ops],
            pc: vec![[E::ZERO; 1 << BYTECODE_SLOT_BITS]; ops],
        };
        let mut wanted = vec![0u16; ops];
        for &(op, s) in pc {
            wanted[op] |= 1 << s;
        }
        let (low, high) = point.split_at(point.len().min(BLOCK_LOG));
        let (low_weights, high_weights) = (eq_kernel(low), eq_kernel(high));
        // `g^k = g^(block·2^low)·g^position`: the positions' weights times `g^position`, and the step between blocks.
        let low_pc: Vec<E> = if pc.is_empty() {
            Vec::new()
        } else {
            let mut g = K(1);
            low_weights
                .iter()
                .map(|&e| {
                    let v = e * g;
                    g = g * K(2);
                    v
                })
                .collect()
        };
        let step = (0..low.len()).fold(K(2), |g, _| g * g);
        // A block's sums are taken at its positions alone, then weighed by the block once.
        let mut g_block = K(1);
        let powers = powers();
        // A block's sums: per opcode's slot, the offsets' Horner accumulator and its last offset, and the other words'.
        let mut count = vec![E::ZERO; ops];
        let mut horner = vec![[(E::ZERO, E::ZERO, None::<u16>); 1 << BYTECODE_SLOT_BITS]; ops];
        let mut others = vec![[(E::ZERO, E::ZERO); 1 << BYTECODE_SLOT_BITS]; ops];
        for (block, &weight) in self.blocks.iter().zip(&high_weights) {
            let mut start = 0;
            for group in &block.groups {
                let (op, s) = (group.op as usize, group.slot as usize);
                let at = &block.at[start..group.end as usize];
                start = group.end as usize;
                let sum: E = at.iter().map(|&i| low_weights[i as usize]).sum();
                if s == OPCODE_SLOT {
                    count[op] += sum;
                    continue;
                }
                let with_pc = wanted[op] >> s & 1 == 1;
                let sum_pc = if with_pc {
                    at.iter().map(|&i| low_pc[i as usize]).sum()
                } else {
                    E::ZERO
                };
                match group.word {
                    Word::Offset(o) => {
                        let (acc, acc_pc, last) = &mut horner[op][s];
                        if let Some(last) = *last {
                            *acc = times_g_pow(*acc, last - o, powers);
                            if with_pc {
                                *acc_pc = times_g_pow(*acc_pc, last - o, powers);
                            }
                        }
                        (*acc, *acc_pc, *last) = (*acc + sum, *acc_pc + sum_pc, Some(o));
                    }
                    Word::Other(word) => {
                        let (acc, acc_pc) = &mut others[op][s];
                        *acc += sum * word;
                        if with_pc {
                            *acc_pc += sum_pc * word;
                        }
                    }
                }
            }
            // The block's eq weights sum to one, and each instruction has exactly one opcode.
            let common = block.common as usize;
            count[common] = E::ONE + count.iter().sum::<E>();
            let weight_pc = weight * g_block;
            for op in 0..ops {
                split.count[op] += weight * std::mem::replace(&mut count[op], E::ZERO);
                for s in OPCODE_SLOT + 1..1 << BYTECODE_SLOT_BITS {
                    let (acc, acc_pc, last) = std::mem::replace(&mut horner[op][s], (E::ZERO, E::ZERO, None));
                    let (other, other_pc) = std::mem::replace(&mut others[op][s], (E::ZERO, E::ZERO));
                    let o = last.unwrap_or(0);
                    split.slots[op][s] += weight * (times_g_pow(acc, o, powers) + other);
                    if wanted[op] >> s & 1 == 1 {
                        split.pc[op][s] += weight_pc * (times_g_pow(acc_pc, o, powers) + other_pc);
                    }
                }
            }
            g_block = g_block * step;
        }
        Ok(split)
    }
}

fn is_valid_encoding_of_a_leanisa_program(stacked_bytecode: &[u64]) -> bool {
    let n = stacked_bytecode.len() >> BYTECODE_SLOT_BITS;
    let instruction = |pc: usize| {
        let slot = |s: usize| stacked_bytecode[s * n + pc];
        let zero_from = |first: usize| (first..1 << BYTECODE_SLOT_BITS).all(|s| slot(s) == 0);
        (0..OPCODE_SLOT).all(|s| slot(s) == 0)
            && match (0..N_TABLES).find(|&op| slot(OPCODE_SLOT) == 1 << op) {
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
        && stacked_bytecode.len() == n << BYTECODE_SLOT_BITS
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
    use crate::field::xorshift;
    use crate::layout::{OP_JUMP, OP_MUL, OP_XOR};

    #[test]
    fn times_g_pow_is_the_product() {
        let powers = powers();
        for value in [
            E::new(u64::MAX, u64::MAX, u64::MAX),
            E::new(1 << 63, 1, 1 << 62),
            E::new(0x9E37_79B9_7F4A_7C15, 0x2545_F491, 0xDEAD_BEEF),
        ] {
            for d in (0..300).chain([u16::MAX - 1, u16::MAX]) {
                assert_eq!(times_g_pow(value, d, powers), value * powers[d as usize], "g^{d}");
            }
        }
    }

    #[test]
    fn split_matches_a_sum_over_instructions() {
        // Programs of all six opcodes, a different one most frequent in each block, with random and repeated operands
        // and offsets `g^o` near each other and far apart, small and across the block split, with no slot, DEREF's flag
        // or two of its offsets read times `pc`.
        let mut next = xorshift(0x2545_F491_4F6C_DD1D);
        let powers: Vec<u64> = std::iter::successors(Some(K(1)), |&power| Some(power * K(2)))
            .take(1 << 16)
            .map(|power| power.0)
            .collect();
        for log_n in [0, 3, BLOCK_LOG, BLOCK_LOG + 2] {
            let n = 1usize << log_n;
            let mut stacked_bytecode = vec![0u64; n << BYTECODE_SLOT_BITS];
            for k in 0..n {
                let ops = [OP_XOR, OP_MUL, OP_SET, OP_DEREF, OP_JUMP, OP_KECCAK];
                let op = ops[if next().is_multiple_of(2) {
                    k >> BLOCK_LOG
                } else {
                    next() as usize
                } % ops.len()];
                let mut operand = || match next() % 4 {
                    0 => next(),
                    1 => 7,
                    2 => powers[next() as usize % 200],
                    _ => powers[next() as usize % powers.len()],
                };
                let mut tuple = [0u64; 1 << BYTECODE_SLOT_BITS];
                tuple[OPCODE_SLOT] = 1 << op;
                let last = if op == OP_KECCAK { 13 } else { 6 };
                for word in &mut tuple[4..=last] {
                    *word = operand();
                }
                match op {
                    OP_DEREF => (tuple[7], tuple[8]) = [(0, 0), (1, 0), (0, 1)][next() as usize % 3],
                    OP_KECCAK => {
                        tuple[KECCAK_BYTECODE_FLAG_SLOT] = std::iter::repeat_with(|| next() % (1 << KECCAK_FLAGS))
                            .find(|&word| keccak_flags_are_valid(word))
                            .unwrap();
                    }
                    _ => {}
                }
                for (s, word) in tuple.into_iter().enumerate() {
                    stacked_bytecode[s * n + k] = word;
                }
            }
            let point: Vec<E> = (0..log_n).map(|_| E::new(next(), next(), next())).collect();
            let bytecode = Bytecode::new(&stacked_bytecode).expect("a program");
            for pc in [&[][..], &[(OP_DEREF, 7)], &[(OP_DEREF, 5), (OP_DEREF, 6)]] {
                let split = bytecode.split(&point, pc).expect("a point over the instructions");

                let ops = N_TABLES;
                let (mut count, mut slots, mut at_pc) = (
                    vec![E::ZERO; ops],
                    vec![[E::ZERO; 1 << BYTECODE_SLOT_BITS]; ops],
                    vec![[E::ZERO; 1 << BYTECODE_SLOT_BITS]; ops],
                );
                let (eq, mut g_k) = (eq_kernel(&point), K(1));
                for (k, &e) in eq.iter().enumerate() {
                    let op = stacked_bytecode[3 * n + k].trailing_zeros() as usize;
                    count[op] += e;
                    for s in 4..1 << BYTECODE_SLOT_BITS {
                        let word = K(stacked_bytecode[s * n + k]);
                        slots[op][s] += e * word;
                        if pc.contains(&(op, s)) {
                            at_pc[op][s] += e * (g_k * word);
                        }
                    }
                    g_k = g_k * K(2);
                }
                assert_eq!(split.count, count);
                assert_eq!(split.slots, slots);
                assert_eq!(split.pc, at_pc);
            }
        }
    }

    #[test]
    fn value_slots_only_on_an_even_row() {
        assert!(keccak_flags_are_valid(1 << KECCAK_FLAG_VAL));
        assert!(!keccak_flags_are_valid(1 << KECCAK_FLAG_VAL | 1 << KECCAK_FLAG_IN_ODD));
        assert!(!keccak_flags_are_valid(1 << KECCAK_FLAGS));
    }
}

//! The program a proof is about, prepared once so that verifying many proofs of it hashes and
//! groups its bytecode once (`crates/verifier`'s `Bytecode`), as words the verifier reads in place:
//!
//! - words `0 .. 3`, the Fiat-Shamir IV: Keccak-256 of the tag and the bytecode;
//! - word `4`, the bytecode's word count;
//! - then each block of `2^BLOCK_LOG` consecutive bytecode words, in order: the count of its
//!   distinct nonzero values, then each value, the count of its positions in the block, and the
//!   positions, 16 bits each, four a word from the low bits.
//!
//! [`prepare`] writes them. The verifier trusts them as it trusts the bytecode: it reads no word
//! outside them, and rejects where they end early or late.

use crate::field::{EW, Scaled, ZERO, bit_e, eq_eval_fn, eq_kernel_scaled};
use crate::transcript::require;

/// How many low coordinates a block spans; its cubic-field equality table fits the working area.
pub const BLOCK_LOG: usize = 13;
/// The words before the blocks.
const HEADER: usize = 5;
/// The positions a word packs.
const PACKED: u64 = 4;

/// A prepared program's words.
#[derive(Clone, Copy)]
#[repr(C)]
pub struct Program<'a> {
    words: &'a [u64],
}

impl<'a> Program<'a> {
    /// The program of `words`, which hold at least the header.
    #[inline(always)]
    pub fn new(words: &'a [u64]) -> Option<Self> {
        require(words.len() >= HEADER)?;
        Some(Self { words })
    }

    /// The Fiat-Shamir IV.
    #[inline(always)]
    pub fn iv(&self) -> [u64; 4] {
        match self.words {
            &[a, b, c, d, ..] => [a, b, c, d],
            _ => [0; 4],
        }
    }

    /// The bytecode's word count.
    #[inline(always)]
    pub fn len(&self) -> u64 {
        self.words.get(4).copied().unwrap_or(0)
    }

    /// The word at `at`, which then moves past it.
    #[inline(always)]
    fn next(&self, at: &mut usize) -> Option<u64> {
        let word = *self.words.get(*at)?;
        *at += 1;
        Some(word)
    }

    /// A block's value at the low coordinates, whose eq table is `low`: each distinct value times
    /// the sum of its positions' weights.
    #[inline(never)]
    fn block_value(&self, at: &mut usize, low: &[EW]) -> Option<EW> {
        let mut block = ZERO;
        for _ in 0..self.next(at)? {
            let value = self.next(at)?;
            let mut left = self.next(at)?;
            let mut sum = ZERO;
            while left > 0 {
                let mut packed = self.next(at)?;
                let n = if left < PACKED { left } else { PACKED };
                for _ in 0..n {
                    sum = sum + *low.get((packed & 0xffff) as usize)?;
                    packed >>= 16;
                }
                left -= n;
            }
            block = block + EW::scale(value, sum);
        }
        Some(block)
    }

    /// The bytecode's multilinear extension at the LSB-first `point` (`Bytecode::evaluate`): the
    /// low coordinates' eq table, into `low`, weighs the values of a block, and the high
    /// coordinates weigh the blocks. `scaled` is working space.
    #[inline(never)]
    pub fn evaluate(&self, point: &[EW], low: &mut [EW; 1 << BLOCK_LOG], scaled: &mut Scaled) -> Option<EW> {
        require(point.len() < 64 && self.len() == 1u64 << point.len())?;
        let (low_point, high_point) = point.split_at_checked(point.len().min(BLOCK_LOG))?;
        let size = eq_kernel_scaled(low_point, low, scaled)?;
        let low = low.get(..size)?;
        let mut at = HEADER;
        let mut total = ZERO;
        for block in 0..1u64 << high_point.len() {
            let weight = eq_eval_fn(high_point.len(), |k| bit_e(block, k), high_point);
            total = total + weight * self.block_value(&mut at, low)?;
        }
        require(at == self.words.len())?;
        Some(total)
    }
}

/// The first eight bytes of `leanvm-v1`, little-endian (`tagLow`).
#[cfg(not(target_os = "none"))]
const TAG_LOW: u64 = 0x762d_6d76_6e61_656c;
/// The tag's ninth byte (`tagLast`).
#[cfg(not(target_os = "none"))]
const TAG_LAST: u64 = 0x31;

/// Word `k` of `ivWords bytecode`: `tagLow`, then word `k + 1` the top byte of the previous word of
/// `ext` (the tag's ninth for `k = 0`) and the low seven of word `k`.
#[cfg(not(target_os = "none"))]
fn iv_word(bytecode: &[u64], k: usize) -> u64 {
    let ext = |i: usize| match i {
        0 => TAG_LAST << 56,
        _ => bytecode.get(i - 1).copied().unwrap_or(0),
    };
    if k == 0 {
        TAG_LOW
    } else {
        (ext(k - 1) >> 56) | (ext(k) << 8)
    }
}

/// The prepared words of `bytecode`, the stacked bytecode's words: its IV (`fiatShamirIv`,
/// Keccak-256 of the tag and the bytecode, `9 + 8n` bytes of `ivWords`), its count, its blocks.
/// A block's values are in the order of their position counts, the fewest first, then of the values.
///
/// It does not check `is_valid_encoding_of_a_leanisa_program`: `crates/verifier`'s `Bytecode::new`
/// does.
#[cfg(not(target_os = "none"))]
pub fn prepare(bytecode: &[u64]) -> alloc::vec::Vec<u64> {
    use alloc::collections::BTreeMap;
    use alloc::vec::Vec;
    let n = bytecode.len();
    let mut out: Vec<u64> = crate::keccak::keccak256_words(n + 2, 9 + 8 * n, |k| iv_word(bytecode, k)).to_vec();
    out.push(n as u64);
    for block in bytecode.chunks(1 << BLOCK_LOG) {
        let mut members = BTreeMap::<u64, Vec<u64>>::new();
        for (position, &word) in block.iter().enumerate().filter(|&(_, &word)| word != 0) {
            members.entry(word).or_default().push(position as u64);
        }
        let mut members: Vec<(u64, Vec<u64>)> = members.into_iter().collect();
        members.sort_by_key(|(_, at)| at.len());
        out.push(members.len() as u64);
        for (word, at) in members {
            out.extend([word, at.len() as u64]);
            out.extend(
                at.chunks(PACKED as usize)
                    .map(|four| four.iter().rev().fold(0, |w, &p| (w << 16) | p)),
            );
        }
    }
    out
}

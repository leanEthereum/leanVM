//! The KECCAK row model built from the instruction's description, on bytes, shared by the verifier's layout tests, the
//! instruction set's and `bench/tests/identical_proofs.rs`. Of the implementation it takes only the names of the layouts
//! and of the write modes, which the including module has in scope.

use super::{RateLayout, WriteMode};

/// A xorshift generator, the verifier having no dependencies.
pub struct Rng(pub u64);

impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }
}

/// A memory word, its three limbs.
pub type Word = [u64; 3];

/// Up to eight bytes, little endian.
pub fn le(b: &[u8]) -> u64 {
    let mut x = [0u8; 8];
    x[..b.len()].copy_from_slice(b);
    u64::from_le_bytes(x)
}

/// A state's bytes, lanes little endian.
pub fn state_bytes(a: &[u64; 25]) -> [u8; 200] {
    let mut bytes = [0u8; 200];
    for (l, lane) in a.iter().enumerate() {
        bytes[8 * l..8 * l + 8].copy_from_slice(&lane.to_le_bytes());
    }
    bytes
}

/// The word holding `bytes`, at most 24, from its byte 0, zero beyond.
pub fn word_of(bytes: &[u8]) -> Word {
    let mut b = [0u8; 24];
    b[..bytes.len()].copy_from_slice(bytes);
    [le(&b[..8]), le(&b[8..16]), le(&b[16..])]
}

/// The rate's bytes each of the nine words holds in `layout`, `[a, b)`.
pub fn ranges(layout: RateLayout) -> [(usize, usize); 9] {
    match layout {
        RateLayout::Even => std::array::from_fn(|c| (16 * c, (16 * c + 16).min(136))),
        RateLayout::Odd => std::array::from_fn(|c| ((16 * c).saturating_sub(8), 16 * c + 8)),
        #[rustfmt::skip]
        RateLayout::Head => [
            (0, 16), (16, 34), (34, 42), (42, 62), (62, 82), (82, 102), (102, 122), (122, 136), (0, 0),
        ],
        RateLayout::Packed(s) => {
            let mut ranges = [(0, 0); 9];
            ranges[0] = (0, s);
            let mut at = s;
            for range in &mut ranges[1..] {
                if at < 136 {
                    *range = (at, (at + 20).min(136));
                    at += 20;
                }
            }
            ranges
        }
    }
}

/// The nine message words holding the rate of `state` in `layout`.
pub fn message_words(layout: RateLayout, state: &[u8; 200]) -> [Word; 9] {
    ranges(layout).map(|(a, b)| word_of(&state[a..b]))
}

/// The four capacity cells of `state`: lanes 17 to 24, two to a cell.
pub fn capacity_cells(state: &[u8; 200]) -> [Word; 4] {
    std::array::from_fn(|k| word_of(&state[136 + 16 * k..152 + 16 * k]))
}

/// The words a row writes under `write` from `out` on, of the output `h`.
pub fn writes(write: WriteMode, h: &[u8; 200]) -> Vec<Word> {
    match write {
        WriteMode::State(layout) => message_words(layout, h).into_iter().chain(capacity_cells(h)).collect(),
        WriteMode::Two => vec![word_of(&h[..16]), word_of(&h[16..32])],
        WriteMode::Value => vec![word_of(&h[..20])],
        WriteMode::Cut(t) => vec![word_of(&h[..t]), word_of(&h[t..20])],
    }
}

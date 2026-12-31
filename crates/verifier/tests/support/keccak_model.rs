//! The KECCAK row model built from the instruction's description, on bytes, shared by the verifier's layout tests, the
//! prover's and `bench/tests/identical_proofs.rs`, independent of every implementation.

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

/// The offsets of the packed layouts and of the cut writes.
pub const OFFSETS: [usize; 5] = [2, 6, 10, 14, 18];

/// A layout of the rate's 136 bytes in nine words.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rate {
    Even,
    Odd,
    Head,
    Packed(usize),
}

/// A write mode.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    State(Rate),
    Two,
    Value,
    Cut(usize),
}

/// A flag word, read by name: bit 0 `odd`, 1 `head`, 2 to 6 `packed_s`, 7 `out_odd`, 8 to 12 `out_packed_s`, 13
/// `state`, 14 `two`, 15 `value`, 16 to 20 `cut_t`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Flags {
    pub read: Rate,
    pub mode: Mode,
}

impl Flags {
    /// The flags of a valid word.
    pub fn of(word: u64) -> Self {
        let f = |k: usize| word >> k & 1 == 1;
        let offset = |from: usize| (0..5).find(|&k| f(from + k)).map(|k| OFFSETS[k]);
        let read = match (f(0), f(1), offset(2)) {
            (true, _, _) => Rate::Odd,
            (_, true, _) => Rate::Head,
            (_, _, Some(s)) => Rate::Packed(s),
            _ => Rate::Even,
        };
        let out = match (f(7), offset(8)) {
            (true, _) => Rate::Odd,
            (_, Some(s)) => Rate::Packed(s),
            _ => Rate::Even,
        };
        let mode = match (f(13), f(14), f(15)) {
            (true, _, _) => Mode::State(out),
            (_, true, _) => Mode::Two,
            (_, _, true) => Mode::Value,
            _ => Mode::Cut(offset(16).expect("a write mode")),
        };
        Self { read, mode }
    }

    /// The description's validity rule: no bit from 21 on, at most one of bits 0 to 6, exactly one of bits 13 to 20, at
    /// most one of bits 7 to 12 and only with `state`.
    pub fn valid(word: u64) -> bool {
        let ones = |from: usize, to: usize| (from..to).filter(|&k| word >> k & 1 == 1).count();
        word >> 21 == 0
            && ones(0, 7) <= 1
            && ones(13, 21) == 1
            && ones(7, 13) <= 1
            && (ones(7, 13) == 0 || word >> 13 & 1 == 1)
    }

    /// The words the row writes.
    pub fn written(&self) -> usize {
        match self.mode {
            Mode::State(_) => 13,
            Mode::Two | Mode::Cut(_) => 2,
            Mode::Value => 1,
        }
    }
}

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

/// The rate's bytes each of the nine words holds in `layout`, `[a, b)`, but for the even layout's word 8 and the odd
/// one's word 0, which hold a fill limb.
pub fn ranges(layout: Rate) -> [(usize, usize); 9] {
    match layout {
        Rate::Even => std::array::from_fn(|c| (16 * c, 16 * c + 16)),
        Rate::Odd => std::array::from_fn(|c| ((16 * c).saturating_sub(8), 16 * c + 8)),
        #[rustfmt::skip]
        Rate::Head => [
            (0, 16), (16, 32), (32, 42), (42, 62), (62, 82), (82, 102), (102, 122), (122, 136), (0, 0),
        ],
        Rate::Packed(s) => {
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

/// The nine message words holding the rate of `state` in `layout`, a fill limb `fill`.
pub fn message_words(layout: Rate, state: &[u8; 200], fill: u64) -> [Word; 9] {
    let ranges = ranges(layout);
    std::array::from_fn(|c| match (layout, c) {
        (Rate::Even, 8) => [le(&state[128..136]), fill, 0],
        (Rate::Odd, 0) => [fill, le(&state[0..8]), 0],
        _ => word_of(&state[ranges[c].0..ranges[c].1]),
    })
}

/// The four capacity cells of `state`: lanes 17 to 24, two to a cell.
pub fn capacity_cells(state: &[u8; 200]) -> [Word; 4] {
    std::array::from_fn(|k| word_of(&state[136 + 16 * k..152 + 16 * k]))
}

/// The words a row of mode `mode` writes from `out` on, of the output `h`.
pub fn writes(mode: Mode, h: &[u8; 200]) -> Vec<Word> {
    match mode {
        Mode::State(layout) => message_words(layout, h, 0)
            .into_iter()
            .chain(capacity_cells(h))
            .collect(),
        Mode::Two => vec![word_of(&h[..16]), word_of(&h[16..32])],
        Mode::Value => vec![word_of(&h[..20])],
        Mode::Cut(t) => vec![word_of(&h[..t]), word_of(&h[t..20])],
    }
}

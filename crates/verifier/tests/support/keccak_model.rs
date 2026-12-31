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

/// A flag word, read by name: bit 0 `even`, 1 `odd`, 2 `head`, 3 to 7 `packed_s`; 8 `state_even`, 9 `state_odd`, 10 to
/// 14 `state_packed_s`, 15 `two`, 16 `value`, 17 to 21 `cut_t`.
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
        let read = match (f(0), f(1), f(2)) {
            (true, _, _) => Rate::Even,
            (_, true, _) => Rate::Odd,
            (_, _, true) => Rate::Head,
            _ => Rate::Packed(offset(3).expect("a read layout")),
        };
        let mode = match (f(8), f(9), offset(10), f(15), f(16)) {
            (true, ..) => Mode::State(Rate::Even),
            (_, true, ..) => Mode::State(Rate::Odd),
            (_, _, Some(s), ..) => Mode::State(Rate::Packed(s)),
            (.., true, _) => Mode::Two,
            (.., true) => Mode::Value,
            _ => Mode::Cut(offset(17).expect("a write mode")),
        };
        Self { read, mode }
    }

    /// The description's validity rule: no bit from 22 on, exactly one of bits 0 to 7, exactly one of bits 8 to 21.
    pub fn valid(word: u64) -> bool {
        let ones = |from: usize, to: usize| (from..to).filter(|&k| word >> k & 1 == 1).count();
        word >> 22 == 0 && ones(0, 8) == 1 && ones(8, 22) == 1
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
            (0, 16), (16, 34), (34, 42), (42, 62), (62, 82), (82, 102), (102, 122), (122, 136), (0, 0),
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

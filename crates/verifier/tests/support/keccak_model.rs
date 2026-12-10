//! The KECCAK row model built from the instruction's description, shared by the verifier's layout tests and
//! `bench/tests/identical_proofs.rs`, independent of every implementation.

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

/// A state's value: its first 18 bytes.
pub fn value(h: &[u64; 25]) -> [u8; 18] {
    let mut v = [0u8; 18];
    v[..8].copy_from_slice(&h[0].to_le_bytes());
    v[8..16].copy_from_slice(&h[1].to_le_bytes());
    v[16..].copy_from_slice(&h[2].to_le_bytes()[..2]);
    v
}

/// Up to eight bytes, little endian.
pub fn le(b: &[u8]) -> u64 {
    let mut x = [0u8; 8];
    x[..b.len()].copy_from_slice(b);
    u64::from_le_bytes(x)
}

/// The lanes of message cell `cell`'s low and high limbs: in the even layout cell `c < 8` holds lanes `2c` and `2c + 1`
/// and cell 8 lane 16, in the odd one cell 0's high limb lane 0 and cell `c >= 1` lanes `2c - 1` and `2c`.
pub fn cell_lanes(odd: bool, cell: usize) -> (Option<usize>, Option<usize>) {
    match (odd, cell) {
        (true, 0) => (None, Some(0)),
        (true, c) => (Some(2 * c - 1), Some(2 * c)),
        (false, 8) => (Some(16), None),
        (false, c) => (Some(2 * c), Some(2 * c + 1)),
    }
}

/// A flag word, read by name: bit 0 `odd`, 1 `out_odd`, 2 `out_two`, 3 `out_all`, 4 `be`, 5 to 12 `place = 2c`, 13
/// and 14 `split = 58, 76`, and the immediate from bit 24 on.
#[derive(Clone, Copy, Debug)]
pub struct Flags {
    pub odd: bool,
    pub out_odd: bool,
    pub out_two: bool,
    pub out_all: bool,
    pub be: bool,
    /// The byte offset of a placed write.
    pub place: Option<usize>,
    /// The split point.
    pub split: Option<usize>,
    pub imm: u64,
}

impl Flags {
    pub fn of(word: u64) -> Self {
        let f = |k: usize| word >> k & 1 == 1;
        Self {
            odd: f(0),
            out_odd: f(1),
            out_two: f(2),
            out_all: f(3),
            be: f(4),
            place: (0..8).find(|&c| f(5 + c)).map(|c| 2 * c),
            split: [58, 76]
                .into_iter()
                .enumerate()
                .find(|&(k, _)| f(13 + k))
                .map(|(_, p)| p),
            imm: word >> 24,
        }
    }

    /// The description's validity rule.
    pub fn valid(word: u64) -> bool {
        let x = Self::of(word);
        let places = (word >> 5 & 0xff).count_ones();
        let splits = (word >> 13 & 0b11).count_ones();
        word >> 15 & 0x1ff == 0
            && !(x.out_two && x.out_all)
            && places <= 1
            && (places == 0 || (x.out_two && !x.out_odd))
            && splits <= 1
            && (splits == 0 || x.odd)
            && (!x.be || x.odd)
            && (x.imm == 0 || x.be)
    }

    /// The split cell and the bytes of its low limb below the split point, if any: odd cell `c` holds bytes `16c - 8`
    /// to `16c + 8`.
    pub fn split_cell(self) -> Option<(usize, usize)> {
        self.split.map(|p| ((p + 8) / 16, (p + 8) % 16))
    }
}

/// The low `bytes` bytes of `x`.
pub fn low(x: u64, bytes: usize) -> u64 {
    if bytes >= 8 { x } else { x & ((1 << (8 * bytes)) - 1) }
}

/// The limb of message cell `c` on `lane`, its high one if `high`, that a row of `fl` with input `a` reads. A limb
/// with no lane is the fill limb `fill`.
pub fn message_limb(fl: Flags, a: &[u64; 25], c: usize, lane: Option<usize>, high: bool, fill: u64) -> u64 {
    let Some(l) = lane else {
        return fill;
    };
    let imm = if c == 2 && high { fl.imm } else { 0 };
    imm ^ match (c, high) {
        (2, _) if fl.be => a[l].swap_bytes(),
        (c, false) => match fl.split_cell() {
            Some((cell, bytes)) if cell == c => a[l] ^ low(a[l], bytes),
            _ => a[l],
        },
        _ => a[l],
    }
}

/// The cell the low part `o_lo` reads: the split cell's low limb's bytes below the split point, else zero.
pub fn lo_cell(fl: Flags, a: &[u64; 25]) -> [u64; 2] {
    match fl.split_cell() {
        Some((cell, bytes)) => [low(a[2 * cell - 1], bytes), 0],
        None => [0, 0],
    }
}

/// The cells a row of `fl` writes from `out` on, `(offset, value)`, the output `h`, a placed write's cells' prior
/// bytes `prior` (four limbs).
pub fn writes(fl: Flags, h: &[u64; 25], prior: [u64; 4]) -> Vec<(u64, [u64; 2])> {
    if let Some(o) = fl.place {
        let mut bytes = [0u8; 32];
        for (k, limb) in prior.iter().enumerate() {
            bytes[8 * k..8 * k + 8].copy_from_slice(&limb.to_le_bytes());
        }
        bytes[o..o + 18].copy_from_slice(&value(h));
        return vec![
            (0, [le(&bytes[..8]), le(&bytes[8..16])]),
            (1, [le(&bytes[16..24]), le(&bytes[24..])]),
        ];
    }
    let n = if fl.out_all {
        13
    } else if fl.out_two {
        2
    } else {
        1
    };
    (0..n)
        .map(|k| {
            let (lo, hi) = if k < 9 {
                cell_lanes(fl.out_odd, k)
            } else {
                (Some(2 * k - 1), Some(2 * k))
            };
            let lane = |l: Option<usize>| l.map_or(0, |l| h[l]);
            (k as u64, [lane(lo), lane(hi)])
        })
        .collect()
}

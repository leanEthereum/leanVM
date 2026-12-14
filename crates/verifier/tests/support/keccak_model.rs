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

/// A state's value: its first 20 bytes.
pub fn value(h: &[u64; 25]) -> [u8; 20] {
    let mut v = [0u8; 20];
    v[..8].copy_from_slice(&h[0].to_le_bytes());
    v[8..16].copy_from_slice(&h[1].to_le_bytes());
    v[16..].copy_from_slice(&h[2].to_le_bytes()[..4]);
    v
}

/// A value cell: a value's bytes in its three limbs, zero past them.
pub fn value_cell(v: &[u8]) -> [u64; 3] {
    [le(&v[..8]), le(&v[8..16]), le(&v[16..])]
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

/// A flag word, read by name: bit 0 `odd`, 1 `out_odd`, 2 `out_two`, 3 `out_all`, 4 `val`, 5 to 12 `place = 2c`, 13
/// `out_val`.
#[derive(Clone, Copy, Debug)]
pub struct Flags {
    pub odd: bool,
    pub out_odd: bool,
    pub out_two: bool,
    pub out_all: bool,
    pub val: bool,
    /// The byte offset of a placed write.
    pub place: Option<usize>,
    pub out_val: bool,
}

impl Flags {
    pub fn of(word: u64) -> Self {
        let f = |k: usize| word >> k & 1 == 1;
        Self {
            odd: f(0),
            out_odd: f(1),
            out_two: f(2),
            out_all: f(3),
            val: f(4),
            place: (0..8).find(|&c| f(5 + c)).map(|c| 2 * c),
            out_val: f(13),
        }
    }

    /// The description's validity rule: no bit from 14 on, at most one write mode (`out_two`, `out_all`, a placed
    /// write, `out_val`), the odd output layout only for a state, the value cells read only on an even row.
    pub fn valid(word: u64) -> bool {
        let x = Self::of(word);
        let places = (word >> 5 & 0xff).count_ones();
        let modes = places + u32::from(x.out_two) + u32::from(x.out_all) + u32::from(x.out_val);
        word >> 14 == 0 && modes <= 1 && !(x.out_odd && (places == 1 || x.out_val)) && !(x.val && x.odd)
    }
}

/// The input's bytes, lanes little endian.
pub fn input_bytes(a: &[u64; 25]) -> [u8; 200] {
    let mut bytes = [0u8; 200];
    for (l, lane) in a.iter().enumerate() {
        bytes[8 * l..8 * l + 8].copy_from_slice(&lane.to_le_bytes());
    }
    bytes
}

/// The limb on `lane` of a message cell that a row of `fl` with input `a` reads. A limb with no lane is the fill limb
/// `fill`. Under `val` the input's bytes 42 to 81 are the value cells', zero in the message cells.
pub fn message_limb(fl: Flags, a: &[u64; 25], lane: Option<usize>, fill: u64) -> u64 {
    let Some(l) = lane else {
        return fill;
    };
    let mut bytes = a[l].to_le_bytes();
    for (k, byte) in bytes.iter_mut().enumerate() {
        if fl.val && (42..82).contains(&(8 * l + k)) {
            *byte = 0;
        }
    }
    u64::from_le_bytes(bytes)
}

/// The two value cells `o_x0` and `o_x1` read: under `val` input bytes 42 to 62 and 62 to 82, each a value cell; zero
/// without.
pub fn slot_cells(fl: Flags, a: &[u64; 25]) -> [[u64; 3]; 2] {
    if !fl.val {
        return [[0; 3]; 2];
    }
    let bytes = input_bytes(a);
    [value_cell(&bytes[42..62]), value_cell(&bytes[62..82])]
}

/// The cells a placed write at byte `o` writes: two, or three when the value passes byte 32.
pub fn placed_cells(o: usize) -> usize {
    (o + 20).div_ceil(16)
}

/// The cells a row of `fl` writes from `out` on, `(offset, value)`, the output `h`, a placed write's cells' prior
/// bytes `prior` (six limbs, the first `2 placed_cells(o)` read).
pub fn writes(fl: Flags, h: &[u64; 25], prior: [u64; 6]) -> Vec<(u64, [u64; 3])> {
    if let Some(o) = fl.place {
        let mut bytes = [0u8; 48];
        for (k, limb) in prior.iter().enumerate() {
            bytes[8 * k..8 * k + 8].copy_from_slice(&limb.to_le_bytes());
        }
        bytes[o..o + 20].copy_from_slice(&value(h));
        return (0..placed_cells(o))
            .map(|c| {
                (
                    c as u64,
                    [le(&bytes[16 * c..16 * c + 8]), le(&bytes[16 * c + 8..16 * c + 16]), 0],
                )
            })
            .collect();
    }
    if fl.out_val {
        return vec![(0, value_cell(&value(h)))];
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
            (k as u64, [lane(lo), lane(hi), 0])
        })
        .collect()
}

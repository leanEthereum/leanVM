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

/// A flag word, read by name: bit 0 `odd`, 1 `out_odd`, 2 `out_two`, 3 `out_all`, 4 `val`, 5 to 12 `place = 2c`.
#[derive(Clone, Copy, Debug)]
pub struct Flags {
    pub odd: bool,
    pub out_odd: bool,
    pub out_two: bool,
    pub out_all: bool,
    pub val: bool,
    /// The byte offset of a placed write.
    pub place: Option<usize>,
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
        }
    }

    /// The description's validity rule.
    pub fn valid(word: u64) -> bool {
        let x = Self::of(word);
        let places = (word >> 5 & 0xff).count_ones();
        word >> 13 == 0
            && !(x.out_two && x.out_all)
            && places <= 1
            && (places == 0 || (x.out_two && !x.out_odd))
            && !(x.val && x.odd)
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
/// `fill`. Under `val` the input's bytes 40 to 76 are the slots', zero in the message cells.
pub fn message_limb(fl: Flags, a: &[u64; 25], lane: Option<usize>, fill: u64) -> u64 {
    let Some(l) = lane else {
        return fill;
    };
    let mut bytes = a[l].to_le_bytes();
    for (k, byte) in bytes.iter_mut().enumerate() {
        if fl.val && (40..76).contains(&(8 * l + k)) {
            *byte = 0;
        }
    }
    u64::from_le_bytes(bytes)
}

/// The four cells the value slots `o_x0` and `o_x1` read: under `val` input bytes 40 to 58 and 58 to 76, each at a
/// slot's bytes 0 to 18, zero at its bytes 18 to 32; zero without.
pub fn slot_cells(fl: Flags, a: &[u64; 25]) -> [[u64; 2]; 4] {
    if !fl.val {
        return [[0; 2]; 4];
    }
    let bytes = input_bytes(a);
    let slot = |at: usize| {
        let v = &bytes[at..at + 18];
        [[le(&v[..8]), le(&v[8..16])], [le(&v[16..]), 0]]
    };
    let ([c0, c1], [c2, c3]) = (slot(40), slot(58));
    [c0, c1, c2, c3]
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

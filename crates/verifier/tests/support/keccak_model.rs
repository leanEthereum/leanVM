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

/// A flag word, read by name: bit 0 `odd`, 1 `out_odd`, 2 `val`, 3 `state`, 4 `two`, 5 to 12 `place = 2c`.
#[derive(Clone, Copy, Debug)]
pub struct Flags {
    pub odd: bool,
    pub out_odd: bool,
    pub val: bool,
    pub state: bool,
    pub two: bool,
    /// The byte offset of a placed write.
    pub place: Option<usize>,
}

impl Flags {
    pub fn of(word: u64) -> Self {
        let f = |k: usize| word >> k & 1 == 1;
        Self {
            odd: f(0),
            out_odd: f(1),
            val: f(2),
            state: f(3),
            two: f(4),
            place: (0..8).find(|&c| f(5 + c)).map(|c| 2 * c),
        }
    }

    /// The description's validity rule: no bit from 13 on, exactly one write mode (the state, its first two cells or a
    /// placed write), the odd output layout only for the state, the value slots read only on an even row.
    pub fn valid(word: u64) -> bool {
        let x = Self::of(word);
        let modes = (word >> 5 & 0xff).count_ones() + u32::from(x.state) + u32::from(x.two);
        word >> 13 == 0 && modes == 1 && !(x.out_odd && !x.state) && !(x.val && x.odd)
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

/// The four cells the value slots `o_x0` and `o_x1` read: under `val` input bytes 42 to 62 and 62 to 82, each at a
/// slot's bytes 0 to 20, zero at its bytes 20 to 32; zero without.
pub fn slot_cells(fl: Flags, a: &[u64; 25]) -> [[u64; 3]; 4] {
    if !fl.val {
        return [[0; 3]; 4];
    }
    let bytes = input_bytes(a);
    let slot = |at: usize| {
        let v = &bytes[at..at + 20];
        [[le(&v[..8]), le(&v[8..16]), 0], [le(&v[16..]), 0, 0]]
    };
    let ([c0, c1], [c2, c3]) = (slot(42), slot(62));
    [c0, c1, c2, c3]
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
    (0..if fl.two { 2 } else { 13 })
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

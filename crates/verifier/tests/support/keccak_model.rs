//! The KECCAK row model built from `doc/leanvm/body/02-vm-specification.tex`, shared by the verifier's layout tests and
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

/// A flag word, read by name.
#[derive(Clone, Copy, Debug)]
pub struct Flags {
    pub odd: bool,
    pub w0: bool,
    pub w1: bool,
    pub trunc: bool,
    pub st: bool,
    pub out_odd: bool,
    pub kp: bool,
    pub start: bool,
    pub chain: bool,
    pub node_l: bool,
    pub node_r: bool,
    pub shift: Option<usize>,
    pub dig: bool,
    pub sw: Option<usize>,
    pub enc: bool,
}

impl Flags {
    pub fn of(word: u64) -> Self {
        let f = |k: usize| word >> k & 1 == 1;
        let one = |base: usize| (0..8).find(|&s| f(base + s));
        Self {
            odd: f(0),
            w0: f(1),
            w1: f(2),
            trunc: f(3),
            st: f(4),
            out_odd: f(5),
            kp: f(6),
            start: f(7),
            chain: f(8),
            node_l: f(9),
            node_r: f(10),
            shift: one(11),
            dig: f(19),
            sw: one(20),
            enc: f(28),
        }
    }

    /// Whether the row takes a hinted value.
    pub fn free(self) -> bool {
        self.start || self.node_l || self.node_r || self.dig || self.enc
    }
}

/// A row's input state, its hinted value and the input bits, `(lane, bit)`, the value rides.
pub type Input = ([u64; 25], [u8; 18], Vec<(usize, usize)>);

/// A random input state of a row of `fl`, with a random hinted value (four bytes for an encoding) in place.
pub fn input(rng: &mut Rng, fl: Flags) -> Input {
    let mut hinted = [0u8; 18];
    let hinted_len = if fl.enc { 4 } else { 18 };
    for b in &mut hinted[..hinted_len] {
        *b = rng.next() as u8;
    }
    let mut a: [u64; 25] = std::array::from_fn(|_| rng.next());
    let mut free = Vec::new();
    let mut ride = |bits: &[(usize, std::ops::Range<usize>)]| {
        free.extend(bits.iter().flat_map(|(lane, bits)| bits.clone().map(|b| (*lane, b))))
    };
    if fl.start || fl.node_r {
        (a[5], a[6], a[7]) = (le(&hinted[..8]), le(&hinted[8..16]), a[7] & !0xffff | le(&hinted[16..]));
        ride(&[(5, 0..64), (6, 0..64), (7, 0..16)]);
    }
    if fl.node_l {
        a[7] = lo16(a[7]) | le(&hinted[..6]) << 16;
        (a[8], a[9]) = (le(&hinted[6..14]), a[9] & !0xffff_ffff | le(&hinted[14..]));
        ride(&[(7, 16..64), (8, 0..64), (9, 0..32)]);
    }
    if fl.enc {
        a[7] = a[7] & !mid(u64::MAX) | le(&hinted[..4]) << 16;
        ride(&[(7, 16..48)]);
    }
    if fl.dig {
        (a[0], a[1], a[2]) = (le(&hinted[..8]), le(&hinted[8..16]), a[2] & !0xffff | le(&hinted[16..]));
        ride(&[(0, 0..64), (1, 0..64), (2, 0..16)]);
    }
    (a, hinted, free)
}

fn lo16(x: u64) -> u64 {
    x & 0xffff
}

fn lo32(x: u64) -> u64 {
    x & 0xffff_ffff
}

fn mid(x: u64) -> u64 {
    x & 0x0000_ffff_ffff_0000
}

/// Whether a row of `fl` leaves message cell `c` unread.
pub fn unread(fl: Flags, c: usize) -> bool {
    (c == 0 && fl.dig) || (c == 3 && fl.start)
}

/// The limb of message cell `c` on `lane`, its high one if `high`, that a row of `fl` with input `a` and immediate
/// `imm` reads. A limb with no lane is the fill limb `fill`, zero under a stream write.
pub fn message_limb(fl: Flags, a: &[u64; 25], imm: u64, c: usize, lane: Option<usize>, high: bool, fill: u64) -> u64 {
    let Some(l) = lane else {
        return if fl.sw.is_some() { 0 } else { fill };
    };
    // Under `sh_s`, cell 2's high limb is `x^(8 - s)` times lane 4 read big endian.
    let times_x = |v: u64| v << 1 ^ if v >> 63 == 1 { 0x1b } else { 0 };
    let shifted = fl.shift.map(|s| (s..8).fold(a[4].swap_bytes(), |v, _| times_x(v)));
    // Under `nodeR` the value at byte 58 as a truncated output's cells: bytes 0..8, 8..16, then 16 and 17.
    let r58 = |k: usize| match k {
        0 | 1 => a[7 + k] >> 16 | a[8 + k] << 48,
        _ => a[9] >> 16 & 0xffff,
    };
    let term = match (c, high) {
        (2, false) if fl.kp => a[3].swap_bytes(),
        (2, true) => shifted.unwrap_or(a[l]),
        (4, false) if fl.start => a[7] ^ lo16(a[7]),
        (4, false) if fl.chain => a[7] ^ 1 << 16,
        (4, false) if fl.enc => a[7] ^ mid(a[7]) ^ 1 << 48,
        (4, false) if fl.node_l => lo16(a[7]),
        (3, false) if fl.node_r => r58(0),
        (3, true) if fl.node_r => r58(1),
        (4, false) if fl.node_r => r58(2),
        (4, true) if fl.node_l || fl.node_r => 0,
        (5, false) if fl.node_l || fl.node_r => a[9] ^ lo32(a[9]),
        (1, false) if fl.dig => a[2] ^ lo16(a[2]),
        _ => a[l],
    };
    term ^ if c == 2 && high { imm } else { 0 }
}

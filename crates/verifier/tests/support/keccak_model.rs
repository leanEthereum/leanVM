//! Helpers of the KECCAK row model built from `doc/leanvm/body/02-vm-specification.tex`, shared by the verifier's
//! layout tests and `bench/tests/identical_proofs.rs`, independent of every implementation.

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

/// The value window `W_s`: byte `b` is the value's byte `s + b`, zero outside the value.
pub fn window(v: &[u8; 18], s: isize) -> u64 {
    (0..8isize)
        .filter(|b| (0..18).contains(&(s + b)))
        .fold(0, |w, b| w | u64::from(v[(s + b) as usize]) << (8 * b))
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

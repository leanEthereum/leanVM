//! The KECCAK row model built from the instruction's description, on bytes, shared by the verifier's layout tests, the
//! instruction set's and `bench/tests/identical_proofs.rs`. It takes nothing of the implementation.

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

/// The bytes each of the thirteen words holds in input layout `i`. In layouts 3 to 7 the first holds `4 i - 10`, and the
/// next eight twenty each up to byte 136.
pub fn input_sizes(i: usize) -> Vec<usize> {
    let mut sizes = match i {
        0 => vec![16, 16, 16, 16, 16, 16, 16, 16, 8],
        1 => vec![8, 16, 16, 16, 16, 16, 16, 16, 16],
        2 => vec![16, 18, 8, 20, 20, 20, 20, 14, 0],
        _ => vec![4 * i - 10],
    };
    while sizes.len() < 9 {
        sizes.push((136 - sizes.iter().sum::<usize>()).min(20));
    }
    sizes.extend([16; 4]);
    sizes
}

/// The bytes each word written holds in output layout `j`. Layouts 10 to 14 cut twenty bytes at byte `4 j - 38`.
pub fn output_sizes(j: usize) -> Vec<usize> {
    match j {
        0..8 => input_sizes(j),
        8 => vec![16, 16],
        9 => vec![20],
        _ => vec![4 * j - 38, 58 - 4 * j],
    }
}

/// The words holding the first bytes of `state`, laid end to end, as many each as `sizes` gives.
pub fn words(sizes: &[usize], state: &[u8; 200]) -> Vec<Word> {
    let mut at = 0;
    let word = |&size: &usize| {
        at += size;
        word_of(&state[at - size..at])
    };
    sizes.iter().map(word).collect()
}

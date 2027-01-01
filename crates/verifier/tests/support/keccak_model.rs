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

/// A state's bytes, lanes little endian.
pub fn state_bytes(a: &[u64; 25]) -> [u8; 200] {
    let mut bytes = [0u8; 200];
    for (l, lane) in a.iter().enumerate() {
        bytes[8 * l..8 * l + 8].copy_from_slice(&lane.to_le_bytes());
    }
    bytes
}

/// The bytes each of the twelve words holds in input layout `i`. In layouts 2 to 6 the first holds `4 i - 6`, and the
/// next eight twenty each up to byte 136.
pub fn input_sizes(i: usize) -> Vec<usize> {
    let mut sizes = match i {
        0 => vec![16, 16, 16, 16, 16, 16, 16, 16, 8],
        1 => vec![8, 16, 16, 16, 16, 16, 16, 16, 16],
        7 => vec![16, 18, 8, 20, 20, 20, 20, 14, 0],
        _ => vec![4 * i - 6],
    };
    while sizes.len() < 9 {
        sizes.push((136 - sizes.iter().sum::<usize>()).min(20));
    }
    sizes.extend([24, 24, 16]);
    sizes
}

/// The bytes each word written holds in output layout `j`. Layouts 9 to 13 cut twenty bytes at byte `4 j - 34`.
pub fn output_sizes(j: usize) -> Vec<usize> {
    match j {
        0..7 => input_sizes(j),
        7 => vec![16, 16],
        8 => vec![20],
        _ => vec![4 * j - 34, 54 - 4 * j],
    }
}

/// The words holding the first bytes of `state`, laid end to end, as many each as `sizes` gives, zero beyond.
pub fn words(sizes: &[usize], state: &[u8; 200]) -> Vec<Word> {
    let mut at = 0;
    let word = |&size: &usize| {
        let mut bytes = [0; 24];
        bytes[..size].copy_from_slice(&state[at..at + size]);
        at += size;
        std::array::from_fn(|i| u64::from_le_bytes(bytes[8 * i..8 * i + 8].try_into().unwrap()))
    };
    sizes.iter().map(word).collect()
}

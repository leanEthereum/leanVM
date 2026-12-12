//! Keccak-256 (Ethereum's), the permutation the VM's `KECCAK` applies, and digests.

use crate::field::E;

pub const STATE_LANES: usize = 25;
/// The sponge rate in bytes.
pub const RATE: usize = 136;
pub const ROUNDS: usize = 24;
// `keccak_f` runs the rounds in pairs.
const _: () = assert!(ROUNDS.is_multiple_of(2));

pub const KECCAK_RC: [u64; ROUNDS] = [
    0x0000000000000001,
    0x0000000000008082,
    0x800000000000808A,
    0x8000000080008000,
    0x000000000000808B,
    0x0000000080000001,
    0x8000000080008081,
    0x8000000000008009,
    0x000000000000008A,
    0x0000000000000088,
    0x0000000080008009,
    0x000000008000000A,
    0x000000008000808B,
    0x800000000000008B,
    0x8000000000008089,
    0x8000000000008003,
    0x8000000000008002,
    0x8000000000000080,
    0x000000000000800A,
    0x800000008000000A,
    0x8000000080008081,
    0x8000000000008080,
    0x0000000080000001,
    0x8000000080008008,
];
pub const KECCAK_RHO: [u32; STATE_LANES] = [
    0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14,
];
/// Where lane `x + 5y` lands.
pub const KECCAK_PI: [usize; STATE_LANES] = {
    let mut pi = [0; STATE_LANES];
    let mut i = 0;
    while i < STATE_LANES {
        pi[i] = i / 5 + 5 * ((2 * (i % 5) + 3 * (i / 5)) % 5);
        i += 1;
    }
    pi
};

/// The lane pi sends to lane `i`.
const PI_SOURCE: [usize; STATE_LANES] = {
    let mut source = [0; STATE_LANES];
    let mut i = 0;
    while i < STATE_LANES {
        source[KECCAK_PI[i]] = i;
        i += 1;
    }
    source
};

/// Output row `y`'s lanes before chi: the lanes pi sends there, after theta, each rotated by its rho.
#[inline(always)]
fn pi_row(a: &[u64; STATE_LANES], d: &[u64; 5], y: usize) -> [u64; 5] {
    std::array::from_fn(|x| {
        let lane = PI_SOURCE[5 * y + x];
        (a[lane] ^ d[lane % 5]).rotate_left(KECCAK_RHO[lane])
    })
}

/// One round from `a` into `out`, a row at a time: each output row is formed from the lanes pi sends there and passed
/// through chi, and `c`, the column parities of `a` on entry, becomes those of `out`.
#[inline(always)]
fn round(a: &[u64; STATE_LANES], out: &mut [u64; STATE_LANES], c: &mut [u64; 5], rc: u64) {
    let d: [u64; 5] = std::array::from_fn(|x| c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1));
    for y in 0..5 {
        let b = pi_row(a, &d, y);
        let mut row: [u64; 5] = std::array::from_fn(|x| b[x] ^ (!b[(x + 1) % 5] & b[(x + 2) % 5]));
        if y == 0 {
            row[0] ^= rc;
        }
        for x in 0..5 {
            out[5 * y + x] = row[x];
            c[x] = if y == 0 { row[x] } else { c[x] ^ row[x] };
        }
    }
}

/// The Keccak-f[1600] permutation, a row at a time into a second state and back: LLVM vectorizes a round formed whole
/// into cross-lane shuffles that lose to scalar code on `znver4` and `znver5`.
pub fn keccak_f(a: &mut [u64; STATE_LANES]) {
    let mut c: [u64; 5] = std::array::from_fn(|x| a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20]);
    let mut e = *a;
    for &[rc0, rc1] in KECCAK_RC.as_chunks::<2>().0 {
        round(a, &mut e, &mut c, rc0);
        round(&e, a, &mut c, rc1);
    }
}

fn xor_block(state: &mut [u64; STATE_LANES], block: &[u8; RATE]) {
    for (lane, word) in state.iter_mut().zip(block.as_chunks::<8>().0) {
        *lane ^= u64::from_le_bytes(*word);
    }
}

/// Keccak-256 of `data`: 136-byte blocks, the last holding the remaining 0 to 135 bytes and the padding
/// `0x01 ‖ 0^* ‖ 0x80`.
pub fn keccak_hash(data: &[u8]) -> Digest {
    let mut state = [0u64; STATE_LANES];
    let (blocks, tail) = data.as_chunks::<RATE>();
    for block in blocks {
        xor_block(&mut state, block);
        keccak_f(&mut state);
    }
    let mut block = [0u8; RATE];
    block[..tail.len()].copy_from_slice(tail);
    block[tail.len()] ^= 0x01;
    block[RATE - 1] ^= 0x80;
    xor_block(&mut state, &block);
    keccak_f(&mut state);
    let mut value = [0u8; 32];
    for (bytes, lane) in value.as_chunks_mut().0.iter_mut().zip(state) {
        *bytes = lane.to_le_bytes();
    }
    Digest(value)
}

/// 256 bits
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Digest(pub [u8; 32]);

impl Digest {
    /// Its four 64-bit words, the form a seed takes in the sponge's lanes.
    pub fn words(&self) -> [u64; 4] {
        std::array::from_fn(|i| u64::from_le_bytes(self.0.as_chunks().0[i]))
    }

    /// Its two 128-bit halves, the one form a digest travels in.
    pub fn halves(&self) -> (E, E) {
        let [w0, w1, w2, w3] = self.words();
        (E::new(w0, w1), E::new(w2, w3))
    }

    pub fn from_halves(low: E, high: E) -> Self {
        let mut value = [0u8; 32];
        for (bytes, word) in value
            .as_chunks_mut()
            .0
            .iter_mut()
            .zip([low.c0, low.c1, high.c0, high.c1])
        {
            *bytes = word.to_le_bytes();
        }
        Self(value)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Keccak-256 of the bytes `00 01 ..` (mod 256), from the `sha3` crate's `Keccak256`, on each side of a block
    /// boundary.
    const VECTORS: [(usize, &str); 11] = [
        (0, "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"),
        (1, "bc36789e7a1e281436464229828f817d6612f7b477d66591ff96a9e064bcc98a"),
        (127, "c52f0bd08793b9e8601b29753539e1bf47f8e483eed0a901e8761982449c9b4c"),
        (128, "ed4c9adc183fb8cb025b1500ec3eeae1b45517314441a187605de1bb8a64726e"),
        (135, "cbdfd9dee5faad3818d6b06f95a219fd290b0e1706f6a82e5a595b9ce9faca62"),
        (136, "7ce759f1ab7f9ce437719970c26b0a66ff11fe3e38e17df89cf5d29c7d7f807e"),
        (137, "ac73d4fae68b8453f764007c1a20ce95994187861f0c3227a3a8e99a73a3b1db"),
        (200, "bfb0aa97863e797943cf7c33bb7e880bb4543f3d2703c0923c6901c2af57b890"),
        (271, "7c974895b2a88303ff2dc6b58f438ceb0b298cac91099ac0539cc0f477506191"),
        (272, "fdf2ec49e749960d3c8521a0219af8d03e30e2b3bf19bd16150ee0eaf133d66e"),
        (512, "f55ba327291604f0e5be6651752398b7be2331aad65f5763ce067df95cc13be1"),
    ];

    #[test]
    fn matches_reference_vectors() {
        for (n, want) in VECTORS {
            let input: Vec<u8> = (0..n).map(|i| i as u8).collect();
            let got: String = keccak_hash(&input).0.iter().map(|byte| format!("{byte:02x}")).collect();
            assert_eq!(got, want, "{n} bytes");
        }
    }
}

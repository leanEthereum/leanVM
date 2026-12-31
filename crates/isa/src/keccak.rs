//! `KECCAK` on memory words, shared by both executors: the state the words a row reads give, and the words it writes.

use crate::{KeccakFlags, Op, RATE_CELLS, STATE_CELLS};
use verifier::keccak::STATE_LANES;
use verifier::layout::{RateLayout, WriteMode};

/// A memory word as its three limbs, low first.
pub type Limbs = [u64; 3];

/// A `KECCAK` instruction: its eleven offsets (the nine message words, `cap`, `out`) in the order of their bytecode
/// slots, and its flags.
#[derive(Clone, Copy, Debug)]
pub struct KeccakOp {
    pub offsets: [u32; RATE_CELLS + 2],
    pub flags: KeccakFlags,
}

impl KeccakOp {
    /// # Panics
    ///
    /// If `op` is no `KECCAK`.
    pub fn of(op: &Op) -> Self {
        let Op::Keccak { m, cap, out, flags } = *op else {
            // Without `op`: formatting it takes its address, which keeps every instruction the executor runs in memory.
            unreachable!("not a KECCAK")
        };
        let mut offsets = [out; RATE_CELLS + 2];
        offsets[..RATE_CELLS].copy_from_slice(&m);
        offsets[RATE_CELLS] = cap;
        Self { offsets, flags }
    }

    /// Read `c` of a row at frame `fp`, a message word then the capacity cells, is cell `fp + offset + step`: its
    /// `(offset, step)`.
    pub fn cell_parts(&self, c: usize) -> (u32, u32) {
        match c.checked_sub(RATE_CELLS) {
            None => (self.offsets[c], 0),
            Some(k) => (self.offsets[RATE_CELLS], k as u32),
        }
    }

    pub fn out(&self) -> u32 {
        self.offsets[RATE_CELLS + 1]
    }
}

/// A state's bytes, then the eight that its last word, of 24, spans past them.
const STATE_BYTES: usize = 8 * STATE_LANES + 8;

fn limb(bytes: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap())
}

/// The masks of a word's first `n <= 24` bytes, at `n`.
const FIRST_BYTES: [Limbs; 25] = {
    let mut masks = [[0; 3]; 25];
    let mut n = 1;
    while n < 25 {
        masks[n] = masks[n - 1];
        masks[n][(n - 1) / 8] |= 0xff << (8 * ((n - 1) % 8));
        n += 1;
    }
    masks
};

/// The state a `KECCAK` permutes, from the thirteen words it reads in [`KeccakOp::cell_parts`]' order, their bytes as
/// [`RateLayout::range`] places them. `Err(c)` names read `c`, whose word holds a byte beyond those its layout gives it.
pub fn keccak_input(read: RateLayout, reads: &[Limbs; STATE_CELLS]) -> Result<[u64; STATE_LANES], usize> {
    let mut state = [0; STATE_BYTES];
    for (c, word) in reads.iter().enumerate() {
        let (a, b) = read.range(c);
        let own = FIRST_BYTES[b - a];
        if (0..3).any(|i| word[i] & !own[i] != 0) {
            return Err(c);
        }
        // The word's zeros past its own bytes are overwritten: the next word starts at `b`.
        for (bytes, limb) in state[a..a + 24].as_chunks_mut().0.iter_mut().zip(word) {
            *bytes = limb.to_le_bytes();
        }
    }
    Ok(std::array::from_fn(|l| limb(&state, 8 * l)))
}

/// The words a `KECCAK` of mode `write` writes from `out` on, of the output `lanes`.
pub fn keccak_writes(write: WriteMode, lanes: &[u64; STATE_LANES]) -> impl Iterator<Item = Limbs> {
    let mut state = [0; STATE_BYTES];
    for (bytes, lane) in state.as_chunks_mut().0.iter_mut().zip(lanes) {
        *bytes = lane.to_le_bytes();
    }
    (0..write.words()).map(move |k| {
        let (a, b) = write.range(k);
        let own = FIRST_BYTES[b - a];
        std::array::from_fn(|i| limb(&state, a + 8 * i) & own[i])
    })
}

#[cfg(test)]
#[path = "../../verifier/tests/support/keccak_model.rs"]
mod keccak_model;

#[cfg(test)]
mod tests {
    use super::keccak_model::{Rng, capacity_cells, message_words, state_bytes, writes};
    use super::*;
    use verifier::layout::{KECCAK_READ_LAYOUTS, KECCAK_WRITE_MODES};

    /// In every layout, the model's words of a state give the state, and a bit set in any byte of a word past its own is
    /// refused at that word.
    #[test]
    fn the_reads_are_the_models() {
        let mut rng = Rng(0x1234_5678_9abc_def1);
        let state = std::array::from_fn(|_| rng.next());
        let bytes = state_bytes(&state);
        for layout in KECCAK_READ_LAYOUTS {
            let mut words = [[0; 3]; STATE_CELLS];
            words[..RATE_CELLS].copy_from_slice(&message_words(layout, &bytes));
            words[RATE_CELLS..].copy_from_slice(&capacity_cells(&bytes));
            assert_eq!(keccak_input(layout, &words), Ok(state), "{layout:?}");
            for c in 0..STATE_CELLS {
                let held = match c {
                    0..RATE_CELLS => keccak_model::ranges(layout)[c],
                    _ => (0, 16),
                };
                for byte in held.1 - held.0..24 {
                    let mut bad = words;
                    bad[c][byte / 8] |= 1 << (8 * (byte % 8));
                    assert_eq!(keccak_input(layout, &bad), Err(c), "{layout:?} word {c} byte {byte}");
                }
            }
        }
    }

    #[test]
    fn the_writes_are_the_models() {
        let mut rng = Rng(0xfeed_f00d_dead_beef);
        let output = std::array::from_fn(|_| rng.next());
        for write in KECCAK_WRITE_MODES {
            let words: Vec<Limbs> = keccak_writes(write, &output).collect();
            assert_eq!(words, writes(write, &state_bytes(&output)), "{write:?}");
        }
    }
}

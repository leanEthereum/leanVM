//! `KECCAK` on memory words, shared by both executors: the state the words a row reads give, and the words it writes.

use crate::{KECCAK_O9, KECCAK_WORDS, KeccakFlags, Op};
use verifier::keccak::STATE_LANES;
use verifier::layout::{KECCAK_INPUT_LAYOUTS, KECCAK_OUTPUT_LAYOUTS};

/// A memory word as its three limbs, low first.
pub type Limbs = [u64; 3];

/// A `KECCAK` instruction: its eleven offsets, `o_0` to `o_9` then `o_out`, and its flags.
#[derive(Clone, Copy, Debug)]
pub struct KeccakOp {
    pub offsets: [u32; KECCAK_O9 + 2],
    pub flags: KeccakFlags,
}

impl KeccakOp {
    /// # Panics
    ///
    /// If `op` is no `KECCAK`.
    pub fn of(op: &Op) -> Self {
        let Op::Keccak { o, o9, out, flags } = *op else {
            // Without `op`: formatting it takes its address, which keeps every instruction the executor runs in memory.
            unreachable!("not a KECCAK")
        };
        let mut offsets = [out; KECCAK_O9 + 2];
        offsets[..KECCAK_O9].copy_from_slice(&o);
        offsets[KECCAK_O9] = o9;
        Self { offsets, flags }
    }

    /// The word `c` that a row at frame `fp` reads is cell `fp + offset + step`: its `(offset, step)`.
    pub fn cell_parts(&self, c: usize) -> (u32, u32) {
        match c.checked_sub(KECCAK_O9) {
            None => (self.offsets[c], 0),
            Some(k) => (self.offsets[KECCAK_O9], k as u32),
        }
    }

    pub fn out(&self) -> u32 {
        self.offsets[KECCAK_O9 + 1]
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

/// The state a `KECCAK` in input layout `layout` permutes: the bytes of the thirteen words it reads, laid end to end.
/// `Err(c)` names word `c`, which holds a byte beyond those the layout gives it.
pub fn keccak_input(layout: usize, reads: &[Limbs; KECCAK_WORDS]) -> Result<[u64; STATE_LANES], usize> {
    let mut state = [0; STATE_BYTES];
    let mut at = 0;
    for (c, (word, &size)) in reads.iter().zip(&KECCAK_INPUT_LAYOUTS[layout]).enumerate() {
        let own = FIRST_BYTES[size];
        if (0..3).any(|i| word[i] & !own[i] != 0) {
            return Err(c);
        }
        // The word's zeros past its own bytes are overwritten: the next word starts where they do.
        for (bytes, limb) in state[at..at + 24].as_chunks_mut().0.iter_mut().zip(word) {
            *bytes = limb.to_le_bytes();
        }
        at += size;
    }
    Ok(std::array::from_fn(|l| limb(&state, 8 * l)))
}

/// The words a `KECCAK` in output layout `layout` writes from `out` on, of the output `lanes`.
pub fn keccak_writes(layout: usize, lanes: &[u64; STATE_LANES]) -> impl Iterator<Item = Limbs> {
    let mut state = [0; STATE_BYTES];
    for (bytes, lane) in state.as_chunks_mut().0.iter_mut().zip(lanes) {
        *bytes = lane.to_le_bytes();
    }
    let mut next = 0;
    KECCAK_OUTPUT_LAYOUTS[layout].iter().map(move |&size| {
        let (at, own) = (next, FIRST_BYTES[size]);
        next += size;
        std::array::from_fn(|i| limb(&state, at + 8 * i) & own[i])
    })
}

#[cfg(test)]
#[path = "../../verifier/tests/support/keccak_model.rs"]
mod keccak_model;

#[cfg(test)]
mod tests {
    use super::keccak_model::{Rng, input_sizes, output_sizes, state_bytes, words};
    use super::*;

    /// In every input layout, the model's words of a state give the state, and a bit set in any byte of a word past its
    /// own is refused at that word.
    #[test]
    fn the_reads_are_the_models() {
        let mut rng = Rng(0x1234_5678_9abc_def1);
        let state = std::array::from_fn(|_| rng.next());
        for layout in 0..KECCAK_INPUT_LAYOUTS.len() {
            let sizes = input_sizes(layout);
            let reads = words(&sizes, &state_bytes(&state)).try_into().unwrap();
            assert_eq!(keccak_input(layout, &reads), Ok(state), "input layout {layout}");
            for (c, size) in sizes.into_iter().enumerate() {
                for byte in size..24 {
                    let mut bad = reads;
                    bad[c][byte / 8] |= 1 << (8 * (byte % 8));
                    assert_eq!(
                        keccak_input(layout, &bad),
                        Err(c),
                        "input layout {layout} word {c} byte {byte}"
                    );
                }
            }
        }
    }

    #[test]
    fn the_writes_are_the_models() {
        let mut rng = Rng(0xfeed_f00d_dead_beef);
        let output = std::array::from_fn(|_| rng.next());
        for layout in 0..KECCAK_OUTPUT_LAYOUTS.len() {
            let written: Vec<Limbs> = keccak_writes(layout, &output).collect();
            assert_eq!(
                written,
                words(&output_sizes(layout), &state_bytes(&output)),
                "output layout {layout}"
            );
        }
    }
}

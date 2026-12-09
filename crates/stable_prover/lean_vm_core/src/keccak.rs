//! The `KECCAK` glue to the Keccak reduction ([`keccak_gkr`], Annex C), over the one commitment.
//!
//! The VM's `KECCAK` is Keccak-f\[1600\] of a state whose rate lanes nine message cells give in one of two layouts
//! ([`keccak_cell_lanes`]), the capacity zero, or of the previous row's output when the row continues it
//! (`continue_state`). The committed column `q_keccak` holds every step's input lanes and its state every
//! [`KECCAK_DEPTH`] rounds before the output, a slot per lane and a word per step; the output is not committed. The
//! `KECCAK` table commits no lane of its own: a claim on an input lane is a claim on its slot of `q_keccak`, and the
//! claims on the output lanes are the reduction's claim on the permutation's output ([`keccak_gkr::OutputClaim`]).
//! The reduction proves the rounds between, and its two claims on `q_keccak` join the one opening.

use keccak_gkr::{Openings, OutputClaim, Shape, Witness};
use primitives::field::{F64, F128};
use primitives::hash::STATE_LANES;
use primitives::transcript::ProverState;
use verifier::layout::{KECCAK_DEPTH, keccak_cell_lanes};

/// The reduction's shape at its fewest steps.
pub const MIN_SHAPE: Shape = shape(0);
/// `log2` of `q_keccak`'s slots a step: one per lane of each committed state, rounded up to a power of two.
pub const SLOT_LOG: usize = MIN_SHAPE.slot_log();
/// Slots a step's committed states occupy: the ones from here to `2^SLOT_LOG` carry the KECCAK table's own columns
/// (`cpu::keccak_value`).
pub const SLOTS: usize = MIN_SHAPE.slots();
/// The fewest steps the reduction is sized for, one of its blocks.
pub const MIN_STEPS: usize = MIN_SHAPE.n();
/// Cells one `KECCAK` row flushes: nine read, the token read, three written or, past what it writes, cancelled.
pub(crate) const ROW_CELLS: usize = verifier::layout::KECCAK_COUNTS;

const fn shape(n_steps: usize) -> Shape {
    Shape::new(n_steps, KECCAK_DEPTH)
}

/// `log2` of the steps the reduction proves for `n` executed ones.
pub(crate) fn n_steps_log(n: usize) -> usize {
    shape(n).n_log()
}

/// The lanes the nine message cells `cell(0..9)` hold in a layout, the capacity zero.
pub(crate) fn state_of_cells(odd: bool, cell: impl Fn(usize) -> F128) -> [u64; STATE_LANES] {
    // The layout a constant, the loop compiles to straight-line moves.
    fn read<const ODD: bool>(cell: impl Fn(usize) -> F128) -> [u64; STATE_LANES] {
        let mut s = [0; STATE_LANES];
        for (c, &(lo, hi)) in const { keccak_cell_lanes(ODD) }.iter().enumerate() {
            let w = cell(c);
            if let Some(l) = lo {
                s[l] = w.c0;
            }
            if let Some(h) = hi {
                s[h] = w.c1;
            }
        }
        s
    }
    if odd { read::<true>(cell) } else { read::<false>(cell) }
}

/// A `KeccakFree` entry's value as three words, bytes 0..8, 8..16 and 16..18, or `None` if the entry sets a bit past
/// the value's `bytes` bytes.
pub(crate) fn hinted_value([a, b]: [F128; 2], bytes: usize) -> Option<[u64; 3]> {
    let fits = |(i, &limb): (usize, &u64)| {
        let kept = bytes.saturating_sub(8 * i);
        kept >= 8 || limb >> (8 * kept) == 0
    };
    [a.c0, a.c1, b.c0, b.c1]
        .iter()
        .enumerate()
        .all(fits)
        .then_some([a.c0, a.c1, b.c0])
}

/// A continued row's input, from its message's lanes and the state `prev` it continues: the message added to the
/// state, a sponge block.
pub(crate) fn continue_state(lanes: &mut [u64; STATE_LANES], prev: &[u64; STATE_LANES]) {
    for (lane, prev) in lanes.iter_mut().zip(prev) {
        *lane ^= prev;
    }
}

/// The reduction's sizes. Its witness, every round's state of every step, is rebuilt from `q_keccak`'s input states
/// when it runs: held from the witness build instead, it would sit beside the bus's trees, at the prover's peak.
pub(crate) struct Reduction {
    shape: Shape,
    steps: usize,
}

impl Reduction {
    /// Rebuild the witness from `q_keccak`, the whole committed column, and run the reduction.
    pub(crate) fn prove(self, ps: &mut ProverState, q_keccak: &[F64], output: &OutputClaim) -> Openings {
        let witness =
            tracing::info_span!("Witness").in_scope(|| Witness::from_committed(self.shape, self.steps, q_keccak));
        witness.prove(ps, q_keccak, output)
    }
}

/// Write the committed states of the steps `inputs`, padded with all-zero steps, over `q_keccak`'s first [`SLOTS`]
/// slots, `states`: the spare slots past them are their columns' to fill.
pub(crate) fn place(inputs: &[[u64; STATE_LANES]], states: &mut [F64]) -> Reduction {
    let shape = shape(inputs.len());
    keccak_gkr::commit_states(shape, inputs, states);
    Reduction {
        shape,
        steps: inputs.len(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_instances(n: usize) -> Vec<[u64; STATE_LANES]> {
        (0..n as u64)
            .map(|i| std::array::from_fn(|l| 0x0101_0101_0101_0101u64.wrapping_mul(i + 1) ^ l as u64))
            .collect()
    }

    /// A padded message laid out in cells, block `k`'s nine cells from cell `17k / 2` in the layout of its parity,
    /// each block continuing the previous output, hashes to its Keccak-256.
    #[test]
    fn blocks_absorb_a_message() {
        use primitives::hash::{PAD_FIRST, PAD_LAST, RATE, permutations};
        for n in [0, 1, 64, 127, 135, 136, 137, 200, 271, 272, 300, 543, 1000] {
            let msg: Vec<u8> = (0..n).map(|i| (i * 7 + 3) as u8).collect();
            let blocks = permutations(n);
            let mut padded = msg.clone();
            padded.resize(blocks * RATE + 8, 0);
            padded[n] ^= PAD_FIRST;
            padded[blocks * RATE - 1] ^= PAD_LAST;
            let cells: Vec<F128> = padded
                .as_chunks::<16>()
                .0
                .iter()
                .map(|c| u128::from_le_bytes(*c).into())
                .collect();
            let mut state = [0; STATE_LANES];
            for k in 0..blocks {
                let mut lanes = state_of_cells(k % 2 == 1, |c| cells[17 * k / 2 + c]);
                continue_state(&mut lanes, &state);
                state = lanes;
                primitives::hash::keccak_f(&mut state);
            }
            let digest: Vec<u8> = state[..4].iter().flat_map(|w| w.to_le_bytes()).collect();
            assert_eq!(digest, primitives::hash::hash(&msg), "{n} bytes");
        }
    }

    /// The committed column holds every step's input lanes, a word per step. The output lanes
    /// have no slot.
    #[test]
    fn qkeccak_words_match_layout() {
        let instances = sample_instances(5);
        let n = 1usize << n_steps_log(instances.len());
        let mut q_keccak = vec![F64::ZERO; SLOTS * n];
        place(&instances, &mut q_keccak);
        for (j, input) in instances.iter().enumerate() {
            for i in 0..STATE_LANES {
                assert_eq!(q_keccak[i * n + j], F64(input[i]));
            }
        }
    }
}

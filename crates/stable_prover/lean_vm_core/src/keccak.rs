//! The `KECCAK` glue to the Keccak reduction ([`keccak_gkr`], Annex C), over the one commitment.
//!
//! The VM's `KECCAK` is Keccak-f\[1600\] of a state whose rate lanes nine message cells give in one of two layouts
//! and whose capacity lanes four more cells give ([`keccak_cell_lanes`]). The committed column `q_keccak` holds every
//! step's input lanes and its state every [`KECCAK_DEPTH`] rounds before the output, a slot per lane and a word per
//! step; the output is not committed. The `KECCAK` table commits no lane of its own: a claim on an input lane is a
//! claim on its slot of `q_keccak`, and the table's claims on its output and input words are the reduction's claims
//! on the permutation's output and on the committed block (`claims`). The reduction proves the rounds between, and
//! its claim on `q_keccak` joins the one opening.

use crate::cpu::{from_scalar, to_scalar};
use keccak_gkr::{Opening, OutputClaim, Shape, Witness};
use primitives::field::{F64, F128};
use primitives::hash::STATE_LANES;
use primitives::multilinear::eq_table;
use primitives::transcript::ProverState;
use verifier::keccak::{INPUT_WORDS, OUTPUT_WORDS, input_word_windows, output_weights};
use verifier::layout::{KECCAK_DEPTH, keccak_cell_lanes};
use verifier::{KECCAK_INPUT_BASE, KECCAK_WORD_BITS};

/// The reduction's shape at its fewest steps.
pub const MIN_SHAPE: Shape = shape(0);
/// `log2` of `q_keccak`'s slots a step: one per lane of each committed state, rounded up to a power of two.
pub const SLOT_LOG: usize = MIN_SHAPE.slot_log();
/// Slots a step's committed states occupy: the ones from here to `2^SLOT_LOG` carry the KECCAK table's own columns
/// (`cpu::keccak_value`).
pub const SLOTS: usize = MIN_SHAPE.slots();
/// The fewest steps the reduction is sized for, one of its blocks.
pub const MIN_STEPS: usize = MIN_SHAPE.n();
/// Cells one `KECCAK` row flushes: nine message cells, four capacity cells and the value slots' four read, then
/// thirteen written or, past what it writes, cancelled.
pub(crate) const ROW_CELLS: usize = verifier::layout::KECCAK_COUNTS;

const fn shape(n_steps: usize) -> Shape {
    Shape::new(n_steps, KECCAK_DEPTH)
}

/// `log2` of the steps the reduction proves for `n` executed ones.
pub(crate) fn n_steps_log(n: usize) -> usize {
    shape(n).n_log()
}

/// The lanes a state's thirteen cells `cell(0..13)` hold, its rate in a layout ([`keccak_cell_lanes`]).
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

/// Under `val` the lanes the message cells gave, `lanes`, take input bytes 40 to 76 from the value slots' four cells
/// `slots`: slot `x0` (cells 0, 1) bytes 40 to 58, slot `x1` (cells 2, 3) bytes 58 to 76, each at its bytes 0 to 18.
/// The message cells must hold zero there and each slot zero at its bytes 18 to 32; without `val` the slots must be
/// zero. `Err(k)` names the read, a message cell or `isa::STATE_CELLS + k` for slot cell `k`, holding bits its form
/// pins otherwise.
pub(crate) fn take_values(val: bool, lanes: &mut [u64; STATE_LANES], slots: [F128; 4]) -> Result<(), usize> {
    let slot = isa::STATE_CELLS;
    if !val {
        return match slots.iter().position(|&s| s != F128::ZERO) {
            Some(k) => Err(slot + k),
            None => Ok(()),
        };
    }
    // Lanes 5 to 8 and lane 9's low half, in even cells 2 to 4.
    let value_bytes = |l: usize| if l == 9 { u64::from(u32::MAX) } else { u64::MAX };
    if let Some(l) = (5..10).find(|&l| lanes[l] & value_bytes(l) != 0) {
        return Err(l / 2);
    }
    let [s0, s1, s2, s3] = slots;
    for (k, s) in [(1, s1), (3, s3)] {
        if s.c0 >> 16 != 0 || s.c1 != 0 {
            return Err(slot + k);
        }
    }
    lanes[5] = s0.c0;
    lanes[6] = s0.c1;
    lanes[7] = s1.c0 | s2.c0 << 16;
    lanes[8] = s2.c0 >> 48 | s2.c1 << 16;
    lanes[9] |= s2.c1 >> 48 | s3.c0 << 16;
    Ok(())
}

/// The `KECCAK` table's claims at its point `tau` on the output words and the input words as the reduction's claims
/// there (`verifier`'s `keccak_claims`): an `eq` table over [`KECCAK_WORD_BITS`] challenges batches the words, the
/// output's by bit, the input words' by slot and bit of the committed block. The prover sends nothing: both values
/// follow from the table's evaluations.
pub(crate) fn claims(ps: &mut ProverState, tau: &[F128]) -> OutputClaim {
    let weights = eq_table(&ps.sample_vec(KECCAK_WORD_BITS));
    let output: Vec<_> = weights[..OUTPUT_WORDS].iter().map(to_scalar).collect();
    OutputClaim {
        instance: tau.to_vec(),
        weights: output_weights(&output).into_iter().map(from_scalar).collect(),
        block_weights: block_weights(&weights[KECCAK_INPUT_BASE..][..INPUT_WORDS]),
    }
}

/// The committed block's weights, per slot and bit, of a claim combining the input words by `input_weights`: bit `z`
/// of a word weighs `x^z`.
fn block_weights(input_weights: &[F128]) -> Vec<F128> {
    let mut weights = vec![F128::ZERO; 64 << SLOT_LOG];
    for (v, &weight) in input_weights.iter().enumerate() {
        for win in input_word_windows(v) {
            for z in 0..win.len {
                weights[64 * win.slot + win.from + z] += weight * F128::new(1 << (win.to + z), 0);
            }
        }
    }
    weights
}

/// The reduction's sizes. Its witness, every round's state of every step, is rebuilt from `q_keccak`'s input states
/// when it runs: held from the witness build instead, it would sit beside the bus's trees, at the prover's peak.
pub(crate) struct Reduction {
    shape: Shape,
    steps: usize,
}

impl Reduction {
    /// Rebuild the witness from `q_keccak`, the whole committed column, and run the reduction.
    pub(crate) fn prove(self, ps: &mut ProverState, q_keccak: &[F64], output: &OutputClaim) -> Opening {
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
    /// each block added to the previous output, hashes to its Keccak-256.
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
                let block = |c: usize| if c < 9 { cells[17 * k / 2 + c] } else { F128::ZERO };
                let lanes = state_of_cells(k % 2 == 1, block);
                for (lane, block) in state.iter_mut().zip(lanes) {
                    *lane ^= block;
                }
                primitives::hash::keccak_f(&mut state);
            }
            let digest: Vec<u8> = state[..4].iter().flat_map(|w| w.to_le_bytes()).collect();
            assert_eq!(digest, primitives::hash::hash(&msg), "{n} bytes");
        }
    }

    /// The committed column holds every step's input lanes, a word per step. The output words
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

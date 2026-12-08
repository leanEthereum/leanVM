//! The `KECCAK` glue to the Keccak reduction ([`keccak_gkr`], Annex C), over the one commitment.
//!
//! The VM's `KECCAK` is Keccak-f\[1600\] of the 25 lanes thirteen cells hold, read and written each in one of two
//! layouts ([`keccak_cell_lanes`]). The committed column `q_keccak` holds every step's input lanes, a slot per lane
//! and a word per step; the output is not committed. The `KECCAK` table commits no lane of its own: a claim on an
//! input lane is a claim on its slot of `q_keccak`, and the claims on the output words are the reduction's claim on
//! the permutation's output ([`keccak_gkr::OutputClaim`]). The reduction proves the rounds between, and its claim on
//! `q_keccak` joins the one opening.

use keccak_gkr::{OutputClaim, Shape, Witness};
use primitives::field::{F64, F128};
use primitives::hash::STATE_LANES;
use primitives::transcript::ProverState;
use verifier::layout::keccak_cell_lanes;

pub use isa::STATE_CELLS;

/// The fewest steps the reduction is sized for, one of its blocks.
pub const MIN_STEPS: usize = Shape::new(0).n();
/// Cells one `KECCAK` row flushes: thirteen read, thirteen written or, past what it writes, cancelled.
pub(crate) const ROW_CELLS: usize = 2 * STATE_CELLS;

/// `log2` of the steps the reduction proves for `n` executed ones.
pub(crate) fn n_steps_log(n: usize) -> usize {
    Shape::new(n).n_log()
}

/// The 25 lanes the thirteen state cells `cell(0..13)` hold in a layout.
pub(crate) fn state_of_cells(odd: bool, cell: impl Fn(usize) -> F128) -> [u64; STATE_LANES] {
    // The layout a constant, the loop compiles to straight-line moves.
    fn read<const ODD: bool>(cell: impl Fn(usize) -> F128) -> [u64; STATE_LANES] {
        let mut s = [0; STATE_LANES];
        for c in 0..STATE_CELLS {
            let (lo, hi) = const { keccak_cell_lanes(ODD) }[c];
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

/// The thirteen state cells holding 25 lanes in a layout, a free limb zero.
pub(crate) fn cells_of_state(s: &[u64; STATE_LANES], odd: bool) -> [F128; STATE_CELLS] {
    let lanes = keccak_cell_lanes(odd);
    std::array::from_fn(|c| {
        let (lo, hi) = lanes[c];
        F128::new(lo.map_or(0, |l| s[l]), hi.map_or(0, |h| s[h]))
    })
}

/// The cells a `KECCAK` writes of its output `lanes`: the layout's, or a window's two (`isa::window_limbs`), zero
/// past them, or the even layout's with each value pair its window (`OutCells::Wide`).
pub(crate) fn written_cells(
    lanes: &[u64; STATE_LANES],
    out_odd: bool,
    out_cells: isa::OutCells,
) -> [F128; STATE_CELLS] {
    let Some(s) = out_cells.window() else {
        return cells_of_state(lanes, out_odd);
    };
    let (mut cells, values) = match out_cells {
        isa::OutCells::Wide(..) => (cells_of_state(lanes, false), verifier::keccak::VALUES),
        _ => ([F128::ZERO; STATE_CELLS], 1),
    };
    for (v, &c) in verifier::layout::VALUE_CELLS[..values].iter().enumerate() {
        let [a, b, d, e] = isa::window_limbs(s, v, lanes, out_cells.pad());
        [cells[c], cells[c + 1]] = [F128::new(a, b), F128::new(d, e)];
    }
    cells
}

/// What a `KECCAK` instruction writes, given the cells it reads.
#[cfg(test)]
pub(crate) fn permute_cells(cells: &[F128; STATE_CELLS], in_odd: bool, out_odd: bool) -> [F128; STATE_CELLS] {
    let mut s = state_of_cells(in_odd, |c| cells[c]);
    primitives::hash::keccak_f(&mut s);
    cells_of_state(&s, out_odd)
}

/// The reduction's sizes. Its witness, every round's state of every step, is rebuilt from `q_keccak`'s input states
/// when it runs: held from the witness build instead, it would sit beside the bus's trees, at the prover's peak.
pub(crate) struct Reduction {
    shape: Shape,
    steps: usize,
}

impl Reduction {
    /// Rebuild the witness from `q_keccak`, the whole committed column, and run the reduction. Returns the point of
    /// `q_keccak` its slices are opened at.
    pub(crate) fn prove(self, ps: &mut ProverState, q_keccak: &[F64], output: &OutputClaim) -> Vec<F128> {
        let witness =
            tracing::info_span!("Witness").in_scope(|| Witness::from_committed(self.shape, self.steps, q_keccak));
        witness.prove(ps, q_keccak, output)
    }
}

/// Write the steps `inputs`, padded with all-zero steps, over `q_keccak`'s first `STATE_LANES` slots, `committed`: the
/// spare slots past them are their columns' to fill.
pub(crate) fn place(inputs: &[[u64; STATE_LANES]], committed: &mut [F64]) -> Reduction {
    let shape = Shape::new(inputs.len());
    keccak_gkr::commit_inputs(shape, inputs, committed);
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

    /// Both layouts round-trip, and a padded message laid out in cells, block `k`'s nine cells
    /// from cell `17k / 2` XORed into the previous output, read and written in the layout of each
    /// block's parity, the last written even, hashes to its Keccak-256.
    #[test]
    fn layouts_absorb_a_message() {
        use primitives::hash::{PAD_FIRST, PAD_LAST, RATE, permutations};
        let s: [u64; STATE_LANES] = std::array::from_fn(|i| 0x1111 * (i as u64 + 1));
        for odd in [false, true] {
            let cells = cells_of_state(&s, odd);
            assert_eq!(state_of_cells(odd, |c| cells[c]), s);
        }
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
                .map(|c| {
                    let w = |k: usize| u64::from_le_bytes(c[8 * k..8 * k + 8].try_into().unwrap());
                    F128::new(w(0), w(1))
                })
                .collect();
            let mut state = [F128::ZERO; STATE_CELLS];
            for k in 0..blocks {
                for (j, cell) in state.iter_mut().take(9).enumerate() {
                    *cell += cells[17 * k / 2 + j];
                }
                state = permute_cells(&state, k % 2 == 1, k + 1 < blocks && k % 2 == 0);
            }
            let digest: Vec<u8> = [state[0].c0, state[0].c1, state[1].c0, state[1].c1]
                .iter()
                .flat_map(|w| w.to_le_bytes())
                .collect();
            assert_eq!(digest, primitives::hash::hash(&msg), "{n} bytes");
        }
    }

    /// The committed column holds every step's input lanes, a word per step. The output words
    /// have no slot.
    #[test]
    fn qkeccak_words_match_layout() {
        let instances = sample_instances(5);
        let n = 1usize << n_steps_log(instances.len());
        let mut q_keccak = vec![F64::ZERO; STATE_LANES * n];
        place(&instances, &mut q_keccak);
        for (j, input) in instances.iter().enumerate() {
            for i in 0..STATE_LANES {
                assert_eq!(q_keccak[i * n + j], F64(input[i]));
            }
        }
    }
}

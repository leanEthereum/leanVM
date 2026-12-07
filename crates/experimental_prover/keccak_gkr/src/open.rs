//! From the claim the layers leave to an opening of the commitment.
//!
//! The claim weighs every bit of the committed inputs. The commitment holds those bits as
//! lanes, 64 positions to a word, so an opening is the 64 partial evaluations along `z` at one
//! point of the word index, an instance then a slot. A short sumcheck over the instances of a
//! pack, then over the slot, gets there.

use pcs::stack_open::{RingSwitchClaim, RingSwitchOpen};
use primitives::bit_fold::{BLOCK as ROWS, BitFold};
use primitives::field::{F64, F128, F128Unreduced};
use primitives::hash::STATE_LANES;
use primitives::multilinear::{eq_table, interp, poly_eval};
use primitives::transcript::ProverState;
use verifier::keccak::LANE_BITS;

use crate::protocol::{Claim, dot};
use crate::witness::{BLOCK_WORDS, Shape, Witness, words};

/// The 64 slices of the committed stack at `point`: bit `z` of every word, as a multilinear.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Opening {
    pub point: Vec<F128>,
    pub slices: Vec<F128>,
}

impl Opening {
    /// The opening as the ring-switched claim on the committed inputs, placed at `offset` of the stack.
    pub fn into_pcs_claim(self, offset: usize) -> RingSwitchOpen {
        RingSwitchOpen {
            offset,
            claims: vec![RingSwitchClaim {
                suffix_point: self.point,
                s_hat_v: Some(self.slices),
            }],
        }
    }
}

/// Every position of the committed inputs, at a pack `point`, keeping the sixteen instances of a
/// pack apart: entry `(i + 16 * lane) * 64 + z`, zero on the spare slots.
///
/// The weight of a pack is a product over its index in a run of blocks and the run's own
/// index. The first factor is a fixed weight per bit of a run, so a run's bits meet it as one
/// [`BitFold`] row per position and instance, and only a run's sum is multiplied. Every bit of
/// the padding block is that of its first word, so the blocks it stands for weigh it together.
fn fold_packs(witness: &Witness, point: &[F128]) -> Vec<F128> {
    let shape = witness.shape;
    let written = witness.written();
    let padding = eq_table(&point[5..])[written..].iter().sum();
    let run_vars = (point.len() - 5).min(3);
    let (low, runs) = (eq_table(&point[..5 + run_vars]), eq_table(&point[5 + run_vars..]));
    // Bit `w` of byte `4 * block + p` of a row is pack `p + 4 * w` of the run's block. A run has
    // eight blocks but at small batches, and the bytes past it weigh nothing.
    let weights: Vec<F128> = (0..8 * 32)
        .map(|b| {
            let (block, p, w) = (b / 32, b / 8 % 4, b % 8);
            low.get(32 * block + 4 * w + p).copied().unwrap_or(F128::ZERO)
        })
        .collect();
    let fold = BitFold::new(&weights);
    // A task per four positions `j ..` of a lane, row `16 * dz + i` being instance `i` of a pack
    // at `j + dz`.
    let positions: Vec<[F128; ROWS]> = parallel::map_collect(16 * STATE_LANES, |task| {
        let lane = task / 16;
        let j = 64 * lane + 4 * (task % 16);
        let mut acc = [F128Unreduced::ZERO; ROWS];
        for (run, &scale) in runs.iter().enumerate().take(written.div_ceil(1 << run_vars)) {
            let mut cols = [[0u8; ROWS]; 32];
            for block in 0..(1 << run_vars).min(written - (run << run_vars)) {
                for dz in 0..4 {
                    let state = words(witness.layer(0, (run << run_vars) + block), j + dz);
                    // Byte `16 * p + i` gathers instance `i` of pack `p + 4 * w` at bit `w`.
                    let mut gathered = [0u8; 64];
                    primitives::bits::bit_transpose_64bytes(&le_bytes(state), &mut gathered);
                    for (p, gathered) in gathered.as_chunks::<16>().0.iter().enumerate() {
                        cols[4 * block + p][16 * dz..][..16].copy_from_slice(gathered);
                    }
                }
            }
            let mut sums = [F128::ZERO; ROWS];
            fold.fold_columns(&cols, &mut sums);
            for (acc, sum) in acc.iter_mut().zip(sums) {
                *acc ^= scale.mul_unreduced(sum);
            }
        }
        let pad: [bool; 4] = std::array::from_fn(|dz| {
            written < shape.n_blocks() && words(witness.layer(0, written), j + dz)[0] & 1 == 1
        });
        std::array::from_fn(|r| acc[r].reduce() + if pad[r / 16] { padding } else { F128::ZERO })
    });
    let mut out = vec![F128::ZERO; (16 * 64) << LANE_BITS];
    for (task, sums) in positions.iter().enumerate() {
        let (lane, z) = (task / 16, 4 * (task % 16));
        for (r, &sum) in sums.iter().enumerate() {
            out[(r % 16 + 16 * lane) * 64 + z + r / 16] = sum;
        }
    }
    out
}

/// Byte `b` of word `x` at `8 * x + b`.
fn le_bytes(words: &[u64; BLOCK_WORDS]) -> [u8; 64] {
    let mut bytes = [0u8; 64];
    for (bytes, word) in bytes.as_chunks_mut::<8>().0.iter_mut().zip(words) {
        *bytes = word.to_le_bytes();
    }
    bytes
}

/// The sum over rows of the two tables' dot product: its round values at `0` and infinity.
fn round_values(a: &[F128], b: &[F128], width: usize) -> (F128, F128) {
    let mut zero = F128::ZERO;
    let mut infinity = F128::ZERO;
    for (a, b) in a.chunks_exact(2 * width).zip(b.chunks_exact(2 * width)) {
        for j in 0..width {
            zero += a[j] * b[j];
            infinity += (a[j] + a[width + j]) * (b[j] + b[width + j]);
        }
    }
    (zero, infinity)
}

fn fold(table: &[F128], width: usize, challenge: F128) -> Vec<F128> {
    table
        .chunks_exact(2 * width)
        .flat_map(|pair| (0..width).map(move |j| interp(pair[j], pair[width + j], challenge)))
        .collect()
}

/// Bind the leading variable of `scale * sum of a * b` in every round, down to one row of `a`.
fn prove_rounds(
    ps: &mut ProverState,
    mut a: Vec<F128>,
    mut b: Vec<F128>,
    width: usize,
    scale: F128,
    value: &mut F128,
) -> (Vec<F128>, Vec<F128>, Vec<F128>) {
    let mut point = Vec::new();
    while a.len() > width {
        let (zero, infinity) = round_values(&a, &b, width);
        let (zero, infinity) = (scale * zero, scale * infinity);
        let coeffs = [zero, *value + infinity, infinity];
        ps.add_round_poly(&coeffs, false);
        let challenge = ps.sample();
        *value = poly_eval(&coeffs, challenge);
        point.push(challenge);
        a = fold(&a, width, challenge);
        b = fold(&b, width, challenge);
    }
    (a, b, point)
}

/// Instance variables of a [`spare_slices`] chunk.
const CHUNK_VARS: usize = 8;

/// The bit slices, at the instance point, of the committed slots the claim weighs nothing on:
/// the spare ones past the lanes, where other columns ride (§cpu). The reduction says
/// nothing about them, but the claim it leaves is on the whole committed block, so the slot
/// fold below has to carry their bits.
///
/// Slice `z` of slot `s` is `Σ_step eq(instance, step) · bit z of committed[s·n + step]`. The
/// `eq` table is the product of one on the low [`CHUNK_VARS`] instance variables and one on the
/// rest, so a chunk of steps is one [`BitFold`] by the low table, row `z` being the chunk's bits
/// `z` read off their transposed bytes, and only the chunk's 64 sums meet the high table.
fn spare_slices(shape: Shape, committed: &[F64], instance: &[F128]) -> Vec<[F128; 64]> {
    let (n, spare) = (shape.n(), (1 << LANE_BITS) - STATE_LANES);
    // An instance point has `Shape::n_log` variables, at least nine.
    let (low, high) = instance.split_at(CHUNK_VARS);
    let (fold, high) = (BitFold::new(&eq_table(low)), eq_table(high));
    let slots = &committed[STATE_LANES * n..];
    // A task per chunk and slot: at small batches there are few of either.
    let slices = parallel::fold_reduce(
        (n >> CHUNK_VARS) * spare,
        || vec![[F128Unreduced::ZERO; 64]; spare],
        |acc, task| {
            let (chunk, slot) = (task / spare, task % spare);
            let steps = &slots[slot * n + (chunk << CHUNK_VARS)..][..1 << CHUNK_VARS];
            // Column `g` gathers bit `z` of the eight steps `8 * g ..` at byte `z`.
            let mut cols = [[0u8; ROWS]; (1 << CHUNK_VARS) / 8];
            for (col, steps) in cols.iter_mut().zip(steps.as_chunks::<8>().0) {
                primitives::bits::bit_transpose_64bytes(&le_bytes(&steps.map(|step| step.0)), col);
            }
            let mut sums = [F128::ZERO; ROWS];
            fold.fold_columns(&cols, &mut sums);
            for (acc, sum) in acc[slot].iter_mut().zip(sums) {
                *acc ^= high[chunk].mul_unreduced(sum);
            }
        },
        |mut a, b| {
            for (a, b) in a.iter_mut().flatten().zip(b.iter().flatten()) {
                *a ^= *b;
            }
            a
        },
    );
    slices.iter().map(|slice| slice.map(F128Unreduced::reduce)).collect()
}

/// Open the claim on the inputs: the instances of a pack first, then the slot.
pub fn open_inputs(ps: &mut ProverState, witness: &Witness, committed: &[F64], claim: &Claim) -> Opening {
    let shape = witness.shape;
    let pack = &claim.point[..shape.pack_vars()];
    let folded = fold_packs(witness, pack);
    // The weight on each `(slot, z)`: the claim's position weights on the lanes, nothing on the spare slots.
    let mut weights = claim.weights.clone();
    weights.resize(64 << LANE_BITS, F128::ZERO);
    // Per instance of a pack, the weighted sum over lanes and positions.
    let per_instance: Vec<F128> = (0..16)
        .map(|i| {
            (0..STATE_LANES)
                .map(|lane| dot(&folded[(i + 16 * lane) * 64..][..64], &weights[lane * 64..][..64]))
                .sum()
        })
        .collect();
    let mut value = claim.value;
    let (_, mu, low) = prove_rounds(ps, per_instance, claim.mu.to_vec(), 1, F128::ONE, &mut value);
    // The slots of the stack at that instance: entry `(i + 16 * slot) * 64 + z` folds over `i`.
    let mut at_instance = vec![F128::ZERO; 64 << LANE_BITS];
    let low_eq = eq_table(&low);
    for (slot, out) in at_instance.as_chunks_mut::<64>().0.iter_mut().enumerate() {
        for i in 0..16 {
            for z in 0..64 {
                out[z] += low_eq[i] * folded[(i + 16 * slot) * 64 + z];
            }
        }
    }
    for (slot, slices) in spare_slices(shape, committed, &[&low, pack].concat())
        .into_iter()
        .enumerate()
    {
        at_instance[(STATE_LANES + slot) * 64..][..64].copy_from_slice(&slices);
    }
    let (slices, _, slot) = prove_rounds(ps, at_instance, weights, 64, mu[0], &mut value);
    ps.add_scalars(&slices);
    Opening {
        point: [&low, pack, &slot].concat(),
        slices,
    }
}

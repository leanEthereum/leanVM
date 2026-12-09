//! From the claims the layers leave to one opening of the commitment.
//!
//! A claim weighs every bit of the committed states it speaks of. The commitment holds those
//! bits as lanes, 64 positions to a word, so an opening is the 64 partial evaluations along `z`
//! at one point of the word index, a step then a slot. Three claims meet there: the inputs' the
//! layers leave, and at the caller's instance point the committed outputs' part of the first
//! claim and the caller's own claim on the block. Batched, one sumcheck over the step and then
//! the slot takes them to one point.
//!
//! The step sumcheck runs on each step's weighted sum of the block's bits ([`step_sums`]), the
//! slot sumcheck on the slices at the step point ([`slot_slices`]).

use pcs::stack_open::{RingSwitchClaim, RingSwitchOpen};
use primitives::bit_fold::{BLOCK as ROWS, BitFold};
use primitives::field::{F64, F128, F128Unreduced};
use primitives::hash::STATE_LANES;
use primitives::multilinear::{eq_table, interp};
use primitives::transcript::ProverState;
use verifier::keccak::BITS;

use crate::protocol::Claim;
use crate::witness::{BLOCK_WORDS, Shape};

/// The 64 slices of the committed block at `point`, sent: bit `z` of every word, as a multilinear.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Opening {
    pub point: Vec<F128>,
    pub slices: Vec<F128>,
}

impl Opening {
    /// The opening as a ring-switched claim on the committed block, placed at `offset` of the stack.
    pub fn into_pcs_claims(self, offset: usize) -> RingSwitchOpen {
        RingSwitchOpen {
            offset,
            claims: vec![RingSwitchClaim {
                suffix_point: self.point,
                s_hat_v: Some(self.slices),
            }],
        }
    }
}

/// The weight a claim puts on each `(slot, z)`: its position weights, on the slots of the states
/// it speaks of, scaled by the segment. `first` is the state segment 0 claims, and only the first
/// `count` segments' states are committed.
pub fn slot_weights(shape: Shape, claim: &Claim, first: usize, count: usize) -> Vec<F128> {
    let segments = eq_table(&claim.point[shape.pack_vars()..]);
    let mut out = vec![F128::ZERO; 64 << shape.slot_log()];
    for segment in 0..count {
        let base = 64 * STATE_LANES * (first + segment);
        for j in 0..BITS {
            out[base + j] = segments[segment] * claim.weights[j];
        }
    }
    out
}

/// Steps a [`step_sums`] task sums: a fold's tables serve all of them in turn, and their sums stay in the L1 cache.
const STEP_CHUNK: usize = 512;

/// Weighted slots a [`step_sums`] fold reads at once, a row of each step's words in them: the fold's last stage runs
/// once for all of them.
const GROUP: usize = 8;

/// Row `q` of a block's [`byte_columns`] is step `STEP[q]` of the block.
const STEP: [usize; ROWS] = {
    let mut step = [0; ROWS];
    let mut q = 0;
    while q < ROWS {
        step[q] = 4 * (q % 16) + 2 * (q / 16 % 2) + q / 32;
        q += 1;
    }
    step
};

/// The 64 words of a slot's block of steps as byte columns: `cols[b]` holds byte `b` of every word, step `STEP[q]` at
/// `q`. One in-lane byte transpose of sixteen registers of four words.
#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
#[target_feature(enable = "avx2")]
fn byte_columns(words: &[F64], cols: &mut [[u8; ROWS]; 8]) {
    use core::arch::x86_64::__m256i;
    // Register `i` lane `l` holds words `4 i + 2 l` and `4 i + 2 l + 1`, so after the transpose register `8 h + b`
    // holds byte `b` of word `4 p + 2 l + h` at byte `16 l + p`.
    let mut regs: [__m256i; 16] = std::array::from_fn(|i| primitives::load_at(words, 4 * i));
    primitives::bits::transpose_bytes16x16_per_lane256(&mut regs);
    for (b, col) in cols.iter_mut().enumerate() {
        primitives::store_at(col, 0, regs[b]);
        primitives::store_at(col, 32, regs[8 + b]);
    }
}

/// The 64 words of a slot's block of steps as byte columns: `cols[b]` holds byte `b` of every word, step `STEP[q]` at
/// `q`.
#[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
fn byte_columns(words: &[F64], cols: &mut [[u8; ROWS]; 8]) {
    for (b, col) in cols.iter_mut().enumerate() {
        for (byte, &step) in col.iter_mut().zip(&STEP) {
            *byte = (words[step].0 >> (8 * b)) as u8;
        }
    }
}

/// The fold of the slots `slots`, `CHUNKS / 8` of them, over the 64 steps from `start`: entry `q` is step `STEP[q]`.
fn fold_group<const CHUNKS: usize>(
    fold: &BitFold,
    committed: &[F64],
    n: usize,
    slots: &[usize],
    start: usize,
    out: &mut [F128; ROWS],
) {
    let mut cols = [[0u8; ROWS]; CHUNKS];
    for (cols, &slot) in cols.as_chunks_mut::<8>().0.iter_mut().zip(slots) {
        let words = &committed[slot * n + start..][..ROWS];
        #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
        // SAFETY: AVX2 is enabled at compile time.
        unsafe {
            byte_columns(words, cols);
        }
        #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
        byte_columns(words, cols);
    }
    fold.fold_columns(&cols, out);
}

/// Each step's sums of the committed block's bits, one under each of `weights`, which weighs bit `z` of slot `s` at
/// `64 s + z`. The weighted slots of a table fold in groups, a row per step of their words, and the others are
/// skipped.
fn step_sums<const K: usize>(shape: Shape, committed: &[F64], weights: [&[F128]; K]) -> Vec<[F128; K]> {
    let n = shape.n();
    // A table's weighted slots, [`GROUP`] at a time, then in groups of the powers of two below.
    let mut groups: Vec<(usize, &[usize])> = Vec::new();
    let slots: [Vec<usize>; K] = weights.map(|weights| {
        (0..weights.len() / 64)
            .filter(|&slot| weights[64 * slot..][..64].iter().any(|&w| w != F128::ZERO))
            .collect()
    });
    for (k, slots) in slots.iter().enumerate() {
        let mut rest = &slots[..];
        while !rest.is_empty() {
            let (group, tail) = rest.split_at(GROUP.min(1 << rest.len().ilog2()));
            groups.push((k, group));
            rest = tail;
        }
    }
    let folds = parallel::map_collect(groups.len(), |i| {
        let (k, slots) = groups[i];
        let row: Vec<F128> = slots
            .iter()
            .flat_map(|&slot| &weights[k][64 * slot..][..64])
            .copied()
            .collect();
        BitFold::new(&row)
    });
    let mut out = vec![[F128::ZERO; K]; n];
    parallel::chunks_mut(&mut out, STEP_CHUNK.min(n), |chunk, sums| {
        let mut folded = [F128::ZERO; ROWS];
        for (&(k, slots), fold) in groups.iter().zip(&folds) {
            for (block, sums) in sums.as_chunks_mut::<ROWS>().0.iter_mut().enumerate() {
                let start = chunk * STEP_CHUNK + block * ROWS;
                match slots.len() {
                    1 => fold_group::<8>(fold, committed, n, slots, start, &mut folded),
                    2 => fold_group::<16>(fold, committed, n, slots, start, &mut folded),
                    4 => fold_group::<32>(fold, committed, n, slots, start, &mut folded),
                    _ => fold_group::<{ 8 * GROUP }>(fold, committed, n, slots, start, &mut folded),
                }
                for (&step, &sum) in STEP.iter().zip(&folded) {
                    sums[step][k] += sum;
                }
            }
        }
    });
    out
}

/// The two claims at the instance point, per step: the committed outputs' part of the first claim and the caller's
/// claim on the block, each with its weights on the block's bits.
pub struct AtInstance {
    sums: Vec<[F128; 2]>,
    committed_weights: Vec<F128>,
    block_weights: Vec<F128>,
}

impl AtInstance {
    pub fn new(shape: Shape, committed: &[F64], first: &Claim, block_weights: &[F128]) -> Self {
        let committed_weights = slot_weights(shape, first, 1, shape.segments() - 1);
        let sums = tracing::info_span!("Step sums")
            .in_scope(|| step_sums(shape, committed, [&committed_weights, block_weights]));
        Self {
            sums,
            committed_weights,
            block_weights: block_weights.to_vec(),
        }
    }

    /// The committed outputs' part of the first claim: its step sums at the instance, whose `eq` table is `eq`.
    pub fn value(&self, eq: &[F128]) -> F128 {
        let n = self.sums.len();
        let chunk = STEP_CHUNK.min(n);
        parallel::fold_reduce(
            n / chunk,
            || F128Unreduced::ZERO,
            |acc, c| {
                for t in c * chunk..(c + 1) * chunk {
                    *acc ^= eq[t].mul_unreduced(self.sums[t][0]);
                }
            },
            |a, b| a ^ b,
        )
        .reduce()
    }
}

/// Open the claim on the inputs, `claim`, with the two at the instance point, whose `eq` table is `eq`: batched by the
/// powers of `gamma`, a sumcheck over the step, then over the slot of the slices there.
pub fn open(
    ps: &mut ProverState,
    shape: Shape,
    committed: &[F64],
    claim: &Claim,
    eq: Vec<F128>,
    at_instance: AtInstance,
) -> Opening {
    ps.grind(fiat_shamir::grinding_bits(2));
    let gamma = ps.sample();
    let inputs = slot_weights(shape, claim, 0, shape.segments());
    let input_sums = tracing::info_span!("Step sums").in_scope(|| step_sums(shape, committed, [&inputs]));
    let AtInstance {
        sums,
        committed_weights,
        block_weights,
    } = at_instance;
    // Rows of two per step: the inputs' step weight and the instance's, against each one's sum.
    let pack = eq_table(&claim.point[..shape.pack_vars()]);
    let row = |t: usize| {
        [
            claim.mu[t % 16] * pack[t / 16],
            eq[t],
            input_sums[t][0],
            gamma * (sums[t][0] + gamma * sums[t][1]),
        ]
    };
    let (at_step, step) = tracing::info_span!("Step sumcheck").in_scope(|| step_sumcheck(ps, shape.n(), row));
    drop((eq, pack, input_sums, sums));
    let slices = tracing::info_span!("Slot slices").in_scope(|| slot_slices(shape, committed, &step));
    let weights = (0..inputs.len())
        .map(|k| at_step[0] * inputs[k] + at_step[1] * gamma * (committed_weights[k] + gamma * block_weights[k]))
        .collect();
    let (slices, slot) = slot_sumcheck(ps, slices, weights);
    ps.add_scalars(&slices);
    Opening {
        point: [step, slot].concat(),
        slices,
    }
}

/// Rows a [`rows_and_sums`] task writes, an even count.
const ROW_CHUNK: usize = 1024;

/// The sumcheck over the step of the `n` rows `[a_0, a_1, b_0, b_1]` that `row` gives, binding `sum a_0 b_0 + a_1 b_1`
/// from the low variable up. Returns the `a` of the one row left and the point.
fn step_sumcheck(ps: &mut ProverState, n: usize, row: impl Fn(usize) -> [F128; 4] + Sync) -> ([F128; 2], Vec<F128>) {
    let mut point = Vec::with_capacity(n.ilog2() as usize);
    let (mut rows, mut sums) = rows_and_sums(n, row);
    while rows.len() > 1 {
        // The linear coefficient follows from the claim and is not sent.
        ps.add_round_poly(&[sums.0, F128::ZERO, sums.1], false);
        let c = ps.sample();
        point.push(c);
        let pairs = rows;
        (rows, sums) = rows_and_sums(pairs.len() / 2, |j| {
            std::array::from_fn(|k| interp(pairs[2 * j][k], pairs[2 * j + 1][k], c))
        });
    }
    ([rows[0][0], rows[0][1]], point)
}

/// The `n` rows `row` gives, and the next round's values at 0 and infinity over their pairs.
fn rows_and_sums(n: usize, row: impl Fn(usize) -> [F128; 4] + Sync) -> (Vec<[F128; 4]>, (F128, F128)) {
    let mut rows = primitives::uninit_vec(n);
    let (zero, infinity) = parallel::map_reduce_chunks_mut(
        [&mut rows[..]],
        [ROW_CHUNK],
        || (),
        || (F128Unreduced::ZERO, F128Unreduced::ZERO),
        |(), (zero, infinity), chunk, [out]| {
            let first = chunk * ROW_CHUNK;
            let (pairs, last) = out.as_chunks_mut::<2>();
            for (p, pair) in pairs.iter_mut().enumerate() {
                let (a, b) = (row(first + 2 * p), row(first + 2 * p + 1));
                pair[0].write(a);
                pair[1].write(b);
                let d: [F128; 4] = std::array::from_fn(|k| a[k] + b[k]);
                *zero ^= a[0].mul_unreduced(a[2]) ^ a[1].mul_unreduced(a[3]);
                *infinity ^= d[0].mul_unreduced(d[2]) ^ d[1].mul_unreduced(d[3]);
            }
            // A single row is the last fold's.
            for (slot, t) in last.iter_mut().zip(first + 2 * pairs.len()..) {
                slot.write(row(t));
            }
        },
        |x, y| (x.0 ^ y.0, x.1 ^ y.1),
    );
    // SAFETY: the tasks write every row.
    (
        unsafe { primitives::assume_init_vec(rows) },
        (zero.reduce(), infinity.reduce()),
    )
}

/// The sumcheck over the slot of `sum a b`, `a` and `b` of 64 entries a slot: binds the slot's variables from the low
/// one up. Returns the 64 entries of `a` left and the point.
fn slot_sumcheck(ps: &mut ProverState, mut a: Vec<F128>, mut b: Vec<F128>) -> (Vec<F128>, Vec<F128>) {
    const WIDTH: usize = 64;
    let fold = |table: &[F128], c: F128| -> Vec<F128> {
        table
            .as_chunks::<{ 2 * WIDTH }>()
            .0
            .iter()
            .flat_map(|pair| (0..WIDTH).map(move |z| interp(pair[z], pair[WIDTH + z], c)))
            .collect()
    };
    let mut point = Vec::new();
    while a.len() > WIDTH {
        let (mut zero, mut infinity) = (F128Unreduced::ZERO, F128Unreduced::ZERO);
        for (a, b) in a
            .as_chunks::<{ 2 * WIDTH }>()
            .0
            .iter()
            .zip(b.as_chunks::<{ 2 * WIDTH }>().0)
        {
            for z in 0..WIDTH {
                zero ^= a[z].mul_unreduced(b[z]);
                infinity ^= (a[z] + a[WIDTH + z]).mul_unreduced(b[z] + b[WIDTH + z]);
            }
        }
        ps.add_round_poly(&[zero.reduce(), F128::ZERO, infinity.reduce()], false);
        let c = ps.sample();
        point.push(c);
        a = fold(&a, c);
        b = fold(&b, c);
    }
    (a, point)
}

/// Step variables of a [`slot_slices`] chunk.
const CHUNK_VARS: usize = 8;

/// Every slot of the committed block as its 64 bit slices at a step point: entry `64 * slot + z` is
/// `sum_step eq(point, step) bit z of committed[slot n + step]`. An opening is of the whole block, so the slots no
/// claim weighs are evaluated too: the spare ones past [`Shape::slots`] carry other columns (§cpu), and the fold that
/// follows must see them.
///
/// The `eq` table is the product of one on the low [`CHUNK_VARS`] step variables and one on the rest, so a chunk of
/// steps is one [`BitFold`] by the low table, row `z` being the chunk's bits `z` read off their transposed bytes, and
/// only the chunk's 64 sums meet the high table.
pub fn slot_slices(shape: Shape, committed: &[F64], point: &[F128]) -> Vec<F128> {
    let (n, slots) = (shape.n(), 1 << shape.slot_log());
    // A step point has `Shape::n_log` variables, at least nine.
    let (low, high) = point.split_at(CHUNK_VARS);
    let (fold, high) = (BitFold::new(&eq_table(low)), eq_table(high));
    // A task per chunk and slot: at small batches there are few chunks.
    let slices = parallel::fold_reduce(
        (n >> CHUNK_VARS) * slots,
        || vec![[F128Unreduced::ZERO; 64]; slots],
        |acc, task| {
            let (chunk, slot) = (task / slots, task % slots);
            let steps = &committed[slot * n + (chunk << CHUNK_VARS)..][..1 << CHUNK_VARS];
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
    slices.iter().flatten().map(|&slice| slice.reduce()).collect()
}

/// Byte `b` of word `x` at `8 * x + b`.
fn le_bytes(words: &[u64; BLOCK_WORDS]) -> [u8; 64] {
    let mut bytes = [0u8; 64];
    for (bytes, word) in bytes.as_chunks_mut::<8>().0.iter_mut().zip(words) {
        *bytes = word.to_le_bytes();
    }
    bytes
}

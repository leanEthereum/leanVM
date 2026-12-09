//! Keccak, by GKR over its rounds: a claim on the permutation's output, `depth` layers down to openings of the
//! committed states.
//!
//! The claim on the output weighs its words ([`output_words`]): the 25 lanes, then the piece of its bytes 16 and 17 that
//! `KECCAK`'s truncated output writes.
//!
//! A claim is a weighted sum of the bits of one state per segment: the weight of bit `j` of instance `i` of pack `y`
//! in segment `m` is `eq(point, (y, m)) * weights[j] * mu[i]`. A pack is sixteen consecutive steps.

use std::ops::{Add, AddAssign};

use crate::field::{E, K};
use crate::hash::{KECCAK_PI, KECCAK_RC, KECCAK_RHO, ROUNDS, STATE_LANES};
use crate::layout::{K_BITS, KECCAK_FILL1_COL, KECCAK_FLAG_COL, KECCAK_FLAGS, QKECCAK_SLOTS};
use crate::multilinear::{dot, eq_kernel, log2_ceil, multilinear_eval, poly_eval};
use crate::transcript::{Transcript, grinding_bits, sumcheck};
use crate::{VerifierError, require};

const PACK_BITS: usize = 4;
pub const PACK: usize = 1 << PACK_BITS;
pub const EMBED_BITS: usize = 24;
pub const PRODUCT_BITS: usize = 2 * EMBED_BITS - 1;
/// The state's bit positions: `j = z + 64 * (x + 5 * y)` is bit `z` of lane `x + 5 * y`.
pub const BITS: usize = 64 * STATE_LANES;
/// The variables of the cube a bit position embeds in, `z` low, then the lane.
pub const LOCAL_BITS: usize = 11;
/// The lane holding the output's bytes 16 and 17, the piece of `KECCAK`'s truncated output: its low 16 bits.
pub const PIECE_LANE: usize = 2;
/// The variables of an output word's index, and of an input word's.
pub const WORD_BITS: usize = 6;

/// A word's run of bits: `len` bits of `slot` (a lane, or a committed slot of q_keccak) from bit `from`, placed at bit
/// `to` of the word.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Window {
    pub slot: usize,
    pub from: usize,
    pub len: usize,
    pub to: usize,
}

const fn window(slot: usize, from: usize, len: usize, to: usize) -> Window {
    Window { slot, from, len, to }
}

/// The value's windows, its bytes `[s, s + 8)` placed at the same bytes of a word, a byte outside `0..18` zero: the
/// value is the output's first 18 bytes, lanes 0 and 1 then the piece.
const fn value_windows(s: isize) -> [Option<Window>; 2] {
    let (lo, hi) = (8 * s, 8 * s + 64);
    let mut out = [None; 2];
    let mut k = 0;
    // The value's bit ranges: [0, 128) in lanes 0 and 1, [128, 144) in lane 2.
    let ranges: [(isize, isize, usize, usize); 3] = [(0, 64, 0, 0), (64, 128, 1, 0), (128, 144, 2, 0)];
    let mut r = 0;
    while r < 3 {
        let (a, b, lane, base) = ranges[r];
        let (x, y) = (if a > lo { a } else { lo }, if b < hi { b } else { hi });
        if x < y {
            out[k] = Some(window(
                lane,
                (x - a) as usize + base,
                (y - x) as usize,
                (x - lo) as usize,
            ));
            k += 1;
        }
        r += 1;
    }
    out
}

/// The output words' value windows past the piece, by their byte offset `s`.
pub const WINDOW_OFFSETS: [isize; 9] = [-6, -4, -2, 2, 4, 6, 10, 12, 14];
/// The words a claim on the output weighs: its 25 lanes, the piece (its bytes 16 and 17), then the value windows.
pub const OUTPUT_WORDS: usize = STATE_LANES + 1 + WINDOW_OFFSETS.len();
const _: () = assert!(OUTPUT_WORDS <= 1 << WORD_BITS);
/// The output word of value window `s` (`W_s`): `W_0` is lane 0, `W_8` lane 1, `W_16` the piece.
pub const fn window_word(s: isize) -> usize {
    match s {
        0 => 0,
        8 => 1,
        16 => STATE_LANES,
        _ => {
            let mut k = 0;
            while WINDOW_OFFSETS[k] != s {
                k += 1;
            }
            STATE_LANES + 1 + k
        }
    }
}

/// `N` words as runs of at most `M` windows each: word `w`'s are `windows[w][..len[w]]`.
struct WordWindows<const N: usize, const M: usize> {
    windows: [[Window; M]; N],
    len: [usize; N],
}

impl<const N: usize, const M: usize> WordWindows<N, M> {
    const fn new() -> Self {
        Self {
            windows: [[window(0, 0, 0, 0); M]; N],
            len: [0; N],
        }
    }

    const fn push(&mut self, w: usize, win: Window) {
        self.windows[w][self.len[w]] = win;
        self.len[w] += 1;
    }

    fn get(&self, w: usize) -> &[Window] {
        &self.windows[w][..self.len[w]]
    }
}

static OUTPUT_WINDOWS: WordWindows<OUTPUT_WORDS, 2> = {
    let mut t = WordWindows::new();
    let mut w = 0;
    while w < OUTPUT_WORDS {
        if w < STATE_LANES {
            t.push(w, window(w, 0, 64, 0));
        } else if w == STATE_LANES {
            t.push(w, window(PIECE_LANE, 0, 16, 0));
        } else {
            let wins = value_windows(WINDOW_OFFSETS[w - STATE_LANES - 1]);
            let mut k = 0;
            while k < wins.len() {
                if let Some(win) = wins[k] {
                    t.push(w, win);
                }
                k += 1;
            }
        }
        w += 1;
    }
    t
};

/// Output word `w`'s windows over the output's lanes.
pub fn output_word_windows(w: usize) -> &'static [Window] {
    OUTPUT_WINDOWS.get(w)
}

/// The value of a word of windows over `slots`.
pub fn word_of<'a>(windows: impl IntoIterator<Item = &'a Window>, slots: impl Fn(usize) -> u64) -> u64 {
    windows.into_iter().fold(0, |acc, w| {
        let bits = slots(w.slot) >> w.from;
        let bits = if w.len < 64 { bits & ((1 << w.len) - 1) } else { bits };
        acc ^ bits << w.to
    })
}

/// A step's output words, as field words.
pub fn output_words(output: &[u64; STATE_LANES]) -> [u64; OUTPUT_WORDS] {
    std::array::from_fn(|w| word_of(output_word_windows(w), |l| output[l]))
}

/// A value's window `W_s`, its bytes `[s, s + 8)` at the same bytes of a word, bytes outside `0..18` zero, from the
/// value's words: bytes 0..8, 8..16, then 16..18.
pub fn value_window(value: &[u64; 3], s: isize) -> u64 {
    word_of(value_windows(s).iter().flatten(), |l| value[l])
}

/// A state's piece, its bytes 16 and 17, from its lane [`PIECE_LANE`]: that lane's low 16 bits.
pub fn piece(lane: u64) -> u64 {
    lane & 0xFFFF
}

/// The previous row's words the KECCAK table reads: its 25 lanes, the piece, `W_-2`, `W_6`, `W_14`, by output word.
pub const PREV_WORDS: [usize; STATE_LANES + 4] = {
    let mut words = [0; STATE_LANES + 4];
    let mut l = 0;
    while l < STATE_LANES {
        words[l] = l;
        l += 1;
    }
    words[STATE_LANES] = STATE_LANES;
    words[STATE_LANES + 1] = window_word(-2);
    words[STATE_LANES + 2] = window_word(6);
    words[STATE_LANES + 3] = window_word(14);
    words
};

/// The index in [`PREV_WORDS`] of output word `w`.
pub const fn prev_word(w: usize) -> usize {
    let mut p = 0;
    while PREV_WORDS[p] != w {
        p += 1;
    }
    p
}

/// q_keccak's slot holding the KECCAK flag word `F`, and the one holding the fill limb `fill1`: the spare slots carry
/// the table's head columns in order.
pub const FLAG_SLOT: usize = QKECCAK_SLOTS + KECCAK_FLAG_COL;
pub const FILL_SLOT: usize = QKECCAK_SLOTS + KECCAK_FILL1_COL;
/// The flags, each a bit of `F`.
pub const N_FLAGS: usize = KECCAK_FLAGS;
/// The input words: the flags, then `lo16(in_2)`, `lo16(in_7)`, `lo32(in_9)`, `Usw(in_3)`, `Vsw(in_4)`, `lo16`, `lo32`
/// and `lo48` of `fill1`, then bits 16..48 of `in_7`. `Usw` and `Vsw` are the lane read big endian (its bytes reversed):
/// an address lane's two fields as integers, the first in the high half.
pub const INPUT_WORDS: usize = N_FLAGS + 9;
const _: () = assert!(INPUT_WORDS <= 1 << WORD_BITS);
pub const IW_LO16_2: usize = N_FLAGS;
pub const IW_LO16_7: usize = N_FLAGS + 1;
pub const IW_LO32_9: usize = N_FLAGS + 2;
pub const IW_USW_3: usize = N_FLAGS + 3;
pub const IW_VSW_4: usize = N_FLAGS + 4;
/// `lo_(2b)(fill1)` for `b = 1, 2, 3`.
pub const IW_FILL_LO: usize = N_FLAGS + 5;
/// Bits 16..48 of `in_7`, in place: an encoding's counter.
pub const IW_MID_7: usize = N_FLAGS + 8;

static INPUT_WINDOWS: WordWindows<INPUT_WORDS, 8> = {
    let mut t = WordWindows::new();
    let mut v = 0;
    while v < INPUT_WORDS {
        match v {
            _ if v < N_FLAGS => t.push(v, window(FLAG_SLOT, v, 1, 0)),
            IW_LO16_2 => t.push(v, window(2, 0, 16, 0)),
            IW_LO16_7 => t.push(v, window(7, 0, 16, 0)),
            IW_LO32_9 => t.push(v, window(9, 0, 32, 0)),
            // The lane read big endian: its bytes reversed.
            IW_USW_3 | IW_VSW_4 => {
                let slot = if v == IW_USW_3 { 3 } else { 4 };
                let mut k = 0;
                while k < 8 {
                    t.push(v, window(slot, 8 * k, 8, 8 * (7 - k)));
                    k += 1;
                }
            }
            IW_MID_7 => t.push(v, window(7, 16, 32, 16)),
            _ => t.push(v, window(FILL_SLOT, 0, 16 * (v - IW_FILL_LO + 1), 0)),
        }
        v += 1;
    }
    t
};

/// Input word `v`'s windows over q_keccak's slots.
pub fn input_word_windows(v: usize) -> &'static [Window] {
    INPUT_WINDOWS.get(v)
}

/// A row's input words, from its input lanes, its flag word and `fill1`.
pub fn input_words(lanes: &[u64; STATE_LANES], flags: u64, fill1: u64) -> [u64; INPUT_WORDS] {
    let slot = |s: usize| match s {
        FLAG_SLOT => flags,
        FILL_SLOT => fill1,
        _ => lanes[s],
    };
    std::array::from_fn(|v| word_of(input_word_windows(v), slot))
}

/// Sixteen bits embed in a binary polynomial of degree at most 23, and a product of two embeddings projects to the
/// AND of what they embed: each unit vector's embedding, and per bit of the projection the product coefficients it is
/// the parity of.
pub const RMFE_EMBED: [u32; PACK] = [
    0x40c50b, 0x7f79f2, 0x4b4e0a, 0x72740c, 0x5357da, 0x1d1c9e, 0x04be6e, 0x785246, 0x097cdc, 0x109e7e, 0x1f1454,
    0x213cfc, 0x4cfcc8, 0x775770, 0x187386, 0x818a16,
];
pub const RMFE_PROJECT: [u64; PACK] = [
    0x1,
    0x7fffffffffff,
    0x274e9d3a74e9,
    0x1d3a74e9d3a7,
    0x65cb972e5cb9,
    0x5cb972e5cb97,
    0x6690aec7cd21,
    0x5d8f9a42bb1f,
    0x73485763e690,
    0x3750967c6ea1,
    0x12cf8dd4259f,
    0x1ba84b3e3750,
    0x0ad0c9f715a1,
    0x064fb8ad0c9f,
    0x456864fb8ad0,
    0x400000000000,
];

/// A batch: `2^log_steps` permutations, a state committed every `depth` rounds.
#[derive(Clone, Copy, Debug)]
pub struct KeccakShape {
    pub log_steps: usize,
    pub depth: usize,
}

impl KeccakShape {
    pub fn segments(&self) -> usize {
        ROUNDS / self.depth
    }

    fn pack_bits(&self) -> usize {
        self.log_steps - PACK_BITS
    }

    /// The slot index of q_keccak: lane `l` of the state segment `m` starts from is slot `25 m + l`.
    pub fn slot_bits(&self) -> usize {
        log2_ceil((STATE_LANES * self.segments()) as u64)
    }
}

struct Claim {
    value: E,
    mu: Vec<E>,      // the weight of each instance of a pack
    point: Vec<E>,   // a pack index, then a segment index
    weights: Vec<E>, // the weight of each bit position
}

/// The position `k` columns along from `j`, in the same row and slice.
#[inline]
pub fn along(j: usize, k: usize) -> usize {
    let (lane, z) = (j / 64, j % 64);
    64 * ((lane % 5 + k) % 5 + 5 * (lane / 5)) + z
}

/// The transpose of theta, rho, pi on weight vectors: `<w, L(a)> = <L^T(w), a>`.
pub fn linear_transpose<T: Copy + Default + Add<Output = T> + AddAssign>(w: &[T]) -> Vec<T> {
    assert_eq!(w.len(), BITS);
    let mut g = [T::default(); BITS]; // the weight each position of theta's output carries
    for lane in 0..STATE_LANES {
        for z in 0..64 {
            g[64 * lane + z] = w[64 * KECCAK_PI[lane] + (z + KECCAK_RHO[lane] as usize) % 64];
        }
    }
    let mut columns = [T::default(); 5 * 64];
    for (j, &weight) in g.iter().enumerate() {
        columns[64 * (j / 64 % 5) + j % 64] += weight;
    }
    (0..BITS)
        .map(|j| {
            let (x, z) = (j / 64 % 5, j % 64);
            g[j] + columns[64 * ((x + 1) % 5) + z] + columns[64 * ((x + 4) % 5) + (z + 1) % 64]
        })
        .collect()
}

/// The instance weights of a claim made at the polynomial point `s`: each unit vector's embedding at `s`.
fn instance_weights(s: E) -> Vec<E> {
    let mut powers = [E::ONE; EMBED_BITS];
    for b in 1..EMBED_BITS {
        powers[b] = powers[b - 1] * s;
    }
    RMFE_EMBED
        .iter()
        .map(|&e| (0..EMBED_BITS).filter(|b| e >> b & 1 == 1).map(|b| powers[b]).sum())
        .collect()
}

/// A claim on the states `step` layers below the committed outputs becomes one on the states a layer further down.
fn verify_layer(
    transcript: &mut Transcript,
    shape: KeccakShape,
    step: usize,
    claim: &Claim,
) -> Result<Claim, VerifierError> {
    // 1] The product polynomial: the claim's weighted sum of the packs' unprojected chi.
    let product = transcript.next_scalars(PRODUCT_BITS)?;
    if transcript.checked() {
        let projected = (0..PRODUCT_BITS)
            .map(|c| {
                let functional = (0..PACK)
                    .filter(|&i| RMFE_PROJECT[i] >> c & 1 == 1)
                    .map(|i| claim.mu[i])
                    .sum::<E>();
                functional * product[c]
            })
            .sum::<E>();
        // iota flips known positions of lane 0 in every instance.
        let segments = eq_kernel(&claim.point[shape.pack_bits()..]);
        let mut iota = E::ZERO;
        for (segment, &weight) in segments.iter().enumerate().take(shape.segments()) {
            let constant = KECCAK_RC[shape.depth * (segment + 1) - step - 1];
            iota += weight
                * (0..64)
                    .filter(|z| constant >> z & 1 == 1)
                    .map(|z| claim.weights[z])
                    .sum::<E>();
        }
        require(
            projected + iota * claim.mu.iter().sum::<E>() == claim.value,
            VerifierError::KeccakProduct,
        )?;
    }

    // 2] At a random point a pack is one field element, and the polynomial's value a sumcheck claim. The polynomial
    // has degree PRODUCT_BITS - 1.
    transcript.grind_check(grinding_bits(PRODUCT_BITS as u128 - 1))?;
    let s = transcript.sample();
    let mu = instance_weights(s);
    let kappa = mu.iter().sum::<E>();
    let value = poly_eval(&product, s);

    // 3] The pack and the segment.
    let equalities: Vec<_> = claim.point.iter().copied().map(Some).collect();
    let (point, value) = sumcheck(transcript, value, 3, &equalities)?;

    // 4] The bit position: `sum_j w[j] (kappa T[j] + (kappa + T[j + 1]) T[j + 2])`, the weights one more multilinear factor.
    let (local, value) = sumcheck(transcript, value, 4, &[None; LOCAL_BITS])?;
    let t = transcript.next_scalars(3)?;
    // Position `j = 64 lane + z` splits the point in two, so `eq(local, j) = eq_z[z] * eq_lane[lane]`.
    let (eq_z, eq_lane) = (eq_kernel(&local[..6]), eq_kernel(&local[6..]));
    if transcript.checked() {
        let at_local = claim
            .weights
            .chunks(64)
            .zip(&eq_lane)
            .map(|(lane, &e)| e * dot(&eq_z, lane))
            .sum::<E>();
        require(
            at_local * (kappa * t[0] + (kappa + t[1]) * t[2]) == value,
            VerifierError::KeccakLayer,
        )?;
    }

    // 5] `t[k] = sum_j eq[j] T[j + k]`: one claim on the state before chi, then on the round's input through the linear map.
    // Position `j` is `k` columns along from `along(j, 5 - k)`, which moves the lane and keeps `z`. The next claim is
    // quadratic in beta.
    transcript.grind_check(grinding_bits(2))?;
    let beta = transcript.sample();
    let lane_weights: [E; STATE_LANES] = std::array::from_fn(|lane| {
        let shifted = |k| eq_lane[along(64 * lane, k) / 64];
        eq_lane[lane] + beta * (shifted(4) + beta * shifted(3))
    });
    let weights: Vec<E> = (0..BITS).map(|j| lane_weights[j / 64] * eq_z[j % 64]).collect();
    Ok(Claim {
        value: t[0] + beta * (t[1] + beta * t[2]),
        mu,
        point,
        weights: linear_transpose(&weights),
    })
}

/// A sumcheck over the slot: the point it ends on, the weight the claim puts on each slice there, and what is left to match.
fn open(
    transcript: &mut Transcript,
    shape: KeccakShape,
    claim: &Claim,
    first: usize,
    count: usize,
    value: E,
) -> Result<(Vec<E>, [E; 64], E), VerifierError> {
    let (slot, value) = sumcheck(transcript, value, 3, &vec![None; shape.slot_bits()])?;
    // The weight on `(slot, z)` is the segment's eq times the claim's position weight, on the slots of the states
    // the claim speaks of: segment `m` holds lane `l` at slot `STATE_LANES * (first + m) + l`.
    // At the slot challenges, each slot's row of 64 scales by `eq(slot, s)`.
    let segments = eq_kernel(&claim.point[shape.pack_bits()..]);
    let slots = eq_kernel(&slot);
    let mut row = [E::ZERO; 64];
    for segment in 0..count {
        for (lane, weights) in claim.weights.chunks(64).enumerate() {
            let scale = segments[segment] * slots[STATE_LANES * (first + segment) + lane];
            for (out, &w) in row.iter_mut().zip(weights) {
                *out += scale * w;
            }
        }
    }
    Ok((slot, row, value))
}

/// The bit weights of a claim combining the output words by `words`: bit `z` of a word weighs `x^z`.
pub fn output_weights(words: &[E]) -> Vec<E> {
    let mut weights = vec![E::ZERO; BITS];
    for (w, &weight) in words.iter().enumerate().take(OUTPUT_WORDS) {
        for win in output_word_windows(w) {
            for z in 0..win.len {
                weights[64 * win.slot + win.from + z] += weight * K(1 << (win.to + z));
            }
        }
    }
    weights
}

/// The weight a claim combining the input words by `rho` puts on each slice at the slot point whose eq table is
/// `slots`.
pub fn input_slice_weights(rho: &[E], slots: &[E]) -> [E; 64] {
    let mut row = [E::ZERO; 64];
    for (v, &weight) in rho.iter().enumerate().take(INPUT_WORDS) {
        for win in input_word_windows(v) {
            let scale = weight * slots[win.slot];
            for z in 0..win.len {
                row[win.from + z] += scale * K(1 << (win.to + z));
            }
        }
    }
    row
}

/// What the reduction leaves: two sets of the column's 64 slices, each at a point of q_keccak: the inputs', and the
/// committed middle states' with the input words'.
pub(crate) struct KeccakOpenings {
    pub inputs: (Vec<E>, Vec<E>),
    pub values: (Vec<E>, Vec<E>),
}

/// The reduction: a random claim on every segment's output at `instance`, `depth` layers down to the committed inputs.
/// The last segment's output is the permutation's, its words ([`output_words`]) claimed by `output` at `instance`; the
/// others are committed. `input_values` claims the input words ([`input_words`]) at `instance`, opened at bit level
/// with the committed outputs.
pub(crate) fn verify_keccak(
    transcript: &mut Transcript,
    shape: KeccakShape,
    instance: &[E],
    output: &[E],
    input_values: &[E],
) -> Result<KeccakOpenings, VerifierError> {
    // `replay_unchecked` reaches this with a child's announced shape, where the contract is an error and
    // never a panic. The pack bound is what keeps `pack_bits` below from underflowing.
    require(
        instance.len() == shape.log_steps
            && output.len() == OUTPUT_WORDS
            && input_values.len() <= INPUT_WORDS
            && shape.log_steps >= PACK_BITS,
        VerifierError::AnnouncedTableSizes,
    )?;
    // One message, the segment then the word: the first claim is multilinear in them.
    let segment_bits = log2_ceil(shape.segments() as u64);
    transcript.grind_check(grinding_bits((segment_bits + WORD_BITS) as u128))?;
    let segment = transcript.samples(segment_bits);
    let point = [&instance[PACK_BITS..], &segment[..]].concat();
    let words = eq_kernel(&transcript.samples(WORD_BITS));
    let segments = eq_kernel(&segment);
    let last = segments[shape.segments() - 1] * dot(&words[..OUTPUT_WORDS], output);
    let committed = transcript.next_scalar()?;
    let first = Claim {
        value: committed + last,
        mu: eq_kernel(&instance[..PACK_BITS]),
        point,
        weights: output_weights(&words[..OUTPUT_WORDS]),
    };
    let mut claim = verify_layer(transcript, shape, 0, &first)?;
    for step in 1..shape.depth {
        claim = verify_layer(transcript, shape, step, &claim)?;
    }

    // The committed outputs and the input words, whose instance weights are an eq already, batched: one sumcheck over
    // the slot, then the slices there.
    transcript.grind_check(grinding_bits((WORD_BITS + 1) as u128))?;
    let mut rho = eq_kernel(&transcript.samples(WORD_BITS));
    rho[input_values.len()..].fill(E::ZERO);
    let lambda = transcript.sample();
    let value = committed + lambda * dot(&rho[..input_values.len()], input_values);
    let (slot, mut weights, value) = open(transcript, shape, &first, 1, shape.segments() - 1, value)?;
    let slices = transcript.next_scalars(K_BITS)?;
    if transcript.checked() {
        let input = input_slice_weights(&rho[..input_values.len()], &eq_kernel(&slot));
        for (out, &w) in weights.iter_mut().zip(&input) {
            *out += lambda * w;
        }
        require(dot(&weights, &slices) == value, VerifierError::KeccakOutputOpening)?;
    }
    let values = ([instance, &slot].concat(), slices);
    // The inputs: the instances of a pack first, then the slot.
    let (low, value) = sumcheck(transcript, claim.value, 3, &[None; PACK_BITS])?;
    let (slot, weights, value) = open(transcript, shape, &claim, 0, shape.segments(), value)?;
    let slices = transcript.next_scalars(K_BITS)?;
    if transcript.checked() {
        require(
            multilinear_eval(&claim.mu, &low)? * dot(&weights, &slices) == value,
            VerifierError::KeccakInputOpening,
        )?;
    }
    let point = [&low, &claim.point[..shape.pack_bits()], &slot].concat();
    Ok(KeccakOpenings {
        inputs: (point, slices),
        values,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn carryless(a: u64, b: u64) -> u64 {
        (0..64).filter(|i| b >> i & 1 == 1).fold(0, |acc, i| acc ^ a << i)
    }

    /// A product of two embeddings projects to the AND of the bits they embed.
    #[test]
    fn the_embedding_projects_products_to_and() {
        let embed = |a: u16| {
            (0..PACK)
                .filter(|i| a >> i & 1 == 1)
                .fold(0, |acc, i| acc ^ RMFE_EMBED[i] as u64)
        };
        let project = |p: u64| {
            (0..PACK).fold(0u16, |acc, i| {
                acc | (((p & RMFE_PROJECT[i]).count_ones() & 1) as u16) << i
            })
        };
        let mut x = 0x9E37_79B9_7F4A_7C15u64;
        for _ in 0..1000 {
            x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let (a, b) = ((x >> 16) as u16, (x >> 40) as u16);
            assert_eq!(project(carryless(embed(a), embed(b))), a & b, "{a:#x} {b:#x}");
        }
    }
}

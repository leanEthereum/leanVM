//! Keccak, by GKR over its rounds: a claim on the permutation's output, `depth` layers down to one opening of the
//! committed states.
//!
//! The claim on the output weighs its bits. The VM's weighs its words ([`output_words`]): the 25 lanes, then the
//! 4-byte chunks of its rate from byte 2, its two-byte heads and the tail of its first 20 bytes.
//!
//! A claim is a weighted sum of the bits of one state per segment: the weight of bit `j` of instance `i` of pack `y`
//! in segment `m` is `eq(point, (y, m)) * weights[j] * mu[i]`. A pack is sixteen consecutive steps.

use std::ops::{Add, AddAssign};

use crate::field::{E, K};
pub use crate::hash::STATE_LANES;
use crate::hash::{KECCAK_PI, KECCAK_RC, KECCAK_RHO, ROUNDS};
use crate::layout::{K_BITS, KECCAK_FLAG_COL, KECCAK_FLAGS, KECCAK_HEAD_AT, QKECCAK_SLOTS, QKECCAK_SPARE};
use crate::multilinear::{dot, eq_eval, eq_kernel, log2_ceil, multilinear_eval, poly_eval};
use crate::transcript::{Transcript, sumcheck};
use crate::{VerifierError, require};

const PACK_BITS: usize = 4;
pub const PACK: usize = 1 << PACK_BITS;
pub const EMBED_BITS: usize = 24;
pub const PRODUCT_BITS: usize = 2 * EMBED_BITS - 1;
/// The state's bit positions: `j = z + 64 * (x + 5 * y)` is bit `z` of lane `x + 5 * y`.
pub const BITS: usize = 64 * STATE_LANES;
/// The variables of the cube a bit position embeds in, `z` low, then the lane.
pub const LOCAL_BITS: usize = 11;
/// The variables of a lane's index.
pub const LANE_BITS: usize = 5;
/// The bytes of the rate, lanes 0 to 16.
pub const RATE_BYTES: usize = 136;
/// A value's bytes: one memory word holds them, in its three limbs.
pub const VALUE_BYTES: usize = 20;
/// The chunks of the rate: chunk `i` is its bytes `[2 + 4 i, min(6 + 4 i, RATE_BYTES))`, the last one two bytes. A value
/// of a signature hash starts at a byte that is 2 modulo 4, so a limb of it is two chunks.
pub const CHUNKS: usize = (RATE_BYTES - 2).div_ceil(4);
/// The two-byte heads of the input, each `[b, b + 2)` for a byte `b` here: what a word holds before the first chunk
/// of its limb, in a packed layout's word 0, or after its lanes, in the header's second word.
pub const INPUT_HEADS: [usize; 4] = [0, 8, 16, 32];
/// The output's heads, for a packed output layout's word 0 and a cut write.
pub const OUTPUT_HEADS: [usize; 3] = [0, 8, 16];
/// The output's tail, its bytes `[18, 20)`: a value's last two.
pub const OUTPUT_TAIL: usize = 18;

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

/// The windows of state bytes `[from, to)`, a run over at most two lanes, placed from byte `at` of a word.
const fn byte_windows(from: usize, to: usize, at: usize) -> [Option<Window>; 2] {
    let mut out = [None; 2];
    let (mut k, mut b) = (0, from);
    while b < to {
        let lane_end = (b / 8 + 1) * 8;
        let end = if lane_end < to { lane_end } else { to };
        out[k] = Some(window(b / 8, 8 * (b % 8), 8 * (end - b), 8 * (at + b - from)));
        k += 1;
        b = end;
    }
    out
}

/// The bytes `[from, to)` of chunk `i`.
pub const fn chunk_bytes(i: usize) -> (usize, usize) {
    let from = 2 + 4 * i;
    (from, if from + 4 < RATE_BYTES { from + 4 } else { RATE_BYTES })
}

/// The output words: the 25 lanes, the chunks from [`OW_CHUNK`], the heads from [`OW_HEAD`], the tail at [`OW_TAIL`].
pub const OW_CHUNK: usize = STATE_LANES;
pub const OW_HEAD: usize = OW_CHUNK + CHUNKS;
pub const OW_TAIL: usize = OW_HEAD + OUTPUT_HEADS.len();
/// The words a claim on the output weighs.
pub const OUTPUT_WORDS: usize = OW_TAIL + 1;
/// The run words, the input words of runs of a slot's bits: the flags, bits of `F`, the chunks from [`IW_CHUNK`], the
/// heads from [`IW_HEAD`].
pub const IW_CHUNK: usize = KECCAK_FLAGS;
pub const IW_HEAD: usize = IW_CHUNK + CHUNKS;
pub const RUN_WORDS: usize = IW_HEAD + INPUT_HEADS.len();
/// The input words: the run words, then the whole slots, the input lanes and the spare slots ([`whole_slot`]).
pub const INPUT_WORDS: usize = RUN_WORDS + STATE_LANES + QKECCAK_SPARE;

/// The index of `b` in `heads`.
const fn head_index(heads: &[usize], b: usize) -> Option<usize> {
    let mut k = 0;
    while k < heads.len() {
        if heads[k] == b {
            return Some(k);
        }
        k += 1;
    }
    None
}

/// The output word (`output`) or the input word holding exactly the state's bytes `[from, to)` at its byte 0, if one
/// does and it is no lane: a chunk, a head or the output's tail.
pub const fn bytes_word(output: bool, from: usize, to: usize) -> Option<usize> {
    let (chunk, head) = if output {
        (OW_CHUNK, OW_HEAD)
    } else {
        (IW_CHUNK, IW_HEAD)
    };
    if from % 4 == 2 && from < RATE_BYTES && to == chunk_bytes((from - 2) / 4).1 {
        return Some(chunk + (from - 2) / 4);
    }
    if to != from + 2 {
        return None;
    }
    if output && from == OUTPUT_TAIL {
        return Some(OW_TAIL);
    }
    let heads: &[usize] = if output { &OUTPUT_HEADS } else { &INPUT_HEADS };
    match head_index(heads, from) {
        Some(k) => Some(head + k),
        None => None,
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

    const fn push_all(&mut self, w: usize, wins: [Option<Window>; 2]) {
        let mut k = 0;
        while k < wins.len() {
            if let Some(win) = wins[k] {
                self.push(w, win);
            }
            k += 1;
        }
    }

    fn get(&self, w: usize) -> &[Window] {
        &self.windows[w][..self.len[w]]
    }
}

static OUTPUT_WINDOWS: WordWindows<OUTPUT_WORDS, 2> = {
    let mut t = WordWindows::new();
    let mut w = 0;
    while w < OUTPUT_WORDS {
        if w < OW_CHUNK {
            t.push(w, window(w, 0, 64, 0));
        } else if w < OW_HEAD {
            let (from, to) = chunk_bytes(w - OW_CHUNK);
            t.push_all(w, byte_windows(from, to, 0));
        } else if w < OW_TAIL {
            let from = OUTPUT_HEADS[w - OW_HEAD];
            t.push_all(w, byte_windows(from, from + 2, 0));
        } else {
            t.push_all(w, byte_windows(OUTPUT_TAIL, OUTPUT_TAIL + 2, 0));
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

/// The state's bytes `[from, to)`, at most eight, from a word's byte 0.
#[inline(always)]
const fn state_bytes(lanes: &[u64; STATE_LANES], from: usize, to: usize) -> u64 {
    let (lane, shift) = (from / 8, 8 * (from % 8));
    let mut word = lanes[lane] >> shift;
    if shift != 0 && to > 8 * (lane + 1) {
        word |= lanes[lane + 1] << (64 - shift);
    }
    if to - from < 8 {
        word &= (1 << (8 * (to - from))) - 1;
    }
    word
}

/// A state's chunks, then its two-byte runs from the bytes `heads`.
#[inline(always)]
fn chunks_and_heads(lanes: &[u64; STATE_LANES], heads: &[usize], words: &mut [u64]) {
    for (i, word) in words[..CHUNKS].iter_mut().enumerate() {
        let (from, to) = chunk_bytes(i);
        *word = state_bytes(lanes, from, to);
    }
    for (word, &from) in words[CHUNKS..].iter_mut().zip(heads) {
        *word = state_bytes(lanes, from, from + 2);
    }
}

/// A step's output words, as field words: each the word of its windows ([`output_word_windows`]).
pub fn output_words(output: &[u64; STATE_LANES]) -> [u64; OUTPUT_WORDS] {
    let mut words = [0; OUTPUT_WORDS];
    words[..OW_CHUNK].copy_from_slice(output);
    chunks_and_heads(output, &OUTPUT_HEADS, &mut words[OW_CHUNK..OW_TAIL]);
    words[OW_TAIL] = state_bytes(output, OUTPUT_TAIL, OUTPUT_TAIL + 2);
    words
}

/// q_keccak's slot holding the KECCAK flag word `F`: the spare slots carry the table's head columns in order.
pub const FLAG_SLOT: usize = QKECCAK_SLOTS + KECCAK_FLAG_COL - KECCAK_HEAD_AT;

/// The slot input word `v` is whole, past the run words: input lane `l` is slot `l`, and spare slot `k` slot
/// `QKECCAK_SLOTS + k`.
pub const fn whole_slot(v: usize) -> usize {
    let k = v - RUN_WORDS;
    if k < STATE_LANES {
        k
    } else {
        QKECCAK_SLOTS + k - STATE_LANES
    }
}

static INPUT_WINDOWS: WordWindows<INPUT_WORDS, 2> = {
    let mut t = WordWindows::new();
    let mut v = 0;
    while v < INPUT_WORDS {
        if v < IW_CHUNK {
            t.push(v, window(FLAG_SLOT, v, 1, 0));
        } else if v < IW_HEAD {
            let (from, to) = chunk_bytes(v - IW_CHUNK);
            t.push_all(v, byte_windows(from, to, 0));
        } else if v >= RUN_WORDS {
            t.push(v, window(whole_slot(v), 0, 64, 0));
        } else {
            let from = INPUT_HEADS[v - IW_HEAD];
            t.push_all(v, byte_windows(from, from + 2, 0));
        }
        v += 1;
    }
    t
};

/// Input word `v`'s windows over q_keccak's slots.
pub fn input_word_windows(v: usize) -> &'static [Window] {
    INPUT_WINDOWS.get(v)
}

/// A row's run words, from its input lanes and its flag word.
pub fn run_words(lanes: &[u64; STATE_LANES], flags: u64) -> [u64; RUN_WORDS] {
    let mut words = [0; RUN_WORDS];
    for (v, word) in words[..IW_CHUNK].iter_mut().enumerate() {
        *word = flags >> v & 1;
    }
    chunks_and_heads(lanes, &INPUT_HEADS, &mut words[IW_CHUNK..]);
    words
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

/// `x^61`, the first power of `x` of absolute trace one.
pub const POINT_OFFSET: E = E::new(1 << 61, 0, 0);
/// `1 / y = 1 + y^2`.
pub const Y_INV: E = E::new(1, 0, 1);

/// A layer's point `s = (t^2 + t + POINT_OFFSET) / y` from its challenge `t`, a 2-to-1 map. `y s` has absolute trace
/// one, while `y u` has trace zero for `u` in `K` or `GF(2^96)` (`y` has trace zero to both), which hold every proper
/// subfield of `E`. So `s` generates `E` and has a power basis.
pub fn layer_point(t: E) -> E {
    (t.square() + t + POINT_OFFSET) * Y_INV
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

    // 2] At a random point a pack is one field element, and the polynomial's value a sumcheck claim.
    let s = layer_point(transcript.sample());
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
    // Position `j` is `k` columns along from `along(j, 5 - k)`, which moves the lane and keeps `z`.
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

/// The weight a claim puts on each slice at the slot point whose eq table is `slots`: the segment's eq times the
/// claim's position weight, on the slots of the states the claim speaks of. Segment `m` holds lane `l` at slot
/// `STATE_LANES * (first + m) + l`, for the first `count` segments.
fn slot_row(shape: KeccakShape, claim: &Claim, first: usize, count: usize, slots: &[E]) -> [E; 64] {
    let segments = eq_kernel(&claim.point[shape.pack_bits()..]);
    let mut row = [E::ZERO; 64];
    for segment in 0..count {
        for (lane, weights) in claim.weights.chunks(64).enumerate() {
            let scale = segments[segment] * slots[STATE_LANES * (first + segment) + lane];
            for (out, &w) in row.iter_mut().zip(weights) {
                *out += scale * w;
            }
        }
    }
    row
}

/// The weights per `64 slot + bit` of a claim combining by `words` the words of `windows`: bit `z` of a word weighs
/// `x^z`.
fn weights_of(windows: fn(usize) -> &'static [Window], words: &[E], len: usize) -> Vec<E> {
    let mut weights = vec![E::ZERO; len];
    for (w, &weight) in words.iter().enumerate() {
        for win in windows(w) {
            for z in 0..win.len {
                weights[64 * win.slot + win.from + z] += weight * K(1 << (win.to + z));
            }
        }
    }
    weights
}

/// The bit weights of a claim combining the output words by `words`.
pub fn output_weights(words: &[E]) -> Vec<E> {
    weights_of(output_word_windows, &words[..words.len().min(OUTPUT_WORDS)], BITS)
}

/// The weights per slot of q_keccak and bit, `64 slot + bit`, of a claim combining the input words by `rho`.
pub fn input_weights(rho: &[E]) -> Vec<E> {
    weights_of(
        input_word_windows,
        &rho[..rho.len().min(INPUT_WORDS)],
        64 * (QKECCAK_SLOTS + QKECCAK_SPARE),
    )
}

/// The weight a claim combining the input words by `rho` puts on each slice at the slot point whose eq table is
/// `slots`.
pub fn input_slice_weights(rho: &[E], slots: &[E]) -> [E; 64] {
    let weights = input_weights(rho);
    std::array::from_fn(|z| weights.chunks(64).zip(slots).map(|(w, &s)| s * w[z]).sum())
}

/// The reduction: a claim on every segment's output at `instance`, `depth` layers down to the committed states, then
/// one opening of them. The last segment's output is the permutation's: `output` weighs its bits (bit `j` is bit
/// `j % 64` of lane `j / 64`) and `output_value` claims the weighted sum at `instance`. The other segments' outputs are
/// committed. `inputs` weighs the input words ([`input_word_windows`]) and `input_value` claims their weighted sum at
/// `instance`, opened at bit level with the committed states. Returns the opening's point and its 64 slices, the bits
/// of `q_keccak` there.
pub(crate) fn verify_keccak(
    transcript: &mut Transcript,
    shape: KeccakShape,
    instance: &[E],
    (output, output_value): (&[E], E),
    (inputs, input_value): (&[E], E),
) -> Result<(Vec<E>, Vec<E>), VerifierError> {
    // `replay_unchecked` reaches this with a child's announced shape, where the contract is an error and
    // never a panic. The pack bound is what keeps `pack_bits` below from underflowing.
    require(
        instance.len() == shape.log_steps
            && output.len() == BITS
            && inputs.len() <= INPUT_WORDS
            && shape.log_steps >= PACK_BITS,
        VerifierError::AnnouncedTableSizes,
    )?;
    // The first claim, at a random segment, is multilinear in it.
    let segment_bits = log2_ceil(shape.segments() as u64);
    let segment = transcript.samples(segment_bits);
    let point = [&instance[PACK_BITS..], &segment[..]].concat();
    let committed = transcript.next_scalar()?;
    let first = Claim {
        value: committed + eq_kernel(&segment)[shape.segments() - 1] * output_value,
        mu: eq_kernel(&instance[..PACK_BITS]),
        point,
        weights: output.to_vec(),
    };
    let mut claim = verify_layer(transcript, shape, 0, &first)?;
    for step in 1..shape.depth {
        claim = verify_layer(transcript, shape, step, &claim)?;
    }

    // Three claims on q_keccak: the inputs' the layers leave, and at `instance` the committed outputs' and the input
    // words'. Batched by the powers of gamma, one sumcheck over the step then the slot, then the 64 slices there.
    let gamma = transcript.sample();
    let value = claim.value + gamma * (committed + gamma * input_value);
    let (at, value) = sumcheck(transcript, value, 3, &vec![None; shape.log_steps + shape.slot_bits()])?;
    let slices = transcript.next_scalars(K_BITS)?;
    if transcript.checked() {
        let (step, slot) = at.split_at(shape.log_steps);
        let slots = eq_kernel(slot);
        let (low, pack) = step.split_at(PACK_BITS);
        let on_inputs = multilinear_eval(&claim.mu, low)? * eq_eval(&claim.point[..shape.pack_bits()], pack);
        let on_instance = eq_eval(instance, step);
        let inputs_row = slot_row(shape, &claim, 0, shape.segments(), &slots);
        let committed_row = slot_row(shape, &first, 1, shape.segments() - 1, &slots);
        let words_row = input_slice_weights(inputs, &slots);
        let weights: Vec<E> = (0..K_BITS)
            .map(|z| on_inputs * inputs_row[z] + on_instance * gamma * (committed_row[z] + gamma * words_row[z]))
            .collect();
        require(dot(&weights, &slices) == value, VerifierError::KeccakOpening)?;
    }
    Ok((at, slices))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::{powers, random_e};

    /// `v^(2^n)`.
    fn frobenius(v: E, n: usize) -> E {
        (0..n).fold(v, |v, _| v.square())
    }

    /// The dimension of the span of `elements` over GF(2).
    fn rank(elements: impl IntoIterator<Item = E>) -> usize {
        let bit = |v: &[u64; 3], i: usize| v[i / 64] >> (i % 64) & 1 == 1;
        // `rows[i]`, a reduced row whose highest bit is `i`.
        let mut rows: Vec<Option<[u64; 3]>> = vec![None; 192];
        for e in elements {
            let mut v = [e.c0, e.c1, e.c2];
            for i in (0..192).rev() {
                if bit(&v, i) {
                    match rows[i] {
                        Some(row) => (0..3).for_each(|k| v[k] ^= row[k]),
                        None => {
                            rows[i] = Some(v);
                            break;
                        }
                    }
                }
            }
        }
        rows.iter().flatten().count()
    }

    #[test]
    fn the_point_constants_have_their_traces() {
        let trace = |v: E| (0..192).map(|i| frobenius(v, i)).sum::<E>();
        assert_eq!(trace(POINT_OFFSET), E::ONE);
        assert!((0..61).all(|k| trace(E::new(1 << k, 0, 0)) == E::ZERO));
        let y = E::new(0, 1, 0);
        assert_eq!(y * Y_INV, E::ONE);
        assert_eq!(y + frobenius(y, 64) + frobenius(y, 128), E::ZERO);
        assert_eq!(y + frobenius(y, 96), E::ZERO);
    }

    /// For challenges in `K`, in `GF(2^96)` (norms `u^(2^96 + 1)`) and random ones.
    #[test]
    fn layer_points_generate() {
        let generates = |s: E| rank(powers(s, 192)) == 192;
        let mut random = random_e(2);
        let mut challenges = vec![E::ZERO, E::ONE, E::GEN, E::new(0, 1, 0), E::new(0, 0, 1)];
        for _ in 0..20 {
            let (u, v) = (random(), random());
            challenges.extend([E::new(u.c0, 0, 0), u * frobenius(u, 96), v]);
        }
        for t in challenges {
            assert!(generates(layer_point(t)), "{t:?}");
        }
    }

    /// The words computed from the lanes are the words of their windows.
    #[test]
    fn the_words_are_their_windows() {
        let mut x = 0x0123_4567_89ab_cdefu64;
        for _ in 0..50 {
            let lanes: [u64; STATE_LANES] = std::array::from_fn(|_| {
                x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                x ^ x >> 29
            });
            let flags = x >> 40 & ((1 << KECCAK_FLAGS) - 1);
            let output: [u64; OUTPUT_WORDS] = std::array::from_fn(|w| word_of(output_word_windows(w), |l| lanes[l]));
            assert_eq!(output_words(&lanes), output);
            let slot = |s: usize| if s == FLAG_SLOT { flags } else { lanes[s] };
            let run: [u64; RUN_WORDS] = std::array::from_fn(|v| word_of(input_word_windows(v), slot));
            assert_eq!(run_words(&lanes, flags), run);
        }
    }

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

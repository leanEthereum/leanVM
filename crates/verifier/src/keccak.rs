//! Keccak, by GKR over its rounds: a claim on the permutation's output, one layer per round down to an opening of
//! the committed inputs.
//!
//! The claim on the output weighs its words ([`output_words`]): the 25 lanes, then the pieces of its [`VALUES`] 18-byte
//! values that `KECCAK`'s window mode writes.
//!
//! A claim is a weighted sum of the bits of one state: the weight of bit `j` of instance `i` of pack `y` is
//! `eq(point, y) * weights[j] * mu[i]`. A pack is sixteen consecutive steps.

use std::ops::{Add, AddAssign};

use crate::field::{E, K};
use crate::hash::{KECCAK_PI, KECCAK_RC, KECCAK_RHO, ROUNDS, STATE_LANES};
use crate::layout::{K_BITS, VALUE_CELLS, keccak_cell_lanes};
use crate::multilinear::{dot, eq_kernel, multilinear_eval, poly_eval};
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
/// The variables of a lane's index, and of a slot of q_keccak: lane `l` of a step's input is slot `l`.
pub const LANE_BITS: usize = 5;
/// The 18-byte values `KECCAK`'s window mode writes: value `v` is the output's bytes from `VALUE_OFFSETS[v]` on, the
/// even layout's cell pair from `VALUE_CELLS[v]` on.
pub const VALUES: usize = 6;
/// Each value's first byte: its pair's first lane, whose four limbs are consecutive lanes, a value past the previous
/// one's 18 bytes. A piece then starts at a multiple of 16 bits.
pub const VALUE_OFFSETS: [usize; VALUES] = {
    let lanes = keccak_cell_lanes(false);
    let mut offsets = [0; VALUES];
    let mut v = 0;
    while v < VALUES {
        let cell = VALUE_CELLS[v];
        let lane = lanes[cell].0.unwrap();
        assert!(matches!(lanes[cell], (_, Some(l)) if l == lane + 1));
        assert!(matches!(lanes[cell + 1], (Some(l), Some(h)) if l == lane + 2 && h == lane + 3));
        offsets[v] = 8 * lane;
        assert!(v == 0 || offsets[v] >= offsets[v - 1] + 2 * VALUE_PIECES);
        v += 1;
    }
    offsets
};
/// A value's pieces, sixteen bits each.
pub const VALUE_PIECES: usize = 9;
/// The values' pieces: piece `9 v + q` is bits `8 VALUE_OFFSETS[v] + 16 q` on of the output, sixteen of them.
pub const PIECES: usize = VALUE_PIECES * VALUES;
/// The words a claim on the output weighs: its lanes, then its pieces.
pub const OUTPUT_WORDS: usize = STATE_LANES + PIECES;
/// The variables of an output word's index.
pub const OUTPUT_WORD_BITS: usize = 7;
const _: () = assert!(OUTPUT_WORDS <= 1 << OUTPUT_WORD_BITS && VALUE_OFFSETS[VALUES - 1] + 2 * VALUE_PIECES <= 200);

/// The output bit piece `p` starts at.
pub const fn piece_bit(p: usize) -> usize {
    8 * VALUE_OFFSETS[p / VALUE_PIECES] + 16 * (p % VALUE_PIECES)
}

/// The piece output bit `j` lies in, if any.
pub fn piece_of_bit(j: usize) -> Option<usize> {
    (0..VALUES).find_map(|v| {
        let rel = j.checked_sub(8 * VALUE_OFFSETS[v])?;
        (rel < 16 * VALUE_PIECES).then_some(VALUE_PIECES * v + rel / 16)
    })
}

/// A step's output words, as field words: lane `l`, then piece `p`, the sixteen bits from [`piece_bit`]`(p)` on.
pub fn output_words(output: &[u64; STATE_LANES]) -> [u64; OUTPUT_WORDS] {
    std::array::from_fn(|w| match w.checked_sub(STATE_LANES) {
        None => output[w],
        Some(p) => output[piece_bit(p) / 64] >> (piece_bit(p) % 64) & 0xFFFF,
    })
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

struct Claim {
    value: E,
    mu: Vec<E>,      // the weight of each instance of a pack
    point: Vec<E>,   // a pack index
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

/// A claim on the states `step` layers below the output becomes one on the states a layer further down.
fn verify_layer(transcript: &mut Transcript, step: usize, claim: &Claim) -> Result<Claim, VerifierError> {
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
        let constant = KECCAK_RC[ROUNDS - step - 1];
        let iota = (0..64)
            .filter(|z| constant >> z & 1 == 1)
            .map(|z| claim.weights[z])
            .sum::<E>();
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

    // 3] The pack.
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

/// The reduction: a random claim on the permutation's output at `instance`, its words ([`output_words`]) claimed by
/// `output` there, one layer per round down to the committed inputs. Returns a point of q_keccak and its 64 slices
/// there.
pub(crate) fn verify_keccak(
    transcript: &mut Transcript,
    instance: &[E],
    output: &[E],
) -> Result<(Vec<E>, Vec<E>), VerifierError> {
    // `replay_unchecked` reaches this with a child's announced sizes, where the contract is an error and never a
    // panic. The pack bound is what keeps the split below from underflowing.
    require(
        output.len() == OUTPUT_WORDS && instance.len() >= PACK_BITS,
        VerifierError::AnnouncedTableSizes,
    )?;
    // The first claim combines the output words, multilinear in the word: bit z of a word weighs x^z. Bit `j` lies in
    // lane `j / 64` and, within a value, in piece `piece_of_bit(j)`.
    transcript.grind_check(grinding_bits(OUTPUT_WORD_BITS as u128))?;
    let words = eq_kernel(&transcript.samples(OUTPUT_WORD_BITS));
    let piece = |j: usize| piece_of_bit(j).map_or(E::ZERO, |p| words[STATE_LANES + p] * K(1 << (j % 16)));
    let mut claim = Claim {
        value: dot(&words[..OUTPUT_WORDS], output),
        mu: eq_kernel(&instance[..PACK_BITS]),
        point: instance[PACK_BITS..].to_vec(),
        weights: (0..BITS).map(|j| words[j / 64] * K(1 << (j % 64)) + piece(j)).collect(),
    };
    for step in 0..ROUNDS {
        claim = verify_layer(transcript, step, &claim)?;
    }

    // The inputs: the instances of a pack first, then the slot. At the slot challenges, lane `l`'s row of 64
    // position weights scales by `eq(slot, l)`.
    let (low, value) = sumcheck(transcript, claim.value, 3, &[None; PACK_BITS])?;
    let (slot, value) = sumcheck(transcript, value, 3, &[None; LANE_BITS])?;
    let slots = eq_kernel(&slot);
    let mut weights = [E::ZERO; 64];
    for (lane, row) in claim.weights.chunks(64).enumerate() {
        for (out, &w) in weights.iter_mut().zip(row) {
            *out += slots[lane] * w;
        }
    }
    let slices = transcript.next_scalars(K_BITS)?;
    if transcript.checked() {
        require(
            multilinear_eval(&claim.mu, &low)? * dot(&weights, &slices) == value,
            VerifierError::KeccakInputOpening,
        )?;
    }
    Ok(([&low, &claim.point[..], &slot].concat(), slices))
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

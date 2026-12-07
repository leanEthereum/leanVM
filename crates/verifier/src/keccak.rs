//! Keccak, by GKR over its rounds: a claim on the permutation's output, `depth` layers down to openings of the
//! committed states.
//!
//! A claim is a weighted sum of the bits of one state per segment: the weight of bit `j` of instance `i` of pack `y`
//! in segment `m` is `eq(point, (y, m)) * weights[j] * mu[i]`. A pack is sixteen consecutive steps.

use std::ops::{Add, AddAssign};

use crate::field::{E, K};
use crate::hash::{KECCAK_PI, KECCAK_RC, KECCAK_RHO, ROUNDS, STATE_LANES};
use crate::layout::{K_BITS, KECCAK_OUTPUT_LANES};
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
/// The variables of a lane's index.
pub const LANE_BITS: usize = 5;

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

/// What the reduction leaves: the committed segment outputs as 64 slices at one point of q_keccak, if any segment's
/// output is committed, and the column's 64 slices at another.
pub(crate) struct KeccakOpenings {
    pub outputs: Option<(Vec<E>, Vec<E>)>,
    pub inputs: (Vec<E>, Vec<E>),
}

/// The reduction: a random claim on every segment's output at `instance`, `depth` layers down to the committed inputs.
/// The last segment's output is the permutation's, claimed by `output`, its 25 lanes as words plus the low 32 bits of
/// lane 2 at `instance`; the others are committed.
pub(crate) fn verify_keccak(
    transcript: &mut Transcript,
    shape: KeccakShape,
    instance: &[E],
    output: &[E],
) -> Result<KeccakOpenings, VerifierError> {
    // `replay_unchecked` reaches this with a child's announced shape, where the contract is an error and
    // never a panic. The pack bound is what keeps `pack_bits` below from underflowing.
    require(
        instance.len() == shape.log_steps && output.len() == KECCAK_OUTPUT_LANES && shape.log_steps >= PACK_BITS,
        VerifierError::AnnouncedTableSizes,
    )?;
    // One message, the segment then the lane: the first claim is multilinear in them.
    let segment_bits = log2_ceil(shape.segments() as u64);
    transcript.grind_check(grinding_bits((segment_bits + LANE_BITS) as u128))?;
    let segment = transcript.samples(segment_bits);
    let point = [&instance[PACK_BITS..], &segment[..]].concat();
    // The first claim combines the output lanes as words, plus the low 16 bits of lane 2 at slot `STATE_LANES`.
    let lanes = eq_kernel(&transcript.samples(LANE_BITS));
    let weights = (0..BITS)
        .map(|j| {
            let (lane, z) = (j / 64, j % 64);
            let w = if lane == 2 && z < 16 {
                lanes[lane] + lanes[STATE_LANES]
            } else {
                lanes[lane]
            };
            w * K(1 << z)
        })
        .collect();
    let last = eq_kernel(&segment)[shape.segments() - 1] * dot(&lanes[..KECCAK_OUTPUT_LANES], output);
    let committed = if shape.segments() > 1 {
        transcript.next_scalar()?
    } else {
        E::ZERO
    };
    let first = Claim {
        value: committed + last,
        mu: eq_kernel(&instance[..PACK_BITS]),
        point,
        weights,
    };
    let mut claim = verify_layer(transcript, shape, 0, &first)?;
    for step in 1..shape.depth {
        claim = verify_layer(transcript, shape, step, &claim)?;
    }

    // The committed outputs, whose instance weights are an eq already: 64 slices at `(instance, slot)`.
    let mut outputs = None;
    if shape.segments() > 1 {
        let (slot, weights, value) = open(transcript, shape, &first, 1, shape.segments() - 1, committed)?;
        let slices = transcript.next_scalars(K_BITS)?;
        if transcript.checked() {
            require(dot(&weights, &slices) == value, VerifierError::KeccakOutputOpening)?;
        }
        outputs = Some(([instance, &slot].concat(), slices));
    }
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
        outputs,
        inputs: (point, slices),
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

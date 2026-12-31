//! `KECCAK`'s validity, by GKR over its rounds (`NativeVm/Model/KeccakGkr.lean`). A
//! claim's 1600 bit weights live in the scratch (`KeccakScratch`), the rest of it on the stack.

use crate::buf::Buf;
use crate::data::{
    KECCAK_INPUT_WINDOWS, KECCAK_INW, KECCAK_OUT, KECCAK_OUTPUT_WINDOWS, KECCAK_RC, KECCAK_RHO, RMFE_EMBED,
    RMFE_PROJECT,
};
use crate::field::{EW, Scaled, ZERO, dot, eq_eval, eq_kernel, multilinear_eval, poly_eval, powers, sum_e};
use crate::layout::{LayoutW, OP_KECCAK, QKECCAK_SLOT_BITS};
use crate::stack::POINT_CAP;
use crate::tables::{TABLE_POINT_CAP, TableEvalW};
use crate::transcript::{TState, require};

/// `keccakBits`.
const BITS: usize = 1600;
/// `keccakLocalBits`.
const LOCAL_BITS: usize = 11;
const SLICE_BITS: usize = 6;
/// `keccakDepth`, `keccakSegments`, `keccakSegmentBits`.
const DEPTH: usize = 12;
const SEGMENTS: usize = 2;
const SEGMENT_BITS: usize = 1;
const LANES: usize = 25;
/// `embedBits`, `productBits`.
const EMBED_BITS: usize = 24;
const PRODUCT_BITS: usize = 2 * EMBED_BITS - 1;
/// An element of absolute trace one, and `1 / y = 1 + y²` in the cubic extension.
const POINT_OFFSET: EW = EW::new(1 << 61, 0, 0);
const Y_INV: EW = EW::new(1, 0, 1);
/// The instance weights: one per entry of `RMFE_EMBED`.
const MU: usize = RMFE_EMBED.len();
/// `kBits`.
const K_BITS: usize = 64;
const OUTPUT_WORDS: usize = KECCAK_OUTPUT_WINDOWS.len();
const INPUT_WORDS: usize = KECCAK_INPUT_WINDOWS.len();
/// A claim's point: the pack index (`logSteps - 4` coordinates) and the segment.
const CLAIM_POINT_CAP: usize = TABLE_POINT_CAP;
/// The slots of `q_keccak`.
const SLOTS: usize = 1 << QKECCAK_SLOT_BITS;

/// `keccakPi`.
#[inline(never)]
const fn keccak_pi(i: usize) -> usize {
    i / 5 + 5 * ((2 * (i % 5) + 3 * (i / 5)) % 5)
}

/// The first, running and pre-transpose bit weights, the transpose workspace, the equality table and slice weights for
/// the layers and opening, and the output words' then the input words' weights.
#[repr(C)]
pub struct KeccakScratch {
    first_weights: [EW; BITS],
    weights: [EW; BITS],
    layer_weights: [EW; BITS],
    g: [EW; BITS],
    columns: [EW; 5 * 64],
    eq: [EW; K_BITS],
    rows: [[EW; K_BITS]; 2],
    word_weights: [EW; OUTPUT_WORDS + INPUT_WORDS],
}

/// `KeccakClaimW` but its bit weights: the value, the instance weights, the point.
#[derive(Clone, Copy)]
#[repr(C)]
struct KeccakClaimW {
    value: EW,
    mu: Buf<EW, MU>,
    point: Buf<EW, CLAIM_POINT_CAP>,
}

/// `keccakOut` (`KeccakOutAt`): `q_keccak`'s point and its 64 slices, which ring switching takes.
#[repr(C)]
pub struct KeccakOutW {
    pub point: Buf<EW, POINT_CAP>,
    pub slices: [EW; K_BITS],
}

/// Bit `b` of a word (`testBitW`).
#[inline(always)]
fn test_bit(w: u64, b: usize) -> bool {
    b < 64 && (w >> b) & 1 == 1
}

/// `keccakAlong j k`: the position `k` columns along from `j`.
#[inline(always)]
fn along(j: usize, k: usize) -> usize {
    let (lane, z) = (j / 64, j % 64);
    64 * ((lane % 5 + k) % 5 + 5 * (lane / 5)) + z
}

/// `keccakLinearTranspose`: the transpose of θ, ρ, π on weight vectors, `w` into `out`.
#[inline(never)]
fn linear_transpose(w: &[EW; BITS], g: &mut [EW; BITS], columns: &mut [EW; 5 * 64], out: &mut [EW; BITS]) {
    for lane in 0..25 {
        let (pi, rho) = (keccak_pi(lane), KECCAK_RHO[lane] as usize);
        for z in 0..64 {
            g[64 * lane + z] = w[(64 * pi + (z + rho) % 64) % BITS];
        }
    }
    for x in 0..5 {
        for z in 0..64 {
            let mut sum = ZERO;
            for y in 0..5 {
                sum = sum + g[64 * (x + 5 * y) + z];
            }
            columns[64 * x + z] = sum;
        }
    }
    for lane in 0..25 {
        for z in 0..64 {
            out[64 * lane + z] = g[64 * lane + z]
                + columns[64 * ((lane % 5 + 1) % 5) + z]
                + columns[64 * ((lane % 5 + 4) % 5) + (z + 1) % 64];
        }
    }
}

/// `keccakInstanceWeights s`: each unit vector's embedding at `s`.
#[inline(never)]
fn instance_weights(s: EW) -> Buf<EW, MU> {
    let mut s_powers = [ZERO; EMBED_BITS];
    powers(s, &mut s_powers);
    let mut mu = Buf {
        len: MU,
        items: [ZERO; MU],
    };
    for (m, &e) in mu.items.iter_mut().zip(&RMFE_EMBED) {
        *m = s_powers
            .iter()
            .enumerate()
            .fold(ZERO, |acc, (b, &p)| if test_bit(e, b) { acc + p } else { acc });
    }
    mu
}

/// The equality kernel of a claim's segment coordinates, `claim.point.extract packBits`.
#[inline(always)]
fn segment_kernel(point: &[EW], pack_bits: usize, out: &mut [EW; 4]) -> Option<()> {
    eq_kernel(point.get(pack_bits..).unwrap_or(&[]), out).map(|_| ())
}

/// `verifyKeccakLayer logSteps step claim`, the claim's bit weights `scratch.weights`, replaced.
#[inline(never)]
fn verify_layer(
    t: &mut TState,
    log_steps: usize,
    step: usize,
    claim: &mut KeccakClaimW,
    scratch: &mut KeccakScratch,
) -> Option<()> {
    let pack_bits = log_steps.saturating_sub(4);
    let mut product = [ZERO; PRODUCT_BITS];
    t.read_scalars(&mut product)?;
    let mu = claim.mu.as_slice();
    let mut projected = ZERO;
    for (c, &p) in product.iter().enumerate() {
        let masked = mu
            .iter()
            .zip(&RMFE_PROJECT)
            .fold(ZERO, |acc, (&m, &mask)| if test_bit(mask, c) { acc + m } else { acc });
        projected = projected + masked * p;
    }
    let mut segments = [ZERO; 4];
    segment_kernel(claim.point.as_slice(), pack_bits, &mut segments)?;
    let weights = if step == 0 {
        &scratch.first_weights
    } else {
        &scratch.weights
    };
    let mut iota = ZERO;
    for (segment, &weight) in segments.iter().enumerate().take(SEGMENTS) {
        let round = (DEPTH * (segment + 1)).checked_sub(step + 1);
        let constant = round.and_then(|r| KECCAK_RC.get(r).copied()).unwrap_or(0);
        let bits = weights[..K_BITS]
            .iter()
            .enumerate()
            .fold(ZERO, |acc, (z, &w)| if test_bit(constant, z) { acc + w } else { acc });
        iota = iota + weight * bits;
    }
    require(projected + iota * sum_e(mu) == claim.value)?;
    let challenge = t.sample_challenge();
    let s = (challenge.square() + challenge + POINT_OFFSET) * Y_INV;
    let mu = instance_weights(s);
    let kappa = sum_e(mu.as_slice());
    let mut point = [ZERO; CLAIM_POINT_CAP];
    let old = claim.point.as_slice();
    let point = point.get_mut(..old.len())?;
    let value = t.sumcheck(poly_eval(&product, s), 3, |i| old.get(i).copied(), point)?;
    let mut local_point = [ZERO; LOCAL_BITS];
    let value = t.sumcheck_plain(value, 4, &mut local_point)?;
    let mut tv = [ZERO; 3];
    t.read_scalars(&mut tv)?;
    // Position `64 * lane + z` splits into independent lane and slice equality factors.
    let eq_z = &mut scratch.eq;
    let mut eq_lane = [ZERO; 1 << (LOCAL_BITS - SLICE_BITS)];
    eq_kernel(&local_point[..SLICE_BITS], eq_z)?;
    eq_kernel(&local_point[SLICE_BITS..], &mut eq_lane)?;
    let mut at_local = ZERO;
    for (lane, &lane_weight) in weights.chunks_exact(K_BITS).zip(&eq_lane) {
        at_local = at_local + lane_weight * dot(eq_z, lane);
    }
    let [t0, t1, t2] = tv;
    require(at_local * (kappa * t0 + (kappa + t1) * t2) == value)?;
    let beta = t.sample_challenge();
    for (lane, weights) in scratch.layer_weights.chunks_exact_mut(K_BITS).enumerate() {
        let shifted = |k| eq_lane[along(K_BITS * lane, k) / K_BITS];
        let lane_weight = eq_lane[lane] + beta * (shifted(4) + beta * shifted(3));
        for (weight, &z_weight) in weights.iter_mut().zip(eq_z.iter()) {
            *weight = lane_weight * z_weight;
        }
    }
    linear_transpose(
        &scratch.layer_weights,
        &mut scratch.g,
        &mut scratch.columns,
        &mut scratch.weights,
    );
    claim.value = t0 + beta * (t1 + beta * t2);
    claim.mu = mu;
    claim.point.set(point)?;
    Some(())
}

/// The claim's slice weights at the slot point. `slots` gives the equality weights of its segments' committed lanes in order.
#[inline(never)]
fn slot_weights(segment_point: &[EW], weights: &[EW; BITS], slots: &[EW], row: &mut [EW; K_BITS]) -> Option<()> {
    let mut segments = [ZERO; 1 << SEGMENT_BITS];
    eq_kernel(segment_point, &mut segments)?;
    row.fill(ZERO);
    for (lane, weights) in weights.chunks_exact(K_BITS).enumerate() {
        let mut factor = ZERO;
        for (slots, segment) in slots.chunks_exact(LANES).zip(segments) {
            factor = factor + segment * *slots.get(lane)?;
        }
        for (out, &w) in row.iter_mut().zip(weights) {
            *out = *out + factor * w;
        }
    }
    Some(())
}

/// Add a window's bit weights to the corresponding run in a lane or opening row.
#[inline(always)]
fn add_window(row: &mut [EW], to: usize, weight: EW) {
    for (z, out) in (to..).zip(row) {
        *out = *out + EW::scale(1u64 << z, weight);
    }
}

/// Open the three claims on `q_keccak` together: the layers' inputs, the first claim's committed outputs, and the input words.
#[allow(clippy::too_many_arguments)]
#[inline(never)]
fn keccak_open(
    t: &mut TState,
    inst: &[EW],
    first: &KeccakClaimW,
    claim: &KeccakClaimW,
    committed: EW,
    input_value: EW,
    scratch: &mut KeccakScratch,
    out: &mut KeccakOutW,
) -> Option<()> {
    let gamma = t.sample_challenge();
    let value = claim.value + gamma * (committed + gamma * input_value);
    let at = out.point.resize(inst.len() + QKECCAK_SLOT_BITS)?;
    let value = t.sumcheck_plain(value, 3, at)?;
    t.read_scalars(&mut out.slices)?;

    let (step, slot) = at.split_at_checked(inst.len())?;
    let (low, pack) = step.split_at_checked(4)?;
    let (claim_pack, claim_segment) = claim.point.as_slice().split_at_checked(pack.len())?;
    let first_segment = first.point.as_slice().get(pack.len()..)?;
    let slots = &mut scratch.eq[..SLOTS];
    eq_kernel(slot, slots)?;
    let [inputs_row, committed_row] = &mut scratch.rows;
    slot_weights(
        claim_segment,
        &scratch.weights,
        slots.get(..LANES * SEGMENTS)?,
        inputs_row,
    )?;
    slot_weights(
        first_segment,
        &scratch.first_weights,
        slots.get(LANES..LANES * SEGMENTS)?,
        committed_row,
    )?;

    let input_weights = &scratch.word_weights[OUTPUT_WORDS..];
    for (&weight, windows) in input_weights.iter().zip(&KECCAK_INPUT_WINDOWS) {
        let weight = gamma * weight;
        for &(slot, from, len, to) in windows {
            if len != 0 {
                add_window(committed_row.get_mut(from..from + len)?, to, weight * *slots.get(slot)?);
            }
        }
    }
    let on_inputs = multilinear_eval(claim.mu.as_slice(), low) * eq_eval(claim_pack, pack);
    let on_instance = eq_eval(inst, step);
    require(on_inputs * dot(inputs_row, &out.slices) + on_instance * gamma * dot(committed_row, &out.slices) == value)
}

/// `keccakFirstClaim`: initialize its bit weights from the output word weights.
#[inline(never)]
fn first_claim(
    inst: &[EW],
    segment: &[EW; SEGMENT_BITS],
    output_weights: &[EW],
    output_value: EW,
    committed: EW,
    weights: &mut [EW; BITS],
) -> Option<KeccakClaimW> {
    weights.fill(ZERO);
    for (&weight, windows) in output_weights.iter().zip(&KECCAK_OUTPUT_WINDOWS) {
        for &(lane, from, len, to) in windows {
            if len != 0 {
                let start = K_BITS * lane + from;
                add_window(weights.get_mut(start..start + len)?, to, weight);
            }
        }
    }
    let mut mu = Buf {
        len: 0,
        items: [ZERO; MU],
    };
    mu.len = eq_kernel(inst.get(..4)?, &mut mu.items)?;
    let mut point = Buf {
        len: 0,
        items: [ZERO; CLAIM_POINT_CAP],
    };
    point.set(inst.get(4..)?)?;
    point.extend(segment)?;
    Some(KeccakClaimW {
        value: committed + segment[0] * output_value,
        mu,
        point,
    })
}

/// `verifyKeccak`: batch the KECCAK table's words, run the layers, and open `q_keccak`.
#[inline(never)]
fn verify_keccak(
    t: &mut TState,
    log_steps: usize,
    inst: &[EW],
    values: &[EW],
    scratch: &mut KeccakScratch,
    out: &mut KeccakOutW,
) -> Option<()> {
    require(inst.len() == log_steps && log_steps >= 4)?;
    let r_word = t.sample_challenge();
    powers(r_word, &mut scratch.word_weights);
    let (output_weights, input_weights) = scratch.word_weights.split_at(OUTPUT_WORDS);
    let output_value = dot(output_weights, values.get(KECCAK_OUT..KECCAK_OUT + OUTPUT_WORDS)?);
    let input_value = dot(input_weights, values.get(KECCAK_INW..KECCAK_INW + INPUT_WORDS)?);

    let mut segment = [ZERO; SEGMENT_BITS];
    t.sample_challenges(&mut segment);
    let committed = t.read_scalar()?;
    let first = first_claim(
        inst,
        &segment,
        output_weights,
        output_value,
        committed,
        &mut scratch.first_weights,
    )?;
    let mut claim = first;
    for step in 0..DEPTH {
        verify_layer(t, log_steps, step, &mut claim, scratch)?;
    }
    keccak_open(t, inst, &first, &claim, committed, input_value, scratch, out)
}

/// **`KECCAK`'s validity** (`keccakPhase`): the table's point and word evaluations into `verifyKeccak`.
#[inline(never)]
pub fn keccak_phase(
    t: &mut TState,
    layout: &LayoutW,
    evals: &[TableEvalW],
    scratch: &mut KeccakScratch,
    _scaled: &mut Scaled,
    out: &mut KeccakOutW,
) -> Option<()> {
    let e = evals.get(OP_KECCAK)?;
    verify_keccak(
        t,
        layout.table_log_heights[OP_KECCAK],
        e.point.as_slice(),
        e.values.as_slice(),
        scratch,
        out,
    )
}

// CREDIT: https://github.com/succinctlabs/flock (flock-core), MIT OR Apache-2.0.
//! Stacked batch-mixed opening for the F64-committed PCS.
//!
//! The committed witness is a stack of `2^log_n` [`F64`] words (committed via
//! [`super::whir::commit`], which only encodes and only transmits the lane blocks
//! that carry data, the stack being zero past them), and one WHIR run discharges
//!
//! - **point claims** ([`StackClaim`]): plain multilinear evaluations of
//!   aligned sub-slices of the stack (a claim's weight is `eq(low_point, .)`
//!   supported on `[offset, offset + 2^|low_point|)`, which may reach past the
//!   committed lanes),
//! - **ring-switched claims** ([`RingSwitchOpen`]): bit-MLE evaluation claims
//!   on the packed sub-block `q_keccak = stack[offset .. offset + 2^qkeccak_vars]`, which
//!   may also reach past the committed lanes,
//!   reduced per claim by [`super::ring_switch::prove_prepare`] and the
//!   deferred finish path to an inner-product
//!   claim `<q_keccak, rs_eq_ind> = sumcheck_claim` against the transparent
//!   E-valued weight `rs_eq_ind`.
//!
//! All claims are lambda-folded into ONE combined weight `b_stack` over the
//! whole stack plus one `target`, then proved by
//! `whir::recursive_prover_with_prepared_basis`. The weight is never
//! materialized over the stack: level 0's fold rounds run on its terms (see the `basis`
//! module), and only the one lane block that survives them is built. A verifier recomputes
//! the target from the claims and evaluates `MLE(b_stack)` once, at the final fold
//! point, from the closed form under "The combined weight".
//!
//! ## Transcript order
//!
//! Sample the shared linear map, then one batching challenge for both claim families, then run WHIR. The caller already bound each claim's slices and value through the transcript, so none is observed again here.
//!
//! ## The combined weight
//!
//! With `sel = offset >> qkeccak_vars` the selector coords of the q_keccak slice,
//! the lifted weight at a full-stack point `x = (x_lo, x_hi)` (split at
//! `qkeccak_vars`, LSB-first) is
//!
//! ```text
//! b(x) = eq(sel, x_hi) * sum_i lambda^i * MLE(rs_eq_ind_i)(x_lo)
//!      + sum_j lambda^(n_rs + j) * eq(claim_j, x)
//! ```
//!
//! which is exactly what a dense `b_stack` scatter would produce (each claim's
//! weight lives on its aligned slice, so scattering the low-dimensional eq /
//! rs_eq_ind tensor at the slice offset IS multiplying by the boolean
//! selector eq).
//!
//! Both families take DISJOINT power ranges of ONE challenge, as the table
//! sumcheck's xi ranges do, so every claim carries a distinct power (the
//! batching step of `thm:rbr`).

use std::borrow::Cow;

use fiat_shamir_prover::{GrindFailed, ProverState};
use primitives::field::{F64, F192, powers};

use super::ring_switch;
use super::whir::{Oracle, ProverData, TreeHash};
use verifier::{MAX_STACKED_CLAIMS, WhirConfig};

mod basis;

pub(crate) use basis::Terms;

// ---------------------------------------------------------------------------
// Claim types
// ---------------------------------------------------------------------------

/// An owning point claim folded into the stacked mixed opening.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StackClaim {
    /// `eq(low_point, .)` on the aligned slice
    /// `[offset, offset + 2^|low_point|)`; `offset` must be a multiple of
    /// `2^|low_point|`.
    Point {
        offset: usize,
        low_point: Vec<F192>,
        value: F192,
    },
}

impl StackClaim {
    #[inline]
    pub fn value(&self) -> F192 {
        let StackClaim::Point { value, .. } = self;
        *value
    }

    /// The aligned dyadic range of the stack its weight is supported on.
    fn range(&self) -> (usize, usize) {
        let StackClaim::Point { offset, low_point, .. } = self;
        (*offset, *offset + (1usize << low_point.len()))
    }
}

/// One ring-switched claim on the q_keccak sub-block: the 64 bit-slice MLEs of
/// q_keccak at `suffix_point` (see [`super::ring_switch`]), which has
/// `qkeccak_vars` coords, the same for every claim.
///
/// `s_hat_v` holds those 64 values. The caller transmits and checks them itself
/// (the Keccak reduction sends them and checks them against its last claim), so this
/// layer only binds them to the commitment. `None` asks the prover to fold the slices from the witness.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RingSwitchClaim {
    pub suffix_point: Vec<F192>,
    pub s_hat_v: Option<Vec<F192>>,
}

/// Prover-side bundle of the ring-switched claims discharged in the same
/// stacked opening as the [`StackClaim`]s. Each claim may carry its
/// precomputed `s_hat_v`.
#[derive(Clone, Debug)]
pub struct RingSwitchOpen {
    /// q_keccak's offset inside the committed stack; must be a multiple of
    /// `2^qkeccak_vars` (an aligned slice).
    pub offset: usize,
    pub claims: Vec<RingSwitchClaim>,
}

impl RingSwitchOpen {
    /// log2 of q_keccak's length in F64 words, its claims' point length; the
    /// opener slices `q_keccak = stack[offset .. offset + 2^qkeccak_vars]` (no
    /// separate copy).
    pub(crate) fn qkeccak_vars(&self) -> usize {
        self.claims.first().map_or(0, |claim| claim.suffix_point.len())
    }
}

// ---------------------------------------------------------------------------
// Prover
// ---------------------------------------------------------------------------

/// Open the committed `F64` stack: discharge every `point_claims` slice
/// evaluation AND the ring-switched q_keccak claims (`ring`) in ONE WHIR
/// run, reusing the caller's [`super::whir::commit`] output as L0.
///
/// `stack` is the committed message (not stored in [`ProverData`]), consumed: it goes once nothing reads it, after
/// level 0's fold rounds or, when the commit kept no codeword, after the L0 open. It is the `2^log_n`-word stack truncated
/// to the lane blocks that carry data, zero past them. `config.log_inv_rates[0]` must be the commit's
/// `log_inv_rate` (enforced by shape asserts inside the WHIR prover).
///
/// # Errors
///
/// [`GrindFailed`] if a query grind finds no nonce below [`fiat_shamir_prover::GRIND_TRIES`].
pub fn open_batch_mixed_whir_stacked<const N: usize, H: TreeHash<N>>(
    ps: &mut ProverState,
    log_n: usize,
    stack: Vec<F64>,
    prover_data: ProverData<N, H>,
    config: &WhirConfig,
    point_claims: &[StackClaim],
    ring: &RingSwitchOpen,
) -> Result<(), GrindFailed> {
    let qkeccak_len = 1usize << ring.qkeccak_vars();
    assert!(
        ring.offset.is_multiple_of(qkeccak_len),
        "q_keccak offset must be 2^qkeccak_vars-aligned"
    );
    assert!(
        ring.offset + qkeccak_len <= 1 << log_n,
        "q_keccak slice must fit inside the stack"
    );
    assert!(
        point_claims.iter().all(|c| c.range().1 <= 1 << log_n),
        "every claim must live inside the stack"
    );
    assert!(
        ring.claims.len() + point_claims.len() <= MAX_STACKED_CLAIMS,
        "at most MAX_STACKED_CLAIMS stacked claims"
    );
    let span = tracing::info_span!("Ring switch").entered();

    // 1. Ring-switch reduction: prepare every claim's s_hat_v (the caller bound
    //    them upstream), then sample one shared linear map.
    // The part of q_keccak the stack holds, zero past it.
    let qkeccak = &stack[ring.offset.min(stack.len())..(ring.offset + qkeccak_len).min(stack.len())];
    let mut rs_states = Vec::with_capacity(ring.claims.len());
    for claim in &ring.claims {
        assert_eq!(
            claim.suffix_point.len(),
            ring.qkeccak_vars(),
            "every ring-switch suffix point must have qkeccak_vars coords"
        );
        rs_states.push(ring_switch::prove_prepare(
            qkeccak,
            &claim.suffix_point,
            claim.s_hat_v.as_deref(),
        ));
    }
    let map_challenges = ring_switch::sample_map_challenges(ps);
    let coordinate_weights = ring_switch::build_coordinate_weights(&map_challenges);

    // 2. The ONE batching challenge both families take disjoint power ranges of. Nothing is
    //    observed first: every claim value reached the caller through a binding stream read, so
    //    the challenge already depends on all of them (`lean_vm_core::pcs::open`).
    let lambdas = powers(ps.sample(), ring.claims.len() + point_claims.len());
    let (lambdas_rs, lambdas_pd) = lambdas.split_at(ring.claims.len());

    let rs_outputs: Vec<_> = rs_states
        .into_iter()
        .zip(lambdas_rs.iter().copied())
        .map(|(state, lambda)| ring_switch::prove_finish_deferred(state, &coordinate_weights, lambda))
        .collect();
    drop(span);

    // 3. Combined target and lifted stack weight b_stack: the lambda-weighted
    //    rs_eq_ind sum scattered at the q_keccak slice, plus the point-claim
    //    eq tensors scattered at their offsets (the weight itself stays factored).
    let target = rs_outputs.iter().map(|out| out.batched_sumcheck_claim).sum::<F192>()
        + point_claims
            .iter()
            .zip(lambdas_pd)
            .map(|(claim, &lambda)| lambda * claim.value())
            .sum();

    // Level 0's fold rounds run on the weight's terms and projections of lanes onto them, so the
    // lifted weight over the stack is never built.
    let lane_vars = log_n - config.folds[0];
    let rings: Vec<_> = rs_outputs.into_iter().map(|output| output.weight).collect();
    let initial_basis = tracing::info_span!("Basis")
        .in_scope(|| basis::initial_basis(&[], &stack, log_n, lane_vars, point_claims, lambdas_pd, ring, &rings));

    // 4. One WHIR over the full stack against the combined claim (the
    //    prover takes the stack; no copy).
    let lanes = stack.len() >> lane_vars;
    super::whir::recursive_prover_with_prepared_basis(
        config,
        log_n,
        Cow::Owned(stack),
        initial_basis,
        target,
        prover_data.into(),
        lanes,
        None,
        ps,
    )
}

/// One opening of [`open_points`]: its transcript, its claims, their batching scalars, which the caller sampled after
/// binding the claims and their values, and each claim's projection onto the stack's lanes ([`project_claims`]).
pub struct PointOpening<'p> {
    pub ps: ProverState,
    pub claims: Vec<StackClaim>,
    pub scalars: Vec<F192>,
    pub projections: Vec<&'p [F192]>,
}

/// Opens the stack `stack`, committed in `oracle`, in one WHIR opening on `config` for each of `openings`, with no ring
/// switch. Each opening's transcript is the one it gives alone: several share the sweep that folds the stack's lanes.
///
/// `oracle` is owned, which a lone opening drops once nothing reads it, or borrowed, for another opening of the same
/// commitment. Each opened level-0 row carries its last `carried_lanes` words: at least the lanes `stack` holds, which
/// are the committed ones, and at most all `2^INITIAL_FOLDING_FACTOR`, the others zero. A deeper level's codeword of
/// more than `keep_deeper` bytes is not kept where its rows can be rebuilt from its message, which is kept instead;
/// with no `keep_deeper`, every one is kept.
///
/// # Panics
///
/// If an opening has more than [`MAX_STACKED_CLAIMS`] claims, a claim outside the stack, or not one scalar and one
/// projection per claim.
///
/// # Errors
///
/// [`GrindFailed`] if a query grind finds no nonce below [`fiat_shamir_prover::GRIND_TRIES`].
pub fn open_points<'a, const N: usize, H: TreeHash<N>>(
    config: &WhirConfig,
    oracle: impl Into<Oracle<'a, N, H>>,
    stack: impl Into<Cow<'a, [F64]>>,
    carried_lanes: usize,
    keep_deeper: Option<usize>,
    openings: &mut [PointOpening<'_>],
) -> Result<(), GrindFailed> {
    let (oracle, stack) = (oracle.into(), stack.into());
    let log_n = config.log_n;
    let lane_vars = log_n - config.folds[0];
    let ring = RingSwitchOpen {
        offset: 0,
        claims: Vec::new(),
    };
    let mut bases = Vec::with_capacity(openings.len());
    for opening in openings.iter_mut() {
        let PointOpening {
            claims,
            scalars,
            projections,
            ps,
        } = opening;
        assert_eq!(claims.len(), scalars.len(), "a scalar for each claim");
        assert_eq!(claims.len(), projections.len(), "a projection for each claim");
        assert!(
            claims.len() <= MAX_STACKED_CLAIMS,
            "at most MAX_STACKED_CLAIMS stacked claims"
        );
        assert!(
            claims.iter().all(|c| c.range().1 <= 1 << log_n),
            "every claim must live inside the stack"
        );
        let target = claims
            .iter()
            .zip(&*scalars)
            .map(|(claim, &scalar)| scalar * claim.value())
            .sum();
        let known: Vec<Option<&[F192]>> = projections.iter().map(|&p| Some(p)).collect();
        let basis = tracing::info_span!("Basis")
            .in_scope(|| basis::initial_basis(&known, &stack, log_n, lane_vars, claims, scalars, &ring, &[]));
        bases.push((basis, target, ps));
    }
    if let [_] = bases[..] {
        let (basis, target, ps) = bases.pop().expect("one opening");
        let prove = super::whir::recursive_prover_with_prepared_basis;
        prove(
            config,
            log_n,
            stack,
            basis,
            target,
            oracle,
            carried_lanes,
            keep_deeper,
            ps,
        )
    } else {
        super::whir::recursive_prover_many(config, log_n, &stack, bases, &oracle, carried_lanes, keep_deeper)
    }
}

/// The projection of each claim's weight onto each lane of `stack`, in one sweep of it: what [`PointOpening`] takes.
/// It depends on the stack and the claim alone, so it serves every opening of them.
pub fn project_claims(stack: &[F64], config: &WhirConfig, claims: &[StackClaim]) -> Vec<Vec<F192>> {
    let lane_vars = config.log_n - config.folds[0];
    let ring = RingSwitchOpen {
        offset: 0,
        claims: Vec::new(),
    };
    let ones = vec![F192::ONE; claims.len()];
    let basis = basis::initial_basis(&[], stack, config.log_n, lane_vars, claims, &ones, &ring, &[]);
    let rows = basis.terms.project(stack);
    (0..claims.len())
        .map(|c| rows.chunks_exact(claims.len()).map(|row| row[c]).collect())
        .collect()
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{Rng, SeedableRng, rngs::StdRng};

    use crate::whir::tests::{fold_ref, msg_ref};
    use crate::whir_lanes::LaneRounds;

    /// The level-0 rounds on a projected basis must send the messages of the dense rounds on the transposed stack and
    /// dense weight, and leave the same lane and weight, across claims inside
    /// one lane and spanning lanes, strides above the lane bit, shared and distinct points, one over the whole stack
    /// past its lanes, and a q_keccak ring both spanning lanes and selected by lane bits, over a stack with runs of
    /// equal blocks.
    #[test]
    fn projected_lane_rounds_match_the_dense_rounds() {
        const LANE_ROUNDS: usize = 6;
        let mut rng = StdRng::seed_from_u64(0xBA515);
        for (lane_vars, lanes_count, qkeccak_vars) in [
            (6usize, 1usize, 6usize),
            (6, 3, 7),
            (8, 13, 10),
            (8, 13, 8),
            (8, 5, 6),
            (10, 37, 12),
            (12, 5, 13),
            // Sixteen blocks a lane: the claims' sums run eight blocks at a time.
            (14, 3, 15),
            // Sixty-four blocks a lane: runs of equal blocks cross the projection's sweeps and the lane fold's tasks.
            (16, 3, 17),
        ] {
            let lane_block = 1usize << lane_vars;
            let mut stack: Vec<F64> = (0..lanes_count * lane_block).map(|_| rng.random()).collect();
            // Runs of equal blocks across lane boundaries and the lane fold's tasks, changing in some lanes only.
            let block = 1usize << basis::LOW_VARS;
            for b in (1..stack.len() / block).filter(|&b| b % 5 != 0 && b % 7 != 3) {
                stack.copy_within((b - 1) * block..b * block, b * block);
            }
            let qkeccak_len = 1usize << qkeccak_vars;
            for offset in [0, qkeccak_len] {
                if offset + qkeccak_len > stack.len() {
                    continue;
                }
                let ring = RingSwitchOpen {
                    offset,
                    claims: (0..2)
                        .map(|_| RingSwitchClaim {
                            suffix_point: (0..qkeccak_vars).map(|_| rng.random()).collect(),
                            s_hat_v: None,
                        })
                        .collect(),
                };
                let coordinates = rng.random();
                let rs_outputs: Vec<_> = ring
                    .claims
                    .iter()
                    .map(|claim| {
                        let state =
                            ring_switch::prove_prepare(&stack[offset..offset + qkeccak_len], &claim.suffix_point, None);
                        ring_switch::prove_finish_deferred(state, &coordinates, rng.random())
                    })
                    .collect();
                let last_lane = (lanes_count - 1) * lane_block;
                let shared: Vec<F192> = (0..lane_vars).map(|_| rng.random()).collect();
                // Two claims on one low point at separated offsets: a pattern active on some blocks only.
                let separated: Vec<F192> = (0..10).map(|_| rng.random()).collect();
                let mut shapes = vec![
                    (1024, 10, Some(separated.clone())),
                    (6144, 10, Some(separated)),
                    (offset, qkeccak_vars, None),
                    (offset, qkeccak_vars, None),
                    (last_lane, lane_vars, Some(shared.clone())),
                    (0, lane_vars, Some(shared)),
                    (last_lane, lane_vars, None),
                    (8, 3, None),
                    (8, 3, None),
                    (0, 0, None),
                    (last_lane + 4, 2, None),
                ];
                for spanned in 1..=2 {
                    if lanes_count >= 1 << spanned {
                        shapes.push((0, lane_vars + spanned, None));
                    }
                }
                shapes.retain(|&(offset, vars, _)| offset + (1 << vars) <= stack.len());
                // The whole stack, past the committed lanes.
                shapes.push((0, lane_vars + LANE_ROUNDS, None));
                let claims: Vec<_> = shapes
                    .into_iter()
                    .map(|(offset, vars, point)| StackClaim::Point {
                        offset,
                        low_point: point.unwrap_or_else(|| (0..vars).map(|_| rng.random()).collect()),
                        value: rng.random(),
                    })
                    .collect();
                let lambdas: Vec<F192> = (0..claims.len()).map(|_| rng.random()).collect();

                // Oracle: the dense weight written out naively, one eq entry at a time.
                let mut dense = vec![F192::ZERO; lane_block << LANE_ROUNDS];
                ring_switch::combine_deferred_chunk(&rs_outputs, &mut dense[offset..offset + qkeccak_len]);
                for (claim, &lambda) in claims.iter().zip(&lambdas) {
                    let StackClaim::Point { offset, low_point, .. } = claim;
                    for j in 0..1usize << low_point.len() {
                        let w = low_point.iter().enumerate().fold(lambda, |w, (i, &p_i)| {
                            w * if (j >> i) & 1 == 1 { p_i } else { F192::ONE + p_i }
                        });
                        dense[offset + j] += w;
                    }
                }

                let rings: Vec<_> = rs_outputs.iter().map(|output| output.weight.clone()).collect();
                let projected = basis::initial_basis(
                    &[],
                    &stack,
                    lane_vars + LANE_ROUNDS,
                    lane_vars,
                    &claims,
                    &lambdas,
                    &ring,
                    &rings,
                );
                let mut lanes = LaneRounds::new(Cow::Owned(stack.clone()), projected, lane_block);
                let context =
                    format!("lane_vars={lane_vars}, lanes={lanes_count}, qkeccak_vars={qkeccak_vars}, offset={offset}");
                // The reference: the stack and the weight coefficient by coefficient, lanes interleaved, the stack's
                // absent ones zero.
                let stride = 1usize << LANE_ROUNDS;
                let transpose = |v: &dyn Fn(usize) -> F192| -> Vec<F192> {
                    (0..lane_block * stride)
                        .map(|i| v(i % stride * lane_block + i / stride))
                        .collect()
                };
                let mut f = transpose(&|i| stack.get(i).map_or(F192::ZERO, |&word| F192::from(word)));
                let mut w = transpose(&|i| dense[i]);
                for round in 0..LANE_ROUNDS {
                    let r = rng.random();
                    assert_eq!(lanes.message(), msg_ref(&f, &w), "{context}, round {round}");
                    (f, w) = (fold_ref(&f, r), fold_ref(&w, r));
                    lanes.fold(r);
                }
                let (p, b, _) = lanes.finish(false);
                assert_eq!(p, f, "{context}, lane");
                assert_eq!(b, w, "{context}, weight");
            }
        }
    }
}

//! Deferred evaluation of a recursion circuit's registered structure columns (`W = RegisteredStack`).
//!
//! When a recursion circuit verifies child proofs of a circuit with registered structure columns, evaluating each
//! column's multilinear extension inside the parent circuit would cost work linear in the child's size.
//! Instead, each child verifier emits its claimed registered column evaluations as `FreshRegistered`, and this
//! module batches any combination of fresh child claims and carried [`DeferredWiringClaim`]s into a single evaluation
//! claim `(w_point, W(w_point))` via a degree-two product sumcheck over `W`, discharged natively at the root.

use std::collections::BTreeMap;

use fiat_shamir::{ProverState, Sequential};
use verifier::circuit::{Circuit, RegisteredStack};
use verifier::{Digest, E, K, grinding_bits};

fn native_powers(x: E, n: usize) -> Vec<E> {
    let mut out = Vec::with_capacity(n);
    let mut cur = ONE;
    for _ in 0..n {
        out.push(cur);
        cur *= x;
    }
    out
}

fn native_eq_kernel(point: &[E]) -> Vec<E> {
    let mut out = vec![ZERO; 1usize << point.len()];
    out[0] = ONE;
    for (k, &r) in point.iter().enumerate() {
        let (low, high) = out[..2 << k].split_at_mut(1 << k);
        for (v, h) in low.iter_mut().zip(high) {
            *h = *v * r;
            *v += *h;
        }
    }
    out
}

use super::arith::{dot, eq_bits, eq_eval, powers};
use super::builder::{Builder, ONE, Var, ZERO};
use super::transcript::{Source, Transcript};
use super::verify::{FreshRegistered, sumcheck};

/// Domain separator for the deferred wiring batching transcript.
pub const DEFERRED_WIRING_LABEL: &[u8] = b"leancircuit/deferred-wiring/v1";

/// Fixed 32-byte Fiat-Shamir IV for the deferred wiring batching transcript.
pub fn deferred_wiring_iv() -> Digest {
    Digest(keccak256::hash(DEFERRED_WIRING_LABEL))
}

/// Convert a 32-byte digest into two `E` scalars (four `K` limbs in little-endian word order).
pub fn digest_to_scalars(digest: Digest) -> [E; 2] {
    let [w0, w1, w2, w3] = digest.words();
    [E::new(w0, w1), E::new(w2, w3)]
}

/// One deferred evaluation claim `W(point) == value` on a circuit's [`RegisteredStack`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeferredWiringClaim {
    /// Evaluation point (LSB-first, length `stack.vars`).
    pub point: Vec<E>,
    /// Claimed value `W(point)`.
    pub value: E,
}

impl DeferredWiringClaim {
    /// The trivial leaf claim `(0..0, W(0..0))`.
    pub fn leaf(stack: &RegisteredStack, circuit: &Circuit) -> Self {
        Self {
            point: vec![ZERO; stack.vars],
            value: stack.value_at_zero(circuit),
        }
    }

    /// Recompute `W(point)` natively from `circuit` (fast-pathing the all-zero point).
    pub fn recompute(stack: &RegisteredStack, circuit: &Circuit, point: Vec<E>) -> Self {
        assert_eq!(point.len(), stack.vars, "deferred wiring point length");
        let value = if point.iter().all(|&x| x == ZERO) {
            stack.value_at_zero(circuit)
        } else {
            stack.evaluate(circuit, &point)
        };
        Self { point, value }
    }
}

/// Concrete fresh registered-column claim for host-side batching proof generation.
#[derive(Clone, Debug)]
pub struct FreshWiringInput {
    /// Optional active gate value (`None` = unconditionally active, `Some(ONE)` = active, `Some(ZERO)` = inactive).
    pub active: Option<E>,
    /// Child's table sumcheck evaluation point (LSB-first).
    pub table_point: Vec<E>,
    /// Claimed evaluation of each registered column in `RegisteredStack::slots` order.
    pub evals: Vec<E>,
}

/// Concrete carried deferred claim for host-side batching proof generation.
#[derive(Clone, Debug)]
pub struct CarriedWiringInput {
    /// Optional active gate value (`None` = unconditionally active, `Some(ONE)` = active, `Some(ZERO)` = inactive).
    pub active: Option<E>,
    /// Carried claim `(point, value)`.
    pub claim: DeferredWiringClaim,
}

/// In-circuit fresh registered-column claim fed into [`verify_deferred_batch`].
#[derive(Clone, Debug)]
pub struct FreshWiringVars {
    /// Optional boolean gate wire (`None` = always active).
    pub active: Option<Var>,
    /// The child verifier's deferred registered column claims.
    pub fresh: FreshRegistered,
}

/// In-circuit carried deferred claim fed into [`verify_deferred_batch`].
#[derive(Clone, Debug)]
pub struct CarriedWiringVars {
    /// Optional boolean gate wire (`None` = always active).
    pub active: Option<Var>,
    /// Carried evaluation point wires (length `stack.vars`).
    pub point: Vec<Var>,
    /// Carried evaluation value wire.
    pub value: Var,
}

/// Parallel evaluation of `W(point)` from a pre-materialized `w_base` slice (`w_base.len() == 1 << point.len()`).
pub fn evaluate_w_parallel(w_base: &[K], point: &[E]) -> E {
    let n = point.len();
    assert_eq!(w_base.len(), 1usize << n, "w_base length matches 2^point.len()");
    if n == 0 {
        return E::from(w_base[0]);
    }
    if point.iter().all(|&x| x == ZERO) {
        return E::from(w_base[0]);
    }
    let mid = n / 2;
    let lo_len = 1usize << mid;
    let hi_len = 1usize << (n - mid);
    let eq_lo = native_eq_kernel(&point[..mid]);
    let eq_hi = native_eq_kernel(&point[mid..]);
    if hi_len < 16 {
        let mut total = ZERO;
        for (hi, &eh) in eq_hi.iter().enumerate() {
            let slice = &w_base[hi * lo_len..(hi + 1) * lo_len];
            let mut inner = ZERO;
            for (&w, &el) in slice.iter().zip(&eq_lo) {
                inner += el * w;
            }
            total += eh * inner;
        }
        return total;
    }
    parallel::fold_reduce(
        hi_len,
        || ZERO,
        |acc, hi| {
            let slice = &w_base[hi * lo_len..(hi + 1) * lo_len];
            let mut inner = ZERO;
            for (&w, &el) in slice.iter().zip(&eq_lo) {
                inner += el * w;
            }
            *acc += eq_hi[hi] * inner;
        },
        |a, b| a + b,
    )
}

/// Prove the batching sumcheck over `W = stack.materialize(circuit)` combining `fresh` and `carried` into one reduced
/// [`DeferredWiringClaim`].
///
/// Returns `(stream, reduced)`, where `stream` feeds `StreamSource` inside [`verify_deferred_batch`].
pub fn prove_deferred_batch(
    stack: &RegisteredStack,
    circuit: &Circuit,
    fresh: &[FreshWiringInput],
    carried: &[CarriedWiringInput],
) -> (Vec<E>, DeferredWiringClaim) {
    let w_base = stack.materialize(circuit);
    prove_deferred_batch_with_w(stack, &w_base, fresh, carried)
}

/// Prove the batching sumcheck over a pre-materialized `w_base` slice (`stack.materialize(circuit)`), parallelized
/// across the thread pool.
pub fn prove_deferred_batch_with_w(
    stack: &RegisteredStack,
    w_base: &[K],
    fresh: &[FreshWiringInput],
    carried: &[CarriedWiringInput],
) -> (Vec<E>, DeferredWiringClaim) {
    let k_reg = stack.vars;
    let n_slots = stack.slots.len();
    let n_terms = fresh.len() + carried.len();
    assert!(n_terms > 0, "deferred batch requires at least one claim");
    assert!(n_slots > 0, "deferred batch requires registered columns");
    assert_eq!(w_base.len(), 1usize << k_reg, "w_base length matches RegisteredStack");

    let mut prover: ProverState<E, Sequential> = ProverState::new(deferred_wiring_iv().words(), [0u64; 4]);

    // 1] Observe every claim in the exact order `verify_deferred_batch` does.
    for f in fresh {
        assert_eq!(f.evals.len(), n_slots);
        if let Some(a) = f.active {
            prover.add_scalar(a);
        }
        for &p in &f.table_point {
            prover.add_scalar(p);
        }
        for &e in &f.evals {
            prover.add_scalar(e);
        }
    }
    for c in carried {
        assert_eq!(c.claim.point.len(), k_reg);
        if let Some(a) = c.active {
            prover.add_scalar(a);
        }
        for &p in &c.claim.point {
            prover.add_scalar(p);
        }
        prover.add_scalar(c.claim.value);
    }

    // 2] Sample combiners `alpha` (across registered slots) and `lam` (across claims).
    let alpha = if !fresh.is_empty() && n_slots > 1 {
        prover.grind(grinding_bits((n_slots - 1) as u128));
        prover.sample()
    } else {
        ONE
    };
    let alpha_pows = native_powers(alpha, n_slots);

    let lam = if n_terms > 1 {
        prover.grind(grinding_bits((n_terms - 1) as u128));
        prover.sample()
    } else {
        ONE
    };
    let lam_pows = native_powers(lam, n_terms);

    let fresh_weights: Vec<E> = fresh
        .iter()
        .enumerate()
        .map(|(i, f)| f.active.map_or(lam_pows[i], |a| a * lam_pows[i]))
        .collect();
    let carried_weights: Vec<E> = carried
        .iter()
        .enumerate()
        .map(|(j, c)| {
            c.active
                .map_or(lam_pows[fresh.len() + j], |a| a * lam_pows[fresh.len() + j])
        })
        .collect();

    // Fast path: when no claim is active (`Q == 0` identically), every round polynomial is `(0, 0)` and we only need
    // `W(challenges)` at the end without allocating `Q` or folding `W`.
    let any_active = fresh_weights.iter().any(|&w| w != ZERO) || carried_weights.iter().any(|&w| w != ZERO);
    if !any_active {
        let mut challenges = Vec::with_capacity(k_reg);
        for _ in 0..k_reg {
            prover.add_scalar(ZERO);
            prover.add_scalar(ZERO);
            prover.grind(grinding_bits(2));
            challenges.push(prover.sample());
        }
        let w_star = evaluate_w_parallel(w_base, &challenges);
        let mut stream = prover.into_proof().stream;
        stream.push(w_star);
        return (
            stream,
            DeferredWiringClaim {
                point: challenges,
                value: w_star,
            },
        );
    }

    // 3] Build the combined weight table `Q` over `{0, 1}^{k_reg}` in parallel.
    let q_len = 1usize << k_reg;
    let mut q = parallel::filled(q_len, ZERO);

    for (f, &weight) in fresh.iter().zip(&fresh_weights) {
        if weight == ZERO {
            continue;
        }
        let mut kernels: BTreeMap<usize, Vec<E>> = BTreeMap::new();
        for slot in &stack.slots {
            let h = slot.placement.variables;
            kernels
                .entry(h)
                .or_insert_with(|| native_eq_kernel(&f.table_point[..h]));
        }
        for (slot_idx, slot) in stack.slots.iter().enumerate() {
            let scale = weight * alpha_pows[slot_idx];
            if scale == ZERO {
                continue;
            }
            let h = slot.placement.variables;
            let start = slot.placement.index as usize;
            let kernel = &kernels[&h];
            let dst = &mut q[start..start + kernel.len()];
            if kernel.len() >= 1 << 13 {
                parallel::chunks_mut(dst, 1 << 12, |chunk_idx, chunk| {
                    let base = chunk_idx << 12;
                    for (k, slot_q) in chunk.iter_mut().enumerate() {
                        *slot_q += scale * kernel[base + k];
                    }
                });
            } else {
                for (slot_q, &eq_val) in dst.iter_mut().zip(kernel) {
                    *slot_q += scale * eq_val;
                }
            }
        }
    }
    for (c, &weight) in carried.iter().zip(&carried_weights) {
        if weight == ZERO {
            continue;
        }
        let mid = k_reg / 2;
        let lo_len = 1usize << mid;
        let eq_lo = native_eq_kernel(&c.claim.point[..mid]);
        let eq_hi = native_eq_kernel(&c.claim.point[mid..]);
        if q_len >= 1 << 13 {
            parallel::chunks_mut(&mut q, lo_len, |hi, chunk| {
                let scale = weight * eq_hi[hi];
                for (slot_q, &el) in chunk.iter_mut().zip(&eq_lo) {
                    *slot_q += scale * el;
                }
            });
        } else {
            for (hi, &eh) in eq_hi.iter().enumerate() {
                let scale = weight * eh;
                let dst = &mut q[hi * lo_len..(hi + 1) * lo_len];
                for (slot_q, &el) in dst.iter_mut().zip(&eq_lo) {
                    *slot_q += scale * el;
                }
            }
        }
    }

    // 4] Degree-2 product sumcheck over `k_reg` LSB-first rounds: `sum_x W(x) * Q(x)`.
    const PAR_MIN_HALF: usize = 1 << 13;
    const CHUNK: usize = 1 << 12;
    let mut challenges = Vec::with_capacity(k_reg);
    let mut w_e: Vec<E> = Vec::new();
    for round in 0..k_reg {
        let half = 1usize << (k_reg - 1 - round);
        let (c0, c2) = if round == 0 {
            if half >= PAR_MIN_HALF {
                let n_chunks = half / CHUNK;
                parallel::fold_reduce(
                    n_chunks,
                    || (ZERO, ZERO),
                    |(s0, s2), ci| {
                        let start = ci * CHUNK;
                        for j in start..start + CHUNK {
                            let (w0, w1) = (w_base[2 * j], w_base[2 * j + 1]);
                            let (q0, q1) = (q[2 * j], q[2 * j + 1]);
                            *s0 += q0 * w0;
                            *s2 += (q0 + q1) * (w0 + w1);
                        }
                    },
                    |(a0, a2), (b0, b2)| (a0 + b0, a2 + b2),
                )
            } else {
                let mut c0 = ZERO;
                let mut c2 = ZERO;
                for j in 0..half {
                    let (w0, w1) = (w_base[2 * j], w_base[2 * j + 1]);
                    let (q0, q1) = (q[2 * j], q[2 * j + 1]);
                    c0 += q0 * w0;
                    c2 += (q0 + q1) * (w0 + w1);
                }
                (c0, c2)
            }
        } else if half >= PAR_MIN_HALF {
            let n_chunks = half / CHUNK;
            parallel::fold_reduce(
                n_chunks,
                || (ZERO, ZERO),
                |(s0, s2), ci| {
                    let start = ci * CHUNK;
                    for j in start..start + CHUNK {
                        let (w0, w1) = (w_e[2 * j], w_e[2 * j + 1]);
                        let (q0, q1) = (q[2 * j], q[2 * j + 1]);
                        *s0 += w0 * q0;
                        *s2 += (w0 + w1) * (q0 + q1);
                    }
                },
                |(a0, a2), (b0, b2)| (a0 + b0, a2 + b2),
            )
        } else {
            let mut c0 = ZERO;
            let mut c2 = ZERO;
            for j in 0..half {
                let (w0, w1) = (w_e[2 * j], w_e[2 * j + 1]);
                let (q0, q1) = (q[2 * j], q[2 * j + 1]);
                c0 += w0 * q0;
                c2 += (w0 + w1) * (q0 + q1);
            }
            (c0, c2)
        };
        prover.add_scalar(c0);
        prover.add_scalar(c2);
        prover.grind(grinding_bits(2));
        let r = prover.sample();
        challenges.push(r);

        if round == 0 {
            if half >= PAR_MIN_HALF {
                let mut next_w = parallel::filled(half, ZERO);
                parallel::chunks_mut(&mut next_w, CHUNK, |ci, chunk| {
                    let start = ci * CHUNK;
                    for (k, dst) in chunk.iter_mut().enumerate() {
                        let j = start + k;
                        let (w0, w1) = (w_base[2 * j], w_base[2 * j + 1]);
                        *dst = E::from(w0) + r * (w0 + w1);
                    }
                });
                w_e = next_w;
            } else {
                w_e = (0..half)
                    .map(|j| {
                        let (w0, w1) = (w_base[2 * j], w_base[2 * j + 1]);
                        E::from(w0) + r * (w0 + w1)
                    })
                    .collect();
            }
        } else if half >= PAR_MIN_HALF {
            let mut next_w = parallel::filled(half, ZERO);
            parallel::chunks_mut(&mut next_w, CHUNK, |ci, chunk| {
                let start = ci * CHUNK;
                for (k, dst) in chunk.iter_mut().enumerate() {
                    let j = start + k;
                    let (w0, w1) = (w_e[2 * j], w_e[2 * j + 1]);
                    *dst = w0 + r * (w0 + w1);
                }
            });
            w_e = next_w;
        } else {
            for j in 0..half {
                let (w0, w1) = (w_e[2 * j], w_e[2 * j + 1]);
                w_e[j] = w0 + r * (w0 + w1);
            }
            w_e.truncate(half);
        }

        if half >= PAR_MIN_HALF {
            let mut next_q = parallel::filled(half, ZERO);
            parallel::chunks_mut(&mut next_q, CHUNK, |ci, chunk| {
                let start = ci * CHUNK;
                for (k, dst) in chunk.iter_mut().enumerate() {
                    let j = start + k;
                    let (q0, q1) = (q[2 * j], q[2 * j + 1]);
                    *dst = q0 + r * (q0 + q1);
                }
            });
            q = next_q;
        } else {
            for j in 0..half {
                let (q0, q1) = (q[2 * j], q[2 * j + 1]);
                q[j] = q0 + r * (q0 + q1);
            }
            q.truncate(half);
        }
    }

    let w_star = if k_reg == 0 { E::from(w_base[0]) } else { w_e[0] };
    let mut stream = prover.into_proof().stream;
    stream.push(w_star);
    (
        stream,
        DeferredWiringClaim {
            point: challenges,
            value: w_star,
        },
    )
}

/// Verify a deferred wiring batching sumcheck inside the recursion circuit.
///
/// Returns `(challenges, w_star)`, the single reduced evaluation claim on `stack` to be bound into the parent node's
/// statement digest and discharged at the root.
pub fn verify_deferred_batch(
    b: &mut Builder,
    stack: &RegisteredStack,
    fresh: &[FreshWiringVars],
    carried: &[CarriedWiringVars],
    source: &mut dyn Source,
) -> (Vec<Var>, Var) {
    let k_reg = stack.vars;
    let n_slots = stack.slots.len();
    let n_terms = fresh.len() + carried.len();
    assert!(n_terms > 0, "deferred batch requires at least one claim");
    assert!(n_slots > 0, "deferred batch requires registered columns");

    b.scope("deferred wiring");
    let iv = digest_to_scalars(deferred_wiring_iv()).map(Var::constant);
    let mut tx = Transcript::from_wires(b, source, iv, [Var::zero(), Var::zero()]);

    // 1] Observe every claim in the transcript.
    for f in fresh {
        assert_eq!(f.fresh.evals.len(), n_slots);
        if let Some(a) = &f.active {
            tx.observe_var(b, a);
        }
        for p in &f.fresh.table_point {
            tx.observe_var(b, p);
        }
        for e in &f.fresh.evals {
            tx.observe_var(b, e);
        }
    }
    for c in carried {
        assert_eq!(c.point.len(), k_reg);
        if let Some(a) = &c.active {
            tx.observe_var(b, a);
        }
        for p in &c.point {
            tx.observe_var(b, p);
        }
        tx.observe_var(b, &c.value);
    }

    // 2] Sample `alpha` and `lam` and form the combined sumcheck target.
    let alpha = if !fresh.is_empty() && n_slots > 1 {
        tx.grind(b, grinding_bits((n_slots - 1) as u128));
        tx.sample(b)
    } else {
        Var::one()
    };
    let alpha_pows = powers(b, &alpha, n_slots);

    let lam = if n_terms > 1 {
        tx.grind(b, grinding_bits((n_terms - 1) as u128));
        tx.sample(b)
    } else {
        Var::one()
    };
    let lam_pows = powers(b, &lam, n_terms);

    let mut fresh_weights = Vec::with_capacity(fresh.len());
    let mut target = Var::zero();
    for (i, f) in fresh.iter().enumerate() {
        let w = match &f.active {
            None => lam_pows[i].clone(),
            Some(a) => b.mul(a, &lam_pows[i]),
        };
        let folded = dot(b, &alpha_pows, &f.fresh.evals);
        target = b.mul_add(&w, &folded, &target);
        fresh_weights.push(w);
    }
    let mut carried_weights = Vec::with_capacity(carried.len());
    for (j, c) in carried.iter().enumerate() {
        let w = match &c.active {
            None => lam_pows[fresh.len() + j].clone(),
            Some(a) => b.mul(a, &lam_pows[fresh.len() + j]),
        };
        target = b.mul_add(&w, &c.value, &target);
        carried_weights.push(w);
    }

    // 3] Run the `k_reg`-round degree-2 sumcheck.
    let (challenges, final_claim) = sumcheck(b, &mut tx, target, 3, &vec![None; k_reg]);
    let w_star = tx.hint_scalar(b);

    // 4] Evaluate `Q(challenges)` in-circuit.
    // Group registered slots by table height so `eq_eval(table_point[..h], challenges[..h])` and the
    // height-grouped selector sum `sum alpha^slot * eq_above` are each computed once.
    let mut by_height: BTreeMap<usize, Vec<(usize, u64)>> = BTreeMap::new();
    for (slot_idx, slot) in stack.slots.iter().enumerate() {
        let h = slot.placement.variables;
        by_height
            .entry(h)
            .or_default()
            .push((slot_idx, slot.placement.index >> h));
    }

    let mut sel_sums: Vec<(usize, Var)> = Vec::with_capacity(by_height.len());
    if !fresh.is_empty() {
        for (h, group) in &by_height {
            let mut sum = Var::zero();
            for &(slot_idx, selector) in group {
                let eq_above = eq_bits(b, selector, &challenges[*h..]);
                sum = b.mul_add(&alpha_pows[slot_idx], &eq_above, &sum);
            }
            sel_sums.push((*h, sum));
        }
    }

    let mut q_at_r = Var::zero();
    for (f, weight) in fresh.iter().zip(&fresh_weights) {
        let mut q_i = Var::zero();
        for (h, sel_sum) in &sel_sums {
            let eq_low = eq_eval(b, &f.fresh.table_point[..*h], &challenges[..*h]);
            q_i = b.mul_add(&eq_low, sel_sum, &q_i);
        }
        q_at_r = b.mul_add(weight, &q_i, &q_at_r);
    }
    for (c, weight) in carried.iter().zip(&carried_weights) {
        let eq_c = eq_eval(b, &c.point, &challenges);
        q_at_r = b.mul_add(weight, &eq_c, &q_at_r);
    }

    b.assert_mul_add_zero(&w_star, &q_at_r, &final_claim, "deferred wiring sumcheck terminal");
    tx.finish(b);
    (challenges, w_star)
}

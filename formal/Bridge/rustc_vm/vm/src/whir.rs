//! The stacked opening (`NativeVm/Model/Whir.lean`), with the ladder of the statement's
//! parameter table (`Whir.ladder`).

use crate::buf::Buf;
pub use crate::data::{INITIAL_FOLD, LEVEL_CAP, QUERY_CAP};
use crate::data::{
    INITIAL_REDUCTION, MAX_LOG_INV_RATE, MAX_STACKED_CLAIMS, MIN_LOG_INV_RATE, QUERY_GRINDING_BITS, QUERY_LEVELS,
    QUERY_TABLE, RESIDUAL_MAX_LOG, SUBSEQUENT_FOLD, SUBSEQUENT_REDUCTION,
};
use crate::field::{EW, ONE, ZERO, eq_eval, kinv, kmul, ksquare, multilinear_eval, powers};
use crate::keccak_gkr::KeccakOutW;
use crate::layout::{LayoutW, MAX_LOG_STACK, MIN_LOG_STACK, QKECCAK};
use crate::ring_switch::RingW;
use crate::stack::{ClaimsW, EqClaimW, STACK_CAP, column_weight, level_shape, on_stack, ring_claim_weight};
use crate::transcript::{MAX_LEAF_WORDS, MerkleW, Rows, TState, require};

/// One pair of glued claims per non-final level.
const GLUED_CAP: usize = LEVEL_CAP - 1;
/// `stackClaimCap`: the ring-switched claim, every column claim, the out-of-domain one.
pub const STACK_CLAIM_CAP: usize = crate::stack::CLAIM_CAP + 2;
/// The lanes of an opened row: `2^initialFold` at level `0`.
const LANE_CAP: usize = 1 << INITIAL_FOLD;
/// The final level's residual polynomial, `2^μ` scalars.
const FOLDED_CAP: usize = 1 << RESIDUAL_MAX_LOG;
/// The roots of `subspaceRoots μ`, `μ + 1`.
const ROOT_CAP: usize = MAX_LOG_STACK + 1;

/// `Whir.Level`: its fold rounds, its rate exponent, its query count.
#[derive(Clone, Copy, Default)]
#[repr(C)]
pub struct Level {
    pub fold: usize,
    pub log_inv_rate: usize,
    pub queries: usize,
}

/// `Whir.ladder μ logInvRate`: the levels and their count; `None` outside the window or when the
/// table has not one count per level. The geometry is `ladderShape` (`levelsFrom`).
#[inline(never)]
pub fn ladder(mu: usize, log_inv_rate: usize) -> Option<([Level; LEVEL_CAP], usize)> {
    require(
        (MIN_LOG_STACK..=MAX_LOG_STACK).contains(&mu) && (MIN_LOG_INV_RATE..=MAX_LOG_INV_RATE).contains(&log_inv_rate),
    )?;
    let mut levels = [Level::default(); LEVEL_CAP];
    let mut n = 0;
    let mut push = |fold, rate| -> Option<()> {
        *levels.get_mut(n)? = Level {
            fold,
            log_inv_rate: rate,
            queries: 0,
        };
        n += 1;
        Some(())
    };
    push(INITIAL_FOLD, log_inv_rate)?;
    // `levelsFrom μ (μ - initialFold) initialFold logInvRate initialReduction`.
    let (mut remaining, mut prev_fold, mut prev_rate, mut reduction) =
        (mu - INITIAL_FOLD, INITIAL_FOLD, log_inv_rate, INITIAL_REDUCTION);
    for _ in 0..mu {
        if remaining <= RESIDUAL_MAX_LOG {
            break;
        }
        let rate = (prev_rate + prev_fold).saturating_sub(reduction);
        let fold = SUBSEQUENT_FOLD.min(remaining);
        push(fold, rate)?;
        (remaining, prev_fold, prev_rate, reduction) = (remaining - fold, fold, rate, SUBSEQUENT_REDUCTION);
    }
    let rate_index = log_inv_rate - MIN_LOG_INV_RATE;
    let stack_index = mu - MIN_LOG_STACK;
    let row = QUERY_TABLE.get(rate_index)?.get(stack_index)?;
    let count = *QUERY_LEVELS.get(rate_index)?.get(stack_index)?;
    require(count == n)?;
    for (level, &q) in levels.iter_mut().zip(row).take(n) {
        level.queries = q as usize;
    }
    Some((levels, n))
}

/// `queryBits c shift depth`: low `depth` bits at `shift` in the 192-bit challenge.
#[inline(never)]
fn query_bits(c: EW, shift: usize, depth: usize) -> u64 {
    let v = match shift {
        0 => c.c0,
        1..=63 => (c.c0 >> shift) | (c.c1 << (64 - shift)),
        64 => c.c1,
        65..=127 => (c.c1 >> (shift - 64)) | (c.c2 << (128 - shift)),
        128..=191 => c.c2 >> (shift - 128),
        _ => 0,
    };
    if depth >= 64 { v } else { v & ((1u64 << depth) - 1) }
}

/// `192 / d` for `d ≤ 192` (`0` at `0`), by table: no division instruction (`div`), which Kraken's
/// x86-64 lacks.
const PER_CHALLENGE: [u8; 193] = {
    let mut table = [0u8; 193];
    let mut d = 1;
    while d < 193 {
        table[d] = (192 / d) as u8;
        d += 1;
    }
    table
};

/// `sampleQueries depth count` (`sampleQueriesAux`).
#[inline(never)]
fn sample_queries(t: &mut TState, depth: usize, count: usize, out: &mut Buf<u64, QUERY_CAP>) -> Option<()> {
    out.clear();
    let per_challenge = PER_CHALLENGE.get(depth).copied().unwrap_or(0) as usize;
    let mut remaining = count;
    for _ in 0..count {
        if remaining == 0 {
            break;
        }
        let c = t.sample_challenge();
        let n = per_challenge.min(remaining);
        for i in 0..n {
            out.push(query_bits(c, i * depth, depth))?;
        }
        remaining -= n;
    }
    Some(())
}

/// `lanesOf`: an opened row's lanes into `out`, level 0's leaf then the zero lanes it leaves out, a deeper
/// level's by `extRow`; their count.
#[inline(never)]
fn lanes_of(index: usize, row: &[u64], out: &mut [EW; LANE_CAP]) -> Option<usize> {
    if index == 0 {
        let (lanes, zeros) = out.split_at_mut_checked(row.len())?;
        for (lane, &w) in lanes.iter_mut().zip(row) {
            *lane = EW::of_k(w);
        }
        zeros.fill(ZERO);
        Some(LANE_CAP)
    } else {
        let (words, _) = row.as_chunks::<3>();
        let n = words.len();
        let lanes = out.get_mut(..n)?;
        for (lane, &[c0, c1, c2]) in lanes.iter_mut().zip(words) {
            *lane = EW::new(c0, c1, c2);
        }
        Some(n)
    }
}

/// `subspaceTable μ`: `subspaceRoots μ` with their inverses.
#[inline(never)]
fn subspace_table(mu: usize) -> Option<Buf<(u64, u64), ROOT_CAP>> {
    let mut layer = [0u64; ROOT_CAP];
    let layer = layer.get_mut(..mu)?;
    for (i, v) in layer.iter_mut().enumerate() {
        *v = 1u64 << (i + 1);
    }
    let mut table = Buf {
        len: 0,
        items: [(0u64, 0u64); ROOT_CAP],
    };
    table.push((1, kinv(1)))?;
    // `subspaceRoots`: square-and-shift the layer by the last root, pop the next root.
    let (mut last, mut start) = (1u64, 0usize);
    for _ in 0..mu {
        let rest = layer.get_mut(start..).unwrap_or(&mut []);
        for v in rest.iter_mut() {
            *v = ksquare(*v) ^ kmul(last, *v);
        }
        match rest.first() {
            Some(&root) => {
                table.push((root, kinv(root)))?;
                last = root;
                start += 1;
            }
            None => break,
        }
    }
    Some(table)
}

/// `subspaceAtTable table x`: `What_i(x)`, then `W_(i+1) = W_i² + W_i(β_i)·W_i`.
#[inline(never)]
fn subspace_at_table(table: &[(u64, u64)], x: u64) -> Buf<u64, ROOT_CAP> {
    let mut what = Buf {
        len: 0,
        items: [0u64; ROOT_CAP],
    };
    let mut w = x;
    for (slot, &(root, inverse)) in what.items.iter_mut().zip(table) {
        *slot = kmul(w, inverse);
        w = ksquare(w) ^ kmul(root, w);
    }
    what.len = table.len().min(ROOT_CAP);
    what
}

/// `novelEval coefficients what`: `Σ_c p_c·X_c(x)`, `novelBasis what |coefficients|` doubling the
/// basis by each `What_i` until it is long enough.
#[inline(never)]
fn novel_eval(coefficients: &[EW], what: &[u64]) -> Option<EW> {
    let count = coefficients.len();
    let mut basis = [0u64; FOLDED_CAP];
    require(count <= FOLDED_CAP)?;
    basis[0] = 1;
    let mut size = 1;
    for &value in what {
        if count <= size {
            break;
        }
        let (low, high) = basis.split_at_mut_checked(size)?;
        for (h, &l) in high.get_mut(..size)?.iter_mut().zip(low.iter()) {
            *h = kmul(l, value);
        }
        size *= 2;
    }
    let basis = basis.get(..count.min(size))?;
    Some(
        coefficients
            .iter()
            .zip(basis)
            .fold(ZERO, |acc, (&p, &b)| acc + EW::scale(b, p)),
    )
}

/// `foldRow`: each round takes adjacent lanes `(v0, v1)` to `v0 + α·(v0 + v1)`.
#[inline(never)]
fn fold_row(values: &mut [EW; LANE_CAP], n: usize, alphas: &[EW]) -> EW {
    let mut size = n.min(LANE_CAP);
    for &alpha in alphas {
        for i in 0..size / 2 {
            if let (Some(&f), Some(&g)) = (values.get(2 * i), values.get(2 * i + 1)) {
                values[i % LANE_CAP] = f + alpha * (f + g);
            }
        }
        size /= 2;
    }
    if size > 0 { values[0] } else { ZERO }
}

/// The two claims glued by a level: `λ` times the OOD equality weight and `λ²` times
/// the induced query weight. Both use the same suffix of the terminal point.
#[derive(Clone, Copy)]
#[repr(C)]
pub struct GluedClaimW {
    pub lambda: EW,
    pub fold_start: usize,
    pub p: Buf<EW, STACK_CAP>,
    pub queries: Buf<u64, QUERY_CAP>,
}

/// `inducedWeight μ queries (powers λ queries.length) point`, without storing the powers.
#[inline(never)]
fn induced_weight(mu: usize, queries: &[u64], lambda: EW, point: &[EW]) -> Option<EW> {
    let table = subspace_table(mu)?;
    let mut total = ZERO;
    let mut weight = ONE;
    for &query in queries {
        let what = subspace_at_table(table.as_slice(), query);
        let product = point
            .iter()
            .zip(what.as_slice())
            .fold(weight, |product, (&challenge, &value)| {
                product * (ONE + EW::scale(1 ^ value, challenge))
            });
        total = total + product;
        weight = weight * lambda;
    }
    Some(total)
}

/// The sum of both glued claims' scaled weights.
#[inline(never)]
fn glued_eval(g: &GluedClaimW, x: &[EW]) -> Option<EW> {
    let p = g.p.as_slice();
    let ood = eq_eval(p, x);
    let queries = induced_weight(p.len(), g.queries.as_slice(), g.lambda, x)?;
    Some(g.lambda * ood + g.lambda.square() * queries)
}

/// `WhirAt`: the running claim, every fold round's `α`, the glued claims.
#[repr(C)]
pub struct WhirStateW {
    pub claim: EW,
    pub alphas: Buf<EW, STACK_CAP>,
    pub glued: Buf<GluedClaimW, GLUED_CAP>,
}

/// WHIR's state, the final level's query positions and the Merkle opening's working words.
#[repr(C)]
pub struct WhirW {
    pub state: WhirStateW,
    pub queries: Buf<u64, QUERY_CAP>,
    pub merkle: MerkleW,
}

/// `BasisAt`: the batching scales.
pub type ScalesW = Buf<EW, STACK_CLAIM_CAP>;

/// `BasisW`: the scales, and the stack claims they weigh: the ring-switched one, the column claims
/// with a placement, the out-of-domain one.
#[repr(C)]
struct BasisW<'a> {
    scales: &'a [EW],
    layout: &'a LayoutW,
    ring: &'a RingW,
    keccak: &'a KeccakOutW,
    claims: &'a ClaimsW,
    ood: &'a EqClaimW,
}

impl BasisW<'_> {
    /// `BasisW.eval`: `dot scales (claims.map (·.weight.eval point))`.
    #[inline(never)]
    fn eval(&self, point: &[EW]) -> Option<EW> {
        let mut scales = self.scales.iter();
        let mut next = || scales.next().copied().unwrap_or(ZERO);
        let ring = self.layout.placement(QKECCAK);
        let mut total = next() * ring_claim_weight(ring, self.keccak.point.as_slice(), &self.ring.coefficients, point)?;
        for c in self.claims.as_slice() {
            if let Some(p) = on_stack(c, self.layout) {
                total = total + next() * column_weight(p, c.point.as_slice(), self.layout.stack_log, point)?;
            }
        }
        Some(total + next() * eq_eval(self.ood.z.as_slice(), point))
    }
}

/// Append one level's plain degree-two sumcheck challenges, and update the claim.
#[inline(never)]
fn fold_rounds(t: &mut TState, n: usize, s: &mut WhirStateW) -> Option<()> {
    let start = s.alphas.len;
    let alphas = s.alphas.resize(start + n)?.get_mut(start..)?;
    s.claim = t.sumcheck_plain(s.claim, 3, alphas)?;
    Some(())
}

/// Fold each authenticated row at the level's challenges, visiting rows in query order.
#[inline(never)]
fn each_row(
    index: usize,
    queries: &[u64],
    rows: &Rows,
    alphas: &[EW],
    mut f: impl FnMut(u64, EW) -> Option<()>,
) -> Option<()> {
    let mut leaf = [0u64; MAX_LEAF_WORDS];
    let mut lanes = [ZERO; LANE_CAP];
    for &query in queries {
        let width = rows.leaf(query, &mut leaf)?;
        let n = lanes_of(index, leaf.get(..width)?, &mut lanes)?;
        f(query, fold_row(&mut lanes, n, alphas))?;
    }
    Some(())
}

/// The final level: read the residual, check the folded rows against it, then close the sumcheck.
#[allow(clippy::too_many_arguments)]
#[inline(never)]
fn final_level(
    t: &mut TState,
    index: usize,
    level: &Level,
    fold_start: usize,
    mu: usize,
    lane_folds: usize,
    basis: &BasisW,
    w: &mut WhirW,
) -> Option<()> {
    let depth = mu + level.log_inv_rate;
    let mut folded = [ZERO; FOLDED_CAP];
    let size = 1usize.checked_shl(u32::try_from(mu).ok()?)?;
    let folded = folded.get_mut(..size)?;
    t.read_scalars(folded)?;
    t.grind(QUERY_GRINDING_BITS)?;
    sample_queries(t, depth, level.queries, &mut w.queries)?;
    let queries = w.queries.as_slice();
    let rows = t.query_openings(index, queries, &mut w.merkle)?;
    let alphas = w.state.alphas.as_slice().get(fold_start..)?;
    let table = subspace_table(mu)?;
    each_row(index, queries, &rows, alphas, |query, row| {
        let what = subspace_at_table(table.as_slice(), query);
        require(row == novel_eval(folded, what.as_slice())?)
    })?;
    let fold_end = w.state.alphas.len;
    let point = w.state.alphas.resize(fold_end + mu)?;
    let claim = t.sumcheck_plain(w.state.claim, 3, point.get_mut(fold_end..)?)?;
    let mut rotated = Buf {
        len: 0,
        items: [ZERO; STACK_CAP],
    };
    rotated.set(point.get(lane_folds..)?)?;
    rotated.extend(point.get(..lane_folds)?)?;
    let mut weight = basis.eval(rotated.as_slice())?;
    for g in w.state.glued.as_slice() {
        weight = weight + glued_eval(g, point.get(g.fold_start..)?)?;
    }
    require(weight * multilinear_eval(folded, point.get(fold_end..)?) == claim)
}

/// A non-final level: read the next root and its OOD claim, then batch and glue the opened rows.
#[allow(clippy::too_many_arguments)]
#[inline(never)]
fn next_level(
    t: &mut TState,
    index: usize,
    level: &Level,
    next: &Level,
    fold_start: usize,
    mu: usize,
    w: &mut WhirW,
) -> Option<()> {
    let depth = mu + level.log_inv_rate;
    let (height, width) = level_shape(mu, next, 3 << next.fold);
    t.read_commitment(height, width)?;
    let g = w.state.glued.items.get_mut(w.state.glued.len)?;
    t.sample_challenges(g.p.resize(mu)?);
    let ood_value = t.read_scalar()?;
    t.grind(QUERY_GRINDING_BITS)?;
    sample_queries(t, depth, level.queries, &mut g.queries)?;
    let lam = t.sample_challenge();
    let queries = g.queries.as_slice();
    let rows = t.query_openings(index, queries, &mut w.merkle)?;
    let alphas = w.state.alphas.as_slice().get(fold_start..)?;
    let mut batched = ZERO;
    let mut weight = ONE;
    each_row(index, queries, &rows, alphas, |_, row| {
        batched = batched + weight * row;
        weight = weight * lam;
        Some(())
    })?;
    glue_level(&mut w.state, lam, ood_value, batched)
}

/// `glueLevel`: finish the claims whose point and queries were read into the next glued slot.
#[inline(never)]
fn glue_level(s: &mut WhirStateW, lam: EW, ood_value: EW, batched: EW) -> Option<()> {
    let g = s.glued.items.get_mut(s.glued.len)?;
    g.lambda = lam;
    g.fold_start = s.alphas.len;
    s.glued.len += 1;
    s.claim = s.claim + lam * ood_value + lam.square() * batched;
    Some(())
}

/// `whirLevels logN laneFolds basis 0 config`: every level of the ladder, the last one final.
#[inline(never)]
fn whir_levels(
    t: &mut TState,
    log_n: usize,
    lane_folds: usize,
    basis: &BasisW,
    levels: &[Level],
    w: &mut WhirW,
) -> Option<()> {
    for (index, level) in levels.iter().enumerate() {
        let fold_start = w.state.alphas.len;
        fold_rounds(t, level.fold, &mut w.state)?;
        let mu = log_n - w.state.alphas.len;
        match levels.get(index + 1) {
            None => return final_level(t, index, level, fold_start, mu, lane_folds, basis, w),
            Some(next) => next_level(t, index, level, next, fold_start, mu, w)?,
        }
    }
    None
}

/// **The stacked opening** (`verifyStackedOpening`, `verifyWhir`): at most `maxStackedClaims` claims, the
/// ring-switched one, the column claims with a placement and the out-of-domain one, batched by the
/// powers of one challenge into one opening.
#[allow(clippy::too_many_arguments)]
#[inline(never)]
pub fn verify_stacked_opening(
    t: &mut TState,
    layout: &LayoutW,
    log_inv_rate: usize,
    ring: &RingW,
    keccak: &KeccakOutW,
    claims: &ClaimsW,
    ood: &EqClaimW,
    scales: &mut ScalesW,
    w: &mut WhirW,
) -> Option<()> {
    let placed = claims
        .as_slice()
        .iter()
        .filter(|c| on_stack(c, layout).is_some())
        .count();
    let count = placed + 2;
    require(count <= MAX_STACKED_CLAIMS)?;
    let scale = t.sample_challenge();
    powers(scale, scales.resize(count)?);
    let scales = scales.as_slice();
    let mut values = scales.iter();
    let mut next = || values.next().copied().unwrap_or(ZERO);
    let mut target = next() * ring.target;
    for c in claims.as_slice() {
        if on_stack(c, layout).is_some() {
            target = target + next() * c.value;
        }
    }
    target = target + next() * ood.value;
    let basis = BasisW {
        scales,
        layout,
        ring,
        keccak,
        claims,
        ood,
    };
    // `verifyWhir`.
    let (levels, n) = ladder(layout.stack_log, log_inv_rate)?;
    let levels = levels.get(..n)?;
    let lane_folds = levels.first().map_or(0, |l| l.fold);
    w.state.claim = target;
    w.state.alphas.clear();
    w.state.glued.clear();
    whir_levels(t, layout.stack_log, lane_folds, &basis, levels, w)
}

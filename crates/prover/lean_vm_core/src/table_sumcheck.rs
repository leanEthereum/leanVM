//! The table sumcheck (§sec:air): what every table owes the bus, proven by one sumcheck for all tables.
//!
//! Each bus tree takes one power of `ξ`, SHARED by every table, so the batch is a
//! polynomial in `ξ` whose coefficients are the per-tree totals, and matching the
//! batch's target pins each total, which is all the bus needs. The target is
//! derived from the bus's leaf claims, never read from the proof.
//!
//! Tables of different heights are combined by back-loaded batching: table `t`'s
//! summand is lifted onto the common `n`-cube by `∏_{i ≥ τ_t} X_i`, which leaves
//! its hypercube sum alone. Rounds bind `X_{n-1}` first, so table `t` sits out the
//! first `n − τ_t` and joins at round `n − τ_t` weighted by the challenges it sat
//! out. Two payoffs: every table active in a round binds the same variable, so one
//! eq table serves the round; and the claims land on nested points `ρ[..τ_t]`.
//!
//! A waiting table still contributes to a round's message: in a round it sits out, a
//! table's variable reaches its summand once, through the padding product, so its
//! contribution is degree 1 in that variable and vanishes at 0, and all of them
//! share the same challenge product. The round polynomial is the cubic
//! `eq(ζ_m, Y)·p(Y) + Y·u`. Its constant, quadratic and cubic coefficients are
//! sent; the running claim fixes the linear coefficient. The verifier evaluates
//! it at the challenge. Heights and `ζ` enter only the per-table `weights`, which
//! may be accumulated along the way or deferred to the end, as the recursion guest does.
//!
//! A waiting table adds `Y·k·σ`, `k` the challenges so far and `σ` its sum, so `u = k·Σσ`. The
//! prover takes `σ` from the message of the round the table joins: `eq` factors, so
//! `σ = (1 + ζ_m)·p(0) + ζ_m·p(1)` at `m = τ − 1`. It never needs the target: it keeps the running
//! claim and `Σσ` relative to it.
//!
//! The eq point is the caller's, the bus's GKR point `ζ`, at which the forms' sums are what
//! the tables owe the bus. Batching derived in `doc/leanvm/main.tex`
//! §sec:air. Both sides take `n = max τ_t` from the tables' heights; a recursive
//! verifier certifies that maximum with one hinted `g`-power (§recursion), so there
//! are no rounds in which no table has joined.

use crate::leaf::BusForm;
use fiat_shamir_prover::ProverState;
use primitives::field::{F64, F64x8, F192, F192x8, Prod8};
use primitives::multilinear::{eq_table, interp, mle_eval, poly_eval, shrink_eq_high};
use std::collections::BTreeMap;
use std::mem::MaybeUninit;

/// One table's involved columns' evaluations at its table-sumcheck point.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Claims {
    pub chi: Vec<F192>,
    pub evals: Vec<F192>,
}

/// One table's place in the shared batch.
pub struct TableInput<'a> {
    pub tau: usize,
    /// Its committed columns, `2^tau` values each, read in place.
    pub cols: &'a [&'a [F64]],
    /// Its summand, a degree-2 form over `cols`.
    pub form: BusForm,
}

/// A linear form over a table's columns, as `(column, coefficient)` terms.
type Lin = Vec<(usize, F192)>;

/// Blocks of eight rows per task of [`expand`], which reads a task's rows in both halves one column at a
/// time: the columns start at multiples of their power-of-two length, so a block's rows across them share
/// cache sets.
const TASK_BLOCKS: usize = 16;

/// Blocks per quarter per task of [`fold_and_message`], which reads four quarters: few enough that the
/// middle rounds still spread over the pool.
const FOLD_BLOCKS: usize = 32;

/// A table's summand `P(v) = constant + lin(v) + Σ_g v[left_g] · right_g(v)`, its products grouped
/// by a shared column. Its homogeneous quadratic part is `Q(v) = Σ_g v[left_g] · right_g(v)`.
///
/// The `right_g` and `lin` are linear, so an active table folds them as single `E` columns
/// instead of folding every column: its state is `[lin, left_0, right_0, left_1, right_1, ..]`.
///
/// A `left_g` is a column, or a sum of columns ([`Self::sums`]): columns that multiply the same partners at the
/// same coefficients, as the flags gating one memory access do its count, are summed before the product.
struct Form {
    constant: F192,
    lin: Lin,
    /// The sums of columns: sum `d` is column `n_cols + d` to the groups.
    sums: Vec<Vec<usize>>,
    groups: Vec<(usize, Lin)>,
    /// Every column a term reads, ascending.
    used: Vec<usize>,
    n_cols: usize,
}

/// The products a sum of columns must save to be worth its group: a group is two more columns of the state, folded
/// every round.
const SUM_SAVES: usize = 16;

impl Form {
    /// The summand of `form`, its products grouped by a greedy vertex cover: the column with the most
    /// remaining products becomes a group's left factor.
    fn new(form: &BusForm) -> Self {
        let lin: Lin = form
            .coeffs
            .iter()
            .copied()
            .enumerate()
            .filter(|(_, c)| !c.is_zero())
            .collect();
        let mut products: BTreeMap<(usize, usize), F192> = BTreeMap::new();
        for &(a, b, q) in &form.prods {
            *products.entry((a.min(b), a.max(b))).or_default() += q;
        }
        products.retain(|_, q| !q.is_zero());
        let n_cols = form.coeffs.len();
        // The columns multiplying a partner at one coefficient, for every partner and coefficient: `Σ_a q·a·b` is
        // `q·(Σ_a a)·b`. A set of them saves a product for each of its columns but one, at each partner.
        let mut partners: Vec<Vec<([u64; 3], usize)>> = vec![Vec::new(); n_cols];
        for (&(a, b), q) in products.iter().filter(|(k, _)| k.0 != k.1) {
            partners[a].push((q.to_limbs(), b));
            partners[b].push((q.to_limbs(), a));
        }
        let mut shared: BTreeMap<Vec<usize>, Vec<usize>> = BTreeMap::new();
        for (b, others) in partners.iter_mut().enumerate() {
            others.sort_unstable();
            for run in others.chunk_by(|x, y| x.0 == y.0).filter(|run| run.len() > 1) {
                shared.entry(run.iter().map(|t| t.1).collect()).or_default().push(b);
            }
        }
        let mut sums = Vec::new();
        for (set, right) in shared {
            let pair = |a: usize, b: usize| (a.min(b), a.max(b));
            // A product an earlier sum took is gone.
            let right: Vec<usize> = (right.into_iter())
                .filter(|&b| set.iter().all(|&a| products.contains_key(&pair(a, b))))
                .collect();
            if right.len() * (set.len() - 1) < SUM_SAVES {
                continue;
            }
            for &b in &right {
                let q = products[&pair(set[0], b)];
                for &a in &set {
                    products.remove(&pair(a, b));
                }
                products.insert((b, n_cols + sums.len()), q);
            }
            sums.push(set);
        }
        let mut edges: Vec<(usize, usize, F192)> = products.into_iter().map(|((a, b), q)| (a, b, q)).collect();
        let n_cols = n_cols + sums.len();
        let mut groups = Vec::new();
        while !edges.is_empty() {
            let mut degree = vec![0usize; n_cols];
            for &(a, b, _) in &edges {
                degree[a] += 1;
                degree[b] += usize::from(a != b);
            }
            let left = (0..n_cols).max_by_key(|&c| degree[c]).unwrap();
            let mut right = Vec::new();
            edges.retain(|&(a, b, q)| {
                let partner = if a == left { b } else { a };
                let mine = a == left || b == left;
                if mine {
                    right.push((partner, q));
                }
                !mine
            });
            groups.push((left, right));
        }
        let n_cols = form.coeffs.len();
        let mut used: Vec<usize> = lin.iter().map(|t| t.0).collect();
        for (left, right) in &groups {
            used.push(*left);
            used.extend(right.iter().map(|t| t.0));
        }
        used.extend(sums.iter().flatten());
        used.retain(|&c| c < n_cols);
        used.sort_unstable();
        used.dedup();
        Self {
            constant: form.constant,
            lin,
            sums,
            groups,
            used,
            n_cols,
        }
    }

    /// Writes the sums of columns after the `n_cols` columns of `vals`.
    #[inline(always)]
    fn fill_sums(&self, vals: &mut [F64x8]) {
        for (d, sum) in self.sums.iter().enumerate() {
            vals[self.n_cols + d] = sum[1..].iter().fold(vals[sum[0]], |acc, &c| acc + vals[c]);
        }
    }

    /// Columns of the state: `lin`, then `left_g` and `right_g` per group.
    fn width(&self) -> usize {
        1 + 2 * self.groups.len()
    }
}

fn load_k(col: &[F64], i: usize) -> F64x8 {
    F64x8::from_array(col[i..i + 8].try_into().unwrap())
}

fn load_e(col: &[F192], i: usize) -> F192x8 {
    F192x8::from_array(col[i..i + 8].try_into().unwrap())
}

fn splat(terms: &Lin) -> Vec<(usize, F192x8)> {
    terms.iter().map(|&(c, w)| (c, F192x8::splat(w))).collect()
}

/// A table's state: per vector of eight rows, its `width` columns side by side, `state[b * width + c]`,
/// the blocks of the rows below the round's `half` first, then those above. Below eight rows, one vector
/// per column holds them all.
type State = Vec<F192x8>;

/// The blocks task `t` covers out of `n`, `per` a task.
fn task_blocks(t: usize, n: usize, per: usize) -> std::ops::Range<usize> {
    t * per..((t + 1) * per).min(n)
}

fn xor<const N: usize>(a: [Prod8; N], b: [Prod8; N]) -> [Prod8; N] {
    std::array::from_fn(|i| a[i] ^ b[i])
}

/// A table's message from its accumulated terms: the eq weights sum to one, so the form's constant
/// enters the endpoint once.
fn finish([endpoint, slope]: [Prod8; 2], constant: F192) -> [F192; 2] {
    [endpoint.reduce() + constant, slope.reduce()]
}

/// The first round a table is active: its state over all its rows, unfolded, and its message with both
/// endpoints, `[p(0), p(1), quadratic]`, in one pass over the `K` columns, which no later round reads.
/// The linear forms are `E x K` mixed dots, and every product of the summand is one mixed product
/// against a reduced `right_g`.
fn expand(form: &Form, cols: &[&[F64]], eqr: &[F192], half: usize) -> (State, [F192; 3]) {
    let lin = splat(&form.lin);
    let rights: Vec<_> = form.groups.iter().map(|(_, right)| splat(right)).collect();
    let dot = |terms: &[(usize, F192x8)], vals: &[F64x8]| {
        terms
            .iter()
            .fold(Prod8::ZERO, |acc, &(c, w)| acc ^ w.mul_base_unreduced(vals[c]))
            .reduce_lanes()
    };
    // Writes all `form.width()` entries of `out`.
    let entries = |vals: &[F64x8], out: &mut [MaybeUninit<F192x8>]| {
        out[0].write(dot(&lin, vals));
        for (g, ((left, _), right)) in form.groups.iter().zip(&rights).enumerate() {
            out[1 + 2 * g].write(F192x8::from(vals[*left]));
            out[2 + 2 * g].write(dot(right, vals));
        }
    };
    let width = form.width();
    if half < 8 {
        let pad = |col: &[F64]| F64x8::from_array(&std::array::from_fn(|i| col.get(i).copied().unwrap_or(F64::ZERO)));
        let mut vals: Vec<F64x8> = cols.iter().map(|&col| pad(col)).collect();
        vals.resize(cols.len() + form.sums.len(), pad(&[]));
        form.fill_sums(&mut vals);
        // SAFETY: `entries` writes all `width` entries.
        let state = unsafe { primitives::filled_vec(width, |state| entries(&vals, state)) };
        let [p0, quadratic] = message_small(form, &state, eqr, half, false);
        let p1 = message_small(form, &state, eqr, half, true)[0];
        return (state, [p0, p1, quadratic]);
    }
    let (blocks, n) = (half / 8, cols.len() + form.sums.len());
    let zero = F64x8::from_array(&[F64::ZERO; 8]);
    let mut acc = [Prod8::ZERO; 3];
    // SAFETY: every task writes all `width` entries of each of its blocks in both halves, and reads a block's
    // entries once it has written them.
    let state = unsafe {
        primitives::filled_vec(2 * blocks * width, |state| {
            let (lows, highs) = state.split_at_mut(blocks * width);
            acc = parallel::map_reduce_chunks_mut(
                [lows, highs],
                [TASK_BLOCKS * width; 2],
                || vec![zero; 2 * n * TASK_BLOCKS],
                || [Prod8::ZERO; 3],
                |vals, acc, t, [lows, highs]| {
                    let rows = task_blocks(t, blocks, TASK_BLOCKS).map(|b| 8 * b);
                    for &c in &form.used {
                        for (v, i) in vals.chunks_exact_mut(2 * n).zip(rows.clone()) {
                            (v[c], v[n + c]) = (load_k(cols[c], i), load_k(cols[c], i + half));
                        }
                    }
                    for v in vals.chunks_exact_mut(2 * n).take(rows.len()) {
                        let (lo, hi) = v.split_at_mut(n);
                        form.fill_sums(lo);
                        form.fill_sums(hi);
                    }
                    let outs = lows.chunks_exact_mut(width).zip(highs.chunks_exact_mut(width));
                    for ((i, (lo, hi)), v) in rows.zip(outs).zip(vals.chunks_exact(2 * n)) {
                        let (lo_k, hi_k) = v.split_at(n);
                        entries(lo_k, lo);
                        entries(hi_k, hi);
                        // SAFETY: `entries` wrote every slot of both rows.
                        let (lo, hi) = (lo.assume_init_mut(), hi.assume_init_mut());
                        let (mut p0, mut p1, mut slope) = (Prod8::ZERO, Prod8::ZERO, Prod8::ZERO);
                        for (g, (left, _)) in form.groups.iter().enumerate() {
                            p0 ^= lo[2 + 2 * g].mul_base_unreduced(lo_k[*left]);
                            p1 ^= hi[2 + 2 * g].mul_base_unreduced(hi_k[*left]);
                            slope ^= (lo[2 + 2 * g] + hi[2 + 2 * g]).mul_base_unreduced(lo_k[*left] + hi_k[*left]);
                        }
                        let eq = load_e(eqr, i);
                        acc[0] ^= (p0.reduce_lanes() + lo[0]).mul_unreduced(eq);
                        acc[1] ^= (p1.reduce_lanes() + hi[0]).mul_unreduced(eq);
                        acc[2] ^= slope.reduce_lanes().mul_unreduced(eq);
                    }
                },
                xor,
            );
        })
    };
    let [p0, p1, quadratic] = acc.map(Prod8::reduce);
    (state, [p0 + form.constant, p1 + form.constant, quadratic])
}

/// A table's message below eight rows per half, where one vector per column holds both halves: each
/// half moved into the low lanes, the rest zero, makes one block.
fn message_small(form: &Form, state: &State, eqr: &[F192], half: usize, at_one: bool) -> [F192; 2] {
    let pad = |row: &dyn Fn(usize) -> F192| {
        F192x8::from_array(&std::array::from_fn(|i| if i < half { row(i) } else { F192::ZERO }))
    };
    let rows: Vec<[F192; 8]> = state.iter().map(|v| v.to_array()).collect();
    let lo: State = rows.iter().map(|v| pad(&|i| v[i])).collect();
    let hi: State = rows.iter().map(|v| pad(&|i| v[half + i])).collect();
    let mut acc = [Prod8::ZERO; 2];
    block_message(&lo, &hi, pad(&|i| eqr[i]), at_one, &mut acc);
    finish(acc, form.constant)
}

/// Adds one block's terms to a table's message: `lo` and `hi` are its state entries in the
/// two halves, `eq` its rows' eq weights.
#[inline(always)]
fn block_message(lo: &[F192x8], hi: &[F192x8], eq: F192x8, at_one: bool, acc: &mut [Prod8; 2]) {
    let end = if at_one { hi } else { lo };
    let (mut endpoint, mut slope) = (Prod8::ZERO, Prod8::ZERO);
    for g in (1..lo.len()).step_by(2) {
        endpoint ^= end[g].mul_unreduced(end[g + 1]);
        slope ^= (lo[g] + hi[g]).mul_unreduced(lo[g + 1] + hi[g + 1]);
    }
    acc[0] ^= (endpoint.reduce_lanes() + end[0]).mul_unreduced(eq);
    acc[1] ^= slope.reduce_lanes().mul_unreduced(eq);
}

/// The state folded by `r`, `v[i] = v[i] + r·(v[i] + v[i + half])` in every column, the upper half
/// dropped, and the next round's message from the folded state, against that round's `eqr` and
/// `at_one`. From sixteen rows per half, in one pass: a task folds block `k` of every quarter into
/// block `k` of both next halves, the pair that message reads.
fn fold_and_message(form: &Form, state: &mut State, r: F192, half: usize, eqr: &[F192], at_one: bool) -> [F192; 2] {
    if half < 16 {
        fold_small(state, r, half);
        return message_small(form, state, eqr, half / 2, at_one);
    }
    let (blocks, width) = (half / 16, form.width());
    let r8 = F192x8::splat(r);
    let (left, right) = state.split_at_mut(2 * blocks * width);
    let (q0, q1) = left.split_at_mut(blocks * width);
    let (q2, q3) = right.split_at_mut(blocks * width);
    let acc = parallel::map_reduce_chunks_mut(
        [q0, q1, q2, q3],
        [FOLD_BLOCKS * width; 4],
        || (),
        || [Prod8::ZERO; 2],
        |(), acc, t, [lo, hi, upper_lo, upper_hi]| {
            let halves = lo.chunks_exact_mut(width).zip(hi.chunks_exact_mut(width));
            let uppers = upper_lo.chunks_exact(width).zip(upper_hi.chunks_exact(width));
            for (k, ((lo, hi), (upper_lo, upper_hi))) in task_blocks(t, blocks, FOLD_BLOCKS).zip(halves.zip(uppers)) {
                for (v, &u) in lo.iter_mut().zip(upper_lo).chain(hi.iter_mut().zip(upper_hi)) {
                    *v = *v + (*v + u) * r8;
                }
                block_message(lo, hi, load_e(eqr, 8 * k), at_one, acc);
            }
        },
        xor,
    );
    state.truncate(2 * blocks * width);
    finish(acc, form.constant)
}

/// [`fold_and_message`]'s fold below sixteen rows per half: at eight the halves are one block each,
/// below that one vector per column holds both.
fn fold_small(state: &mut State, r: F192, half: usize) {
    if half == 8 {
        let width = state.len() / 2;
        let (r8, (lo, hi)) = (F192x8::splat(r), state.split_at_mut(width));
        lo.iter_mut().zip(&*hi).for_each(|(v, &u)| *v = *v + (*v + u) * r8);
        state.truncate(width);
        return;
    }
    for v in state.iter_mut() {
        let mut rows = v.to_array();
        (0..half).for_each(|i| rows[i] = interp(rows[i], rows[i + half], r));
        *v = F192x8::from_array(&rows);
    }
}

/// One table of the batch, and what the rounds have made of it.
struct Table<'a> {
    tau: usize,
    /// Its summand's factor: the challenges it sat out, then the eq factors of the rounds it was active.
    weight: F192,
    form: Form,
    cols: &'a [&'a [F64]],
    /// The state, from the table's first active round: a few `E` columns, the batch's largest transients.
    state: Option<State>,
    /// The next round's message, built by the last fold.
    next_message: Option<[F192; 2]>,
}

impl Table<'_> {
    /// The message of the round that binds variable `m`, while the table is active: the first such
    /// round expands the table's state and takes its sum `σ` out of `waiting`, every later one was
    /// built by the fold before it.
    fn message(&mut self, eqr: &[F192], m: usize, zeta: F192, waiting: &mut F192) -> [F192; 2] {
        if let Some(p) = self.next_message.take() {
            return p;
        }
        let (state, [p0, p1, quadratic]) = expand(&self.form, self.cols, eqr, 1 << m);
        self.state = Some(state);
        *waiting += (F192::ONE + zeta) * p0 + zeta * p1;
        [if zeta.is_zero() { p1 } else { p0 }, quadratic]
    }

    /// Binds variable `m > 0` to `r`, folding the state, and builds the next round's message on the
    /// way against its `eqr` and `at_one`.
    fn bind(&mut self, r: F192, m: usize, eqr: &[F192], at_one: bool) {
        let state = self.state.as_mut().expect("an active table has its state");
        self.next_message = Some(fold_and_message(&self.form, state, r, 1 << m, eqr, at_one));
    }
}

fn round_polynomial([endpoint, quadratic]: [F192; 2], zeta: F192, claim: F192, u: F192) -> [F192; 4] {
    let eq_z = F192::ONE + zeta;
    // claim = (1 + zeta) p(0) + zeta p(1) + u.
    let (p0, p1) = if zeta.is_zero() {
        (claim + u, endpoint)
    } else {
        (endpoint, (claim + u + eq_z * endpoint) * zeta.inv())
    };
    let h2 = eq_z * quadratic + p0 + p1 + quadratic;
    [eq_z * p0, claim + h2 + quadratic, h2, quadratic]
}

/// Prove what every table's batched bus forms sum to over its rows, as ONE
/// sumcheck over `max τ_t` variables. Returns the per-table claims, in input order, on the
/// nested points `ρ[..τ_t]`.
pub fn prove(inputs: &[TableInput<'_>], zeta: &[F192], ps: &mut ProverState) -> Vec<Claims> {
    let n = inputs.iter().map(|t| t.tau).max().unwrap_or(0);
    debug_assert!(zeta.len() >= n, "the eq point must cover the tallest table");
    let mut tables: Vec<Table> = inputs
        .iter()
        .map(|input| Table {
            tau: input.tau,
            weight: F192::ONE,
            form: Form::new(&input.form),
            cols: input.cols,
            state: None,
            next_message: None,
        })
        .collect();
    // ONE eq table over the low (still free) variables serves every active table.
    let mut eqr = eq_table(&zeta[..n.saturating_sub(1)]);
    let mut chi = vec![F192::ZERO; n];
    // `k`, the challenges drawn so far, common to every table that is still waiting.
    let mut k = F192::ONE;
    // `claim` and `waiting` (`Σσ` over the waiting tables) start at zero, not at the target: `claim`
    // then sits `k·target` off, as does `u = k·waiting`, and only `claim + u` reaches a sent
    // coefficient (the linear one is not sent), so the offset cancels.
    let mut claim = F192::ZERO;
    let mut waiting = F192::ZERO;
    for j in 0..n {
        let m = n - 1 - j; // the variable this round binds
        // `msg` is the active tables' degree-2 cofactor, `h`'s multiplicand.
        let mut msg = [F192::ZERO; 2];
        for t in tables.iter_mut().filter(|t| t.tau > m) {
            let p = t.message(&eqr, m, zeta[m], &mut waiting);
            msg[0] += t.weight * p[0];
            msg[1] += t.weight * p[1];
        }
        shrink_eq_high(&mut eqr);
        // The waiting tables contribute the line `Y·k·Σσ`, whose slope `u` is all there
        // is to it. It is NOT sent on its own: it folds into `h` below, and only `h`
        // travels.
        let u = k * waiting;
        // The running claim recovers the missing endpoint of the quadratic cofactor.
        // The fold waits for this message to be bound, since its challenge depends on it;
        // the next round's message rides along with the fold.
        let h = round_polynomial(msg, zeta[m], claim, u);
        ps.add_round_poly(&h, false);
        let rk = ps.sample();
        claim = poly_eval(&h, rk);
        chi[m] = rk;
        k *= rk;
        let eq_k = F192::ONE + zeta[m] + rk;
        for t in &mut tables {
            if t.tau > m {
                t.weight *= eq_k;
                // The last round's fold is never read: the claims come from the columns.
                if m > 0 {
                    t.bind(rk, m, &eqr, zeta[m - 1].is_zero());
                }
            } else {
                t.weight *= rk;
            }
        }
    }

    // Each column's evaluation at its table's point, one task per column: the columns were never folded.
    crate::stage!("Table evals", || {
        tables
            .iter()
            .map(|t| {
                let chi = &chi[..t.tau];
                let evals = parallel::map_collect(t.cols.len(), |c| mle_eval(t.cols[c], chi));
                for &eval in &evals {
                    ps.add_scalar(eval);
                }
                Claims {
                    chi: chi.to_vec(),
                    evals,
                }
            })
            .collect()
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    const COLS: usize = 6;

    /// Products sharing column 0, one of them named twice and either way round, a square, linear
    /// terms and a constant.
    fn synth(pows: &[F192]) -> BusForm {
        let mut form = BusForm::new(COLS);
        form.constant = F192::ONE;
        (form.coeffs[2], form.coeffs[1], form.coeffs[4]) = (pows[0], pows[1], pows[2]);
        form.prods = vec![
            (0, 1, pows[0]),
            (3, 0, pows[1]),
            (0, 4, pows[1]),
            (5, 5, pows[2]),
            (1, 0, pows[2]),
        ];
        form
    }

    fn splitmix(state: &mut u64) -> u64 {
        *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = *state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn random_e(state: &mut u64) -> F192 {
        F192::new(splitmix(state), splitmix(state), splitmix(state))
    }

    fn random_columns(state: &mut u64, rows: usize) -> Vec<Vec<F64>> {
        (0..COLS)
            .map(|_| (0..rows).map(|_| F64(splitmix(state))).collect())
            .collect()
    }

    #[test]
    fn grouped_form_reproduces_the_summand() {
        let mut s = 1;
        let pows: Vec<F192> = (0..3).map(|_| random_e(&mut s)).collect();
        let form = Form::new(&synth(&pows));
        assert_eq!(
            form.groups.len(),
            2,
            "column 0 covers three products, the square is the other group"
        );
        for _ in 0..4 {
            let v: Vec<F192> = (0..COLS).map(|_| random_e(&mut s)).collect();
            let dot = |terms: &Lin| terms.iter().map(|&(c, w)| w * v[c]).sum();
            let quad = form.groups.iter().map(|(l, right)| v[*l] * dot(right)).sum();
            assert_eq!(quad, synth(&pows).eval(&v, true));
            assert_eq!(form.constant + dot(&form.lin) + quad, synth(&pows).eval(&v, false));
        }
    }

    /// Columns 0 to 3 gate columns 4 to 9, each at its own coefficient, as flags gate counts; column 0 also
    /// multiplies column 10, and column 11 is squared.
    fn gated(pows: &[F192]) -> BusForm {
        let mut form = BusForm::new(12);
        form.constant = pows[0];
        (form.coeffs[5], form.coeffs[11]) = (pows[1], pows[2]);
        for b in 4..10 {
            form.prods
                .extend((0..4).map(|a| (a.min(b), a.max(b), pows[b - 4] * pows[1])));
        }
        form.prods.extend([(10, 0, pows[2]), (11, 11, pows[0])]);
        form
    }

    /// The gating columns are summed once, and the form with their sum is the summand: its values, and every
    /// round's message.
    #[test]
    fn columns_sharing_their_partners_are_summed() {
        let mut s = 3;
        let pows: Vec<F192> = (0..6).map(|_| random_e(&mut s)).collect();
        let bus = gated(&pows);
        let form = Form::new(&bus);
        assert_eq!(form.sums, [vec![0, 1, 2, 3]]);
        assert_eq!(form.groups.len(), 3, "the sum, column 0 and the square");
        for _ in 0..4 {
            let mut v: Vec<F192> = (0..12).map(|_| random_e(&mut s)).collect();
            let sums: Vec<F192> = (form.sums.iter()).map(|sum| sum.iter().map(|&c| v[c]).sum()).collect();
            v.extend(sums);
            let dot = |terms: &Lin| terms.iter().map(|&(c, w)| w * v[c]).sum();
            let quad: F192 = form.groups.iter().map(|(l, right)| v[*l] * dot(right)).sum();
            assert_eq!(quad, bus.eval(&v[..12], true));
        }
        for m in [1usize, 3, 4, 6] {
            let kcols: Vec<Vec<F64>> = (0..12)
                .map(|_| (0..2 << m).map(|_| F64(splitmix(&mut s))).collect())
                .collect();
            let views: Vec<&[F64]> = kcols.iter().map(|c| &c[..]).collect();
            let eqr = eq_table(&(0..m).map(|_| random_e(&mut s)).collect::<Vec<_>>());
            let half = 1usize << m;
            let (_, [p0, p1, quadratic]) = expand(&form, &views, &eqr, half);
            let row = |i: usize| -> Vec<F192> { kcols.iter().map(|c| F192::from(c[i])).collect() };
            let mut want = [F192::ZERO; 3];
            for i in 0..half {
                let (lo, hi) = (row(i), row(i + half));
                let sum: Vec<F192> = lo.iter().zip(&hi).map(|(&a, &b)| a + b).collect();
                want[0] += eqr[i] * bus.eval(&lo, false);
                want[1] += eqr[i] * bus.eval(&hi, false);
                want[2] += eqr[i] * bus.eval(&sum, true);
            }
            assert_eq!([p0, p1, quadratic], want, "m {m}");
        }
    }

    /// `[Σ eqr·P(end), Σ eqr·Q(lo + hi)]` by evaluating the summand row by row.
    fn naive_message(pows: &[F192], cols: &[Vec<F192>], eqr: &[F192], half: usize, at_one: bool) -> [F192; 2] {
        (0..half).fold([F192::ZERO; 2], |acc, i| {
            let row = |off: usize| -> Vec<F192> { cols.iter().map(|c| c[i + off]).collect() };
            let (lo, hi) = (row(0), row(half));
            let sum: Vec<F192> = lo.iter().zip(&hi).map(|(&a, &b)| a + b).collect();
            let end = if at_one { &hi } else { &lo };
            [
                acc[0] + eqr[i] * synth(pows).eval(end, false),
                acc[1] + eqr[i] * synth(pows).eval(&sum, true),
            ]
        })
    }

    /// Every round of a table's life, at row counts on both sides of one vector, at both endpoints: the
    /// expanded state's message, then each fold's message for the round after it, against the naive formula.
    #[test]
    fn round_messages_match_naive_evaluation() {
        let mut s = 7;
        let pows: Vec<F192> = (0..3).map(|_| random_e(&mut s)).collect();
        let form = Form::new(&synth(&pows));
        for m in [1usize, 3, 4, 5, 11] {
            let kcols = random_columns(&mut s, 2 << m);
            let views: Vec<&[F64]> = kcols.iter().map(|c| &c[..]).collect();
            let mut naive_cols: Vec<Vec<F192>> = kcols
                .iter()
                .map(|c| c.iter().map(|&x| F192::from(x)).collect())
                .collect();
            let mut eqr = eq_table(&(0..m).map(|_| random_e(&mut s)).collect::<Vec<_>>());
            let mut half = 1usize << m;
            let (state, [p0, p1, quadratic]) = expand(&form, &views, &eqr, half);
            for (at_one, end) in [(false, p0), (true, p1)] {
                let want = naive_message(&pows, &naive_cols, &eqr, half, at_one);
                assert_eq!([end, quadratic], want, "expand, m {m}");
            }
            let mut states = [state.clone(), state];
            while half > 1 {
                let r = random_e(&mut s);
                shrink_eq_high(&mut eqr);
                for c in &mut naive_cols {
                    *c = (0..half).map(|i| interp(c[i], c[i + half], r)).collect();
                }
                for (state, at_one) in states.iter_mut().zip([false, true]) {
                    let p = fold_and_message(&form, state, r, half, &eqr, at_one);
                    let want = naive_message(&pows, &naive_cols, &eqr, half / 2, at_one);
                    assert_eq!(p, want, "m {m} half {half}");
                }
                half /= 2;
            }
        }
    }
}

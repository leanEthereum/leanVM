//! A child circuit's verifier, as rows of the recursion circuit: `verifier::circuit::verify_circuit` step by step,
//! each check an assertion on wires.
//!
//! The walk is the native one, in its transcript order.
//! Where the native verifier spends linear work on vectors with structure, the circuit computes the same value from
//! the structure: the Keccak reduction's bit weights are an `eq` kernel moved by the round's linear map, so their
//! inner products are shifted inner products of two `eq` kernels, each a carry recursion over six bits; the padding
//! corrections share their suffix sums across a table's flushes; the stacked claims share their selectors.

use std::collections::{BTreeMap, HashMap};

use keccak256::{PI as KECCAK_PI, RC as KECCAK_RC, RHO as KECCAK_RHO, STATE_LANES};
use verifier::circuit::{Circuit, CircuitLayout, Column, Direction, Expr, Flush, Monomial, Structure, Table};
use verifier::keccak::{KeccakShape, LANE_BITS, LOCAL_BITS, PACK, PRODUCT_BITS, RMFE_EMBED, RMFE_PROJECT};
use verifier::layout::{BUS_BITS, K_BITS, KECCAK_DEPTH};
use verifier::{
    E, FOLD_GRINDING_BITS, K, MAX_BATCHED_CLAIMS, OOD_GRINDING_BITS, QUERY_GRINDING_BITS, bus_grinding_bits,
    derive_config, grinding_bits, stack_offsets, subspace_roots,
};

use super::arith::{dot, dot_acc, eq_bits, eq_eval, eq_kernel, horner, ml_eval, powers, product};
use super::builder::{Builder, Call, ONE, Var, ZERO};
use super::transcript::{Query, ShapeSource, Source, Transcript};

/// The bus trees: push, pull, count.
const N_TREES: usize = verifier::N_BUS_TREES;
/// `log2` of the instances of a pack.
const PACK_BITS: usize = 4;
const _: () = assert!(PACK == 1 << PACK_BITS);
/// The ring switch's map width.
const RING_MAP_WIDTH: usize = 8;
/// `y`, the extension's generator over K.
const Y: E = E::new(0, 1);

/// A sumcheck: each round's message (its coefficients after the derived one), its grind and its challenge.
pub(super) fn sumcheck(
    b: &mut Builder,
    tx: &mut Transcript,
    mut claim: Var,
    count: usize,
    eqs: &[Option<Var>],
) -> (Vec<Var>, Var) {
    let mut point = Vec::with_capacity(eqs.len());
    for eq in eqs {
        let poly = match eq {
            None => {
                let constant = tx.next_scalar(b);
                let tail = tx.next_scalars(b, count - 2);
                let derived = tail.iter().fold(claim.clone(), |acc, t| acc + t.clone());
                [vec![constant, derived], tail].concat()
            }
            Some(e) => {
                let tail = tx.next_scalars(b, count - 1);
                let sum = tail.iter().fold(Var::zero(), |acc, t| acc + t.clone());
                let first = b.mul_add(e, &sum, &claim);
                [vec![first], tail].concat()
            }
        };
        tx.grind(b, grinding_bits((count - 1 + usize::from(eq.is_some())) as u128));
        let challenge = tx.sample(b);
        claim = horner(b, &poly, &challenge);
        point.push(challenge);
    }
    (point, claim)
}

/// The bus's batched GKR over the three trees: the count root, the point and the trees' leaf values there.
fn gkr(b: &mut Builder, tx: &mut Transcript, depth: usize) -> (Var, Vec<Var>, Vec<Var>) {
    let shared = tx.next_scalar(b);
    let count = tx.next_scalar(b);
    let mut values = vec![shared.clone(), shared, count.clone()];
    let mut point: Vec<Var> = Vec::new();
    let mut layer = depth;
    while layer > 0 {
        let step = if layer % 2 == 1 { 1 } else { 2 };
        tx.grind(b, grinding_bits(N_TREES as u128 - 1));
        let combiner = tx.sample(b);
        let claim = horner(b, &values, &combiner);
        let eqs: Vec<Option<Var>> = point.iter().cloned().map(Some).collect();
        let (x, claim) = sumcheck(b, tx, claim, (1 << step) + 1, &eqs);
        let children: Vec<Vec<Var>> = (0..N_TREES).map(|_| tx.next_scalars(b, 1 << step)).collect();
        let products: Vec<Var> = children.iter().map(|c| product(b, c)).collect();
        let combined = horner(b, &products, &combiner);
        tx.assert_eq(b, &claim, &combined, "a bus GKR layer");
        let last = layer == step;
        tx.grind(b, grinding_bits((step << usize::from(last)) as u128));
        let y = tx.samples(b, step);
        values = children.iter().map(|c| ml_eval(b, c, &y)).collect();
        point = [y, x].concat();
        layer -= step;
    }
    (count, point, values)
}

/// Each bus tree's blocks, as their table and flush.
type SideBlocks<'a> = [Vec<(usize, &'a Flush)>; 2];

/// The bus's blocks: per tree, its block sizes (the public tuple first on the push tree) and the tables' flushes.
fn bus_blocks(circuit: &Circuit) -> ([Vec<usize>; 2], SideBlocks<'_>) {
    let mut sizes = [vec![0], Vec::new()];
    let mut blocks: SideBlocks = [Vec::new(), Vec::new()];
    for (t, table) in circuit.tables.iter().enumerate() {
        for flush in &table.flushes {
            let side = usize::from(flush.direction == Direction::Pull);
            sizes[side].push(table.log_height);
            blocks[side].push((t, flush));
        }
    }
    (sizes, blocks)
}

/// A table's polynomial on its padding rows, by the sorted structure columns of each monomial, coefficients constant.
fn padding_poly(table: &Table, e: &Expr) -> BTreeMap<Vec<usize>, E> {
    let mut out = BTreeMap::new();
    for &(m, c) in e.terms() {
        let mut coeff = E::from(c);
        let mut structure = Vec::new();
        for column in m.columns() {
            match table.columns[column] {
                Column::Structure(_) => structure.push(column),
                _ => coeff = coeff * table.padding[column],
            }
        }
        structure.sort_unstable();
        *out.entry(structure).or_insert(ZERO) += coeff;
    }
    out
}

/// A separable structure column's extension at a point of wires.
fn structure_mle(b: &mut Builder, s: &Structure, point: &[Var]) -> Var {
    assert!(s.registered.is_none(), "a leaf child's structure is separable");
    let mut total = Var::zero();
    for term in &s.terms {
        let factors: Vec<Var> = point
            .iter()
            .enumerate()
            .map(|(k, r)| {
                let (a, c) = term.factors.get(k).copied().unwrap_or((K(1), K(1)));
                // (1 + r) a + r c = a + r (a + c).
                r.scale_k(a + c) + E::from(a)
            })
            .collect();
        total += &product(b, &factors).scale_k(term.coeff);
    }
    total
}

/// The padding corrections of a child's tables: what each block's padding rows add to the sum its form owes against
/// the identity.
///
/// Each is a combination of suffix sums `sum_{z >= rows} eq(point, z) s(z)` of products of structure columns, each a
/// sum of separable terms.
/// A term's sum runs a recursion over the row bits, low first; past a term's last constrained bit every factor is one,
/// and the rest of the recursion is the same linear map of the running pair for every term of the table, computed once.
/// Each term's sum is computed once per table, whatever monomials it appears in.
struct Padding<'c> {
    circuit: &'c Circuit,
    sums: HashMap<(usize, Vec<usize>), Var>,
    terms: HashMap<(usize, Vec<(u64, u64)>), Var>,
    /// Per table, `(alpha_j, beta_j)` for every `j`: the recursion from bit `j` to the top over free bits.
    tails: HashMap<usize, Vec<(Var, Var)>>,
}

impl Padding<'_> {
    fn new(circuit: &Circuit) -> Padding<'_> {
        Padding {
            circuit,
            sums: HashMap::new(),
            terms: HashMap::new(),
            tails: HashMap::new(),
        }
    }

    fn tails(&mut self, b: &mut Builder, t: usize, point: &[Var], n: u64) -> Vec<(Var, Var)> {
        if let Some(tails) = self.tails.get(&t) {
            return tails.clone();
        }
        // Over a free bit k the pair (suffix, all) maps to (c_k suffix + d_k all, all).
        let mut out = vec![(Var::one(), Var::zero()); point.len() + 1];
        for k in (0..point.len()).rev() {
            let r = &point[k];
            let (c, d) = if n >> k & 1 == 0 {
                (r.clone() + ONE, r.clone())
            } else {
                (r.clone(), Var::zero())
            };
            let (alpha, beta) = out[k + 1].clone();
            let next_alpha = b.mul(&alpha, &c);
            let next_beta = b.mul_add(&alpha, &d, &beta);
            out[k] = (next_alpha, next_beta);
        }
        self.tails.insert(t, out.clone());
        out
    }

    /// `sum_{z >= n} eq(point, z) prod_k f_k(z_k)`, the factors given up to the last constrained bit.
    fn term(&mut self, b: &mut Builder, t: usize, factors: &[(K, K)], point: &[Var], n: u64) -> Var {
        let key = (t, factors.iter().map(|&(a, c)| (a.0, c.0)).collect::<Vec<_>>());
        if let Some(v) = self.terms.get(&key) {
            return v.clone();
        }
        let (mut suffix, mut all) = (Var::one(), Var::one());
        for (k, &(a, c)) in factors.iter().enumerate() {
            let r = &point[k];
            let w0 = (r.clone() + ONE).scale_k(a);
            let w1 = r.scale_k(c);
            suffix = if n >> k & 1 == 0 {
                let x = b.mul(&w1, &all);
                b.mul_add(&w0, &suffix, &x)
            } else {
                b.mul(&w1, &suffix)
            };
            let both = &w0 + &w1;
            all = b.mul(&all, &both);
        }
        let tails = self.tails(b, t, point, n);
        let (alpha, beta) = &tails[factors.len()];
        let at = b.mul(alpha, &suffix);
        let v = b.mul_add(beta, &all, &at);
        self.terms.insert(key, v.clone());
        v
    }

    fn sum(&mut self, b: &mut Builder, t: usize, monomial: &[usize], point: &[Var]) -> Var {
        if let Some(v) = self.sums.get(&(t, monomial.to_vec())) {
            return v.clone();
        }
        let table = &self.circuit.tables[t];
        let structure = monomial
            .iter()
            .fold(Structure::constant(K(1)), |acc, &c| match &table.columns[c] {
                Column::Structure(s) => acc.times(s),
                _ => unreachable!("only structure columns stay symbolic"),
            });
        assert!(structure.registered.is_none(), "a leaf child's structure is separable");
        let n = table.rows;
        let mut v = Var::zero();
        if point.len() >= 64 || n < 1 << point.len() {
            for term in &structure.terms {
                let free = term
                    .factors
                    .iter()
                    .rposition(|&f| f != (K(1), K(1)))
                    .map_or(0, |k| k + 1);
                let s = self.term(b, t, &term.factors[..free], point, n);
                v += &s.scale_k(term.coeff);
            }
        }
        self.sums.insert((t, monomial.to_vec()), v.clone());
        v
    }

    /// `sum_{z >= rows} eq(point, z) (leaf(z) + 1)`: `sum_i w_i T_i + (beta + 1) T_0`, `T_i` linear in the table's
    /// suffix sums.
    fn correction(
        &mut self,
        b: &mut Builder,
        t: usize,
        flush: &Flush,
        weights: &[Var],
        beta: &Var,
        point: &[Var],
    ) -> Var {
        let table = &self.circuit.tables[t];
        if let Some(gate) = flush.gate
            && table.columns[gate] == Column::Committed
        {
            return Var::zero();
        }
        let vanishes = |c: usize| matches!(&table.columns[c], Column::Structure(s) if s.vanishes_from(table.rows));
        let with_gate = |mut m: Vec<usize>| {
            if let Some(gate) = flush.gate {
                m.push(gate);
                m.sort_unstable();
            }
            m
        };
        // The identity term `beta + 1`, then each coordinate's.
        let mut parts: Vec<(Var, BTreeMap<Vec<usize>, E>)> =
            vec![(beta.clone() + ONE, BTreeMap::from([(Vec::new(), ONE)]))];
        for (coord, w) in flush.coords.iter().zip(weights) {
            parts.push((w.clone(), padding_poly(table, coord)));
        }
        let mut total = Var::zero();
        for (weight, poly) in parts {
            let mut t_i = Var::zero();
            for (monomial, c) in poly {
                let monomial = with_gate(monomial);
                if c == ZERO || monomial.iter().any(|&col| vanishes(col)) {
                    continue;
                }
                let s = self.sum(b, t, &monomial, point);
                t_i += &s.scale(c);
            }
            if !t_i.is_constant() || t_i.value() != ZERO {
                total = b.mul_add(&weight, &t_i, &total);
            }
        }
        total
    }
}

/// The weight a Keccak claim puts on each bit position of a state.
#[derive(Clone, Debug)]
enum Weights {
    /// The first claim's: lane `l`'s bit `z` weighs `u[l] x^z`.
    First(Vec<Var>),
    /// A layer's: the transpose of theta, rho, pi applied to `a[lane] e[z]`, with `e = eq(p, .)` over six bits.
    Moved { a: Vec<Var>, e: Vec<Var>, p: Vec<Var> },
}

struct KeccakClaim {
    value: Var,
    mu: Vec<Var>,
    point: Vec<Var>,
    weights: Weights,
}

/// `sum_z q[z] e[(z + k) mod 64]` for every `k` asked, with `q = eq(q_point, .)` and `e = eq(p, .)`: a recursion over
/// the six bits of `z`, low first, through the carry `z + k` makes, the states shared by shifts with the same low bits.
struct Shifts {
    m: Vec<[Var; 3]>,
    memo: HashMap<(usize, u64), [Var; 2]>,
}

impl Shifts {
    /// `m[i] = [eq1(q_i, 0) eq1(p_i, 1), eq1(q_i, 1) eq1(p_i, 0), eq1(q_i, 0) eq1(p_i, 0) + eq1(q_i, 1) eq1(p_i, 1)]`:
    /// the bit pairs that differ, and the sum of the pairs that agree, `1 + q_i + p_i`, which is linear.
    fn new(b: &mut Builder, q_point: &[Var], p: &[Var]) -> Self {
        let m = q_point
            .iter()
            .zip(p)
            .map(|(q, r)| {
                let differ01 = b.mul(&(q.clone() + ONE), r);
                let differ10 = b.mul(q, &(r.clone() + ONE));
                [differ01, differ10, q + r + ONE]
            })
            .collect();
        Self {
            m,
            memo: HashMap::new(),
        }
    }

    /// The carry states after the low `level` bits of `k`: with `bit` of `k` and carry `c`, a pair `(z, w)` of bits of
    /// `z` and of `z + k` agree when `bit = c`.
    /// So bit 0 maps `(A0, A1)` to `(A0 D + A1 M01, A1 M10)`, bit 1 to `(A0 M01, A0 M10 + A1 D)`.
    fn state(&mut self, b: &mut Builder, level: usize, k: u64) -> [Var; 2] {
        if level == 0 {
            return [Var::one(), Var::zero()];
        }
        let low = k & ((1 << level) - 1);
        if let Some(s) = self.memo.get(&(level, low)) {
            return s.clone();
        }
        let [a0, a1] = self.state(b, level - 1, low);
        let [m01, m10, d] = self.m[level - 1].clone();
        let next = if low >> (level - 1) & 1 == 0 {
            let x = b.mul(&a1, &m01);
            [b.mul_add(&a0, &d, &x), b.mul(&a1, &m10)]
        } else {
            let x = b.mul(&a1, &d);
            [b.mul(&a0, &m01), b.mul_add(&a0, &m10, &x)]
        };
        self.memo.insert((level, low), next.clone());
        next
    }

    fn at(&mut self, b: &mut Builder, k: u64) -> Var {
        let [s0, s1] = self.state(b, self.m.len(), k % 64);
        s0 + s1
    }
}

/// The position `k` columns along from lane `lane`, in the same row.
fn along(lane: usize, k: usize) -> usize {
    (lane % 5 + k) % 5 + 5 * (lane / 5)
}

/// `sum_lane s[lane] sum_z v[z] W[lane][z]` for moved weights `W`, given `shift(k) = sum_z v[z] e[(z + k) mod 64]`.
fn moved_inner(b: &mut Builder, a: &[Var], s: &[Var], shift: &mut dyn FnMut(&mut Builder, u64) -> Var) -> Var {
    // W[lane][z] = T_lane(z) + sum_{l = x+1 mod 5} T_l(z) + sum_{l = x+4 mod 5} T_l(z+1), T_l(z) = a[pi l] e[(z+rho l)].
    let p: Vec<Var> = (0..STATE_LANES)
        .map(|l| {
            let sh = shift(b, u64::from(KECCAK_RHO[l]));
            b.mul(&a[KECCAK_PI[l]], &sh)
        })
        .collect();
    let q: Vec<Var> = (0..STATE_LANES)
        .map(|l| {
            let sh = shift(b, u64::from(KECCAK_RHO[l]) + 1);
            b.mul(&a[KECCAK_PI[l]], &sh)
        })
        .collect();
    let column = |v: &[Var], x: usize| (0..5).fold(Var::zero(), |acc, y| acc + v[x + 5 * y].clone());
    let mut total = dot(b, s, &p);
    for x in 0..5 {
        let weight = column(s, x);
        let inner = column(&p, (x + 1) % 5) + column(&q, (x + 4) % 5);
        total = b.mul_add(&weight, &inner, &total);
    }
    total
}

/// The instance weights at `s`: each unit vector's embedding at `s`.
fn instance_weights(b: &mut Builder, s: &Var) -> Vec<Var> {
    let embed_bits = 24;
    let pw = powers(b, s, embed_bits);
    RMFE_EMBED
        .iter()
        .map(|&e| {
            (0..embed_bits)
                .filter(|bit| e >> bit & 1 == 1)
                .fold(Var::zero(), |acc, bit| acc + pw[bit].clone())
        })
        .collect()
}

/// One layer of the Keccak reduction, a claim `step` layers below the outputs to one a layer further down.
fn keccak_layer(
    b: &mut Builder,
    tx: &mut Transcript,
    shape: KeccakShape,
    step: usize,
    claim: &KeccakClaim,
) -> KeccakClaim {
    let pack_bits = shape.log_steps - PACK_BITS;
    // 1] The product polynomial against the claim, iota's known flips added.
    b.scope("kr product");
    let product_poly = tx.next_scalars(b, PRODUCT_BITS);
    let functionals: Vec<Var> = (0..PRODUCT_BITS)
        .map(|c| {
            (0..PACK)
                .filter(|&i| RMFE_PROJECT[i] >> c & 1 == 1)
                .fold(Var::zero(), |acc, i| acc + claim.mu[i].clone())
        })
        .collect();
    let projected = dot(b, &functionals, &product_poly);
    let segments = eq_kernel(b, &claim.point[pack_bits..]);
    let iota = match &claim.weights {
        Weights::First(u) => {
            let mut mix = Var::zero();
            for (segment, w) in segments.iter().enumerate().take(shape.segments()) {
                let constant = KECCAK_RC[shape.depth * (segment + 1) - step - 1];
                mix += &w.scale_k(K(constant));
            }
            b.mul(&u[0], &mix)
        }
        Weights::Moved { a, e, .. } => {
            // Lane 0's weights: T_0, the lanes of column 1 at z, the lanes of column 4 at z + 1.
            let terms: Vec<(usize, u64)> = std::iter::once((0, 0))
                .chain((0..5).map(|y| (1 + 5 * y, 0)))
                .chain((0..5).map(|y| (4 + 5 * y, 1)))
                .collect();
            let mut total = Var::zero();
            for (segment, w) in segments.iter().enumerate().take(shape.segments()) {
                let constant = KECCAK_RC[shape.depth * (segment + 1) - step - 1];
                let mut inner = Var::zero();
                for &(l, delta) in &terms {
                    let shift = u64::from(KECCAK_RHO[l]) + delta;
                    let sum = (0..64u64)
                        .filter(|z| constant >> z & 1 == 1)
                        .fold(Var::zero(), |acc, z| acc + e[((z + shift) % 64) as usize].clone());
                    inner = b.mul_add(&a[KECCAK_PI[l]], &sum, &inner);
                }
                total = b.mul_add(w, &inner, &total);
            }
            total
        }
    };
    let mu_sum = claim.mu.iter().fold(Var::zero(), |acc, m| acc + m.clone());
    let lhs = b.mul_add(&iota, &mu_sum, &projected);
    tx.assert_eq(b, &lhs, &claim.value, "a Keccak product");

    // 2] A random point of the packs.
    b.scope("kr point");
    tx.grind(b, grinding_bits(PRODUCT_BITS as u128 - 1));
    let s = tx.sample(b);
    let mu = instance_weights(b, &s);
    let kappa = mu.iter().fold(Var::zero(), |acc, m| acc + m.clone());
    let value = horner(b, &product_poly, &s);

    // 3] The pack and the segment.
    b.scope("kr sumchecks");
    let eqs: Vec<Option<Var>> = claim.point.iter().cloned().map(Some).collect();
    let (point, value) = sumcheck(b, tx, value, 3, &eqs);

    // 4] The bit position.
    let (local, value) = sumcheck(b, tx, value, 4, &vec![None; LOCAL_BITS]);
    let t = tx.next_scalars(b, 3);
    b.scope("kr kernels");
    let eq_z = eq_kernel(b, &local[..6]);
    let eq_lane = eq_kernel(b, &local[6..]);
    b.scope("kr at_local");
    let at_local = match &claim.weights {
        Weights::First(u) => {
            let lanes = dot(b, &eq_lane[..STATE_LANES], u);
            // sum_z eq(local, z) x^z = prod_i ((1 + r_i) + r_i x^(2^i)).
            let factors: Vec<Var> = local[..6]
                .iter()
                .enumerate()
                .map(|(i, r)| r.scale_k(K(1) + K(1 << (1 << i))) + ONE)
                .collect();
            let powers = product(b, &factors);
            b.mul(&lanes, &powers)
        }
        Weights::Moved { a, p, .. } => {
            let mut shifts = Shifts::new(b, &local[..6], p);
            moved_inner(b, a, &eq_lane[..STATE_LANES], &mut |b, k| shifts.at(b, k))
        }
    };
    // kappa T0 + (kappa + T1) T2.
    let k_t0 = b.mul(&kappa, &t[0]);
    let mixed = b.mul_add(&(kappa + t[1].clone()), &t[2], &k_t0);
    let lhs = b.mul(&at_local, &mixed);
    tx.assert_eq(b, &lhs, &value, "a Keccak layer");

    // 5] One claim on the round's input, quadratic in beta.
    b.scope("kr lanes");
    tx.grind(b, grinding_bits(2));
    let beta = tx.sample(b);
    let a: Vec<Var> = (0..STATE_LANES)
        .map(|lane| {
            let inner = b.mul_add(&beta, &eq_lane[along(lane, 3)], &eq_lane[along(lane, 4)]);
            b.mul_add(&beta, &inner, &eq_lane[lane])
        })
        .collect();
    let inner = b.mul_add(&beta, &t[2], &t[1]);
    let value = b.mul_add(&beta, &inner, &t[0]);
    KeccakClaim {
        value,
        mu,
        point,
        weights: Weights::Moved {
            a,
            e: eq_z,
            p: local[..6].to_vec(),
        },
    }
}

/// The per-lane weights of an opening of `count` segments from segment `first`, at the slot challenges.
fn slot_weights(
    b: &mut Builder,
    claim: &KeccakClaim,
    pack_bits: usize,
    slot: &[Var],
    first: usize,
    count: usize,
) -> Vec<Var> {
    let segments = eq_kernel(b, &claim.point[pack_bits..]);
    let slots = eq_kernel(b, slot);
    (0..STATE_LANES)
        .map(|lane| {
            let mut total = Var::zero();
            for segment in 0..count {
                total = b.mul_add(
                    &segments[segment],
                    &slots[STATE_LANES * (first + segment) + lane],
                    &total,
                );
            }
            total
        })
        .collect()
}

/// What the Keccak reduction leaves: the committed outputs' word at a point, if any, and the inputs' slices at another.
struct KeccakOpenings {
    outputs: Option<(Vec<Var>, Var)>,
    inputs: (Vec<Var>, Vec<Var>),
}

fn verify_keccak(
    b: &mut Builder,
    tx: &mut Transcript,
    shape: KeccakShape,
    instance: &[Var],
    output: &[Var],
) -> KeccakOpenings {
    let pack_bits = shape.log_steps - PACK_BITS;
    let segment_bits = (usize::BITS - (shape.segments() - 1).leading_zeros()) as usize;
    tx.grind(b, grinding_bits((segment_bits + LANE_BITS) as u128));
    let segment = tx.samples(b, segment_bits);
    let point = [&instance[PACK_BITS..], &segment[..]].concat();
    let lane_point = tx.samples(b, LANE_BITS);
    let lanes = eq_kernel(b, &lane_point);
    let last_segment = eq_bits(b, shape.segments() as u64 - 1, &segment);
    let outputs_dot = dot(b, &lanes[..STATE_LANES], output);
    let last = b.mul(&last_segment, &outputs_dot);
    let committed = if shape.segments() > 1 {
        tx.next_scalar(b)
    } else {
        Var::zero()
    };
    let first = KeccakClaim {
        value: committed.clone() + last,
        mu: eq_kernel(b, &instance[..PACK_BITS]),
        point,
        weights: Weights::First(lanes[..STATE_LANES].to_vec()),
    };
    let mut claim = keccak_layer(b, tx, shape, 0, &first);
    for step in 1..shape.depth {
        claim = keccak_layer(b, tx, shape, step, &claim);
    }

    b.scope("kr open");
    let mut outputs = None;
    if shape.segments() > 1 {
        let (slot, value) = sumcheck(b, tx, committed, 3, &vec![None; shape.slot_bits()]);
        let s = slot_weights(b, &first, pack_bits, &slot, 1, shape.segments() - 1);
        let Weights::First(u) = &first.weights else {
            unreachable!("the first claim")
        };
        let w0 = dot(b, &s, u);
        let word = tx.next_scalar(b);
        let lhs = b.mul(&w0, &word);
        tx.assert_eq(b, &lhs, &value, "a Keccak output opening");
        outputs = Some(([instance, &slot[..]].concat(), word));
    }
    let (low, value) = sumcheck(b, tx, claim.value.clone(), 3, &[None, None, None, None]);
    let (slot, value) = sumcheck(b, tx, value, 3, &vec![None; shape.slot_bits()]);
    let s = slot_weights(b, &claim, pack_bits, &slot, 0, shape.segments());
    let slices = tx.next_scalars(b, K_BITS);
    let Weights::Moved { a, e, .. } = &claim.weights else {
        unreachable!("a layer's claim")
    };
    let inner = moved_inner(b, a, &s, &mut |b, k| {
        let shifted: Vec<Var> = (0..64).map(|z| e[((z + k) % 64) as usize].clone()).collect();
        dot(b, &slices, &shifted)
    });
    let mu_at = ml_eval(b, &claim.mu, &low);
    let lhs = b.mul(&mu_at, &inner);
    tx.assert_eq(b, &lhs, &value, "a Keccak input opening");
    let point = [&low[..], &claim.point[..pack_bits], &slot[..]].concat();
    KeccakOpenings {
        outputs,
        inputs: (point, slices),
    }
}

/// `value^(2^(8 p))`.
fn frobenius_8(b: &mut Builder, value: &Var, p: usize) -> Var {
    (0..RING_MAP_WIDTH * p).fold(value.clone(), |v, _| b.square(&v))
}

/// The ring switch: the target and the coefficients of the weight the stacked opening checks against.
fn ring_switch(b: &mut Builder, tx: &mut Transcript, s: &[Var], batch_bits: u32) -> (Var, Vec<Var>) {
    tx.grind(b, batch_bits);
    let challenges = tx.samples(b, 2 * RING_MAP_WIDTH);
    let (f, g) = challenges.split_at(RING_MAP_WIDTH);
    // coefficients[p 8 + b] = f_p g_b^(2^(8 p)).
    let mut coefficients = Vec::with_capacity(K_BITS);
    let mut gp = g.to_vec();
    for (p, f_p) in f.iter().enumerate() {
        if p > 0 {
            gp = gp.iter().map(|v| frobenius_8(b, v, 1)).collect();
        }
        for g_b in &gp {
            coefficients.push(b.mul(f_p, g_b));
        }
    }
    // The target: sum_p f_p (sum_j psi(s_j) z_p^j)^(2^(8 p)), z_p = GEN^(2^(8 (8 - p))) walked down from p = 7.
    let images: Vec<Var> = s
        .iter()
        .map(|value| {
            let mut psi = Var::zero();
            let mut power = value.clone();
            for (i, g_b) in g.iter().enumerate() {
                psi = b.mul_add(g_b, &power, &psi);
                if i + 1 < g.len() {
                    power = b.square(&power);
                }
            }
            psi
        })
        .collect();
    let mut target = Var::zero();
    let mut z = E::new(2, 0);
    for p in (0..RING_MAP_WIDTH).rev() {
        z = (0..RING_MAP_WIDTH).fold(z, |v, _| v.square());
        let mut zj = ONE;
        let mut at = Var::zero();
        for image in &images {
            at += &image.scale(zj);
            zj *= z;
        }
        let at = b.wire(&at);
        let frob = frobenius_8(b, &at, p);
        target = b.mul_add(&f[p], &frob, &target);
    }
    (target, coefficients)
}

/// `sum_c coefficients[c] prod_i (1 + r_i^(2^c) + x_i)`, the ring switch's weight at `x`.
fn ring_weight(b: &mut Builder, r: &[Var], x: &[Var], coefficients: &[Var]) -> Var {
    let mut total = Var::zero();
    let mut frob = r.to_vec();
    for (c, coefficient) in coefficients.iter().enumerate() {
        let factors: Vec<Var> = frob.iter().zip(x).map(|(v, xi)| v + xi + ONE).collect();
        let prod = product(b, &factors);
        total = b.mul_add(coefficient, &prod, &total);
        if c + 1 < coefficients.len() {
            frob = frob.iter().map(|v| b.square(v)).collect();
        }
    }
    total
}

/// The normalized subspace polynomials `What_i(x)`, `i <= mu`.
/// `roots` the subspace polynomials' normalizers and their inverses.
fn subspace_at(b: &mut Builder, roots: &[(K, K)], x: &Var) -> Vec<Var> {
    let mut basis = x.clone();
    let mut values = Vec::with_capacity(roots.len());
    for (i, &(root, inverse)) in roots.iter().enumerate() {
        values.push(basis.scale_k(inverse));
        if i + 1 < roots.len() {
            basis = b.square_plus(&basis, root);
        }
    }
    values
}

/// `sum_c p_c X_c(x)`, `X_c = prod_{i: c_i = 1} What_i(x)`.
fn novel_eval(b: &mut Builder, coefficients: &[Var], what: &[Var]) -> Var {
    let mut basis = vec![Var::one()];
    for value in what {
        if basis.len() >= coefficients.len() {
            break;
        }
        let doubled: Vec<Var> = basis.iter().map(|v| b.mul(v, value)).collect();
        basis.extend(doubled);
    }
    basis.truncate(coefficients.len());
    dot(b, coefficients, &basis)
}

/// One opened row folded at its point `x`, round by round: `values[i] = values[2i+1] + (alpha + beta x) values[2i]`.
fn fold_row(b: &mut Builder, mut values: Vec<Var>, x: &Var, rounds: &[(Var, Var)]) -> Var {
    for (alpha, beta) in rounds {
        let affine = b.mul_add(beta, x, alpha);
        let affine = b.wire(&affine);
        values = values
            .as_chunks::<2>()
            .0
            .iter()
            .map(|[v0, v1]| b.mul_add(&affine, v0, v1))
            .collect();
    }
    assert_eq!(values.len(), 1, "one round per lane variable");
    values.pop().expect("one value")
}

/// A claim glued into WHIR's running claim, and the weight it owes back at the terminal point.
enum Glued {
    Ood {
        scalar: Var,
        start: usize,
        z: Vec<Var>,
    },
    Queries {
        scalar: Var,
        start: usize,
        whats: Vec<Vec<Var>>,
        weights: Vec<Var>,
    },
}

/// One stacked claim's weight: an `eq` at a point of the low coordinates times a selector of the rest, or the ring
/// switch's, or the OOD sample's.
enum StackWeight {
    Column {
        group: usize,
        point: Vec<Var>,
        variables: usize,
        index: u64,
    },
    Ring {
        variables: usize,
        index: u64,
        r: Vec<Var>,
        coefficients: Vec<Var>,
    },
    Full(Vec<Var>),
}

/// `sum_i scales_i weight_i(x)`, the selectors' products shared among the claims that agree on their top bits.
fn evaluate_basis(b: &mut Builder, claims: &[StackWeight], scales: &[Var], x: &[Var]) -> Var {
    let n = x.len();
    let mut memo: HashMap<(usize, u64), Var> = HashMap::new();
    // eq(bits of `selector`, x[variables..]): the top `n - variables` coordinates, from the top down.
    let mut selector = |b: &mut Builder, variables: usize, selector: u64| -> Var {
        let mut acc = Var::one();
        for m in 1..=n - variables {
            let top = selector >> (n - variables - m);
            if let Some(v) = memo.get(&(m, top)) {
                acc = v.clone();
                continue;
            }
            let coord = n - m;
            let bit = top & 1;
            let factor = x[coord].clone() + E::new(1 ^ bit, 0);
            acc = b.mul(&acc, &factor);
            memo.insert((m, top), acc.clone());
        }
        acc
    };
    let mut total = Var::zero();
    // Column claims of one table share their low point: group them.
    let mut groups: BTreeMap<(usize, usize), (Vec<Var>, Var)> = BTreeMap::new();
    for (claim, scale) in claims.iter().zip(scales) {
        match claim {
            StackWeight::Column {
                group,
                point,
                variables,
                index,
            } => {
                let sel = selector(b, *variables, index >> variables);
                let entry = groups
                    .entry((*group, *variables))
                    .or_insert_with(|| (point.clone(), Var::zero()));
                entry.1 = b.mul_add(scale, &sel, &entry.1);
            }
            StackWeight::Ring {
                variables,
                index,
                r,
                coefficients,
            } => {
                let sel = selector(b, *variables, index >> variables);
                let w = ring_weight(b, r, &x[..*variables], coefficients);
                let sw = b.mul(&sel, &w);
                total = b.mul_add(scale, &sw, &total);
            }
            StackWeight::Full(z) => {
                let w = eq_eval(b, z, x);
                total = b.mul_add(scale, &w, &total);
            }
        }
    }
    for (_, (point, sum)) in groups {
        let e = eq_eval(b, &point, &x[..point.len()]);
        total = b.mul_add(&e, &sum, &total);
    }
    total
}

/// Core WHIR verifier returning `(rotated_terminal_point, glued_weight, folded_at_tail, claim)` without evaluating
/// `evaluate_basis` or asserting the final terminal, allowing multi-rate callers to share a single `evaluate_basis`.
fn verify_whir_core(
    b: &mut Builder,
    tx: &mut Transcript,
    log_n: usize,
    log_inv_rate: usize,
    target: Var,
    root: [Var; 2],
) -> (Vec<Var>, Var, Var, Var) {
    let config = derive_config(log_n, log_inv_rate).expect("a child's opening shape");
    let levels = config.folds.len();
    let mut claim = target;
    let mut alphas: Vec<Var> = Vec::new();
    let mut glued: Vec<Glued> = Vec::new();
    let mut root = root;
    for (level, (&fold_count, &level_rate)) in config.folds.iter().zip(&config.log_inv_rates).enumerate() {
        b.scope("whir rounds");
        let mut rounds = Vec::with_capacity(fold_count);
        for _ in 0..fold_count {
            let table = tx.next_scalars(b, 4);
            let (u0, w, c0, c1) = (&table[0], &table[1], &table[2], &table[3]);
            tx.grind(b, FOLD_GRINDING_BITS);
            let alpha = tx.sample(b);
            let beta = tx.sample(b);
            // u0 + beta c0 + alpha (u0 + claim + alpha w + beta (c0 + c1)).
            let bc0 = b.mul(&beta, c0);
            let bc1 = b.mul(&beta, c1);
            let aw = b.mul(&alpha, w);
            let inner = u0.clone() + claim.clone() + aw + bc0.clone() + bc1;
            claim = b.mul_add(&alpha, &inner, &(u0.clone() + bc0));
            alphas.push(alpha.clone());
            rounds.push((alpha, beta));
        }
        let mu = log_n - alphas.len();
        let final_level = level == levels - 1;
        let roots: Vec<(K, K)> = subspace_roots(mu).into_iter().map(|r| (r, r.inv())).collect();
        let depth = mu + level_rate;
        let lanes = 1 << fold_count;
        let words = if level == 0 { lanes } else { 2 * lanes };
        let lanes_of = |row: &[Var]| -> Vec<Var> {
            if level == 0 {
                row.iter().rev().cloned().collect()
            } else {
                row.as_chunks::<2>()
                    .0
                    .iter()
                    .map(|[w0, w1]| w0.clone() + w1.scale(Y))
                    .collect()
            }
        };
        if final_level {
            let folded = tx.next_scalars(b, (1 << mu) + fold_count);
            tx.grind(b, QUERY_GRINDING_BITS);
            let queries = tx.sample_queries(b, depth, config.queries[level]);
            let rows = tx.merkle(b, [&root[0], &root[1]], &queries, words);
            b.scope("whir queries");
            for (query, row) in queries.iter().zip(&rows) {
                let what = subspace_at(b, &roots, &query.position);
                let value = fold_row(b, lanes_of(row), &query.position, &rounds);
                let expected = novel_eval(b, &folded, &what);
                tx.assert_eq(b, &value, &expected, "a WHIR final query");
            }
            b.scope("whir rounds");
            let (tail, claim) = sumcheck(b, tx, claim, 3, &vec![None; mu]);
            let point = [&alphas[..], &tail[..]].concat();
            let lane_folds = config.folds[0];
            let rotated = [&point[lane_folds..], &point[..lane_folds]].concat();
            b.scope("whir glued");
            let mut glued_weight = Var::zero();
            for g in &glued {
                match g {
                    Glued::Ood { scalar, start, z } => {
                        let w = eq_eval(b, z, &point[*start..]);
                        glued_weight = b.mul_add(scalar, &w, &glued_weight);
                    }
                    Glued::Queries {
                        scalar,
                        start,
                        whats,
                        weights,
                    } => {
                        let p = &point[*start..];
                        let mut sum = Var::zero();
                        for (what, qw) in whats.iter().zip(weights) {
                            let mut prod = qw.clone();
                            for (pk, wk) in p.iter().zip(what) {
                                // prod (1 + p_k (1 + What_k)): p_k What_k + p_k, then times the running product.
                                let f = b.mul_add(pk, wk, pk);
                                prod = b.mul_add(&prod, &f, &prod);
                            }
                            sum += &prod;
                        }
                        glued_weight = b.mul_add(scalar, &sum, &glued_weight);
                    }
                }
            }
            let at = ml_eval(b, &folded[..1 << mu], &tail);
            return (rotated, glued_weight, at, claim);
        }
        let halves = tx.next_scalars(b, 2);
        let high = tx.next_scalars(b, fold_count);
        tx.grind(b, OOD_GRINDING_BITS);
        let z = tx.samples(b, mu);
        let ood_value = tx.next_scalar(b);
        tx.grind(b, QUERY_GRINDING_BITS);
        let queries: Vec<Query> = tx.sample_queries(b, depth, config.queries[level]);
        let lambda = tx.sample(b);
        let weights = powers(b, &lambda, queries.len());
        let rows = tx.merkle(b, [&root[0], &root[1]], &queries, words);
        b.scope("whir queries");
        let mut batched = Var::zero();
        let mut whats = Vec::with_capacity(queries.len());
        for ((query, row), qw) in queries.iter().zip(&rows).zip(&weights) {
            let what = subspace_at(b, &roots, &query.position);
            let high_at = novel_eval(b, &high, &what);
            let correction = b.mul(&high_at, &what[mu]);
            let folded = fold_row(b, lanes_of(row), &query.position, &rounds);
            batched = b.mul_add(qw, &(folded + correction), &batched);
            whats.push(what[..mu].to_vec());
        }
        claim = b.mul_add(&lambda, &ood_value, &claim);
        let lambda2 = b.mul(&lambda, &lambda);
        claim = b.mul_add(&lambda2, &batched, &claim);
        glued.push(Glued::Ood {
            scalar: lambda,
            start: alphas.len(),
            z,
        });
        glued.push(Glued::Queries {
            scalar: lambda2,
            start: alphas.len(),
            whats,
            weights,
        });
        root = [halves[0].clone(), halves[1].clone()];
    }
    unreachable!("the opening ends at its final level");
}

/// WHIR, the stacked commitment's opening, its terminal weight `evaluate_basis`.
#[expect(
    clippy::too_many_arguments,
    reason = "the opening's inputs, as the native verifier takes them"
)]
fn verify_whir(
    b: &mut Builder,
    tx: &mut Transcript,
    log_n: usize,
    log_inv_rate: usize,
    target: Var,
    root: [Var; 2],
    claims: &[StackWeight],
    scales: &[Var],
) {
    let (rotated, glued_weight, at, claim) = verify_whir_core(b, tx, log_n, log_inv_rate, target, root);
    b.scope("stacked claims");
    let basis = evaluate_basis(b, claims, scales, &rotated);
    let terminal = b.mul(&(basis + glued_weight), &at);
    tx.assert_eq(b, &terminal, &claim, "the WHIR terminal");
}

/// The value of a degree-two polynomial of a table's columns at their evaluations, products shared.
fn expr_at(b: &mut Builder, e: &Expr, evals: &[Var], products: &mut HashMap<(usize, usize), Var>) -> Var {
    let mut out = Var::zero();
    for &(m, c) in e.terms() {
        let v = match m {
            Monomial::One => Var::one(),
            Monomial::Linear(a) => evals[a].clone(),
            Monomial::Quadratic(x, y) => products
                .entry((x.min(y), x.max(y)))
                .or_insert_with(|| b.mul(&evals[x], &evals[y]))
                .clone(),
        };
        out += &v.scale_k(c);
    }
    out
}

/// The registered structure column evaluations claimed by a child proof at its table sumcheck point, deferred out of
/// the child verifier to be batched against the child circuit's [`verifier::circuit::RegisteredStack`].
#[derive(Clone, Debug)]
pub struct FreshRegistered {
    /// The child's table sumcheck evaluation point `point` (LSB-first, length `max_table_log`).
    pub table_point: Vec<Var>,
    /// Claimed evaluation of each `Structure::registered` column of the child circuit, in canonical `(table, column)`
    /// order matching `RegisteredStack::slots`.
    pub evals: Vec<Var>,
}

/// Verify a child's proof of `circuit` at rate `2^-log_inv_rate`, its public input the first four output lanes of
/// `statement`, inside the recursion circuit.
///
/// Any `Structure::registered` columns of `circuit` are not evaluated in-circuit; their claimed table-sumcheck
/// evaluations are returned in [`FreshRegistered`] for deferred batching.
///
/// # Panics
///
/// If the child circuit is not one the native verifier accepts proofs of (malformed, too large, an unsupported rate).
pub fn verify_child(
    b: &mut Builder,
    circuit: &Circuit,
    log_inv_rate: usize,
    statement: &Call,
    source: &mut dyn Source,
) -> FreshRegistered {
    // Every circuit a node verifies is a key's, validated when the key was built.
    debug_assert!(circuit.validate().is_ok(), "a child circuit is well formed");
    let iv = circuit.fiat_shamir_iv().words();
    let (mut tx, public) = Transcript::new(b, source, iv, statement);
    verify_child_with_tx(b, circuit, log_inv_rate, &mut tx, public)
}

/// Verify a child's proof of `circuit` at rate `2^-log_inv_rate` on an already-initialized transcript `tx` whose
/// public input lanes are `public` (four `K`-embedded wires).
pub fn verify_child_with_tx(
    b: &mut Builder,
    circuit: &Circuit,
    log_inv_rate: usize,
    tx: &mut Transcript,
    public: [Var; 4],
) -> FreshRegistered {
    // What the native verifier checks of the circuit alone: none of it costs a row.
    // Every circuit a node verifies is a key's, validated when the key was built.
    debug_assert!(circuit.validate().is_ok(), "a child circuit is well formed");
    let layout = CircuitLayout::new(circuit).expect("a child circuit fits the commitment");
    assert!(
        verifier::circuit::stacked_claims(&layout) <= MAX_BATCHED_CLAIMS,
        "a child's opening batches at most the claims the grind covers"
    );

    // 1] The rate, then the commitment's root and its OOD sample.
    b.scope("commitment");
    let rate = tx.next_scalar(b);
    tx.assert_eq(
        b,
        &rate,
        &Var::constant(E::new(log_inv_rate as u64, 0)),
        "the child's rate",
    );
    let (fresh, root, target, claims, scales) = verify_pre_whir(b, circuit, &layout, tx, public);
    verify_whir(b, tx, layout.stack_log, log_inv_rate, target, root, &claims, &scales);
    tx.finish(b);
    fresh
}

/// Verify a child proof of `circuit` at any supported rate (`MIN_LOG_INV_RATE..=MAX_LOG_INV_RATE`), gated by boolean
/// wire `active`.
///
/// The rate-independent prefix (commitment, OOD, Bus GKR, Table Sumcheck, Keccak reduction, Ring Switch) runs once;
/// `CAP_DUP` then forks the sponge's nine capacity lanes into four rate-specialized WHIR branches, only the selected
/// rate's branch active.
pub fn verify_child_any_rate(
    b: &mut Builder,
    circuit: &Circuit,
    iv: [Var; 2],
    pi: [Var; 2],
    public: [Var; 4],
    active: Var,
    active_rate: Option<usize>,
    source: &mut dyn Source,
) -> FreshRegistered {
    // Every circuit a node verifies is a key's, validated when the key was built.
    debug_assert!(circuit.validate().is_ok(), "a child circuit is well formed");
    let layout = CircuitLayout::new(circuit).expect("a child circuit fits the commitment");
    assert!(
        verifier::circuit::stacked_claims(&layout) <= MAX_BATCHED_CLAIMS,
        "a child's opening batches at most the claims the grind covers"
    );

    let mut tx = Transcript::from_wires(b, source, iv, pi);
    tx.set_active(active.clone());

    b.scope("commitment");
    let rate_var = tx.next_scalar(b);
    let r_sel: [Var; 4] = std::array::from_fn(|idx| {
        let want = idx + 1;
        let bit = u64::from(active_rate == Some(want));
        let v = b.hint(E::new(bit, 0));
        b.assert_bool(&v, "rate selector bit");
        v
    });
    for i in 0..4 {
        for j in (i + 1)..4 {
            b.assert_mul_add_zero(&r_sel[i], &r_sel[j], &Var::zero(), "rate selectors mutually exclusive");
        }
    }
    let sum_sel = r_sel[0].clone() + r_sel[1].clone() + r_sel[2].clone() + r_sel[3].clone();
    b.assert_eq(&sum_sel, &active, "active child picks exactly one rate");
    let expected_rate = r_sel[0].scale(E::new(1, 0))
        + r_sel[1].scale(E::new(2, 0))
        + r_sel[2].scale(E::new(3, 0))
        + r_sel[3].scale(E::new(4, 0));
    b.assert_eq_if(&active, &rate_var, &expected_rate, "child rate matches selector");

    let (fresh, root, target, claims, scales) = verify_pre_whir(b, circuit, &layout, &mut tx, public);
    let forked = tx.fork_cap_for_rates(b);
    let mut mux_rotated = vec![Var::zero(); layout.stack_log];
    let mut mux_glued = Var::zero();
    let mut mux_at = Var::zero();
    let mut mux_claim = Var::zero();
    for (idx, prev_call) in forked.into_iter().enumerate() {
        let rate_num = idx + 1;
        let mut dummy = ShapeSource;
        let branch_source: &mut dyn Source = if active_rate == Some(rate_num) {
            source
        } else {
            &mut dummy
        };
        let mut branch_tx = Transcript::resume(branch_source, prev_call, Some(r_sel[idx].clone()));
        let (rotated, glued_weight, at, claim) = verify_whir_core(
            b,
            &mut branch_tx,
            layout.stack_log,
            rate_num,
            target.clone(),
            root.clone(),
        );
        branch_tx.finish(b);
        for (dst, coord) in mux_rotated.iter_mut().zip(&rotated) {
            *dst = b.mul_add(&r_sel[idx], coord, dst);
        }
        mux_glued = b.mul_add(&r_sel[idx], &glued_weight, &mux_glued);
        mux_at = b.mul_add(&r_sel[idx], &at, &mux_at);
        mux_claim = b.mul_add(&r_sel[idx], &claim, &mux_claim);
    }
    b.scope("stacked claims");
    let basis = evaluate_basis(b, &claims, &scales, &mux_rotated);
    let terminal = b.mul(&(basis + mux_glued), &mux_at);
    b.assert_eq_if(&active, &terminal, &mux_claim, "the WHIR terminal");
    fresh
}

/// Verify a child proof of `circuit` at a single fixed `log_inv_rate`, gated by boolean wire `active`.
#[expect(
    clippy::too_many_arguments,
    reason = "matches verify_child_any_rate without the rate-branching overhead"
)]
pub fn verify_child_fixed_rate(
    b: &mut Builder,
    circuit: &Circuit,
    iv: [Var; 2],
    pi: [Var; 2],
    public: [Var; 4],
    active: Var,
    log_inv_rate: usize,
    source: &mut dyn Source,
) -> FreshRegistered {
    let mut tx = Transcript::from_wires(b, source, iv, pi);
    tx.set_active(active);
    verify_child_with_tx(b, circuit, log_inv_rate, &mut tx, public)
}

/// Everything in `verify_child` after reading the rate and before `verify_whir` (100% rate-independent).
fn verify_pre_whir(
    b: &mut Builder,
    circuit: &Circuit,
    layout: &CircuitLayout,
    tx: &mut Transcript,
    public: [Var; 4],
) -> (FreshRegistered, [Var; 2], Var, Vec<StackWeight>, Vec<Var>) {
    let halves = tx.next_scalars(b, 2);
    let root = [halves[0].clone(), halves[1].clone()];
    tx.grind(b, OOD_GRINDING_BITS);
    let ood_point = tx.samples(b, layout.stack_log);
    let ood_value = tx.next_scalar(b);

    // 2] The bus.
    b.scope("bus gkr");
    let (sizes, sides) = bus_blocks(circuit);
    let depth = verifier::circuit::bus_depth(circuit);
    assert!(depth < 64, "a child's bus fits the protocol");
    tx.grind(b, bus_grinding_bits(depth));
    let weights = tx.samples(b, 1 << BUS_BITS);
    let beta = tx.sample(b);
    let (count_root, zeta, tree_values) = gkr(b, tx, depth);
    tx.assert_nonzero(b, &count_root, "the bus count");

    b.scope("bus padding");
    let mut padding = Padding::new(circuit);
    let mut blocks: [Vec<(usize, &Flush, Var)>; 2] = [Vec::new(), Vec::new()];
    let mut totals = Vec::with_capacity(N_TREES);
    for side in 0..2 {
        let (offsets, _) = stack_offsets(&sizes[side]);
        let selector = |b: &mut Builder, block: usize| {
            let variables = sizes[side][block];
            eq_bits(b, offsets[block] >> variables, &zeta[variables..])
        };
        let mut total = tree_values[side].clone() + ONE;
        let framework = usize::from(side == 0);
        if side == 0 {
            let channel = E::from(circuit.public_channel);
            let mut fp = weights[0].scale(channel) + beta.clone() + ONE;
            for (w, pi) in weights[1..5].iter().zip(&public) {
                fp = b.mul_add(w, pi, &fp);
            }
            let sel = selector(b, 0);
            total = b.mul_add(&sel, &fp, &total);
        }
        for (i, &(t, flush)) in sides[side].iter().enumerate() {
            let table = &circuit.tables[t];
            let sel = selector(b, framework + i);
            let correction = padding.correction(b, t, flush, &weights, &beta, &zeta[..table.log_height]);
            total = b.mul_add(&sel, &(correction + ONE), &total);
            blocks[side].push((t, flush, sel));
        }
        totals.push(total);
    }
    totals.push(tree_values[2].clone() + ONE);

    // 3] The table sumcheck.
    b.scope("table sumcheck");
    let n_constraints: usize = circuit.tables.iter().map(|t| t.constraints.len()).sum();
    let n_powers = n_constraints + N_TREES;
    tx.grind(b, grinding_bits(n_powers as u128 - 1));
    let xi = tx.sample(b);
    let xi_powers = powers(b, &xi, n_powers);
    let (constraint_powers, form_powers) = xi_powers.split_at(n_constraints);
    let heights: Vec<usize> = circuit.tables.iter().map(|t| t.log_height).collect();
    let n_rounds = heights.iter().copied().max().unwrap_or(0);
    let target = dot(b, form_powers, &totals);
    let (challenges, claim) = sumcheck(b, tx, target, 4, &vec![None; n_rounds]);
    let point: Vec<Var> = challenges.into_iter().rev().collect();
    let table_weights: Vec<Var> = heights
        .iter()
        .map(|&h| {
            let factors: Vec<Var> = (0..n_rounds)
                .map(|v| {
                    if h > v {
                        zeta[v].clone() + point[v].clone() + ONE
                    } else {
                        point[v].clone()
                    }
                })
                .collect();
            product(b, &factors)
        })
        .collect();
    b.scope("table terminal");
    let evaluations: Vec<Vec<Var>> = circuit.tables.iter().map(|t| tx.next_scalars(b, t.width())).collect();
    // Each block's weight in the terminal: its tree's power times its selector.
    let block_weights: [Vec<Var>; 2] = std::array::from_fn(|side| {
        blocks[side]
            .iter()
            .map(|(_, _, sel)| b.mul(&form_powers[side], sel))
            .collect()
    });
    let mut terminal = Var::zero();
    let mut fresh_reg_evals = Vec::new();
    let mut cursor = 0;
    for (t, table) in circuit.tables.iter().enumerate() {
        let evals = &evaluations[t];
        let table_point = &point[..table.log_height];
        for (c, column) in table.columns.iter().enumerate() {
            if let Column::Structure(s) = column {
                if s.registered.is_some() {
                    fresh_reg_evals.push(evals[c].clone());
                } else {
                    let mle = structure_mle(b, s, table_point);
                    tx.assert_eq(b, &mle, &evals[c], "a structure column's evaluation");
                }
            }
        }
        let mut products = HashMap::new();
        // sum_c xi^c C_c: per monomial, its coefficient a combination of powers.
        let mut by_monomial: BTreeMap<Monomial, Var> = BTreeMap::new();
        for (i, constraint) in table.constraints.iter().enumerate() {
            for &(m, c) in constraint.terms() {
                let entry = by_monomial.entry(m).or_insert_with(Var::zero);
                *entry += &constraint_powers[cursor + i].scale_k(c);
            }
        }
        cursor += table.constraints.len();
        let mut summand = Var::zero();
        for (m, coefficient) in by_monomial {
            let value = expr_at(b, &Expr::from_terms([(m, K(1))]), evals, &mut products);
            summand = b.mul_add(&coefficient, &value, &summand);
        }
        for side in 0..2 {
            for ((bt, flush, _), weight) in blocks[side].iter().zip(&block_weights[side]) {
                if *bt != t {
                    continue;
                }
                let coords: Vec<Var> = flush
                    .coords
                    .iter()
                    .map(|e| expr_at(b, e, evals, &mut products))
                    .collect();
                let fingerprint = dot_acc(b, &weights[..coords.len()], &coords, beta.clone());
                let leaf = match flush.gate {
                    None => fingerprint,
                    Some(gate) => b.mul_add(&evals[gate], &(fingerprint + ONE), &Var::one()),
                };
                summand = b.mul_add(weight, &leaf, &summand);
            }
        }
        terminal = b.mul_add(&table_weights[t], &summand, &terminal);
    }
    tx.assert_eq(b, &terminal, &claim, "the table sumcheck's terminal");

    // 4] The Keccak reduction, then the ring switch.
    b.scope("keccak reduction");
    let k = circuit.keccak.table;
    let (q, shape) = layout.keccak;
    let table = &circuit.tables[k];
    let mut output = vec![Var::zero(); STATE_LANES];
    for (c, column) in table.columns.iter().enumerate() {
        if let Column::KeccakOut(l) = column {
            output[*l] = evaluations[k][c].clone();
        }
    }
    assert_eq!(shape.depth, KECCAK_DEPTH);
    let openings = verify_keccak(b, tx, shape, &point[..table.log_height], &output);
    let (input_point, slices) = openings.inputs;
    b.scope("ring switch");
    let batch_bits = verifier::batch_grinding_bits(verifier::circuit::stacked_claims(layout));
    let (ring_target, coefficients) = ring_switch(b, tx, &slices, batch_bits);

    // 5] Every claim on the stack, in one opening.
    b.scope("whir");
    let mut claims = vec![StackWeight::Ring {
        variables: q.variables,
        index: q.index,
        r: input_point,
        coefficients,
    }];
    let mut values = vec![ring_target];
    let table_points: Vec<Vec<Var>> = circuit.tables.iter().map(|t| point[..t.log_height].to_vec()).collect();
    for (t, placements) in layout.placements.iter().enumerate() {
        for (c, placement) in placements.iter().enumerate() {
            if let Some(p) = placement {
                claims.push(StackWeight::Column {
                    group: t,
                    point: table_points[t].clone(),
                    variables: p.variables,
                    index: p.index,
                });
                values.push(evaluations[t][c].clone());
            }
        }
    }
    if let Some((point, word)) = openings.outputs {
        claims.push(StackWeight::Column {
            group: usize::MAX,
            point,
            variables: q.variables,
            index: q.index,
        });
        values.push(word);
    }
    claims.push(StackWeight::Full(ood_point));
    values.push(ood_value);
    let batch = tx.sample(b);
    let scales = powers(b, &batch, claims.len());
    let target = dot(b, &scales, &values);
    (
        FreshRegistered {
            table_point: point,
            evals: fresh_reg_evals,
        },
        root,
        target,
        claims,
        scales,
    )
}

//! The bus (§sec:gp to §sec:leafstack): its three trees' leaves, their grand products by GKR, and the leaf claims
//! that GKR ends on, split into what the verifier can check.
//!
//! A tree's leaves are a stack of blocks, one per flush of each table and one per boundary set: block `b` holds the
//! fingerprints `β + Σ_x α_x·σ_x(z)` of its rows' tuples (characteristic two), the identity on its padding rows.
//! The push and pull trees have one product (the bus balances), the count tree the product of every access count
//! (each nonzero). The batched GKR ([`gkr`]) leaves one claim per tree at one point `ζ`, which splits by block
//! (eq:gkr_leaves): a boundary block's share is a combination of public columns and of committed columns at `ζ`,
//! whose values are sent; a table's blocks become one degree-two [`Form`] over its columns, `B^s_j`, which the table
//! sumcheck proves ([`crate::constraints`]).

use crate::constraints::Form;
use crate::gkr::{self, Ones};
use pcs::sumcheck::product_sumcheck;
use primitives::cast_slice;
use primitives::field::{Acc8, F64, F64x8, F128, F128x8, g_pow, mul_by_g};
use primitives::multilinear::eq_eval;
use primitives::transcript::ProverState;
use std::ops::Range;
use verifier::N_BUS_TREES;
use verifier::layout::{BUS_BITS, GLOBAL_COLUMN_BASES, TABLE_WIDTHS};

/// One tuple coordinate as a function of the block's row `z`.
#[derive(Clone, Debug)]
pub enum Coord {
    /// A public constant (domain separator, opcode, the seed count `1`).
    Const(F64),
    /// A committed column, value `col[z]`.
    Col(usize),
    /// `g^k · col[z]`, a virtual column (§sec:vm): a count's increment or the fall-through pc, `k = 1`.
    GCol(usize, u32),
    /// The product `g^k · col_a[z] · col_b[z]` of two committed columns: an address `fp·g^o` rides the bus as one,
    /// committed nowhere (§sec:m3).
    Prod(usize, usize, u32),
    /// `c * col[z]`, a committed column scaled by any constant of `K` (a circuit's coefficient).
    Lin(F64, usize),
    /// `c * col_a[z] * col_b[z]`, the product of two committed columns scaled by any constant of `K`.
    Quad(F64, usize, usize),
    /// The index column `g^z` (§sec:idxcol), free via the factored MLE.
    Index,
    /// Column `s` of the stacked bytecode (§sec:e2e-bc, [`isa::Program::stacked_bytecode`]): public, not committed,
    /// both parties form its MLE.
    Public(usize),
    /// A sum of `Const`/`Col`/`GCol`/`Prod` terms: a value a row derives from its columns (an `XOR`/`MUL` result, a
    /// `DEREF` store, a `JUMP` successor) without committing it. Only a table's blocks carry one, or a `Prod`: the
    /// table sumcheck settles them, while a boundary block's coordinates must be single columns.
    Sum(Vec<Coord>),
}

/// A flushing rule: `2^kappa` rows, each a tuple of coordinates. The first `rows` flush; the rest are a table's
/// padding rows (§sec:e2e-pad), whose leaves are `1`, and `padding` is the tuple at the table's padding row, which the
/// guest's padding term reads.
#[derive(Clone, Debug)]
pub struct Block {
    pub kappa: usize,
    pub rows: usize,
    pub coords: Vec<Coord>,
    pub padding: Vec<F64>,
    /// The table whose flush this is, by index; `None` for a boundary block.
    pub owner: Option<usize>,
    /// A boolean column that turns the flush on row by row: a row's leaf is its fingerprint where the gate is 1 and
    /// the identity where it is 0, `1 + gate * (1 + fingerprint)`.
    /// A gated block's coordinates are linear in its table's columns, so its leaf stays of degree two.
    pub gate: Option<usize>,
}

impl Block {
    /// A boundary block, every row of which flushes.
    pub fn full(kappa: usize, coords: Vec<Coord>) -> Self {
        Self {
            kappa,
            rows: 1 << kappa,
            coords,
            padding: Vec::new(),
            owner: None,
            gate: None,
        }
    }
}

/// A table coordinate's value on a row whose local columns are `row`.
pub(crate) fn coord_at(c: &Coord, row: &[F64]) -> F64 {
    match c {
        Coord::Const(v) => *v,
        Coord::Col(i) => row[*i],
        Coord::GCol(i, k) => g_pow(*k as usize) * row[*i],
        Coord::Prod(i, j, k) => g_pow(*k as usize) * row[*i] * row[*j],
        Coord::Lin(c, i) => *c * row[*i],
        Coord::Quad(c, i, j) => *c * row[*i] * row[*j],
        Coord::Sum(cs) => cs.iter().map(|c| coord_at(c, row)).sum(),
        Coord::Index | Coord::Public(_) => unreachable!("a table's bus block carries no virtual coordinate"),
    }
}

/// Placement of each block in the stacked leaf vector (input order).
#[derive(Clone, Debug)]
pub struct Layout {
    pub mu: usize,
    pub offsets: Vec<usize>,
}

/// Stack blocks largest-first at aligned offsets; `μ = ⌈log2 Σ 2^{κ_b}⌉`.
pub fn layout(blocks: &[Block]) -> Layout {
    let kappas: Vec<usize> = blocks.iter().map(|b| b.kappa).collect();
    let (offsets, mu) = verifier::stack_offsets(&kappas);
    Layout {
        mu,
        offsets: offsets.into_iter().map(|offset| offset as usize).collect(),
    }
}

/// An evaluation claim on a committed column, settled by the PCS opening.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ColumnClaim {
    pub col: usize,
    pub point: Vec<F128>,
    pub value: F128,
}

/// What the bus hands on: the boundary blocks' column claims, the GKR's point `ζ` (the table sumcheck's eq point),
/// and per tree each table's form `B^s_j`. What the forms sum to is never sent: the verifier derives each tree's total.
pub struct BusProof {
    pub claims: Vec<ColumnClaim>,
    pub point: Vec<F128>,
    /// `forms[tree][table]`.
    pub forms: [Vec<Form>; N_BUS_TREES],
}

/// One bus tree: its blocks, where they sit, and its fingerprint weights `α⃗` and `β`.
struct Tree<'a> {
    blocks: &'a [Block],
    layout: Layout,
    alpha: &'a [F128],
    beta: F128,
}

/// Prove the bus balances (§sec:gp to §sec:leafstack).
///
/// The stream: the [`verifier::bus_grinding_bits`] grind and the fingerprint `(α⃗, β)`; the batched GKR
/// ([`gkr::prove_products`]); the boundary blocks' fresh column values; the bytecode's share
/// ([`prove_bytecode_share`]).
pub(crate) fn prove_balance(
    blocks: [&[Block]; N_BUS_TREES],
    cols: &[&[F64]],
    stacked_bytecode: &[u64],
    ps: &mut ProverState,
) -> BusProof {
    assert_eq!(
        layout(blocks[0]).mu,
        layout(blocks[1]).mu,
        "push and pull blocks are paired, so their layouts match"
    );
    let tables: Vec<Range<usize>> = (GLOBAL_COLUMN_BASES.iter().zip(TABLE_WIDTHS))
        .map(|(&base, width)| base..base + width)
        .collect();
    prove_balance_of(blocks, cols, &tables, Some(stacked_bytecode), ps)
}

/// The bus over any tables: `tables[t]` is the range of global columns table `t` owns, and `bytecode` the
/// stacked public columns a public coordinate names, whose share of the push tree is proved after the leaves (the VM's
/// bytecode), or `None` when no block names one.
pub fn prove_balance_of(
    blocks: [&[Block]; N_BUS_TREES],
    cols: &[&[F64]],
    tables: &[Range<usize>],
    bytecode: Option<&[u64]>,
    ps: &mut ProverState,
) -> BusProof {
    // The columns [`Coord::Public`] names.
    let public: Vec<&[F64]> = bytecode.map_or_else(Vec::new, |bytecode| {
        cast_slice(bytecode).chunks_exact(bytecode.len() >> BUS_BITS).collect()
    });
    let mut layouts = blocks.map(layout);
    // The VM's push and pull blocks are paired, so their depths match; a circuit's need not, and the deeper sets the
    // trees' common depth.
    let mu = layouts[0].mu.max(layouts[1].mu);
    assert!(layouts[2].mu <= mu, "the count tree is the shortest");
    let widest = blocks.iter().flat_map(|b| b.iter()).map(|b| b.coords.len()).max();
    assert!(
        widest.unwrap_or(0) <= 1 << BUS_BITS,
        "a tuple's coordinates index its slots"
    );

    let bits = verifier::bus_grinding_bits(mu);
    tracing::info_span!("Bus grind", mu, bits).in_scope(|| ps.grind(bits));
    let alpha = ps.sample_vec(1 << BUS_BITS);
    let beta = ps.sample();
    // The count tree's leaf is the count itself: weight one in slot 0, `β = 0`. Its leaves are a prefix of the push
    // tree's depth, at which `ζ` splits.
    let mut count_alpha = vec![F128::ZERO; 1 << BUS_BITS];
    count_alpha[0] = F128::ONE;
    let fingerprints = [(&alpha, beta), (&alpha, beta), (&count_alpha, F128::ZERO)];
    for layout in &mut layouts {
        layout.mu = mu;
    }
    let trees: [Tree; N_BUS_TREES] = std::array::from_fn(|s| Tree {
        blocks: blocks[s],
        layout: layouts[s].clone(),
        alpha: fingerprints[s].0,
        beta: fingerprints[s].1,
    });

    let leaves = crate::stage!("Bus leaves", || trees
        .each_ref()
        .map(|tree| build_leaves(tree, cols, &public)));
    let ones = trees.each_ref().map(padding_runs);
    let (zeta, _) = crate::stage!("Bus GKR", || gkr::prove_products(leaves, ones, ps));

    let mut claims = Vec::new();
    let mut forms: [Vec<Form>; N_BUS_TREES] =
        std::array::from_fn(|_| tables.iter().map(|range| Form::new(range.len())).collect());
    crate::stage!("Bus decompose", || {
        for (tree, forms) in trees.iter().zip(&mut forms) {
            decompose(tree, cols, &zeta, tables, forms, &mut claims, ps);
        }
        if bytecode.is_some() {
            prove_bytecode_share(blocks[0], &public, &zeta, &alpha, ps);
        }
    });
    BusProof {
        claims,
        point: zeta,
        forms,
    }
}

/// A non-constant coordinate's term of a leaf, which is its coefficient times this. `GCol` folds its `g^k` into the
/// coefficient.
enum Term<'a> {
    Col(usize),
    Prod(usize, usize),
    Index,
    Public(&'a [F64]),
}

/// One block's leaves, `constant + Σ_terms w·term(z)` on its first `rows` rows and the identity past them.
struct Formula<'a> {
    offset: usize,
    size: usize,
    rows: usize,
    constant: F128,
    terms: Vec<(Term<'a>, F128x8)>,
}

impl<'a> Formula<'a> {
    fn new(block: &'a Block, offset: usize, alpha: &[F128], beta: F128, public: &[&'a [F64]]) -> Self {
        let mut constant = beta;
        let mut terms = Vec::with_capacity(block.coords.len());
        for (c, &w) in block.coords.iter().zip(alpha) {
            Self::add(c, w, public, &mut terms, &mut constant);
        }
        if let Some(gate) = block.gate {
            // `1 + gate * (1 + constant + sum_i w_i col_i)`: each linear term becomes a product with the gate.
            let gated = terms.into_iter().map(|(term, w)| match term {
                Term::Col(i) => (Term::Prod(gate, i), w),
                _ => panic!("a gated block's coordinates are linear in its table's columns"),
            });
            terms = std::iter::once((Term::Col(gate), constant + F128::ONE))
                .chain(gated)
                .collect();
            constant = F128::ONE;
        }
        Self {
            offset,
            size: 1 << block.kappa,
            rows: block.rows,
            constant,
            terms: terms.into_iter().map(|(t, w)| (t, F128x8::splat(w))).collect(),
        }
    }

    /// Add coordinate `c` at weight `w`. A [`Coord::Sum`]'s terms share its weight, and the products of one pair in
    /// a sum (a gated count's) one term.
    fn add(c: &'a Coord, w: F128, public: &[&'a [F64]], terms: &mut Vec<(Term<'a>, F128)>, constant: &mut F128) {
        match c {
            Coord::Const(v) => *constant += w.mul_base(*v),
            Coord::Col(i) => terms.push((Term::Col(*i), w)),
            Coord::GCol(i, k) => terms.push((Term::Col(*i), w.mul_base(g_pow(*k as usize)))),
            Coord::Prod(i, j, k) => Self::add_prod(*i, *j, w.mul_base(g_pow(*k as usize)), terms),
            Coord::Lin(c, i) => terms.push((Term::Col(*i), w.mul_base(*c))),
            Coord::Quad(c, i, j) => Self::add_prod(*i, *j, w.mul_base(*c), terms),
            Coord::Index => terms.push((Term::Index, w)),
            Coord::Public(s) => terms.push((Term::Public(public[*s]), w)),
            Coord::Sum(cs) => {
                for c in cs {
                    Self::add(c, w, public, terms, constant);
                }
            }
        }
    }

    /// A product term, merged into the previous one when it names the same pair (a gated count's).
    fn add_prod(i: usize, j: usize, v: F128, terms: &mut Vec<(Term<'a>, F128)>) {
        match terms.last_mut() {
            Some((Term::Prod(a, b), u)) if (*a, *b) == (i, j) => *u += v,
            _ => terms.push((Term::Prod(i, j), v)),
        }
    }

    /// The leaves of rows `z..z + 8`, each a sum of products reduced once.
    #[inline(always)]
    fn leaves(&self, cols: &[&[F64]], z: usize) -> [F128; 8] {
        if z >= self.rows {
            return [F128::ONE; 8];
        }
        let n = self.rows - z;
        let load = |values: &[F64]| crate::load_k(values, z, n);
        let sum = self.terms.iter().fold(Acc8::ZERO, |acc, (term, w)| {
            acc + w.mul_base_unreduced(match *term {
                Term::Col(i) => load(cols[i]),
                Term::Prod(i, j) => load(cols[i]) * load(cols[j]),
                Term::Index => F64x8::splat(F64(isa::g_pow(z as u32))) * F64x8::from_array(&G_POWERS),
                Term::Public(vals) => load(vals),
            })
        });
        let mut leaves = (sum.reduce() + F128x8::splat(self.constant)).to_array();
        leaves[n.min(8)..].fill(F128::ONE);
        leaves
    }
}

/// `g^0` to `g^7`, which step a row's index to the next seven's.
const G_POWERS: [F64; 8] = {
    let mut powers = [F64::ONE; 8];
    let mut i = 1;
    while i < 8 {
        powers[i] = mul_by_g(powers[i - 1]);
        i += 1;
    }
    powers
};

/// A tree's leaves, every block's rows at its offset, up to the last block: the identity past them is left out.
/// Each leaf is written once, eight at a time.
fn build_leaves(tree: &Tree, cols: &[&[F64]], public: &[&[F64]]) -> Vec<F128> {
    let mut formulas: Vec<Formula> = (tree.blocks.iter().zip(&tree.layout.offsets))
        .map(|(block, &offset)| Formula::new(block, offset, tree.alpha, tree.beta, public))
        .collect();
    formulas.sort_unstable_by_key(|f| f.offset);
    if formulas.is_empty() {
        return vec![F128::ONE];
    }
    // The blocks tile the leaves from zero, largest first ([`verifier::stack_offsets`]).
    let len = formulas.iter().map(|f| f.size).sum::<usize>();
    let at = |i: usize| &formulas[formulas.partition_point(|f| f.offset <= i) - 1];
    let mut leaves = parallel::map_collect(len.div_ceil(8), |k| {
        let f = at(8 * k);
        if f.size >= 8 {
            // Aligned at its size, the block holds all eight.
            return f.leaves(cols, 8 * k - f.offset);
        }
        // The blocks of fewer than eight rows, which come last: a leaf at a time.
        std::array::from_fn(|i| match 8 * k + i {
            z if z < len => at(z).leaves(cols, z - at(z).offset)[0],
            _ => F128::ONE,
        })
    })
    .into_flattened();
    leaves.truncate(len);
    leaves
}

/// The leaves of a tree's padding rows, which hold the identity, as sorted runs.
fn padding_runs(tree: &Tree) -> Ones {
    let mut runs: Ones = (tree.blocks.iter().zip(&tree.layout.offsets))
        .filter(|(block, _)| block.rows < 1 << block.kappa)
        .map(|(block, &offset)| offset + block.rows..offset + (1 << block.kappa))
        .collect();
    runs.sort_unstable_by_key(|run| run.start);
    runs
}

/// Split a tree's leaf claim by block (eq:gkr_leaves). A table's blocks accumulate into its form, `forms[t]`; a
/// boundary block's committed columns are claimed at `ζ_{<κ}`, each value not already in `claims` sent and recorded,
/// in coordinate order. The rest of the claim is public, and the verifier derives the forms' share from it.
fn decompose(
    tree: &Tree,
    cols: &[&[F64]],
    zeta: &[F128],
    tables: &[Range<usize>],
    forms: &mut [Form],
    claims: &mut Vec<ColumnClaim>,
    ps: &mut ProverState,
) {
    let (alpha, beta) = (tree.alpha, tree.beta);
    assert_eq!(zeta.len(), tree.layout.mu);
    for (block, &offset) in tree.blocks.iter().zip(&tree.layout.offsets) {
        let (zeta_lo, zeta_hi) = zeta.split_at(block.kappa);
        if let Some(t) = block.owner {
            let sel = offset >> block.kappa;
            let sel_bits: Vec<F128> = (0..zeta_hi.len())
                .map(|k| F128::new(((sel >> k) & 1) as u64, 0))
                .collect();
            let eq_sel = eq_eval(&sel_bits, zeta_hi);
            let base = tables[t].start;
            let mut fingerprint = Form::new(tables[t].len());
            fingerprint.constant = beta;
            for (c, &w) in block.coords.iter().zip(alpha) {
                add_to_form(c, w, base, &mut fingerprint);
            }
            let leaf = match block.gate {
                None => fingerprint,
                Some(gate) => gated(fingerprint, gate - base),
            };
            forms[t] = Form::sum([std::mem::replace(&mut forms[t], Form::new(0)), leaf.scaled(eq_sel)]);
            continue;
        }
        assert!(block.gate.is_none(), "a boundary block flushes every row");

        // The block's columns not yet claimed at `ζ_lo`, in coordinate order, at `ζ_lo` in one pass.
        let mut fresh: Vec<usize> = Vec::new();
        for c in &block.coords {
            if let Coord::Col(i) | Coord::GCol(i, _) | Coord::Lin(_, i) = c
                && !known_claim(claims, *i, zeta_lo)
                && !fresh.contains(i)
            {
                fresh.push(*i);
            }
        }
        let terms: Vec<(&[F64], Option<&[F64]>)> = fresh.iter().map(|&i| (cols[i], None)).collect();
        for (&col, value) in fresh.iter().zip(crate::eq::eq_sums(zeta_lo, &terms)) {
            ps.add_scalar(value);
            let point = zeta_lo.to_vec();
            claims.push(ColumnClaim { col, point, value });
        }
    }
}

/// Add coordinate `c` of a table's block to that table's form at weight `w`, global column `i` its local `i - base`.
/// A [`Coord::Sum`]'s terms share its weight.
fn add_to_form(c: &Coord, w: F128, base: usize, form: &mut Form) {
    match c {
        Coord::Const(v) => form.constant += w.mul_base(*v),
        Coord::Col(i) => form.coeffs[*i - base] += w,
        Coord::GCol(i, k) => form.coeffs[*i - base] += w.mul_base(g_pow(*k as usize)),
        Coord::Prod(i, j, k) => form.prods.push((*i - base, *j - base, w.mul_base(g_pow(*k as usize)))),
        Coord::Lin(c, i) => form.coeffs[*i - base] += w.mul_base(*c),
        Coord::Quad(c, i, j) => form.prods.push((*i - base, *j - base, w.mul_base(*c))),
        Coord::Sum(cs) => {
            for c in cs {
                add_to_form(c, w, base, form);
            }
        }
        Coord::Index | Coord::Public(_) => unreachable!("a table's bus block carries no virtual coordinate"),
    }
}

/// A gated block's leaf as a form, `1 + gate * (1 + fingerprint)`, from its fingerprint's form, which is linear.
fn gated(fingerprint: Form, gate: usize) -> Form {
    assert!(
        fingerprint.prods.is_empty(),
        "a gated block's coordinates are linear in its table's columns"
    );
    let mut leaf = Form::new(fingerprint.coeffs.len());
    leaf.constant = F128::ONE;
    leaf.coeffs[gate] = fingerprint.constant + F128::ONE;
    leaf.prods = (fingerprint.coeffs.iter().enumerate())
        .filter(|(_, c)| !c.is_zero())
        .map(|(i, &c)| (gate, i, c))
        .collect();
    leaf
}

/// Whether `(col, point)` is already claimed: push and pull share their point, so a column read by both, or by two
/// blocks of one height, is sent and opened once.
fn known_claim(claims: &[ColumnClaim], col: usize, point: &[F128]) -> bool {
    claims.iter().any(|c| c.col == col && c.point == point)
}

/// A block's public columns, in coordinate order.
fn public_columns<'a>(block: &Block, public: &[&'a [F64]]) -> impl Iterator<Item = &'a [F64]> {
    block.coords.iter().filter_map(|c| match c {
        Coord::Public(s) => Some(public[*s]),
        _ => None,
    })
}

/// The program's share of a bytecode leaf, `S = Σ_x α_x·P(ζ_lo, x)` over the slots `x` of the stacked bytecode `P`
/// (§sec:e2e-bc), reduced to one evaluation of `P`. The stream: `S`, a sumcheck of [`BUS_BITS`] degree-two rounds
/// over `x`, the low bit bound first, ending at `r⃗`, then `P(ζ_lo, r⃗)`, whose product with `α̃(r⃗)` the verifier
/// checks against the last round.
fn prove_bytecode_share(push: &[Block], public: &[&[F64]], zeta: &[F128], alpha: &[F128], ps: &mut ProverState) {
    let block = (push.iter())
        .find(|block| public_columns(block, public).next().is_some())
        .expect("the push side seeds the bytecode");
    let zeta_lo = &zeta[..block.kappa];
    let columns: Vec<(&[F64], Option<&[F64]>)> = public_columns(block, public).map(|c| (c, None)).collect();
    let mut evals = crate::eq::eq_sums(zeta_lo, &columns).into_iter();
    let slots: Vec<F128> = (0..1 << BUS_BITS)
        .map(|x| match block.coords.get(x) {
            Some(Coord::Public(_)) => evals.next().unwrap(),
            _ => F128::ZERO,
        })
        .collect();
    ps.add_scalar(alpha.iter().zip(&slots).map(|(&a, &p)| a * p).sum());
    let (_, slots, _) = product_sumcheck(ps, alpha.to_vec(), slots, 1, F128::ONE);
    ps.add_scalar(slots[0]);
}

#[cfg(test)]
mod tests {
    use super::*;
    use primitives::test_rng::Rng;

    /// A coordinate's value at row `z`, from its definition.
    fn coord_value(c: &Coord, cols: &[&[F64]], public: &[&[F64]], z: usize) -> F64 {
        match c {
            Coord::Const(v) => *v,
            Coord::Col(i) => cols[*i][z],
            Coord::GCol(i, k) => g_pow(*k as usize) * cols[*i][z],
            Coord::Prod(i, j, k) => g_pow(*k as usize) * cols[*i][z] * cols[*j][z],
            Coord::Lin(c, i) => *c * cols[*i][z],
            Coord::Quad(c, i, j) => *c * cols[*i][z] * cols[*j][z],
            Coord::Index => g_pow(z),
            Coord::Public(s) => public[*s][z],
            Coord::Sum(cs) => cs.iter().map(|c| coord_value(c, cols, public, z)).sum(),
        }
    }

    /// The leaves by their definition, every block at its offset.
    fn naive_leaves(tree: &Tree, cols: &[&[F64]], public: &[&[F64]]) -> Vec<F128> {
        let len = tree.blocks.iter().map(|blk| 1 << blk.kappa).sum::<usize>().max(1);
        let mut leaves = vec![F128::ONE; len];
        for (b, blk) in tree.blocks.iter().enumerate() {
            for z in 0..blk.rows {
                leaves[tree.layout.offsets[b] + z] = (blk.coords.iter().zip(tree.alpha))
                    .fold(tree.beta, |acc, (c, &wi)| {
                        acc + wi.mul_base(coord_value(c, cols, public, z))
                    });
            }
        }
        leaves
    }

    /// The builder's leaves are their definitions.
    #[test]
    fn built_leaves_match_the_definition() {
        let mut rng = Rng::new(0x9E37_79B9_7F4A_7C15);
        let columns: Vec<Vec<F64>> = (0..6)
            .map(|_| (0..1 << 12).map(|_| F64(rng.next_u64())).collect())
            .collect();
        let cols: Vec<&[F64]> = columns.iter().map(Vec::as_slice).collect();
        let bytecode: Vec<F64> = (0..1 << 11).map(|_| F64(rng.next_u64())).collect();
        let public = [bytecode.as_slice()];
        let block = |kappa: usize, rows: usize, coords: Vec<Coord>| Block {
            kappa,
            rows,
            coords,
            padding: Vec::new(),
            owner: None,
            gate: None,
        };
        use Coord::*;
        let wide = |count: Coord| {
            vec![
                Const(F64(5)),
                Index,
                count,
                Prod(0, 2, 1),
                Sum(vec![Col(4), GCol(5, 3)]),
            ]
        };
        let narrow = |count: Coord| vec![Const(F64(7)), Col(3), count, Public(0)];
        let push = vec![
            block(12, 3001, wide(GCol(1, 1))),
            block(11, 1 << 11, narrow(Col(2))),
            block(2, 3, vec![Const(F64(1)), Col(4)]),
            block(0, 1, vec![Const(F64(2))]),
        ];
        let pull = vec![
            block(12, 3001, wide(Col(1))),
            block(11, 1 << 11, narrow(GCol(2, 1))),
            block(1, 2, vec![Const(F64(3)), Col(0)]),
        ];
        let count = vec![block(12, 3001, vec![Col(1)]), block(11, 1 << 11, vec![Col(2)])];
        let alpha = rng.ext_vec(1 << BUS_BITS);
        let beta = F128::new(27, 18);
        for (blocks, beta) in [(&push, beta), (&pull, beta), (&count, F128::ZERO)] {
            let tree = Tree {
                blocks,
                layout: layout(blocks),
                alpha: &alpha,
                beta,
            };
            assert_eq!(build_leaves(&tree, &cols, &public), naive_leaves(&tree, &cols, &public));
        }
    }
}

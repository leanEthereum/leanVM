//! The bus: a single shared channel balanced by a grand product (§sec:gp through §sec:leafstack). Each
//! interaction wires a table's columns into width-`m` tuples and flushes them in a
//! direction; the bus balances when pushed and pulled tuples form the same
//! multiset, proven by grand products over the leaf vectors `β − π_α(σ)` under one
//! fingerprint `(α⃗, β)`, `α⃗` a weight per tuple slot, plus the count tree. One
//! batched GKR reduces the three trees to leaf claims `Ṽ₀(ζ)` at one point,
//! decomposed into evaluation claims on the committed columns. Tuple coordinates
//! `σ_i` are `K`-valued (column entries, g-powers, separators); the fingerprint
//! challenges `α, β` are `E`-valued, so a leaf accumulates via the mixed `mul_base`
//! product (3 PMULL per coordinate).

use crate::gkr;
use crate::transcript::ProverState;
use primitives::cast_slice;
use primitives::field::{F64, F192, F192Unreduced, g_pow};
use primitives::multilinear::{eq_eval, interp, mle_eval_par};
use std::mem::MaybeUninit;
use std::ops::Range;
use verifier::N_BUS_TREES;
use verifier::layout::BUS_BITS;

/// One tuple coordinate as a function of the block's row `z`.
#[derive(Clone, Debug)]
pub enum Coord {
    /// A public constant (domain separator, opcode, the seed count `1`).
    Const(F64),
    /// A committed column, value `col[z]`.
    Col(usize),
    /// `c · col[z]` for a constant `c`: a virtual column (§sec:vm), such as a count's increment `g·count`.
    Scaled(usize, F64),
    /// The product `c · col_a[z] · col_b[z]` of two committed columns. An address
    /// is `fp·g^o`, so this carries one on the bus without committing it: the
    /// coordinate IS the product, so no column can disagree with it (§sec:m3).
    Prod(usize, usize, F64),
    /// The index column `g^z` (§sec:idxcol), free via the factored MLE.
    Index,
    /// Column `s` of the stacked bytecode (§sec:e2e-bc, [`isa::Program::stacked_bytecode`]): public, not committed,
    /// both parties form its MLE.
    Public(usize),
    /// A sum of `Const`/`Col`/`Scaled`/`Prod` terms: any degree-2 form over the
    /// table's columns, which is all §sec:m3 asks of a coordinate. This is what
    /// carries a value a row DERIVES from its columns (an `XOR`/`MUL` result, a
    /// `DEREF` store, a `JUMP` successor) without committing a column for it, and
    /// with it the identity that would have tied the two. Like [`Coord::Prod`],
    /// only a table's blocks may carry one: the table sumcheck settles them,
    /// while a framework block has to split into per-column openings.
    Sum(Vec<Coord>),
}

/// A flushing rule: `2^kappa` rows, each a tuple of coordinates. The first `rows` flush;
/// the rest are a table's padding rows (§sec:e2e-pad), whose leaves are `1`.
#[derive(Clone, Debug)]
pub struct Block {
    pub kappa: usize,
    pub rows: usize,
    pub coords: Vec<Coord>,
}

impl Block {
    /// A block every row of which flushes.
    pub fn full(kappa: usize, coords: Vec<Coord>) -> Self {
        Self {
            kappa,
            rows: 1 << kappa,
            coords,
        }
    }
}

/// Columns committed in aligned pieces (`verifier::layout::MemoryPiece`), zero past them: the memory columns. A
/// framework block reading them flushes their rows `0..rows()` and holds 1 past them.
#[derive(Default)]
pub(crate) struct Pieces<'a> {
    /// The columns, by global index.
    pub columns: Vec<usize>,
    /// Each piece's first row and log size, largest first.
    pub pieces: Vec<(usize, usize)>,
    /// `words[j][p]`: piece `p` of column `columns[j]`.
    pub words: Vec<Vec<&'a [F64]>>,
}

impl Pieces<'_> {
    fn position(&self, col: usize) -> Option<usize> {
        self.columns.iter().position(|&c| c == col)
    }

    /// The rows the pieces cover.
    fn rows(&self) -> usize {
        self.pieces.iter().map(|&(_, log)| 1 << log).sum()
    }

    /// The column `columns[j]`, zero past its pieces, at `point`: each piece's evaluation at the low coordinates,
    /// weighed by its selector.
    fn evaluate(&self, j: usize, point: &[F192]) -> F192 {
        (self.pieces.iter().zip(&self.words[j]))
            .map(|(&(first, log), words)| piece_selector(first, log, point) * mle_eval_par(words, &point[..log]))
            .sum()
    }
}

/// A piece's share of a claim at `point` on its whole column, the piece being the column's `2^log` rows from `first`:
/// `eq` of the coordinates above `log` and the bits of `first`.
pub(crate) fn piece_selector(first: usize, log: usize, point: &[F192]) -> F192 {
    let bits: Vec<F192> = (log..point.len())
        .map(|k| F192::from(F64(((first >> k) & 1) as u64)))
        .collect();
    eq_eval(&bits, &point[log..])
}

/// Placement of each block in the stacked leaf vector (input order).
#[derive(Clone, Debug)]
pub struct Layout {
    pub mu: usize,
    pub offsets: Vec<usize>,
}

/// An evaluation claim on a committed column, settled against the witness.
/// Reconstructed identically by both sides (its value is in the proof).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ColumnClaim {
    pub col: usize,
    pub point: Vec<F192>,
    pub value: F192,
}

/// The count tree's weights: the count alone, in slot `0` (`α⃗ = (1, 0, …, 0)`, `β = 0`).
fn count_weights() -> Vec<F192> {
    let mut w = vec![F192::ZERO; 1 << BUS_BITS];
    w[0] = F192::ONE;
    w
}

/// Check the bus layout's shape. Push and pull have the same logical height, and the count
/// product is checked by the same GKR rather than by a separate root-at-random test.
fn check_bus_shape(push_blocks: &[Block], pull_blocks: &[Block], push: &Layout, pull: &Layout, count: &Layout) {
    assert_eq!(
        push.mu, pull.mu,
        "push/pull bus blocks are paired, so their layouts match"
    );
    assert!(count.mu <= push.mu, "count sums fewer bus messages than push");
    let widest = push_blocks
        .iter()
        .chain(pull_blocks)
        .map(|block| block.coords.len())
        .max()
        .unwrap_or(0);
    assert!(widest <= 1 << BUS_BITS, "a tuple's coordinates index its slots");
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

/// What a leaf term reads at row `z`, in `K`: a column (the stacked bytecode's numbered after
/// the committed ones), the product of two, or the index column `g^z`.
#[derive(Clone, Copy, PartialEq)]
enum Source {
    Col(usize),
    Prod(usize, usize),
    Index,
}

/// A non-constant coordinate as `(source, coefficient)`: its leaf contribution is
/// the mixed product `coeff · source(z)` with `coeff ∈ E`.
/// `Scaled` and `Prod` fold their constant into the coefficient.
type Term = (Source, F192);

/// Add a term to a formula's, summed into the one of the same source, which a zero sum drops.
fn add_term(terms: &mut Vec<Term>, (source, coeff): Term) {
    match terms.iter().position(|t| t.0 == source) {
        Some(i) => {
            terms[i].1 += coeff;
            if terms[i].1 == F192::ZERO {
                terms.swap_remove(i);
            }
        }
        None => terms.push((source, coeff)),
    }
}

/// Flatten one coordinate into leaf terms at coefficient `w`, the stacked bytecode's
/// columns numbered from `public`. A [`Coord::Sum`] spreads its children over the
/// SAME `w`: they are one coordinate, so they share its `α`-power.
fn push_terms(c: &Coord, w: F192, public: usize, terms: &mut Vec<Term>, constant: &mut F192) {
    match *c {
        Coord::Const(v) => *constant += w.mul_base(v),
        Coord::Col(i) => add_term(terms, (Source::Col(i), w)),
        Coord::Scaled(i, k) => add_term(terms, (Source::Col(i), w.mul_base(k))),
        Coord::Prod(i, j, k) => add_term(terms, (Source::Prod(i, j), w.mul_base(k))),
        Coord::Index => add_term(terms, (Source::Index, w)),
        Coord::Public(s) => add_term(terms, (Source::Col(public + s), w)),
        Coord::Sum(ref cs) => {
            for c in cs {
                push_terms(c, w, public, terms, constant);
            }
        }
    }
}

/// One block's leaf formula: `const_part + Σ terms(z)` on its real rows, the identity
/// on its padding rows.
#[derive(Clone)]
struct LeafBlock {
    side: usize,
    offset: usize,
    kappa: usize,
    rows: usize,
    const_part: F192,
    terms: Vec<Term>,
    /// Whether [`fill`](Self::fill) adds the leaves onto the previous block's, this formula being their
    /// [`delta`](Self::delta).
    onto: bool,
}

impl LeafBlock {
    /// `other`'s formula less this one's, for a block of the same shape: shared terms cancel.
    fn delta(&self, other: &Self) -> Self {
        let mut terms = self.terms.clone();
        for &t in &other.terms {
            add_term(&mut terms, t);
        }
        Self {
            const_part: self.const_part + other.const_part,
            terms,
            onto: true,
            ..*other
        }
    }

    /// The leaf of real row `z`, whose index column value `g^z` is `index`.
    #[inline]
    fn leaf(&self, z: usize, cols: &[&[F64]], index: F64) -> F192 {
        // The α-weighted coordinate sum defers its reductions: each mixed
        // product contributes its three raw limb products (3 PMULL, no
        // reduction tail), one combined reduction per row at the end,
        // bit-identical to summing reduced `mul_base` terms.
        let mut acc = F192Unreduced::ZERO;
        for &(source, c) in &self.terms {
            acc ^= c.mul_base_unreduced(match source {
                Source::Col(i) => cols[i][z],
                Source::Prod(i, j) => cols[i][z] * cols[j][z],
                Source::Index => index,
            });
        }
        self.const_part + acc.reduce()
    }

    /// The leaves of rows `z0..z0 + out.len()`, or with [`onto`](Self::onto) the previous
    /// block's there plus this formula's. Returns `out`, written.
    ///
    /// # Safety
    ///
    /// With [`onto`](Self::onto), `out` holds the previous block's leaves.
    unsafe fn fill<'o>(&self, z0: usize, out: &'o mut [MaybeUninit<F192>], cols: &[&[F64]]) -> &'o mut [F192] {
        let real = self.rows.saturating_sub(z0).min(out.len());
        let (real_out, padding) = out.split_at_mut(real);
        // A padding row's leaf is the identity, so it leaves the product alone.
        padding.fill(MaybeUninit::new(F192::ONE));
        #[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "vpclmulqdq"))]
        // SAFETY: forwarded to the caller.
        let done = unsafe { self.fill_lanes(z0, real_out, cols) };
        #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "vpclmulqdq")))]
        let done = 0;
        let mut index = g_pow(z0 + done);
        for (i, slot) in real_out.iter_mut().enumerate().skip(done) {
            let leaf = self.leaf(z0 + i, cols, index);
            // SAFETY: with `onto`, the slot holds the previous block's leaf, by the caller's contract.
            slot.write(if self.onto {
                (unsafe { slot.assume_init() }) + leaf
            } else {
                leaf
            });
            index = index.mul_by_g();
        }
        // SAFETY: the lanes wrote the first `done` real rows, the loop the rest of them, and the fill the padding.
        unsafe { out.assume_init_mut() }
    }

    /// [`fill`](Self::fill) [`lanes::N`] rows at a time, every term one lane-wise mixed
    /// product; returns how many rows it wrote.
    ///
    /// # Safety
    ///
    /// As [`fill`](Self::fill).
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "vpclmulqdq"))]
    unsafe fn fill_lanes(&self, z0: usize, out: &mut [MaybeUninit<F192>], cols: &[&[F64]]) -> usize {
        use lanes::{E, K, Mixed, N};
        let load = |source: &[F64], z: usize| K::load(source[z..z + N].try_into().unwrap());
        // `g^z` for the `N` rows, stepped by `g^N`.
        let mut index = K::new(std::array::from_fn(|i| g_pow(z0 + i)));
        let step = K::splat(g_pow(N));
        let coeffs: Vec<E> = self.terms.iter().map(|&(_, c)| E::splat(c)).collect();
        let constant = E::splat(self.const_part);
        let (chunks, _) = out.as_chunks_mut::<N>();
        for (k, slot) in chunks.iter_mut().enumerate() {
            let z = z0 + N * k;
            let mut acc = Mixed::ZERO;
            for (&(source, _), &c) in self.terms.iter().zip(&coeffs) {
                match source {
                    Source::Col(i) => acc.add(c, load(cols[i], z)),
                    Source::Prod(i, j) => acc.add(c, load(cols[i], z) * load(cols[j], z)),
                    Source::Index => acc.add(c, index),
                }
            }
            index = index * step;
            let leaves = acc.reduce() + constant;
            // SAFETY: with `onto`, the slot holds the previous block's leaves, by the caller's contract.
            let previous = || E::load(unsafe { slot.assume_init_ref() }.try_into().unwrap());
            if self.onto { leaves + previous() } else { leaves }.write(slot);
        }
        N * chunks.len()
    }
}

/// The lane-wise kernels [`LeafBlock::fill_lanes`] runs on: eight lanes with AVX-512
/// ([`primitives::field::x8`]), four without ([`primitives::field::x4`]).
#[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "vpclmulqdq"))]
mod lanes {
    pub(super) use primitives::field::x8::{F64x8 as K, F192x8 as E, Mixed8 as Mixed};
    pub(super) const N: usize = 8;
}
#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    target_feature = "vpclmulqdq",
    not(target_feature = "avx512f")
))]
mod lanes {
    pub(super) use primitives::field::x4::{F64x4 as K, F192x4 as E, Mixed4 as Mixed};
    pub(super) const N: usize = 4;
}

/// `dst[i] = ∏ src[4i..4i+4]`, an incomplete last four-tuple padded with the identity. Returns `dst`, written.
fn padded_products<'d>(src: &[F192], dst: &'d mut [MaybeUninit<F192>]) -> &'d mut [F192] {
    let full = src.len() / 4;
    assert!(
        (full..=full + 1).contains(&dst.len()),
        "a product per four-tuple, and one more at most"
    );
    gkr::products_into(&src[..4 * full], &mut dst[..full]);
    if full < dst.len() {
        dst[full].write(src[4 * full..].iter().product());
    }
    // SAFETY: the products wrote `dst[..full]`, and the incomplete tuple's (the empty product for an empty one) the
    // one slot after them, if any.
    unsafe { dst.assume_init_mut() }
}

/// Build every tree's leaves: block `b` row `z` holds `β − Σ_i w_i c_i(z)` for the
/// tree's fingerprint weights `w`, followed implicitly by the identity `1`
/// up to `2^μ`. The row-invariant weights and constant coordinates are folded once
/// per block into its `const_part`.
///
/// The blocks of one height and row count (a table's push, pull and count blocks,
/// which read the same columns) are built together, a chunk of rows at a time, so a
/// column is read from memory once however many blocks flush it. Each chunk's four- and sixteen-tuple products, the GKR's levels two and four,
/// are formed while it is in cache.
pub(crate) fn build_leaves(
    sides: [(&[Block], &Layout, &[F192], F192); N_BUS_TREES],
    cols: &[&[F64]],
    public: &[&[F64]],
    pieces: &Pieces,
) -> [gkr::Leaves; N_BUS_TREES] {
    /// Rows staged at a time: one block's chunk stays in L1 while its products are formed.
    const CHUNK: usize = 1 << 11;
    /// Leaves per task, whatever the group's block count, so that tasks balance.
    const TASK_LEAVES: usize = 1 << 15;
    /// Blocks below this height are left to a serial pass, being too small to own
    /// whole sixteen-tuples.
    const CHUNKED: usize = 4;

    // A term reads the stacked bytecode's columns after the committed ones, then the pieces' words.
    let committed = cols.len();
    let first_piece = committed + public.len();
    let piece_words: Vec<&[F64]> = pieces.words.iter().flatten().copied().collect();
    let cols = &[cols, public, &piece_words].concat();
    let mut blocks: Vec<LeafBlock> = Vec::new();
    let mut lens = [1usize; N_BUS_TREES];
    for (side, &(side_blocks, lay, w, beta)) in sides.iter().enumerate() {
        // `verifier::stack_offsets` packs the power-of-two blocks contiguously from zero,
        // largest first, so they tile `0..len`, and the blocks of height `CHUNKED` or
        // more precede the smaller ones.
        if !side_blocks.is_empty() {
            lens[side] = side_blocks.iter().map(|blk| 1usize << blk.kappa).sum();
        }
        for (b, blk) in side_blocks.iter().enumerate() {
            assert!(
                lay.offsets[b] + (1 << blk.kappa) <= lens[side],
                "the blocks tile the leaves"
            );
            let mut const_part = beta;
            let mut terms: Vec<Term> = Vec::with_capacity(blk.coords.len());
            for (i, c) in blk.coords.iter().enumerate() {
                push_terms(c, w[i], committed, &mut terms, &mut const_part);
            }
            let reads_pieces = |&(source, _): &Term| matches!(source, Source::Col(i) if pieces.position(i).is_some());
            if terms.iter().any(reads_pieces) {
                // A leaf block per piece, reading the piece's words, its index column scaled by `g^first`, then
                // blocks of 1 up to the block's height.
                assert_eq!(
                    blk.rows,
                    pieces.rows(),
                    "a block reading pieces flushes the rows they cover"
                );
                for (p, &(first, log)) in pieces.pieces.iter().enumerate() {
                    let terms = (terms.iter())
                        .map(|&(source, c)| match source {
                            Source::Col(i) if i < committed => {
                                let j = pieces
                                    .position(i)
                                    .expect("a block reading pieces reads no other column");
                                (Source::Col(first_piece + j * pieces.pieces.len() + p), c)
                            }
                            Source::Index => (Source::Index, c.mul_base(g_pow(first))),
                            _ => panic!("a block reading pieces reads no product and no public column"),
                        })
                        .collect();
                    blocks.push(LeafBlock {
                        side,
                        offset: lay.offsets[b] + first,
                        kappa: log,
                        rows: 1 << log,
                        const_part,
                        terms,
                        onto: false,
                    });
                }
                let mut at = blk.rows;
                while at < 1 << blk.kappa {
                    let log = at.trailing_zeros() as usize;
                    blocks.push(LeafBlock {
                        side,
                        offset: lay.offsets[b] + at,
                        kappa: log,
                        rows: 0,
                        const_part,
                        terms: Vec::new(),
                        onto: false,
                    });
                    at += 1 << log;
                }
                continue;
            }
            blocks.push(LeafBlock {
                side,
                offset: lay.offsets[b],
                kappa: blk.kappa,
                rows: blk.rows,
                const_part,
                terms,
                onto: false,
            });
        }
        debug_assert!(lens[side] <= 1usize << lay.mu);
    }

    // The blocks write every leaf of `0..n` (one identity leaf for a side without
    // blocks, below).
    let mut values: [Vec<MaybeUninit<F192>>; N_BUS_TREES] = lens.map(gkr::level);
    // The chunks write the products of the tuples inside blocks of height `CHUNKED`
    // or more, and the serial pass below the rest.
    let mut fours: [Vec<MaybeUninit<F192>>; N_BUS_TREES] = lens.map(|n| gkr::level(n.div_ceil(4)));
    let mut sixteens: [Vec<MaybeUninit<F192>>; N_BUS_TREES] = lens.map(|n| gkr::level(n.div_ceil(16)));

    let mut shapes: Vec<(usize, usize)> = blocks
        .iter()
        .filter(|b| b.kappa >= CHUNKED)
        .map(|b| (b.kappa, b.rows))
        .collect();
    shapes.sort_unstable();
    shapes.dedup();
    let groups: Vec<Vec<LeafBlock>> = shapes
        .iter()
        .map(|&shape| {
            let mut group: Vec<&LeafBlock> = blocks.iter().filter(|b| (b.kappa, b.rows) == shape).collect();
            // By offset, an interaction's pull block follows its push block, laid out alike, whose
            // formula differs from its own in a coordinate or two: filled onto the push's leaves as
            // their delta, it forms the products they share once.
            group.sort_by_key(|b| b.offset);
            let mut filled = vec![group[0].clone()];
            for pair in group.windows(2) {
                let delta = pair[0].delta(pair[1]);
                let cheaper = delta.terms.len() < pair[1].terms.len();
                filled.push(if cheaper { delta } else { pair[1].clone() });
            }
            filled
        })
        .collect();
    let tasks: Vec<(usize, Range<usize>)> = shapes
        .iter()
        .zip(&groups)
        .enumerate()
        .flat_map(|(g, (&(kappa, _), group))| {
            let height = 1usize << kappa;
            // At least one sixteen per task, or its `sixteens` would go unwritten.
            let rows = (TASK_LEAVES / group.len()).next_power_of_two().clamp(16, height);
            (0..height).step_by(rows).map(move |z| (g, z..z + rows))
        })
        .collect();
    let ptrs = [&mut values, &mut fours, &mut sixteens]
        .map(|level| level.each_mut().map(|v| parallel::SendPtr(v.as_mut_ptr())));
    parallel::for_each(tasks.len(), |task| {
        let (group, ref rows) = tasks[task];
        let mut stage = [MaybeUninit::uninit(); CHUNK];
        let mut stage4 = [MaybeUninit::uninit(); CHUNK / 4];
        let mut stage16 = [MaybeUninit::uninit(); CHUNK / 16];
        // The GKR reads all three levels long after this pass has evicted them.
        // SAFETY: the region drops at the end of this scope, before anything else accesses what it copies.
        let stream = unsafe { primitives::stream::Stream::new() };
        for z0 in rows.clone().step_by(CHUNK) {
            let len = CHUNK.min(rows.len());
            let (leaves, fours, sixteens) = (&mut stage[..len], &mut stage4[..len / 4], &mut stage16[..len / 16]);
            // In order: an `onto` block adds onto the previous block's leaves, still in `leaves`.
            for blk in &groups[group] {
                // SAFETY: a group's first block is not `onto`, so an `onto` block follows the block whose leaves
                // it adds onto.
                let leaves = unsafe { blk.fill(z0, leaves, cols) };
                // Past the block's real rows every leaf, and so every tuple's product, is the identity.
                let live = blk.rows.saturating_sub(z0).next_multiple_of(16).min(len);
                let live_fours = gkr::products_into(&leaves[..live], &mut fours[..live / 4]);
                gkr::products_into(live_fours, &mut sixteens[..live / 16]);
                fours[live / 4..].fill(MaybeUninit::new(F192::ONE));
                sixteens[live / 16..].fill(MaybeUninit::new(F192::ONE));
                let at = blk.offset + z0;
                // SAFETY: a block's chunks are disjoint ranges of its side's leaves, blocks
                // are disjoint, and a chunk owns the tuples it starts, `at` being a multiple
                // of sixteen. The products wrote the stages' live tuples, and the fills the rest.
                unsafe {
                    stream.copy(ptrs[0][blk.side].slice(at, len), leaves);
                    stream.copy(ptrs[1][blk.side].slice(at / 4, len / 4), fours.assume_init_ref());
                    stream.copy(ptrs[2][blk.side].slice(at / 16, len / 16), sixteens.assume_init_ref());
                }
            }
        }
    });

    for (side, v) in values.iter_mut().enumerate() {
        let mut tail = lens[side];
        for blk in blocks.iter().filter(|b| b.side == side && b.kappa < CHUNKED) {
            // SAFETY: a block of the layout is not `onto`.
            unsafe { blk.fill(0, &mut v[blk.offset..blk.offset + (1 << blk.kappa)], cols) };
            tail = tail.min(blk.offset);
        }
        if sides[side].0.is_empty() {
            v[0].write(F192::ONE);
        }
        // SAFETY: every leaf of the side is written: the chunks', the smallest blocks' above, or the one identity leaf.
        let v = unsafe { v.assume_init_ref() };
        // The tuples among the smallest blocks, the last ones padded with the identity.
        let fours = padded_products(&v[tail..], &mut fours[side][tail / 4..]);
        padded_products(fours, &mut sixteens[side][tail / 16..]);
    }
    let mut levels = values.into_iter().zip(fours).zip(sixteens).enumerate();
    std::array::from_fn(|_| {
        let (side, ((values, fours), sixteens)) = levels.next().expect("one level triple per tree");
        // The padding rows of the chunked blocks, by offset.
        let mut ones: Vec<_> = blocks
            .iter()
            .filter(|blk| blk.side == side && blk.kappa >= CHUNKED && blk.rows < 1 << blk.kappa)
            .map(|blk| blk.offset + blk.rows..blk.offset + (1 << blk.kappa))
            .collect();
        ones.sort_unstable_by_key(|r| r.start);
        // Adjacent runs as one, so that a level up covers the rows straddling them.
        ones.dedup_by(|next, run| {
            let adjacent = run.end == next.start;
            if adjacent {
                run.end = next.end;
            }
            adjacent
        });
        // SAFETY: every leaf is written, as above, and every tuple's product: the chunks' inside the chunked
        // blocks, and `padded_products`' from the smallest blocks on.
        let (values, fours, sixteens) = unsafe {
            (
                primitives::assume_init_vec(values),
                primitives::assume_init_vec(fours),
                primitives::assume_init_vec(sixteens),
            )
        };
        gkr::Leaves {
            values,
            fours,
            sixteens,
            ones,
        }
    })
}

/// One table's bus contribution on one side, as a form over that table's committed
/// columns: `Σ_c coeffs[c]·col_c(z) + Σ (a,b,c) c·col_a(z)·col_b(z) + constant`.
/// Every coefficient is a public function of `α`, `β` and the block selectors at
/// `ζ`, because a table's bus blocks carry only `Const`/`Col`/`Scaled`/`Prod`
/// coordinates. The table sumcheck sums this against `eq(ζ[..τ], ·)` instead of
/// opening each column at `ζ`, which is why those per-column claims no longer reach
/// the PCS.
///
/// The quadratic part comes from [`Coord::Prod`] and is free: the AIR identities are
/// already degree 2, so a degree-2 form does not raise the round-polynomial degree
/// the batch pays for.
#[derive(Clone, Debug)]
pub struct BusForm {
    pub coeffs: Vec<F192>,
    /// `(col_a, col_b, coeff)` in LOCAL column indices.
    pub(crate) prods: Vec<(usize, usize, F192)>,
    pub constant: F192,
}

impl BusForm {
    /// The zero form over `n_cols` columns.
    pub(crate) fn new(n_cols: usize) -> Self {
        Self {
            coeffs: vec![F192::ZERO; n_cols],
            prods: Vec::new(),
            constant: F192::ZERO,
        }
    }

    /// The same form scaled by `w`. Every coefficient is `E`-valued already, so
    /// folding the side's `ξ`-power in here costs three multiplies once per table
    /// instead of one per row and round of the zerocheck.
    pub fn scaled(&self, w: F192) -> Self {
        Self {
            coeffs: self.coeffs.iter().map(|&c| c * w).collect(),
            prods: self.prods.iter().map(|&(a, b, c)| (a, b, c * w)).collect(),
            constant: self.constant * w,
        }
    }

    /// The pointwise sum of several forms over the same columns. Their products are
    /// listed together, a pair named in two forms twice.
    pub fn sum(forms: impl IntoIterator<Item = Self>) -> Self {
        let mut forms = forms.into_iter();
        let mut out = forms.next().expect("a table has at least one bus form");
        for form in forms {
            assert_eq!(out.coeffs.len(), form.coeffs.len(), "forms over the same columns");
            for (slot, c) in out.coeffs.iter_mut().zip(form.coeffs) {
                *slot += c;
            }
            out.constant += form.constant;
            out.prods.extend(form.prods);
        }
        out
    }

    /// The form at one point, `evals` the columns' values there; only its degree-two terms when `quadratic`.
    #[cfg(test)]
    pub(crate) fn eval(&self, evals: &[F192], quadratic: bool) -> F192 {
        let linear = if quadratic { F192::ZERO } else { self.linear(evals) };
        self.prods
            .iter()
            .fold(linear, |acc, &(a, b, c)| acc + evals[a] * evals[b] * c)
    }

    /// `constant + Σ coeffs[i]·evals[i]`.
    #[cfg(test)]
    fn linear(&self, evals: &[F192]) -> F192 {
        self.coeffs
            .iter()
            .zip(evals)
            .fold(self.constant, |acc, (&w, &v)| acc + w * v)
    }
}

/// Accumulate one coordinate of a table's block into that table's form, at
/// coefficient `w`. A [`Coord::Sum`]'s children share `w`, so a derived value
/// lands as the several coefficients and products it is made of.
fn accumulate_form(c: &Coord, w: F192, base: usize, form: &mut BusForm) {
    match c {
        Coord::Const(v) => form.constant += w.mul_base(*v),
        Coord::Col(i) => form.coeffs[*i - base] += w,
        Coord::Scaled(i, k) => form.coeffs[*i - base] += w.mul_base(*k),
        Coord::Prod(i, j, k) => form.prods.push((*i - base, *j - base, w.mul_base(*k))),
        Coord::Sum(cs) => {
            for c in cs {
                accumulate_form(c, w, base, form);
            }
        }
        Coord::Index | Coord::Public(_) => {
            unreachable!("a table's bus block carries no virtual coordinate")
        }
    }
}

/// Look up an already-recorded claim on `(col, point)`. Push and pull share
/// their GKR point, so a column read by both sides (or by two same-κ blocks of
/// one side) is streamed and opened ONCE.
fn known_claim(claims: &[ColumnClaim], col: usize, point: &[F192]) -> bool {
    claims.iter().any(|c| c.col == col && c.point == point)
}

/// Walk one side's blocks. A block owned by table `t` (with column base `base`)
/// accumulates into `forms[t]`, for the table sumcheck to settle; a framework block's
/// committed columns are evaluated at `ζ[..κ]` and each FRESH value is written onto the
/// stream and recorded as a claim, in block/coord order.
fn decompose_prove(
    blocks: &[Block],
    lay: &Layout,
    cols: &[&[F64]],
    zeta: &[F192],
    w: &[F192],
    beta: F192,
    owners: &[Option<(usize, usize)>],
    pieces: &Pieces,
    forms: &mut [BusForm],
    claims: &mut Vec<ColumnClaim>,
    ps: &mut ProverState,
) {
    assert_eq!(zeta.len(), lay.mu);
    let mut jobs: Vec<(usize, usize)> = Vec::new();
    for (b, blk) in blocks.iter().enumerate() {
        let kappa = blk.kappa;
        if let Some((t, base)) = owners[b] {
            let sel = lay.offsets[b] >> kappa;
            let sel_bits: Vec<F192> = (0..(lay.mu - kappa))
                .map(|k| F192::from(F64(((sel >> k) & 1) as u64)))
                .collect();
            let eq_hi = eq_eval(&sel_bits, &zeta[kappa..]);
            let form = &mut forms[t];
            form.constant += eq_hi * beta;
            for (i, c) in blk.coords.iter().enumerate() {
                accumulate_form(c, eq_hi * w[i], base, form);
            }
            continue;
        }
        for c in &blk.coords {
            if let Coord::Col(i) | Coord::Scaled(i, _) = c
                && !known_claim(claims, *i, &zeta[..kappa])
                && !jobs.contains(&(*i, kappa))
            {
                jobs.push((*i, kappa));
            }
        }
    }
    // One evaluation at a time, each across the whole pool: a few long columns, one
    // per worker, would leave the rest of it idle.
    for (col, kappa) in jobs {
        let point = &zeta[..kappa];
        let value = match pieces.position(col) {
            Some(j) => pieces.evaluate(j, point),
            None => mle_eval_par(cols[col], point),
        };
        ps.add_scalar(value);
        claims.push(ColumnClaim {
            col,
            point: point.to_vec(),
            value,
        });
    }
}

/// The bus trees in GKR order (push, pull, count), each its blocks, layout, fingerprint
/// weights and `β`. The count channel's leaf is the count itself (a single `Col`), so it
/// runs at [`count_weights`], `β = 0`, and its GKR root is the product of all counts.
fn sides<'a>(
    blocks: [&'a [Block]; N_BUS_TREES],
    lays: [&'a Layout; N_BUS_TREES],
    w: &'a [F192],
    count_w: &'a [F192],
    beta: F192,
) -> [(&'a [Block], &'a Layout, &'a [F192], F192); N_BUS_TREES] {
    [
        (blocks[0], lays[0], w, beta),
        (blocks[1], lays[1], w, beta),
        (blocks[2], lays[2], count_w, F192::ZERO),
    ]
}

/// The program's share of a bytecode leaf, `S = Σ_x α_x·P(ζ_lo, x)` over the slots `x` of the
/// stacked bytecode `P` (§sec:e2e-bc), reduced to one evaluation of `P`. The proof carries: `S`, a
/// sumcheck of [`BUS_BITS`] degree-two rounds over `x`, the low bit bound first, ending at
/// `r⃗`, then `P(ζ_lo, r⃗)`, whose product with `α̃(r⃗)` the verifier checks against the last round.
fn prove_bytecode_share(push: &[Block], zeta: &[F192], w: &[F192], public: &[&[F64]], ps: &mut ProverState) {
    let block = push
        .iter()
        .find(|blk| blk.coords.iter().any(|c| matches!(c, Coord::Public(_))))
        .expect("the push side seeds the bytecode");
    let zeta_lo = &zeta[..block.kappa];
    let mut slots: Vec<F192> = (0..1 << BUS_BITS)
        .map(|x| match block.coords.get(x) {
            Some(Coord::Public(s)) => mle_eval_par(public[*s], zeta_lo),
            _ => F192::ZERO,
        })
        .collect();
    let mut weights = w.to_vec();
    ps.add_scalar(weights.iter().zip(&slots).map(|(&a, &p)| a * p).sum());
    for _ in 0..BUS_BITS {
        let pairs = || weights.as_chunks::<2>().0.iter().zip(slots.as_chunks::<2>().0);
        let c0: F192 = pairs().map(|(a, p)| a[0] * p[0]).sum();
        let c2: F192 = pairs().map(|(a, p)| (a[0] + a[1]) * (p[0] + p[1])).sum();
        let c1: F192 = pairs().map(|(a, p)| a[0] * (p[0] + p[1]) + (a[0] + a[1]) * p[0]).sum();
        ps.add_round_poly(&[c0, c1, c2], false);
        let r = ps.sample();
        let fold = |v: &[F192]| -> Vec<F192> { v.as_chunks::<2>().0.iter().map(|h| interp(h[0], h[1], r)).collect() };
        (weights, slots) = (fold(&weights), fold(&slots));
    }
    ps.add_scalar(slots[0]);
}

/// Everything the bus hands on: the framework blocks' column claims,
/// the shared GKR point (the table sumcheck's eq point), and
/// per tree the tables' forms.
pub(crate) struct BusProof {
    pub claims: Vec<ColumnClaim>,
    /// The GKR point ζ: the zerocheck reuses it, so no fresh point is sampled.
    pub point: Vec<F192>,
    /// `forms[tree][table]`, in GKR order ([`N_BUS_TREES`]).
    pub forms: [Vec<BusForm>; N_BUS_TREES],
}

/// Prove the bus balances; returns the per-column claims to open (§sec:leafstack). The
/// fingerprint follows the witness commitment (the only ordering the grand product
/// needs), and the block structure is public, so no shape is observed.
///
/// The proof carries, in order: the fingerprint `(α⃗, β)`; the
/// batched GKR ([`gkr::prove_products`]); the framework blocks' fresh column values; the
/// bytecode's share ([`prove_bytecode_share`]).
pub(crate) fn prove_balance(
    push: &[Block],
    pull: &[Block],
    count: &[Block],
    cols: &[&[F64]],
    pieces: &Pieces,
    stacked_bytecode: &[u64],
    owners: &[Vec<Option<(usize, usize)>>; 3],
    tables: &[(usize, usize)],
    ps: &mut ProverState,
) -> BusProof {
    // The columns [`Coord::Public`] names.
    let public: Vec<&[F64]> = cast_slice(stacked_bytecode)
        .chunks_exact(stacked_bytecode.len() >> BUS_BITS)
        .collect();
    let push_lay = layout(push);
    let pull_lay = layout(pull);
    let mut count_lay = layout(count);
    check_bus_shape(push, pull, &push_lay, &pull_lay, &count_lay);
    let w = ps.sample_vec(1 << BUS_BITS);
    let beta = ps.sample();
    let count_w = count_weights();
    // The leaves keep the all-one padding implicit; decomposition uses the full logical depth.
    count_lay.mu = push_lay.mu;
    let blocks = [push, pull, count];
    let lays = [&push_lay, &pull_lay, &count_lay];
    let sides = sides(blocks, lays, &w, &count_w, beta);
    let leaves = crate::stage!("Bus leaves", || build_leaves(sides, cols, &public, pieces));
    // All three trees run as ONE RLC-batched GKR (equal μ: push/pull match
    // block-for-block, count is padded), so every claim lands on ONE point ζ.
    let bus_gkr = crate::stage!("Bus GKR", || gkr::prove_products(leaves, ps));

    // Framework blocks keep their per-column claims (deduped: push/pull share ζ);
    // every table block becomes a form for the zerocheck instead.
    let mut claims: Vec<ColumnClaim> = Vec::new();
    // No table total travels: the verifier derives each tree's table share as `Ṽ₀(ζ)` less the
    // framework decomposition and the batch settles it. A transmitted total would appear in
    // exactly one check, which it could always be solved to satisfy, and would settle nothing.
    let mut forms = std::array::from_fn(|_| tables.iter().map(|&(_, n)| BusForm::new(n)).collect::<Vec<_>>());
    crate::stage!("Bus decompose", || {
        for (s, &(blocks, lay, a, g)) in sides.iter().enumerate() {
            decompose_prove(
                blocks,
                lay,
                cols,
                &bus_gkr.point,
                a,
                g,
                &owners[s],
                pieces,
                &mut forms[s],
                &mut claims,
                ps,
            );
        }
        prove_bytecode_share(push, &bus_gkr.point, &w, &public, ps);
    });

    BusProof {
        claims,
        point: bus_gkr.point,
        forms,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::gkr::{Leaves, prove_products};
    use rand::{Rng, SeedableRng, rngs::StdRng};

    /// A level's four-tuple products cover every tuple, an incomplete last one padded with the identity, and a side
    /// with no leaves past its one identity leaf has the empty product, the identity, as its one tuple.
    #[test]
    fn padded_products_pad_with_the_identity() {
        for len in [0usize, 1, 4, 7, 64, 66] {
            let src: Vec<F192> = (0..len as u64).map(|i| F192::new(3 * i + 2, i ^ 0x5A, i * 7)).collect();
            let mut dst = primitives::uninit_vec(len.div_ceil(4).max(1));
            let got = padded_products(&src, &mut dst).to_vec();
            let want: Vec<F192> = if len == 0 {
                vec![F192::ONE]
            } else {
                src.chunks(4).map(|t| t.iter().product()).collect()
            };
            assert_eq!(got, want, "{len} leaves");
        }
    }

    /// A coordinate's value at row `z`, from its definition.
    fn coord_value(c: &Coord, cols: &[&[F64]], public: &[&[F64]], z: usize) -> F64 {
        match c {
            Coord::Const(v) => *v,
            Coord::Col(i) => cols[*i][z],
            Coord::Scaled(i, k) => *k * cols[*i][z],
            Coord::Prod(i, j, k) => *k * cols[*i][z] * cols[*j][z],
            Coord::Index => g_pow(z),
            Coord::Public(s) => public[*s][z],
            Coord::Sum(cs) => cs.iter().map(|c| coord_value(c, cols, public, z)).sum(),
        }
    }

    /// The leaves by their definition, every block at its offset.
    fn naive_leaves(
        blocks: &[Block],
        lay: &Layout,
        cols: &[&[F64]],
        public: &[&[F64]],
        w: &[F192],
        beta: F192,
    ) -> Vec<F192> {
        let len = blocks.iter().map(|b| 1 << b.kappa).sum::<usize>().max(1);
        let mut leaves = vec![F192::ONE; len];
        for (b, blk) in blocks.iter().enumerate() {
            for z in 0..blk.rows {
                leaves[lay.offsets[b] + z] = blk
                    .coords
                    .iter()
                    .zip(w)
                    .fold(beta, |acc, (c, &wi)| acc + wi.mul_base(coord_value(c, cols, public, z)));
            }
        }
        leaves
    }

    /// The builder's leaves and products are their definitions, and its identity runs
    /// leave the proof as it is.
    #[test]
    fn built_leaves_match_the_definition() {
        let mut rng = StdRng::seed_from_u64(0x9E37_79B9_7F4A_7C15);
        let columns: Vec<Vec<F64>> = (0..6).map(|_| (0..1 << 12).map(|_| rng.random()).collect()).collect();
        let cols: Vec<&[F64]> = columns.iter().map(Vec::as_slice).collect();
        let bytecode: Vec<F64> = (0..1 << 11).map(|_| rng.random()).collect();
        let public = [bytecode.as_slice()];
        let block = |kappa: usize, rows: usize, coords: Vec<Coord>| Block { kappa, rows, coords };
        use Coord::*;
        let wide = |count: Coord| {
            vec![
                Const(F64(5)),
                Index,
                count,
                Prod(0, 2, g_pow(1)),
                Sum(vec![Col(4), Scaled(5, g_pow(3))]),
            ]
        };
        let narrow = |count: Coord| vec![Const(F64(7)), Col(3), count, Public(0)];
        let push = vec![
            block(12, 3001, wide(Scaled(1, F64::G))),
            block(11, 1 << 11, narrow(Col(2))),
            block(2, 3, vec![Const(F64(1)), Col(4)]),
            block(0, 1, vec![Const(F64(2))]),
        ];
        let pull = vec![
            block(12, 3001, wide(Col(1))),
            block(11, 1 << 11, narrow(Scaled(2, F64::G))),
            block(1, 2, vec![Const(F64(3)), Col(0)]),
        ];
        let count = vec![block(12, 3001, vec![Col(1)]), block(11, 1 << 11, vec![Col(2)])];
        let lays = [&push, &pull, &count].map(|b| layout(b));
        let w: Vec<F192> = (0..1 << BUS_BITS).map(|_| rng.random()).collect();
        let count_w = count_weights();
        let beta = F192::new(27, 18, 9);
        let sides = sides(
            [&push, &pull, &count],
            [&lays[0], &lays[1], &lays[2]],
            &w,
            &count_w,
            beta,
        );
        let want = sides.map(|(blocks, lay, w, beta)| naive_leaves(blocks, lay, &cols, &public, w, beta));

        let built = build_leaves(sides, &cols, &public, &Pieces::default());
        for (got, want) in built.iter().zip(&want) {
            let reference = Leaves::new(want.clone());
            assert_eq!(
                (&got.values, &got.fours, &got.sixteens),
                (&reference.values, &reference.fours, &reference.sixteens)
            );
            assert!(
                got.ones
                    .iter()
                    .flat_map(Clone::clone)
                    .all(|i| got.values[i] == F192::ONE)
            );
        }
        assert!(built.iter().all(|leaves| !leaves.ones.is_empty()));
        // The GKR wants its first two products equal, so each side is paired with itself.
        let reference = want.map(Leaves::new);
        for side in [0, 1] {
            let pick = |l: &[Leaves; N_BUS_TREES]| [l[side].clone(), l[side].clone(), l[2].clone()];
            let mut proofs = [ProverState::from_label(b"leaves"), ProverState::from_label(b"leaves")];
            let [ps0, ps1] = &mut proofs;
            let planned = prove_products(pick(&built), ps0);
            let reference = prove_products(pick(&reference), ps1);
            assert_eq!((planned.point, planned.values), (reference.point, reference.values));
            let [a, b] = proofs.map(|ps| ps.into_proof());
            assert_eq!(a, b);
        }
    }
}

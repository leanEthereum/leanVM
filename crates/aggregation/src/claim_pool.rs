//! The guest's claim pool and its coordinate terms.

use lean_vm_core::leaf::{Block, Coord};
use primitives::field::F64;
use std::collections::{BTreeMap, HashMap};
use verifier::layout::{GLOBAL_COLUMN_BASES, TABLE_WIDTHS, block_kappa_sources, keccak_column};
use verifier::layout::{MEMORY_0, MEMORY_1, MEMORY_2};

/// One entry of the guest's claim pool.
pub(super) enum ClaimSite {
    /// A committed column read by a framework bus block of kappa source `source`.
    Framework { column: usize, source: (usize, usize) },
    /// A table column's evaluation, which the prover sends, a KECCAK value lane's ([`keccak_column`]) included.
    TableColumn { column: usize, table: usize },
    /// One of the three PI memory limbs (MEMORY_0, MEMORY_1, MEMORY_2).
    MemoryLimb { column: usize },
}

/// The guest's `COORD_KIND_*` code for a coordinate (`guests/lean_ethereum.py`),
/// shared by its `COORD_TYPE` and `TERM_TYPE` arrays.
pub(super) fn coord_kind(c: &Coord) -> usize {
    match c {
        Coord::Const(_) => 0,
        Coord::Col(_) => 1,
        Coord::Scaled(..) => 2,
        Coord::Index => 3,
        Coord::Public(_) => 4,
        Coord::Prod(..) => 5,
        Coord::Sum(..) => 6,
    }
}

/// The `K` scalar a coordinate carries beside its columns: the constant itself,
/// or the one a `Scaled`/`Prod` scales by. Zero for every other kind.
pub(super) fn coord_scale(c: &Coord) -> u64 {
    match c {
        Coord::Const(v) | Coord::Scaled(_, v) | Coord::Prod(_, _, v) => v.0,
        _ => 0,
    }
}

/// A table coordinate's value on a row whose columns from `base` are `row`.
pub(super) fn coord_at(c: &Coord, base: usize, row: &[F64]) -> F64 {
    match c {
        Coord::Const(v) => *v,
        Coord::Col(i) => row[i - base],
        Coord::Scaled(i, k) => *k * row[i - base],
        Coord::Prod(i, j, k) => *k * row[i - base] * row[j - base],
        Coord::Sum(cs) => cs.iter().fold(F64::ZERO, |sum, c| sum + coord_at(c, base, row)),
        Coord::Index | Coord::Public(_) => unreachable!("a table's bus block carries no virtual coordinate"),
    }
}

/// Flatten one table-block coordinate into the guest's term arrays, in local
/// column indices. A [`Coord::Sum`]'s children are its terms; every other kind is
/// one term. `Index`/`Public` never reach a table block.
pub(super) fn push_coord_terms(c: &Coord, base: usize, terms: &mut Vec<Term>) {
    let (column_a, column_b) = match c {
        Coord::Const(_) => (0, 0),
        Coord::Col(i) | Coord::Scaled(i, _) => (*i - base, 0),
        Coord::Prod(i, j, _) => (*i - base, *j - base),
        Coord::Sum(cs) => {
            for c in cs {
                push_coord_terms(c, base, terms);
            }
            return;
        }
        Coord::Index | Coord::Public(_) => {
            unreachable!("a table's bus block carries no virtual coordinate")
        }
    };
    terms.push(Term {
        kind: coord_kind(c),
        constant: coord_scale(c),
        column_a,
        column_b,
    });
}

/// The terms of `a + b` (characteristic 2), merged: constants summed, the scales of
/// one column or one column product summed, and whatever sums to zero dropped.
pub(super) fn coord_difference(a: &[Term], b: &[Term]) -> Vec<Term> {
    let (konst, col, scaled_kind) = (0, 1, 2); // coord_kind of Const, Col, Scaled
    let mut constant = 0;
    let mut scaled: BTreeMap<(usize, usize, usize), u64> = BTreeMap::new();
    for t in a.iter().chain(b) {
        match t.kind {
            k if k == konst => constant ^= t.constant,
            k if k == col => *scaled.entry((scaled_kind, t.column_a, 0)).or_default() ^= 1,
            k if k == scaled_kind => *scaled.entry((scaled_kind, t.column_a, 0)).or_default() ^= t.constant,
            k => {
                let (x, y) = (t.column_a.min(t.column_b), t.column_a.max(t.column_b));
                *scaled.entry((k, x, y)).or_default() ^= t.constant;
            }
        }
    }
    let mut out = Vec::new();
    if constant != 0 {
        out.push(Term {
            kind: konst,
            constant,
            column_a: 0,
            column_b: 0,
        });
    }
    for ((kind, column_a, column_b), constant) in scaled {
        if constant != 0 {
            let kind = if kind == scaled_kind && constant == 1 {
                col
            } else {
                kind
            };
            out.push(Term {
                kind,
                constant,
                column_a,
                column_b,
            });
        }
    }
    out
}

/// The claim pool in the exact order the guest indexes it: the framework bus
/// claims (deduped by `(column, kappa)`, as `leaf.rs` pools them), then every
/// table's columns, virtual ones included, then the PI memory limbs. With it, for every
/// coordinate of every block in order, `(fresh, slot)`: whether it raises its
/// framework claim first, and that claim's slot; zero for one that raises none.
pub(super) fn claim_pool(sides: &[Vec<Block>; 3], kbc: usize) -> (Vec<ClaimSite>, Vec<(usize, usize)>) {
    let (mut pool, mut coords) = (Vec::new(), Vec::new());
    let mut slot_of: HashMap<(usize, usize), usize> = HashMap::new();
    for (blk, &source) in sides.iter().flatten().zip(&block_kappa_sources(kbc)) {
        for c in &blk.coords {
            // Only the framework blocks raise claims: a table's coords are settled inside
            // the table sumcheck.
            let column = match c {
                Coord::Col(i) | Coord::Scaled(i, _) if source.0 < 2 => *i,
                _ => {
                    coords.push((0, 0));
                    continue;
                }
            };
            let key = (column, blk.kappa);
            let fresh = !slot_of.contains_key(&key);
            if fresh {
                // Why the guest reads every `q_keccak` slot claim's instance point off `chi`: a virtual value column
                // is referenced only by its own table's bus blocks, which the table sumcheck settles.
                assert!(
                    keccak_column(column).is_none(),
                    "a framework block must not reference a virtual value column"
                );
                slot_of.insert(key, pool.len());
                pool.push(ClaimSite::Framework { column, source });
            }
            coords.push((usize::from(fresh), slot_of[&key]));
        }
    }
    // A table column's claim for each evaluation the prover sends: every column, in order.
    for (t, (&base, &width)) in GLOBAL_COLUMN_BASES.iter().zip(&TABLE_WIDTHS).enumerate() {
        pool.extend((0..width).map(|local| ClaimSite::TableColumn {
            column: base + local,
            table: t,
        }));
    }
    pool.extend([MEMORY_0, MEMORY_1, MEMORY_2].map(|column| ClaimSite::MemoryLimb { column }));
    (pool, coords)
}

pub(super) struct Term {
    pub(super) kind: usize,
    pub(super) constant: u64,
    pub(super) column_a: usize,
    pub(super) column_b: usize,
}

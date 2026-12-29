//! The constants baked into the guest.

use super::MAX_RECURSIONS;
use super::cells::pack_16_bytes;
use super::child::{MU_CAP, QUERY_WINDOW_BITS, STREAM_CAP, block_groups, col_groups, merkle_cap_depth, whir_levels};
use super::claim_pool::{ClaimSite, claim_pool, coord_difference, coord_kind, coord_scale, push_coord_terms};
use super::deferred::RECURSION_AGG_LABEL;
use super::hints::{DIGIT_GROUP, GRID0, LX_LAST, LX_WINDOW, SP_LAST, SP_ROOTS_LAST, SP_WOTS_BLOCKS, WOTS_BLOCKS};
use super::lean_pcs_opening_proofs;
use super::statement::{BIG_GROUPS, CLAIM_CELLS, CLAIM_GROUP, CLAIM_HINT, STATEMENT_HEADER, frame_parts};
use super::{MAX_LOG_INV_RATE, MIN_LOG_INV_RATE};
use fiat_shamir_prover::RATE_SCALARS;
use fiat_shamir_prover::merkle::hash_to_scalars;
use lean_da::{CELLS_PER_ROW, DA_MAX_ROWS, LOG_BLOB_SYMBOLS, LOG_CELL_SYMBOLS, LOG_CODEWORD_SYMBOLS};
use lean_vm_core::cpu::{layout_of, to_scalar};
use lean_vm_core::keccak::{MIN_SHAPE as KECCAK_MIN_SHAPE, SLOT_LOG};
use lean_vm_core::leaf::{self, Block, Coord};
use pcs::ntt::AdditiveNttF64;
use primitives::field::{F64, F192, g_pow};
use std::collections::BTreeMap;
use std::fmt::Write;
use verifier::QUERY_GRINDING_BITS;
use verifier::layout::{self, BUS_BITS};
use verifier::layout::{
    GLOBAL_COLUMN_BASES, KeccakColumn, N_TABLES, NUM_GLOBAL_COLUMNS, QKECCAK, TABLE_LOG_FLOORS, TABLE_WIDTHS,
    block_kappa_sources, column_kappa_sources, keccak_column, tables,
};

/// Where each range starts when ranges of these lengths are laid end to end from 0.
fn range_starts(lengths: impl IntoIterator<Item = usize>) -> Vec<usize> {
    let mut end = 0;
    (lengths.into_iter())
        .map(|length| {
            end += length;
            end - length
        })
        .collect()
}

/// A value as the guest's literal for it: an integer in decimal, a field element as the integer its limbs spell, a
/// list as `[a, b, ...]`.
trait Literal {
    fn literal(&self) -> String;
}

macro_rules! integer_literal {
    ($($t:ty),*) => {$(
        impl Literal for $t {
            fn literal(&self) -> String {
                self.to_string()
            }
        }
    )*};
}
integer_literal!(u32, u64, u128, usize);

impl Literal for F192 {
    /// The decimal integer `c0 | c1 << 64 | c2 << 128` the word's limbs spell, by long division in chunks of 19 digits.
    fn literal(&self) -> String {
        const CHUNK: u128 = 10_000_000_000_000_000_000;
        let w = to_scalar(self);
        let (mut limbs, mut chunks) = ([w.c2, w.c1, w.c0], Vec::new());
        loop {
            let mut rem = 0u128;
            for limb in &mut limbs {
                let v = rem << 64 | u128::from(*limb);
                *limb = (v / CHUNK) as u64;
                rem = v % CHUNK;
            }
            chunks.push(rem);
            if limbs == [0; 3] {
                break;
            }
        }
        let mut out = chunks.pop().expect("one chunk").to_string();
        for chunk in chunks.iter().rev() {
            write!(out, "{chunk:019}").unwrap();
        }
        out
    }
}

impl<T: Literal> Literal for [T] {
    fn literal(&self) -> String {
        format!("[{}]", self.iter().map(T::literal).collect::<Vec<_>>().join(", "))
    }
}

impl<T: Literal, const N: usize> Literal for [T; N] {
    fn literal(&self) -> String {
        self.as_slice().literal()
    }
}

impl<T: Literal> Literal for Vec<T> {
    fn literal(&self) -> String {
        self.as_slice().literal()
    }
}

impl<T: Literal + ?Sized> Literal for &T {
    fn literal(&self) -> String {
        (**self).literal()
    }
}

/// The placeholder map being built: `NAME_PLACEHOLDER` to its literal.
#[derive(Default)]
struct Placeholders(BTreeMap<String, String>);

impl Placeholders {
    fn set(&mut self, name: &str, value: impl Literal) {
        let previous = self.0.insert(format!("{name}_PLACEHOLDER"), value.literal());
        assert!(previous.is_none(), "{name} is set twice");
    }

    fn list<T: Literal>(&mut self, name: &str, values: impl IntoIterator<Item = T>) {
        self.set(name, values.into_iter().collect::<Vec<_>>());
    }
}

struct ClaimDescriptor {
    buffer: usize,
    column: usize,
    qkeccak_slot: usize,
    /// The kappa source `(src, adj)` of the claim's low dimension.
    source: (usize, usize),
}

// The guest's `POINT_BUF_*`, the point a pooled claim is made at: the bus's `zeta`, the table
// sumcheck's point, the public input's, that point on a slot of `q_keccak`, and none for a
// KECCAK output or input word's, which the Keccak reduction takes and the opening never sees.
const POINT_BUF_ZETA: usize = 0;
const POINT_BUF_RHO: usize = 1;
const POINT_BUF_PI: usize = 2;
const POINT_BUF_QKECCAK_RHO: usize = 3;
const POINT_BUF_KECCAK_OUT: usize = 4;

/// A greedy (Paar) straight-line program computing each row's sum, or product where a row repeats an input:
/// value `inputs + k` is op `k`, the sum or product of two earlier values, the pair most rows share first.
/// Returns the ops and the value holding each (nonempty) row.
fn straight_line(rows: &[Vec<usize>], inputs: usize) -> (Vec<(usize, usize)>, Vec<usize>) {
    let mut rows: Vec<Vec<usize>> = rows.to_vec();
    let mut ops = Vec::new();
    let pairs = |row: &Vec<usize>| {
        let mut out = std::collections::BTreeSet::new();
        for (i, &a) in row.iter().enumerate() {
            for &b in &row[i + 1..] {
                out.insert((a.min(b), a.max(b)));
            }
        }
        out
    };
    loop {
        let mut counts = std::collections::BTreeMap::<(usize, usize), usize>::new();
        for row in &rows {
            for pair in pairs(row) {
                *counts.entry(pair).or_default() += 1;
            }
        }
        // The most shared pair, the first of them; once none is shared, any pair left.
        let Some((&(a, b), _)) = counts.iter().rev().max_by_key(|&(_, &n)| n) else {
            break;
        };
        let new = inputs + ops.len();
        ops.push((a, b));
        for row in &mut rows {
            if let Some(i) = row.iter().position(|&v| v == a) {
                row.remove(i);
                if let Some(j) = row.iter().position(|&v| v == b) {
                    row.remove(j);
                    row.push(new);
                } else {
                    row.insert(i, a);
                }
            }
        }
    }
    let outputs = rows
        .iter()
        .map(|row| {
            assert_eq!(row.len(), 1, "a straight-line row is nonempty");
            row[0]
        })
        .collect();
    (ops, outputs)
}

/// Binary polynomials: the quotient and the remainder of `a` by `m`.
fn poly_divmod(mut a: u64, m: u64) -> (u64, u64) {
    let dm = m.ilog2();
    let mut q = 0;
    while a != 0 && a.ilog2() >= dm {
        let shift = a.ilog2() - dm;
        q |= 1 << shift;
        a ^= m << shift;
    }
    (q, a)
}

/// `p`'s irreducible factors, with multiplicity, smallest first.
fn poly_factors(mut p: u64) -> Vec<u64> {
    let mut factors = Vec::new();
    let mut q = 2u64;
    while p > 1 && 64 - q.leading_zeros() <= (64 - p.leading_zeros()) {
        let (quotient, rem) = poly_divmod(p, q);
        if rem == 0 {
            factors.push(q);
            p = quotient;
        } else {
            q += 1;
        }
    }
    factors
}

/// The recursion program's placeholder map depends on table structure and bytecode
/// size, so one compiled guest serves every proof layout.
pub(super) fn placeholder_map(kbc: usize) -> BTreeMap<String, String> {
    // Only block and coordinate structure is used here; stand-in sizes let us derive it before the guest's
    // bytecode exists.
    let layout = layout_of(kbc, 20, [1 << 10; N_TABLES]);
    let sides = [layout.push, layout.pull, layout.count];
    let mut ph = Placeholders::default();
    constants(&mut ph);
    let (pool, coord_claims) = claim_pool(&sides, kbc);
    bus_placeholders(&mut ph, &sides, kbc, &coord_claims);
    claim_placeholders(&mut ph, &pool, kbc);
    keccak_placeholders(&mut ph);
    // The bus's least push depth over every execution of this bytecode: the least memory, every table at its floor.
    // The GKR's root-most layer is never its last.
    let bus_min_mu = leaf::layout(&layout_of(kbc, verifier::MIN_LOG_MEMORY, [0; N_TABLES]).push).mu;
    assert!(bus_min_mu > 2);
    ph.set("BUS_MIN_MU", bus_min_mu);
    field_placeholders(&mut ph);
    let lean_pcs_shapes = lean_pcs_opening_proofs::all_levels();
    opening_placeholders(&mut ph, kbc, &lean_pcs_shapes);
    lean_pcs_placeholders(&mut ph, &lean_pcs_shapes);
    bytecode_placeholders(&mut ph, &sides, kbc);
    da_placeholders(&mut ph);
    signature_placeholders(&mut ph);
    lean_pcs_claim_placeholders(&mut ph);
    ph.0
}

/// The placeholders that do not depend on the bytecode: copies of the protocol's, the schemes' and this crate's
/// constants.
fn constants(ph: &mut Placeholders) {
    use lean_sphincs::internals as sp;
    use lean_xmss::internals as lx;
    use verifier::keccak::{self, EMBED_BITS, PACK, PRODUCT_BITS};
    // The F192 tower F64[Y]/(Y^3 + Y + 1): Y_TOWER and Y_SQ embed Y and Y^2 for reassembling a word from its limbs;
    // Y_INV = Y^2 + 1 splits a word into its limbs.
    let y_tower = F192::new(0, 1, 0);
    let shape = KECCAK_MIN_SHAPE;
    let constants: &[(&str, &dyn Literal)] = &[
        // Buffer caps and memory bounds.
        ("STREAM_CAP", &STREAM_CAP),
        ("QW", &QUERY_WINDOW_BITS),
        ("MU_CAP", &MU_CAP),
        ("MIN_LOG_MEM", &verifier::MIN_LOG_MEMORY),
        ("MAX_LOG_MEM", &verifier::MAX_LOG_MEMORY),
        ("INV_GEN", &F192::from(F64::G.inv())),
        ("Y_TOWER", &y_tower),
        ("Y_SQ", &(y_tower * y_tower)),
        ("Y_INV", &y_tower.inv()),
        // The tables.
        ("N_TABLES", &N_TABLES),
        ("NO_TABLE", &N_TABLES),
        ("FLOORS", &TABLE_LOG_FLOORS),
        // The column evaluations the prover sends: every column of every table.
        ("TABLE_WIDTHS", &TABLE_WIDTHS),
        (
            "TABLE_COL_BASE",
            &GLOBAL_COLUMN_BASES.map(|base| base - NUM_GLOBAL_COLUMNS),
        ),
        ("N_COL_EVALS", &TABLE_WIDTHS.iter().sum::<usize>()),
        ("TABLE_COLS_CAP", &(TABLE_WIDTHS.iter().max().unwrap() + 1)),
        // The one grind, before each WHIR level's queries.
        ("QUERY_GRIND_BITS", &QUERY_GRINDING_BITS),
        // The Keccak reduction (`keccak_gkr`).
        ("KECCAK_DEPTH", &shape.depth()),
        ("KECCAK_SEGMENTS", &shape.segments()),
        ("KECCAK_SEG_LOG", &shape.seg_log()),
        ("KECCAK_PACK", &PACK),
        ("KECCAK_EMBED_BITS", &EMBED_BITS),
        ("KECCAK_PROD_BITS", &PRODUCT_BITS),
        ("KECCAK_POINT_OFFSET", &F192::from(keccak::POINT_OFFSET)),
        ("KECCAK_PI", &keccak256::PI),
        ("KECCAK_RHO", &keccak256::RHO),
        ("KECCAK_STATE", &isa::STATE_CELLS),
        ("KECCAK_OUT_WORDS", &keccak::OUTPUT_WORDS),
        ("KECCAK_IN_WORDS", &keccak::INPUT_WORDS),
        ("KECCAK_N_FLAGS", &verifier::layout::KECCAK_FLAGS),
        ("KECCAK_FLAG_SLOT", &keccak::FLAG_SLOT),
        ("QKECCAK_SLOT_LOG", &SLOT_LOG),
        // The stacked opening and the statement.
        // A column is below the largest stack, which holds other columns; a table is at most `2^MAX_TABLE_LOG` rows.
        ("N_COLUMN_LOGS", &verifier::MAX_STACKED_LOG),
        ("N_TABLE_LOGS", &(verifier::MAX_TABLE_LOG + 1)),
        ("PCS_MIN_MU", &verifier::MIN_STACKED_LOG),
        ("LANES_0", &(1usize << verifier::INITIAL_FOLDING_FACTOR)),
        ("LIG_N_RATES", &(MAX_LOG_INV_RATE - MIN_LOG_INV_RATE + 1)),
        ("LOG2_BYTECODE_COLS", &BUS_BITS),
        ("STMT_HEADER", &STATEMENT_HEADER),
        // LeanDA (`doc/leanvm` §sec:leanda).
        ("LOG_BLOB_SYMBOLS", &LOG_BLOB_SYMBOLS),
        ("LOG_CELL_SYMBOLS", &LOG_CELL_SYMBOLS),
        ("DA_MAX_ROWS", &DA_MAX_ROWS),
        ("DA_LOG_MAX_ROWS", &DA_MAX_ROWS.ilog2()),
        // Both signature schemes and the coverage caps.
        ("W", &lx::W),
        ("DIGIT_GROUP", &DIGIT_GROUP),
        ("V", &lx::V),
        ("CLAIM_HINT", &CLAIM_HINT),
        ("GRID0", &GRID0),
        ("LX_LAST", &LX_LAST),
        ("WOTS_BLOCKS", &WOTS_BLOCKS),
        ("LX_TARGET_SUM", &lx::TARGET_SUM),
        ("LX_HEIGHT", &lean_xmss::LOG_LIFETIME),
        ("LX_WINDOW", &LX_WINDOW),
        ("CLAIM_GROUP", &CLAIM_GROUP),
        ("CLAIM_CELLS", &CLAIM_CELLS),
        ("BIG_GROUPS", &BIG_GROUPS),
        ("MAX_RECURSIONS", &MAX_RECURSIONS),
        ("SP_TARGET_SUM", &sp::TARGET_SUM),
        ("SP_V", &sp::V),
        ("SP_CHAIN_STEPS", &(sp::CHAIN_LEN - 1)),
        ("SP_LAST", &SP_LAST),
        ("SP_WOTS_BLOCKS", &SP_WOTS_BLOCKS),
        ("SP_FORS_TREES", &sp::FORS_TREES),
        ("SP_FORS_HEIGHT", &sp::FORS_HEIGHT),
        ("SP_ROOTS_LAST", &SP_ROOTS_LAST),
    ];
    for &(name, value) in constants {
        ph.set(name, value);
    }
}

/// The bus blocks and their coordinates and terms, given each coordinate's `(fresh, slot)` in the claim pool.
fn bus_placeholders(ph: &mut Placeholders, sides: &[Vec<Block>; 3], kbc: usize, coord_claims: &[(usize, usize)]) {
    let bks = block_kappa_sources(kbc);
    // Each side's first block, then the end.
    let sblk = range_starts(sides.iter().map(Vec::len).chain([0]));
    assert_eq!(bks.len(), sblk[3], "a kappa source per block");
    // A TABLE block's coordinates, flattened into terms: the guest rebuilds each as
    // `Σ_terms`, so a derived value (an XOR/MUL result, a DEREF store, a JUMP
    // successor) costs terms rather than columns. A framework coordinate has none:
    // it decomposes into pooled claims instead.
    // Per coordinate: its kind, its constant, its value on its table's padding row (zero for a framework
    // coordinate) and its terms.
    let (mut block_coords, mut coordinates, mut terms) = (Vec::new(), Vec::new(), Vec::new());
    let mut paddings: Vec<Vec<u64>> = Vec::new();
    let tables = tables();
    for (blk, &(source, _)) in sides.iter().flatten().zip(&bks) {
        block_coords.push(coordinates.len()..coordinates.len() + blk.coords.len());
        // The table's padding row, in its local columns.
        let table = source.checked_sub(2).map(|t| {
            let row: Vec<F64> = (tables[t].padding.iter())
                .map(|v| {
                    assert!(v.c1 == 0 && v.c2 == 0, "a padding entry is in K");
                    F64(v.c0)
                })
                .collect();
            (GLOBAL_COLUMN_BASES[t], row)
        });
        let mut padding = Vec::new();
        for c in &blk.coords {
            let start = terms.len();
            if let Some((base, _)) = &table {
                push_coord_terms(c, *base, &mut terms);
            }
            let value = table.as_ref().map_or(0, |(base, row)| c.value(&|i| row[i - base]).0);
            padding.push(value);
            coordinates.push((coord_kind(c), coord_scale(c), value, start..terms.len()));
        }
        paddings.push(padding);
    }
    ph.set("SIDE_BLOCK_START", &sblk);
    ph.set("N_BLOCKS", sblk[3]);
    ph.set("N_COORDS", coordinates.len());
    // Push and pull emit bus blocks in matched pairs, so their baked kappa-source
    // segments are identical; the guest computes only push's side total and
    // aliases pull's mu to push's on this basis.
    assert_eq!(
        bks[sblk[0]..sblk[1]],
        bks[sblk[1]..sblk[2]],
        "push/pull kappa sources must match"
    );
    // The guest also reuses push's padding term for pull, which needs the same padding
    // tuples (a padding row's counts are zero, so a count's `g·` changes nothing).
    assert_eq!(
        paddings[sblk[0]..sblk[1]],
        paddings[sblk[1]..sblk[2]],
        "push/pull padding tuples must match"
    );
    let bgroups = block_groups(&bks, &sblk);
    ph.set("N_BLOCK_GROUPS", bgroups.len());
    ph.list("BLOCK_GROUP_START", bgroups.iter().copied().chain([bks.len()]));
    ph.list(
        "SIDE_GROUP_START",
        sblk.iter().map(|&b| bgroups.partition_point(|&start| start < b)),
    );
    ph.list("BLOCK_KAPPA_SRC", bks.iter().map(|&(s, _)| s));
    ph.list("BLOCK_KAPPA_ADJ", bks.iter().map(|&(_, a)| a));
    ph.list(
        "BLOCK_TABLE",
        bks.iter().map(|&(s, _)| s.checked_sub(2).unwrap_or(N_TABLES)),
    );
    ph.list(
        "BLOCK_SIDE",
        sides
            .iter()
            .enumerate()
            .flat_map(|(s, blocks)| std::iter::repeat_n(s, blocks.len())),
    );
    ph.list("BLOCK_COORD_OFF", block_coords.iter().map(|r| r.start));
    ph.list("BLOCK_COORD_COUNT", block_coords.iter().map(|r| r.len()));
    ph.list("COORD_TYPE", coordinates.iter().map(|c| c.0));
    ph.list("COORD_CONST", coordinates.iter().map(|c| c.1));
    ph.list("COORD_PADDING", coordinates.iter().map(|c| c.2));
    ph.list("COORD_TERM_OFF", coordinates.iter().map(|c| c.3.start));
    ph.list("COORD_TERM_COUNT", coordinates.iter().map(|c| c.3.len()));
    let fresh = coord_claims.iter().map(|c| c.0);
    ph.list("COORD_FRESH", fresh.clone());
    // A fresh coordinate's place in the run of words the decomposition absorbs, which
    // decides where it waits in the Fiat-Shamir sponge.
    ph.list("COORD_FRESH_POS", range_starts(fresh.clone()));
    ph.set("N_FRESH", fresh.clone().sum::<usize>());
    ph.set("N_BUS_CLAIMS", fresh.sum::<usize>());
    ph.list("COORD_CLAIM_SLOT", coord_claims.iter().map(|c| c.1));
    // A pull table-block coordinate's difference from its push twin's, as merged terms
    // appended after every coordinate's own: the guest counts a pull block's form as
    // push's plus these, the two blocks sharing eq_hi. A pull block also reads its `Index` coordinates off its push
    // twin's, at the same places.
    let index = coord_kind(&Coord::Index);
    let (mut diff_off, mut diff_count) = (vec![0usize; coordinates.len()], vec![0usize; coordinates.len()]);
    for b in sblk[1]..sblk[2] {
        let (pull, push) = (block_coords[b].clone(), block_coords[b - sblk[1]].clone());
        assert!(
            bks[b] == bks[b - sblk[1]] && pull.len() == push.len(),
            "pull block {b} must mirror its push twin"
        );
        for (p, q) in pull.zip(push) {
            assert_eq!(
                coordinates[p].0 == index,
                coordinates[q].0 == index,
                "pull block {b}'s Index coordinates must sit where its push twin's do"
            );
            let merged = coord_difference(&terms[coordinates[p].3.clone()], &terms[coordinates[q].3.clone()]);
            diff_off[p] = terms.len();
            diff_count[p] = merged.len();
            terms.extend(merged);
        }
    }
    ph.set("COORD_DIFF_OFF", diff_off);
    ph.set("COORD_DIFF_COUNT", diff_count);
    ph.list("TERM_TYPE", terms.iter().map(|t| t.kind));
    ph.list("TERM_CONST", terms.iter().map(|t| t.constant));
    ph.list("TERM_COL_A", terms.iter().map(|t| t.column_a));
    ph.list("TERM_COL_B", terms.iter().map(|t| t.column_b));
    // 1 + g^(2^i).
    let g_squarings = std::iter::successors(Some(F192::from(F64::G)), |g| Some(*g * *g));
    ph.list("INDEX_MLE_FACTORS", g_squarings.take(34).map(|g| F192::ONE + g));
}

/// The claim pool's descriptors.
fn claim_placeholders(ph: &mut Placeholders, pool: &[ClaimSite], kbc: usize) {
    // Each column's index among the committed ones.
    let mut committed = 0..;
    let compact: Vec<Option<usize>> = (column_kappa_sources(kbc).iter())
        .map(|source| source.map(|_| committed.next().unwrap()))
        .collect();
    let compact_col = |column: usize| compact[column].expect("a claim targets a committed column");
    let qkeccak = compact_col(QKECCAK);
    let claims: Vec<ClaimDescriptor> = (pool.iter())
        .map(|site| match *site {
            ClaimSite::Framework { column, source } => (POINT_BUF_ZETA, compact_col(column), 0, source),
            // A table column's claim is at its table's chi[..tau].
            ClaimSite::TableColumn { column, table } => match keccak_column(column) {
                None => (POINT_BUF_RHO, compact_col(column), 0, (2 + table, 0)),
                Some(KeccakColumn::Slot(slot)) => (POINT_BUF_QKECCAK_RHO, qkeccak, slot, (2 + table, 0)),
                // An output or input word: the Keccak reduction takes its claim.
                Some(KeccakColumn::Virtual) => (POINT_BUF_KECCAK_OUT, qkeccak, 0, (2 + table, 0)),
            },
            ClaimSite::MemoryLimb { column } => (POINT_BUF_PI, compact_col(column), 0, (1, 0)),
        })
        .map(|(buffer, column, qkeccak_slot, source)| ClaimDescriptor {
            buffer,
            column,
            qkeccak_slot,
            source,
        })
        .collect();
    ph.set("N_CLAIMS", claims.len());
    ph.list("CLAIM_POINT_BUF", claims.iter().map(|c| c.buffer));
    ph.list("CLAIM_COMMITTED_COL", claims.iter().map(|c| c.column));
    ph.list("CLAIM_KAPPA_SRC", claims.iter().map(|c| c.source.0));
    ph.list("CLAIM_KAPPA_ADJ", claims.iter().map(|c| c.source.1));
    ph.list(
        "CLAIM_QKECCAK_SLOT_BITS",
        claims
            .iter()
            .flat_map(|c| (0..SLOT_LOG).map(move |k| (c.qkeccak_slot >> k) & 1)),
    );
    // The output words' claims, then the input words', consecutive in the pool: the Keccak reduction's claims.
    let out_pool = claims
        .iter()
        .position(|c| c.buffer == POINT_BUF_KECCAK_OUT)
        .expect("the output words' claims");
    let virtual_words = layout::KECCAK_CNT - layout::KECCAK_OUT;
    const {
        assert!(
            layout::KECCAK_INW == layout::KECCAK_OUT + verifier::keccak::OUTPUT_WORDS
                && layout::KECCAK_INW + verifier::keccak::INPUT_WORDS == layout::KECCAK_CNT
        )
    };
    assert!(
        (0..claims.len())
            .all(|j| (claims[j].buffer == POINT_BUF_KECCAK_OUT) == (out_pool..out_pool + virtual_words).contains(&j))
    );
    ph.set("KECCAK_OUT_POOL", out_pool);
    // The stacked opening batches the ring-switched claim, the pool's on-stack claims and the root's OOD claim; the
    // batching is accounted for up to a cap.
    let stacked = 1 + claims.iter().filter(|c| c.buffer != POINT_BUF_KECCAK_OUT).count() + 1;
    assert!(stacked <= verifier::MAX_STACKED_CLAIMS, "too many stacked claims");
    ph.set("QKECCAK_COMMITTED_COL", qkeccak);
}

/// The Keccak reduction's RMFE projection and embedding as straight-line programs, and its iota and linear layer, as
/// index lists the guest unrolls.
fn keccak_placeholders(ph: &mut Placeholders) {
    use verifier::keccak::{EMBED_BITS, PACK, PRODUCT_BITS, RMFE_EMBED, RMFE_PROJECT};
    let shape = KECCAK_MIN_SHAPE;
    let (depth, segments) = (shape.depth(), shape.segments());
    // `starts[i]..starts[i + 1]` indexes row `i`'s entries of the flat list: each row's
    // offset, then the end.
    let mut lists = |starts: &str, entries: &str, rows: Vec<Vec<usize>>| {
        ph.set(starts, range_starts(rows.iter().map(Vec::len).chain([0])));
        ph.set(entries, rows.concat());
    };
    let bits = |word: u64, n: usize| (0..n).filter(|b| word >> b & 1 == 1).collect::<Vec<_>>();
    assert!(segments > 1, "the guest opens a committed segment output");
    // Each unit vector's embedding is a product of small irreducible factors (the modulus's,
    // by the CRT): the factors' monomials, then a straight line of products over them.
    let factored: Vec<Vec<u64>> = RMFE_EMBED.iter().map(|&e| poly_factors(e as u64)).collect();
    let clmul = |a: u64, b: u64| (0..64).filter(|i| b >> i & 1 == 1).fold(0, |acc, i| acc ^ a << i);
    for (row, &e) in factored.iter().zip(&RMFE_EMBED) {
        assert_eq!(row.iter().fold(1, |acc, &f| clmul(acc, f)), e as u64);
    }
    let mut factors: Vec<u64> = factored.concat();
    factors.sort_unstable();
    factors.dedup();
    lists(
        "KECCAK_FAC_START",
        "KECCAK_FAC_IDX",
        factors.iter().map(|&f| bits(f, EMBED_BITS)).collect(),
    );
    // The positions iota flips are `2^i - 1`; per (layer, segment), which `i`.
    lists(
        "KECCAK_IOTA_START",
        "KECCAK_IOTA_IDX",
        (0..depth * segments)
            .map(|at| {
                let round = shape.round(at % segments, at / segments);
                (0..7)
                    .filter(|i| keccak256::positions::iota_bit(round, (1 << i) - 1))
                    .collect()
            })
            .collect(),
    );
    // Each product coefficient's reader, the sum of the instance weights whose projection reads
    // it, as a straight line of sums over the PACK weights.
    let (ops, outputs) = straight_line(
        &(0..PRODUCT_BITS)
            .map(|c| (0..PACK).filter(|&i| RMFE_PROJECT[i] >> c & 1 == 1).collect::<Vec<_>>())
            .collect::<Vec<_>>(),
        PACK,
    );
    ph.list("KECCAK_PROJ_A", ops.iter().map(|op| op.0));
    ph.list("KECCAK_PROJ_B", ops.iter().map(|op| op.1));
    ph.set("KECCAK_PROJ_OUT", outputs);
    ph.set("KECCAK_PROJ_CELLS", PACK + ops.len());
    ph.set(
        "KECCAK_FAC_DEG",
        factors.iter().map(|f| 63 - f.leading_zeros()).max().unwrap() + 1,
    );
    let (ops, outputs) = straight_line(
        &factored
            .iter()
            .map(|row| {
                row.iter()
                    .map(|f| factors.binary_search(f).unwrap())
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>(),
        factors.len(),
    );
    ph.list("KECCAK_EMB_A", ops.iter().map(|op| op.0));
    ph.list("KECCAK_EMB_B", ops.iter().map(|op| op.1));
    ph.set("KECCAK_EMB_OUT", outputs);
    ph.set("KECCAK_FAC_N", factors.len());
    ph.set("KECCAK_EMB_CELLS", factors.len() + ops.len());
    // The rotations the linear layer's transpose reads a slice table at.
    let mut used = [0usize; 64];
    for rot in keccak256::RHO {
        used[rot as usize] = 1;
        used[(rot as usize + 1) % 64] = 1;
    }
    ph.set("KECCAK_SHIFT_USED", used);
    keccak_window_placeholders(ph, segments);
}

/// The output and input words as runs of bits (`verifier::keccak::output_word_windows`, `input_word_windows`), each
/// weighing `scale x^z` on its bit `z`: the lanes' words whole, the other output words' runs 16-bit aligned (the guest
/// weighs a layer's bits by 16-bit blocks), the flags bits of one slot, the other input words' runs bytes, grouped by
/// run and scale.
fn keccak_window_placeholders(ph: &mut Placeholders, segments: usize) {
    use keccak256::STATE_LANES;
    use verifier::keccak::{FLAG_SLOT, INPUT_WORDS, OUTPUT_WORDS, Window, input_word_windows, output_word_windows};
    use verifier::layout::KECCAK_FLAGS;
    let scale = |w: &Window| F192::from(g_pow(w.to) * g_pow(w.from).inv());
    let whole = |slot| Window {
        slot,
        from: 0,
        len: 64,
        to: 0,
    };
    assert!((0..STATE_LANES).all(|w| output_word_windows(w) == [whole(w)]));
    let output: Vec<(usize, Window)> = (STATE_LANES..OUTPUT_WORDS)
        .flat_map(|w| output_word_windows(w).iter().map(move |&win| (w, win)))
        .collect();
    assert!(output.iter().all(|(_, w)| w.from % 16 == 0 && w.len % 16 == 0));
    ph.list("KECCAK_OWIN_WORD", output.iter().map(|(w, _)| *w));
    ph.list("KECCAK_OWIN_LANE", output.iter().map(|(_, w)| w.slot));
    ph.list("KECCAK_OWIN_FROM", output.iter().map(|(_, w)| w.from));
    ph.list("KECCAK_OWIN_END", output.iter().map(|(_, w)| w.from + w.len));
    ph.list("KECCAK_OWIN_SCALE", output.iter().map(|(_, w)| scale(w)));
    let flag = |v| Window {
        slot: FLAG_SLOT,
        from: v,
        len: 1,
        to: 0,
    };
    assert!((0..KECCAK_FLAGS).all(|v| input_word_windows(v) == [flag(v)]));
    let mut groups: BTreeMap<(usize, usize, usize), Vec<(usize, usize)>> = BTreeMap::new();
    for v in KECCAK_FLAGS..INPUT_WORDS {
        for w in input_word_windows(v) {
            assert!(w.from % 8 == 0 && w.len % 8 == 0, "an input word's run is bytes");
            groups.entry((w.from, w.len, w.to)).or_default().push((v, w.slot));
        }
    }
    ph.set(
        "KECCAK_IWIN_START",
        range_starts(groups.values().map(Vec::len).chain([0])),
    );
    ph.list("KECCAK_IWIN_FROM", groups.keys().map(|k| k.0));
    ph.list("KECCAK_IWIN_END", groups.keys().map(|k| k.0 + k.1));
    ph.list(
        "KECCAK_IWIN_SCALE",
        groups
            .keys()
            .map(|&(from, len, to)| scale(&Window { slot: 0, from, len, to })),
    );
    ph.list("KECCAK_IWIN_WORD", groups.values().flatten().map(|e| e.0));
    ph.list("KECCAK_IWIN_SLOT", groups.values().flatten().map(|e| e.1));
    // The slots the opening weighs: the states', the flags' and the input words'.
    let slots = groups.values().flatten().map(|e| e.1);
    let used = slots.chain([FLAG_SLOT, STATE_LANES * segments - 1]).max().unwrap() + 1;
    assert!(2 * used > 1 << SLOT_LOG && used <= 1 << SLOT_LOG);
    ph.set("KECCAK_SLOTS_USED", used);
}

/// The F192 coordinate basis and the ring switch's points.
fn field_placeholders(ph: &mut Placeholders) {
    // Coordinate basis e_i of F192 over F2 (spans the whole field): the 64 binary
    // basis vectors in each of the three tower limbs. The guest uses these vectors to
    // reconstruct a word from its 192 coordinate bits.
    ph.list(
        "COORD_BASIS",
        (0..192).map(|i| {
            let mut limbs = [0; 3];
            limbs[i / 64] = 1u64 << (i % 64);
            F192::from_limbs(limbs)
        }),
    );
    // The ring-switch target's Horner points, inverted: w_p = 1 / z_p, z_p = x^(2^(64 - 8p)) in K.
    ph.list(
        "RING_W",
        (0..8).map(|p| (0..(64 - 8 * p) % 64).fold(F192::new(2, 0, 0), |z, _| z.square()).inv()),
    );
}

/// One candidate of the stacked opening: the WHIR ladder of one size at one rate.
struct OpeningShape {
    folds: Vec<usize>,
    queries: &'static [usize],
    /// The message's columns after each level's folds.
    log_message_columns: Vec<usize>,
    tree_depths: Vec<usize>,
}

/// A value of an opening candidate, and a per-level one.
type Scalar = fn(&OpeningShape) -> usize;
type Level = fn(&OpeningShape, usize) -> usize;

impl OpeningShape {
    fn new(mu: usize, log_inv_rate: usize) -> Self {
        let config = verifier::derive_config(mu, log_inv_rate).expect("every candidate stack has a WHIR config");
        let (log_message_columns, tree_depths) = whir_levels(&config);
        let shape = Self {
            folds: config.folds,
            queries: config.queries,
            log_message_columns,
            tree_depths,
        };
        assert!(
            shape.per_level(Self::row_words).iter().enumerate().all(|(lv, &n)| {
                let bytes = if lv == 0 { 8 * n } else { 24 * n };
                bytes <= 1024 && n % 4 == 0
            }),
            "recursive WHIR guest supports Merkle rows of at most 1024 bytes, whole cells for every two lanes"
        );
        shape
    }

    /// Every level is committed and queried, the yr level last.
    fn levels(&self) -> usize {
        self.folds.len()
    }

    fn yr_log_len(&self) -> usize {
        self.log_message_columns[self.levels() - 1]
    }

    fn per_level(&self, f: Level) -> Vec<usize> {
        (0..self.levels()).map(|lv| f(self, lv)).collect()
    }

    /// A Merkle row's words, one a lane.
    fn row_words(&self, lv: usize) -> usize {
        1 << self.folds[lv]
    }

    fn cap_depth(&self, lv: usize) -> usize {
        merkle_cap_depth(self.queries[lv], self.tree_depths[lv])
    }

    /// The query positions one squeezed word carries.
    fn positions(&self, lv: usize) -> usize {
        192 / self.tree_depths[lv]
    }

    fn squeezes(&self, lv: usize) -> usize {
        self.queries[lv].div_ceil(self.positions(lv))
    }

    fn folds_before(&self, lv: usize) -> usize {
        self.folds[..lv].iter().sum()
    }

    /// The query positions of the levels before `lv`, as many as each squeezes, the levels one after another.
    fn positions_before(&self, lv: usize) -> usize {
        (0..lv).map(|l| self.squeezes(l) * self.positions(l)).sum()
    }

    /// Every level's query positions.
    fn positions_total(&self) -> usize {
        self.positions_before(self.levels())
    }
}

/// The stacked opening's candidate tables, one per committed size and rate: every size the native verifier accepts of
/// an execution of the guest's bytecode, `min_execution_stacked_log(kbc)..=MAX_STACKED_LOG`.
fn opening_placeholders(
    ph: &mut Placeholders,
    kbc: usize,
    lean_pcs_shapes: &[Vec<lean_pcs_opening_proofs::LeanPcsLevel>],
) {
    let (minm, maxm) = (verifier::min_execution_stacked_log(kbc), verifier::MAX_STACKED_LOG);
    let n_log_sizes = maxm - minm + 1;
    // Every execution stacks above the PCS floor, so its placed words fill more than half the stack, and more than half
    // the level-0 lanes: the zero lanes a level-0 leaf leads with are fewer than half.
    assert!(
        minm > verifier::MIN_STACKED_LOG,
        "the guest's executions stack above the PCS floor"
    );
    ph.set("ZERO_LANES_CAP", (1usize << verifier::INITIAL_FOLDING_FACTOR) / 2);
    // The guest's rate selector is `g^rate / g`.
    const _: () = assert!(MIN_LOG_INV_RATE == 1);
    let cands: Vec<OpeningShape> = (MIN_LOG_INV_RATE..=MAX_LOG_INV_RATE)
        .flat_map(|r| (minm..=maxm).map(move |m| OpeningShape::new(m, r)))
        .collect();
    let maxlev = cands.iter().map(OpeningShape::levels).max().unwrap();
    // The guest rotates the terminal point by the lane-fold count to index it by
    // witness coordinate, and the residual segment is what it rotates the last
    // lane challenges past, so the residual may never be longer than that fold
    // (`RESIDUAL_MAX_LOG` < `INITIAL_FOLDING_FACTOR` keeps this true by a margin).
    assert!(
        cands.iter().all(|c| c.yr_log_len() <= c.folds[0]),
        "residual longer than the lane fold: the guest's point rotation has no room"
    );
    // The guest's level-0 rows are `LANES_0` words.
    assert!(
        cands.iter().all(|c| c.folds[0] == verifier::INITIAL_FOLDING_FACTOR),
        "level 0 does not fold by INITIAL_FOLDING_FACTOR"
    );
    // The guest's paired level-0 queries skip the final level's check.
    assert!(cands.iter().all(|c| c.levels() > 1), "level 0 is the final level");
    let per_candidate: [(&str, Scalar); 6] = [
        ("LIG_N_LEVELS", OpeningShape::levels),
        ("LIG_YR_LEVEL", |c| c.levels() - 1),
        ("LIG_YR_LOG_LEN", OpeningShape::yr_log_len),
        ("LIG_YR_LEN", |c| 1 << c.yr_log_len()),
        ("LIG_TOTAL_FOLDS", |c| c.folds.iter().sum()),
        ("LIG_POS_TOTAL", OpeningShape::positions_total),
    ];
    let per_level: [(&str, Level); 11] = [
        ("LIG_QUERIES", |c, lv| c.queries[lv]),
        ("LIG_FOLDS", |c, lv| c.folds[lv]),
        // 16-byte cells per leaf row: level 0's committed rows are base-field
        // F64 (8 bytes a lane, two lanes a cell); deeper levels are F192, three
        // cells for every two lanes.
        ("LIG_LEAF_CELLS", |c, lv| {
            if lv == 0 {
                c.row_words(lv) / 2
            } else {
                3 * c.row_words(lv) / 2
            }
        }),
        ("LIG_TREE_DEPTH", |c, lv| c.tree_depths[lv]),
        ("LIG_CAP_DEPTH", OpeningShape::cap_depth),
        ("LIG_SQUEEZES", OpeningShape::squeezes),
        ("LIG_LOG_MSG_COLS", |c, lv| c.log_message_columns[lv]),
        ("LIG_RESIDUAL_FOLD_OFF", |c, lv| c.folds_before(lv + 1)),
        ("LIG_RESIDUAL_PREFIX_LEN", |c, lv| {
            c.log_message_columns[lv] - c.yr_log_len()
        }),
        ("LIG_FOLDS_OFF", OpeningShape::folds_before),
        ("LIG_POS_OFF", OpeningShape::positions_before),
    ];
    // `open_stacked` has one arm per size and reads these at the size's first-rate row: a rate changes none of them.
    const SIZE_ONLY: [&str; 8] = [
        "LIG_N_LEVELS",
        "LIG_YR_LEVEL",
        "LIG_YR_LOG_LEN",
        "LIG_FOLDS",
        "LIG_LOG_MSG_COLS",
        "LIG_LEAF_CELLS",
        "LIG_FOLDS_OFF",
        "LIG_RESIDUAL_FOLD_OFF",
    ];
    // One row per candidate, rates outer, sizes inner.
    let mut table = |name: &str, rows: Vec<Vec<usize>>| {
        assert!(
            !SIZE_ONLY.contains(&name) || rows.iter().enumerate().all(|(i, row)| *row == rows[i % n_log_sizes]),
            "the size-only opening table {name} varies by rate"
        );
        ph.set(name, rows.concat());
    };
    for (name, f) in per_candidate {
        table(name, cands.iter().map(|c| vec![f(c)]).collect());
    }
    for (name, f) in per_level {
        let padded = |c: &OpeningShape| {
            let mut row = c.per_level(f);
            row.resize(maxlev, 0);
            row
        };
        table(name, cands.iter().map(padded).collect());
    }
    // A per-level value's most over every candidate.
    let most = |f: Level| cands.iter().flat_map(|c| c.per_level(f)).max().unwrap();
    // `decode_query_windows`: a squeezed word's positions, each its path bits QW at a time, then the cap
    // leaf's index. `walk_path` takes one to four whole windows.
    let windows = most(|c, lv| {
        let (depth, cap) = (c.tree_depths[lv], c.cap_depth(lv));
        assert!((2..=8).contains(&cap), "a cap of {cap} levels");
        let path = depth - cap;
        assert!(
            path % QUERY_WINDOW_BITS == 0 && (1..=4).contains(&(path / QUERY_WINDOW_BITS)),
            "a walked path of {path} levels"
        );
        // The bits of a squeezed word above its last position, seven at a time, fill at most four windows.
        let rest = 192 % depth;
        assert!(rest.div_ceil(7) <= 4, "a word's last {rest} bits past its positions");
        c.positions(lv) * (path / QUERY_WINDOW_BITS + 1)
    });
    // The guest's checks of leanPCS opening proofs share these buffers and tables with the stacked opening.
    let lean_pcs_most =
        |f: fn(&lean_pcs_opening_proofs::LeanPcsLevel) -> usize| lean_pcs_shapes.iter().flatten().map(f).max().unwrap();
    ph.set(
        "QUERY_WINDOWS_CAP",
        windows.max(lean_pcs_most(|l| l.positions() * (l.windows() + 1))),
    );
    // A query's cells are this far apart, past every candidate's positions, and a leanPCS level's.
    ph.set(
        "LIG_POS_CAP",
        (cands.iter().map(OpeningShape::positions_total).max().unwrap())
            .max(lean_pcs_most(|l| l.squeezes() * l.positions())),
    );
    let max_cols = most(|c, lv| c.log_message_columns[lv]);
    ph.set("LIG_LOG_MSG_COLS_CAP", max_cols);
    // The final polynomial's variables, a stacked opening's or a leanPCS opening proof's.
    ph.set(
        "YR_LOG_CAP",
        most(|c, _| c.yr_log_len()).max(lean_pcs_opening_proofs::final_variables_cap(lean_pcs_shapes)),
    );
    // A deeper level's row, an E word a lane; level 0's is LANES_0.
    ph.set("LIG_ROW_CAP", most(|c, lv| if lv == 0 { 0 } else { c.row_words(lv) }));
    ph.set("LIG_MAX_LEVELS", maxlev);
    ph.set("LIG_MIN_LOG_SIZE", minm);
    ph.set("LIG_N_LOG_SIZES", n_log_sizes);
    ph.set("LIG_MIN_SHIFT_INV", F192::from(g_pow(minm).inv()));
    let cks: Vec<(usize, usize)> = column_kappa_sources(kbc).into_iter().flatten().collect();
    ph.set("N_COMMITTED_COLS", cks.len());
    ph.list("COL_KAPPA_SRC", cks.iter().map(|&(s, _)| s));
    ph.list("COL_KAPPA_ADJ", cks.iter().map(|&(_, a)| a));
    let groups = col_groups(&cks);
    ph.set("N_COL_GROUPS", groups.len());
    ph.list("COL_GROUP_START", groups.iter().copied().chain([cks.len()]));
    // The subspace-vanishing values of a level's message columns and their inverses, by the column count: block `n`
    // at n(n+1)/2.
    let by_cols: Vec<F64> = (0..=max_cols.max(lean_pcs_most(|l| l.mu)))
        .flat_map(|cols| {
            let values = verifier::subspace_roots(cols);
            assert_eq!(values.len(), cols + 1);
            values.into_iter().map(|v| F64(v.0))
        })
        .collect();
    ph.list("VANISH_BY_COLS", by_cols.iter().map(|&v| F192::from(v)));
    ph.list("VANISH_INVS_BY_COLS", by_cols.iter().map(|v| F192::from(v.inv())));
}

/// The guest's leanPCS opening proofs (`lean_pcs_open`): the levels of every size, from `lean_pcs::config`, one row a
/// size, a level's value at `size * LEAN_PCS_MAX_LEVELS + level`.
fn lean_pcs_placeholders(ph: &mut Placeholders, shapes: &[Vec<lean_pcs_opening_proofs::LeanPcsLevel>]) {
    let max_levels = shapes.iter().map(Vec::len).max().unwrap();
    // Level 0 is never the final level, which the guest runs apart from the others.
    assert!(shapes.iter().all(|levels| levels.len() >= 2));
    ph.set("LEAN_PCS_MAX_LEVELS", max_levels);
    ph.list("LEAN_PCS_LEVELS", shapes.iter().map(Vec::len));
    ph.list(
        "LEAN_PCS_YR",
        shapes
            .iter()
            .map(|levels| lean_pcs_opening_proofs::final_variables(levels)),
    );
    ph.set("LEAN_PCS_YR_CAP", lean_pcs_opening_proofs::final_variables_cap(shapes));
    // A tree's depth and its cap's, among those of every level.
    let mut pairs: Vec<(usize, usize)> = shapes.iter().flatten().map(|l| (l.depth, l.cap)).collect();
    pairs.sort_unstable();
    pairs.dedup();
    ph.set("LEAN_PCS_PAIRS", pairs.len());
    ph.list("LEAN_PCS_PAIR_DEPTH", pairs.iter().map(|&(depth, _)| depth));
    ph.list("LEAN_PCS_PAIR_CAP", pairs.iter().map(|&(_, cap)| cap));
    let pair = |l: &lean_pcs_opening_proofs::LeanPcsLevel| pairs.binary_search(&(l.depth, l.cap)).unwrap();
    type OfLevel<'a> = &'a dyn Fn(&lean_pcs_opening_proofs::LeanPcsLevel) -> usize;
    let per_level: [(&str, OfLevel); 7] = [
        ("LEAN_PCS_Q", &|l| l.queries),
        ("LEAN_PCS_SQZ", &lean_pcs_opening_proofs::LeanPcsLevel::squeezes),
        ("LEAN_PCS_GRIND", &|l| l.grind as usize),
        ("LEAN_PCS_PAIR", &pair),
        ("LEAN_PCS_CAPD", &|l| l.cap),
        ("LEAN_PCS_W", &lean_pcs_opening_proofs::LeanPcsLevel::windows),
        ("LEAN_PCS_MU", &|l| l.mu),
    ];
    for (name, f) in per_level {
        let row = |levels: &Vec<lean_pcs_opening_proofs::LeanPcsLevel>| {
            let mut row: Vec<usize> = levels.iter().map(f).collect();
            row.resize(max_levels, 0);
            row
        };
        ph.set(name, shapes.iter().flat_map(row).collect::<Vec<_>>());
    }
    let most = |f: OfLevel| shapes.iter().flatten().map(f).max().unwrap();
    // The guest folds level 0's rows of K by one count and every later row of E by another.
    let (fold_0, fold) = (shapes[0][0].folds, shapes[0][1].folds);
    assert!(
        (shapes.iter()).all(|levels| levels[0].folds == fold_0 && levels[1..].iter().all(|l| l.folds == fold)),
        "the levels fold by two counts"
    );
    assert!(fold_0 == verifier::INITIAL_FOLDING_FACTOR && fold_0 != fold && fold >= 1);
    ph.set("LEAN_PCS_FOLD_0", fold_0);
    ph.set("LEAN_PCS_FOLD", fold);
    ph.set("LEAN_PCS_GRIND_ARMS", most(&|l| l.grind as usize) + 1);
    ph.set(
        "LEAN_PCS_WINDOWS",
        most(&lean_pcs_opening_proofs::LeanPcsLevel::windows),
    );
    let least_cap = shapes.iter().flatten().map(|l| l.cap).min().unwrap();
    ph.set("LEAN_PCS_CAP_MIN", least_cap);
    ph.set("LEAN_PCS_CAPS", most(&|l| l.cap) - least_cap + 1);
    ph.set("LEAN_PCS_Q_BITS", most(&|l| l.queries).ilog2() + 1);
    // The shape record holds a level's squeezes less two: `level_positions` takes two at least.
    assert!(shapes.iter().flatten().all(|l| l.squeezes() >= 2));
    ph.set(
        "LEAN_PCS_SQZ_CAP",
        most(&lean_pcs_opening_proofs::LeanPcsLevel::squeezes) + 1,
    );
    // The message variables of the levels before the final one.
    let (least, most_mu) = {
        let mus = || {
            shapes
                .iter()
                .flat_map(|levels| &levels[..levels.len() - 1])
                .map(|l| l.mu)
        };
        (mus().min().unwrap(), mus().max().unwrap())
    };
    ph.set("LEAN_PCS_LEVEL_MU_MIN", least);
    ph.set("LEAN_PCS_MUS", most_mu - least + 1);
    // `level_residual_slow` takes a level's variables in two runs, the second the final polynomial's. The split is
    // the stacked opening's for a level of as many variables, so that the two share the code: its final polynomial has
    // from `least_yr` to `RESIDUAL_MAX_LOG` variables, the level's count less a multiple of the later folds.
    let least_yr = verifier::RESIDUAL_MAX_LOG + 1 - verifier::SUBSEQUENT_FOLDING_FACTOR;
    assert!(least_yr <= least, "a level's variables hold the second run");
    let slow_yr = |mu: usize| (mu - least_yr) % verifier::SUBSEQUENT_FOLDING_FACTOR + least_yr;
    ph.list("LEAN_PCS_SLOW_YR", (least..=most_mu).map(slow_yr));
    ph.set("LEAN_PCS_STREAM_CAP", lean_pcs_opening_proofs::stream_cap(shapes));
}

/// The stacked bytecode's claim, the batch's seed, and the statement's layout.
fn bytecode_placeholders(ph: &mut Placeholders, sides: &[Vec<Block>; 3], kbc: usize) {
    ph.set("BYTECODE_LOG", kbc);
    // The stacked bytecode: an encoding column per side for each two public coordinates, aligned with the bus
    // tuple, so their slots span the fingerprint's own bits. The defer region is
    // the claim's point (row, then slot) and its value.
    let public = sides
        .iter()
        .flatten()
        .flat_map(|b| &b.coords)
        .filter(|c| matches!(c, Coord::Public(_)));
    ph.set("BYTECODE_COLS", public.count() / 2);
    let defer_size = kbc + BUS_BITS + 1;
    ph.set("DEFER_SIZE", defer_size);
    ph.set("BYTECODE_VARS", kbc + BUS_BITS);
    // The transcript's first permutation takes the label's hash as its rate, from the zero state
    // (`FiatShamirState::from_label`): the guest runs it.
    let (label_0, label_1) = verifier::Digest(keccak256::hash(RECURSION_AGG_LABEL)).halves();
    ph.set("AGG_LABEL_0", lean_vm_core::cpu::from_scalar(label_0));
    ph.set("AGG_LABEL_1", lean_vm_core::cpu::from_scalar(label_1));
    // A child's words: its statement's two, its fresh claim, and its carried claim's cells.
    let child_words = 2 + 2 * defer_size;
    ph.set(
        "AGG_CHILD_PAD",
        child_words.next_multiple_of(RATE_SCALARS) - child_words,
    );
}

/// LeanDA (`doc/leanvm` §sec:leanda).
fn da_placeholders(ph: &mut Placeholders) {
    let [pad_0, pad_1]: [F192; 2] = hash_to_scalars(&lean_da::root_of_padding_blob());
    ph.set("DA_PAD_BLOB_0", pad_0);
    ph.set("DA_PAD_BLOB_1", pad_1);
    // `Vhat_j` at the domain point whose bits above `j` are `y`'s, `Σ_l bit_l(y) · β_(j+1+l)`: the NTT's twiddles.
    // `Vhat_j(β_j) = 1` and the bits below `j` vanish, so `Vhat_j` at point `i` is `bit_j(i)` plus this at
    // `i >> (j + 1)`: the factors the guest builds `L` from.
    let ntt = AdditiveNttF64::standard(LOG_CODEWORD_SYMBOLS);
    let vhat = |j: usize, y: usize| {
        assert!(
            j <= LOG_BLOB_SYMBOLS && y >> (LOG_BLOB_SYMBOLS - j) == 0,
            "bits above {j} only"
        );
        ntt.twiddle(LOG_BLOB_SYMBOLS - j, y)
    };
    // `Vhat_j` at each parent node `n` of a product tree over bits `top, top - 1, ...`, in heap
    // order: `j` the bit `n` splits, the point its path's bits make.
    let tree = |top: usize, depth: usize| -> Vec<u64> {
        (0..1usize << depth)
            .map(|n| n.checked_ilog2().map_or(0, |d| vhat(top - d as usize, n - (1 << d)).0))
            .collect()
    };
    let cell_bits = CELLS_PER_ROW.ilog2() as usize;
    let (top_tree, cell_tree) = (
        tree(LOG_BLOB_SYMBOLS, cell_bits),
        tree(LOG_CELL_SYMBOLS - 1, LOG_CELL_SYMBOLS),
    );
    ph.list("DA_VHAT", top_tree.into_iter().chain(cell_tree));
    // `Vhat_j(beta_(LOG_CELL_SYMBOLS + b))` for each factor `j` inside a cell and bit `b` of the cell index.
    let column = (0..cell_bits).flat_map(|b| (0..LOG_CELL_SYMBOLS).map(move |j| (j, b)));
    ph.list(
        "DA_VHAT_COLUMN",
        column.map(|(j, b)| vhat(j, 1 << (LOG_CELL_SYMBOLS - 1 - j + b)).0),
    );
}

/// The leanPCS claim's version, variable counts and hash tags (`lean_pcs`).
fn lean_pcs_claim_placeholders(ph: &mut Placeholders) {
    ph.set("LEAN_PCS_VERSION", usize::from(lean_pcs::VERSION));
    ph.set("LEAN_PCS_MIN_VARIABLES", lean_pcs::MIN_VARIABLES);
    ph.set("LEAN_PCS_MAX_VARIABLES", lean_pcs::MAX_VARIABLES);
    ph.set("LEAN_PCS_MAX_CLAIMS", lean_pcs::MAX_CLAIMS_PER_STATEMENT);
    // `h40`'s tags, padded to 32 bytes, two cells.
    for (name, tag) in [("CLAIM", lean_pcs::CLAIM_TAG), ("STATEMENT", lean_pcs::STATEMENT_TAG)] {
        let tag32 = lean_pcs::tag32(tag);
        ph.set(&format!("LEAN_PCS_{name}_TAG_0"), pack_16_bytes(&tag32));
        ph.set(&format!("LEAN_PCS_{name}_TAG_1"), pack_16_bytes(&tag32[16..]));
    }
    // The guest builds `ood_point`'s input at the byte offsets of an 11-byte tag and a 40-byte root, and reads the
    // claim at those of 24-byte elements.
    let tag = lean_pcs::OOD_TAG;
    assert!(tag.len() == 11 && lean_pcs::DIGEST_BYTES == 40 && lean_pcs::EXT_BYTES == 24);
    let mut head = [0; 16];
    head[..tag.len()].copy_from_slice(tag);
    head[tag.len()] = lean_pcs::VERSION;
    // The guest puts SHAKE256's padding byte 0x1F in a claim's last cell, at byte 10 - 8 (n % 2): a claim never ends
    // on a cell. It adds a statement's count byte and 0x1F as one constant: the input never ends on a block, so both
    // are in its last block.
    for n in lean_pcs_opening_proofs::sizes() {
        let (root, zero) = (lean_pcs::Digest([0; lean_pcs::DIGEST_BYTES]), verifier::E::ZERO);
        let commitment = lean_pcs::Commitment { root, ood: zero };
        let point = vec![zero; n];
        let claim = lean_pcs::LeanPcsClaim {
            commitment,
            point,
            value: zero,
        };
        let length = claim.encode().len();
        assert!(length % 16 == 10 - 8 * (n % 2), "a claim of {n} variables");
    }
    for k in 1..=lean_pcs::MAX_CLAIMS_PER_STATEMENT {
        assert!(
            !(32 + lean_pcs::DIGEST_BYTES * k + 1).is_multiple_of(136),
            "a statement of {k} claims"
        );
    }
    ph.set("LEAN_PCS_OOD_HEAD", pack_16_bytes(&head));
    ph.set("LEAN_PCS_OOD_LEN", tag.len() + 2 + lean_pcs::DIGEST_BYTES + 1);
}

/// Both signature schemes' addresses and dispatch tables.
fn signature_placeholders(ph: &mut Placeholders) {
    use lean_sphincs::internals as sp;
    use lean_xmss::internals as lx;
    // leanXMSS's WOTS+C: the digit sums of a dispatched group.
    ph.list(
        "DIGIT_SUMS",
        (0..lx::CHAIN_LEN.pow(DIGIT_GROUP as u32)).map(|k| {
            (0..DIGIT_GROUP)
                .map(|r| k / lx::CHAIN_LEN.pow(r as u32) % lx::CHAIN_LEN)
                .sum::<usize>()
        }),
    );
    // Both schemes' FRAME as the message digest's input holds it (`frame_parts`).
    for (name, frame) in [("LX", &lx::FRAME), ("SP", &sp::FRAME)] {
        let (first, rest) = frame_parts(frame);
        ph.set(&format!("{name}_FRAME0"), first);
        ph.set(&format!("{name}_FRAME"), rest);
    }
    // Each address type where a hash's cell 1 holds it, byte 13: its high limb's bit 40.
    let type_cell = |t: u8| F192::new(0, u64::from(t) << 40, 0);
    ph.set("LX_LEAF_TYPE", type_cell(lx::ADRS_WOTS_PK));
    ph.set("LX_NODE_TYPE", type_cell(lx::ADRS_TREE));
    for (name, t) in [
        ("SP_PK_TYPE", sp::ADRS_WOTS_PK),
        ("SP_TREE_TYPE", sp::ADRS_TREE),
        ("SP_FORS_TYPE", sp::ADRS_FORS_TREE),
        ("SP_ROOTS_TYPE", sp::ADRS_FORS_ROOTS),
        ("SP_ENC_TYPE", sp::ADRS_ENCODING),
    ] {
        ph.set(name, type_cell(t));
    }
}

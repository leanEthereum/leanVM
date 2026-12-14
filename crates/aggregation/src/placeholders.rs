//! The constants baked into the guest.

use super::MAX_RECURSIONS;
use super::child::{QUERY_WINDOW_BITS, STREAM_CAP, col_groups, merkle_cap_depth, source_index, whir_levels};
use super::deferred::RECURSION_AGG_LABEL;
use super::hints::{DIGIT_GROUP, LX_WINDOW, SP_ROOTS, SP_WOTS_BLOCKS, SP_WOTS_STREAM, WOTS_BLOCKS, WOTS_STREAM};
use super::statement::{
    BIG_GROUPS, CLAIM_CELLS, CLAIM_GROUP, CLAIM_INPUT, LX_CLAIM_HINT, SP_CLAIM_HINT, STATEMENT_HEADER, frame_cells,
    lean_sphincs_claim_constants, lean_xmss_claim_constants, lean_xmss_frame_cell,
};
use super::{MAX_LOG_INV_RATE, MIN_LOG_INV_RATE};
use fiat_shamir_prover::RATE_SCALARS;
use fiat_shamir_prover::merkle::hash_to_scalars;
use lean_da::{CELLS_PER_ROW, DA_MAX_ROWS, LOG_BLOB_SYMBOLS, LOG_CELL_SYMBOLS, LOG_CODEWORD_SYMBOLS};
use lean_vm_core::cpu::{from_scalar, to_scalar};
use lean_vm_core::keccak::{MIN_SHAPE as KECCAK_MIN_SHAPE, SLOT_LOG};
use pcs::ntt::AdditiveNttF64;
use primitives::field::{F64, F192, g_pow};
use std::collections::BTreeMap;
use verifier::QUERY_GRINDING_BITS;
use verifier::layout::{BYTECODE_SLOT_BITS, N_TABLES, TABLE_LOG_FLOORS, stack_blocks};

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
    fn literal(&self) -> String {
        zkdsl_compiler::word_literal(to_scalar(self))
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
    let mut ph = Placeholders::default();
    constants(&mut ph);
    keccak_placeholders(&mut ph);
    field_placeholders(&mut ph);
    opening_placeholders(&mut ph, kbc);
    bytecode_placeholders(&mut ph, kbc);
    da_placeholders(&mut ph);
    signature_placeholders(&mut ph);
    link_placeholders(&mut ph, kbc);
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
        ("MIN_LOG_MEM", &verifier::MIN_LOG_MEMORY),
        ("MAX_LOG_MEM", &verifier::MAX_LOG_MEMORY),
        ("INV_GEN", &F192::from(F64::G.inv())),
        ("Y_TOWER", &y_tower),
        ("Y_SQ", &(y_tower * y_tower)),
        ("Y_INV", &y_tower.inv()),
        // The tables.
        ("N_TABLES", &N_TABLES),
        ("FLOORS", &TABLE_LOG_FLOORS),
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
        ("KECCAK_WORD_BITS", &verifier::KECCAK_WORD_BITS),
        ("KECCAK_INPUT_BASE", &verifier::KECCAK_INPUT_BASE),
        ("QKECCAK_SLOT_LOG", &SLOT_LOG),
        // The stacked opening and the statement.
        ("N_COLUMN_LOGS", &(verifier::MAX_STACKED_LOG + 1)),
        ("PCS_MIN_MU", &verifier::MIN_STACKED_LOG),
        ("LANES_0", &(1usize << verifier::INITIAL_FOLDING_FACTOR)),
        ("LIG_N_RATES", &(MAX_LOG_INV_RATE - MIN_LOG_INV_RATE + 1)),
        ("LOG2_BYTECODE_COLS", &BYTECODE_SLOT_BITS),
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
        ("CLAIM_INPUT", &CLAIM_INPUT),
        ("LX_CLAIM_HINT", &LX_CLAIM_HINT),
        ("SP_CLAIM_HINT", &SP_CLAIM_HINT),
        ("HI32_X16", &(y_tower * F192::from(g_pow(16))).inv()),
        ("WOTS_STREAM", &WOTS_STREAM),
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
        ("SP_WOTS_STREAM", &SP_WOTS_STREAM),
        ("SP_WOTS_BLOCKS", &SP_WOTS_BLOCKS),
        ("SP_FORS_TREES", &sp::FORS_TREES),
        ("SP_FORS_HEIGHT", &sp::FORS_HEIGHT),
        ("SP_ROOTS", &SP_ROOTS),
    ];
    for &(name, value) in constants {
        ph.set(name, value);
    }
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
        let (config, log_message_columns, tree_depths) =
            whir_levels(mu, log_inv_rate).expect("every candidate stack has a WHIR config");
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
fn opening_placeholders(ph: &mut Placeholders, kbc: usize) {
    let (minm, maxm) = (verifier::min_execution_stacked_log(kbc), verifier::MAX_STACKED_LOG);
    let n_log_sizes = maxm - minm + 1;
    // The zero lanes a level-0 leaf leads with. Above the PCS floor the placed words fill more than half the stack,
    // so fewer than half the lanes are zero; at the floor, at least the least execution's placed words do.
    let lanes_0 = 1usize << verifier::INITIAL_FOLDING_FACTOR;
    let (_, least_log, least_lanes) = verifier::layout::stacked_placements(verifier::MIN_LOG_MEMORY, &TABLE_LOG_FLOORS);
    assert!(least_lanes > 0);
    let zero_lanes_cap = if least_log == verifier::MIN_STACKED_LOG {
        (lanes_0 - least_lanes + 1).max(lanes_0 / 2)
    } else {
        lanes_0 / 2
    };
    ph.set("ZERO_LANES_CAP", zero_lanes_cap);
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
        c.positions(lv) * (path / QUERY_WINDOW_BITS + 1)
    });
    ph.set("QUERY_WINDOWS_CAP", windows);
    // A query's cells are this far apart, past every candidate's positions.
    ph.set(
        "LIG_POS_CAP",
        cands.iter().map(OpeningShape::positions_total).max().unwrap(),
    );
    let max_cols = most(|c, lv| c.log_message_columns[lv]);
    ph.set("LIG_LOG_MSG_COLS_CAP", max_cols);
    ph.set("YR_LOG_CAP", most(|c, _| c.yr_log_len()));
    // A deeper level's row, an E word a lane; level 0's is LANES_0.
    ph.set("LIG_ROW_CAP", most(|c, lv| if lv == 0 { 0 } else { c.row_words(lv) }));
    ph.set("LIG_MAX_LEVELS", maxlev);
    ph.set("LIG_MIN_LOG_SIZE", minm);
    ph.set("LIG_N_LOG_SIZES", n_log_sizes);
    ph.set("LIG_MIN_SHIFT_INV", F192::from(g_pow(minm).inv()));
    // The stack's blocks, as `certify_placement` reads them: the memory's three, then q_keccak's.
    let blocks = stack_blocks();
    let block_of = |column: usize| blocks.iter().position(|b| b.column == column);
    use verifier::layout::{MEMORY_0, MEMORY_1, MEMORY_2, OP_KECCAK, QKECCAK};
    assert_eq!(
        [MEMORY_0, MEMORY_1, MEMORY_2, QKECCAK].map(block_of),
        [Some(0), Some(1), Some(2), Some(3)],
        "the framework blocks lead the stack"
    );
    // The guest reads q_keccak's claims at h5 + QKECCAK_SLOT_LOG coordinates, its block's size.
    assert_eq!(
        (blocks[3].source, blocks[3].adj),
        (verifier::layout::SizeSource::Table(OP_KECCAK), SLOT_LOG)
    );
    // The guest weighs a table column's claim by its table's height alone (`check_stack_terminal`): every block past
    // the framework's is a column of its own table's height.
    use verifier::layout::{GLOBAL_COLUMN_BASES, SizeSource, TABLE_WIDTHS};
    assert!(
        blocks[4..].iter().all(|b| {
            let t = GLOBAL_COLUMN_BASES.iter().rposition(|&base| base <= b.column).unwrap();
            b.column < GLOBAL_COLUMN_BASES[t] + TABLE_WIDTHS[t] && b.source == SizeSource::Table(t) && b.adj == 0
        }),
        "a table column's block is its table's height"
    );
    ph.set("QKECCAK_BLOCK", 3usize);
    ph.set("N_COMMITTED_COLS", blocks.len());
    ph.list("COL_KAPPA_SRC", blocks.iter().map(|block| source_index(block.source)));
    ph.list("COL_KAPPA_ADJ", blocks.iter().map(|block| block.adj));
    let groups = col_groups(&blocks);
    ph.set("N_COL_GROUPS", groups.len());
    ph.list("COL_GROUP_START", groups.iter().copied().chain([blocks.len()]));
    // The subspace-vanishing values of a level's message columns and their inverses, by the column count: block `n`
    // at n(n+1)/2.
    let by_cols: Vec<F64> = (0..=max_cols)
        .flat_map(|cols| {
            let values = verifier::subspace_roots(cols);
            assert_eq!(values.len(), cols + 1);
            values.into_iter().map(|v| F64(v.0))
        })
        .collect();
    ph.list("VANISH_BY_COLS", by_cols.iter().map(|&v| F192::from(v)));
    ph.list("VANISH_INVS_BY_COLS", by_cols.iter().map(|v| F192::from(v.inv())));
}

/// The deferred claim on the split program, the batch's seed, and the statement's layout.
fn bytecode_placeholders(ph: &mut Placeholders, kbc: usize) {
    use super::split::{KIND_ADDR, KIND_BC, KIND_WORD, SPLIT_LOG, split_terms};
    ph.set("BYTECODE_LOG", kbc);
    let (columns, terms) = split_terms();
    // A fresh claim is the link point's instruction coordinates and the split columns' values there; a carried one,
    // the point (instructions, then columns) and its value.
    let defer_size = kbc + columns.len();
    ph.set("DEFER_SIZE", defer_size);
    ph.set("N_SPLIT", columns.len());
    ph.set("SPLIT_LOG", SPLIT_LOG);
    ph.set("BYTECODE_VARS", kbc + SPLIT_LOG);
    ph.set("N_SPLIT_TERMS", terms.len());
    ph.list("PW_COL", terms.iter().map(|t| t.column));
    ph.list("PW_FRAME", terms.iter().map(|t| usize::from(t.frame)));
    ph.list("PW_KIND", terms.iter().map(|t| t.kind));
    ph.list("PW_ARG", terms.iter().map(|t| t.arg));
    ph.list("PW_COEF", terms.iter().map(|t| from_scalar(t.coef)));
    assert_eq!([KIND_BC, KIND_ADDR, KIND_WORD], [0, 1, 2], "the guest's term kinds");
    // The transcript's first permutation takes the label's hash as its rate, from the zero state
    // (`FiatShamirState::from_label`): the guest runs it.
    let (label_0, label_1) = verifier::Digest(keccak256::hash(RECURSION_AGG_LABEL)).halves();
    ph.set("AGG_LABEL_0", from_scalar(label_0));
    ph.set("AGG_LABEL_1", from_scalar(label_1));
    // A child's words: its statement's two, its fresh claim, and its carried claim's cells.
    let child_words = 2 + defer_size + kbc + SPLIT_LOG + 1;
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
    // leanXMSS: FRAME's lanes 8 and 9 of the message digest's block, the cell no claim carries, and a node's and the
    // leaf's type as lane 3 holds it, its byte 3.
    ph.set("LX_FRAME", lean_xmss_frame_cell());
    // The constant bytes of a claim's cells 4, 5 and 7: FRAME's first and last bytes, the zero leaf index and padding.
    let constants = lean_xmss_claim_constants();
    ph.set("LX_D3_FRAME", constants[4]);
    ph.set("LX_M0_FRAME", constants[5]);
    ph.set("LX_PAD7", constants[7]);
    ph.set("LX_NODE_TYPE", u64::from(lx::ADRS_TREE) << 24);
    ph.set("LX_LEAF_TYPE", u64::from(lx::ADRS_WOTS_PK) << 24);

    // leanSPHINCS: FRAME's cells, and each type as lane 3 holds it, its byte 3.
    let [frame_0, frame_1] = frame_cells(&sp::FRAME);
    ph.set("SP_FRAME_0", frame_0);
    ph.set("SP_FRAME_1", frame_1);
    let constants = lean_sphincs_claim_constants();
    ph.set("SP_D3_FRAME", constants[4]);
    ph.set("SP_PAD7", constants[7]);
    for (name, t) in [
        ("SP_PK_TYPE", sp::ADRS_WOTS_PK),
        ("SP_TREE_TYPE", sp::ADRS_TREE),
        ("SP_FORS_TYPE", sp::ADRS_FORS_TREE),
        ("SP_ROOTS_TYPE", sp::ADRS_FORS_ROOTS),
        ("SP_ENC_TYPE", sp::ADRS_ENCODING),
    ] {
        ph.set(name, u64::from(t) << 24);
    }
}

/// A form term's missing column, and a KECCAK output or input word's claim target: it reaches no stack block.
const NO_POS: usize = 1000;

/// The link's table structure, from `verifier::layout::tables()`, as `verify_link` reads it.
///
/// The non-pointer columns' values arrive in one run, table by table in local column order (`SENT_*`), so every
/// column a form names is a position in that run. Forms are lists of terms `TERM_COEF * a * b`, a missing factor
/// `NO_POS`. A sent column's claim lands on its own stack block, on a slot of q_keccak (`N_COMMITTED_COLS + slot`), or
/// nowhere (an output or input word, `NO_POS`, whose claims the Keccak reduction takes).
fn link_placeholders(ph: &mut Placeholders, kbc: usize) {
    use verifier::layout::{
        GLOBAL_COLUMN_BASES, KECCAK_INW, KECCAK_IX, KECCAK_OUT, KeccakColumn, OP_JUMP, OP_KECCAK, keccak_column,
        qkeccak_slot, tables,
    };
    let tables = tables();
    let blocks = stack_blocks();
    let block_of = |column: usize| blocks.iter().position(|b| b.column == column);

    // The sent run: each table's non-pointer columns.
    let mut sent_pos: Vec<Vec<usize>> = Vec::new();
    let mut sent_target = Vec::new();
    for table in &tables {
        let pointers = table.links.pointers();
        let base = GLOBAL_COLUMN_BASES[table.opcode];
        let mut pos = vec![NO_POS; table.width()];
        for (c, slot) in pos.iter_mut().enumerate().filter(|(c, _)| !pointers.contains(c)) {
            *slot = sent_target.len();
            let column = base + c;
            sent_target.push(match qkeccak_slot(column) {
                _ if keccak_column(column) == Some(KeccakColumn::Virtual) => NO_POS,
                Some(s) => blocks.len() + s,
                None => block_of(column).expect("a sent column is committed"),
            });
        }
        sent_pos.push(pos);
    }
    let n_sent = sent_target.len();

    // Forms over the sent run.
    let (mut form_start, mut coef, mut term_a, mut term_b) = (vec![0], Vec::new(), Vec::new(), Vec::new());
    let mut form = |t: usize, f: &verifier::layout::Form| {
        for (monomial, c) in f.terms() {
            let at = |i: usize| {
                monomial.get(i).map_or(NO_POS, |&local| {
                    let p = sent_pos[t][local];
                    assert_ne!(p, NO_POS, "a form reads a pointer column");
                    p
                })
            };
            assert!(monomial.len() <= 2);
            coef.push(from_scalar(c));
            term_a.push(at(0));
            term_b.push(at(1));
        }
        form_start.push(coef.len());
        form_start.len() - 2
    };
    let pos = |t: usize, local: usize| {
        let p = sent_pos[t][local];
        assert_ne!(p, NO_POS);
        p
    };
    let (mut next0, mut next1, mut pc, mut fp) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    let (mut op_start, mut op_form, mut op_slot) = (Vec::new(), Vec::new(), Vec::new());
    let (mut acc_start, mut acc_addr, mut acc_value, mut acc_gate, mut acc_shift, mut acc_ptr) =
        (Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new());
    // The word reads: the pointer whose word they weigh, their access, and their scale.
    let (mut wr_ptr, mut wr_acc, mut wr_scale) = (Vec::new(), Vec::new(), Vec::new());
    let (mut ptr_start, mut ptr_block) = (Vec::new(), Vec::new());
    for (t, table) in tables.iter().enumerate() {
        assert_eq!(table.opcode, t);
        let links = &table.links;
        let state = links.state();
        let bc = links.bytecode_link();
        assert_eq!(bc.pc, state.pc, "the program is read at the row's pc");
        pc.push(pos(t, state.pc));
        fp.push(pos(t, state.fp));
        next0.push(form(t, &state.next[0]));
        next1.push(form(t, &state.next[1]));
        op_start.push(op_form.len());
        for (slots, operand) in &bc.operands {
            let f = form(t, operand);
            op_form.push(f);
            op_slot.push(slots[0]);
        }
        let pointers = links.pointers();
        ptr_start.push(ptr_block.len());
        acc_start.push(acc_addr.len());
        for access in &links.memory {
            for read in &access.reads {
                if let verifier::layout::Read::Word { pointer, scale } = read {
                    wr_ptr.push(ptr_start[t] + pointers.iter().position(|p| p == pointer).unwrap());
                    wr_acc.push(acc_addr.len());
                    wr_scale.push(form(t, scale));
                }
            }
            acc_addr.push(form(t, &access.address));
            acc_value.push(form(t, &access.value));
            acc_gate.push(access.gate.map_or(NO_POS, |g| pos(t, g)));
            acc_shift.push(access.shift);
            let k = pointers.iter().position(|&p| p == access.pointer).unwrap();
            assert!(k >= 2, "an access reads its own pointer");
            acc_ptr.push(ptr_start[t] + k);
        }
        // A pointer column on a q_keccak slot is `N_COMMITTED_COLS + slot`, as a sent one is.
        for &p in &pointers {
            let column = GLOBAL_COLUMN_BASES[t] + p;
            ptr_block.push(match qkeccak_slot(column) {
                Some(s) => blocks.len() + s,
                None => block_of(column).expect("a pointer column has a block or a slot"),
            });
        }
        assert_eq!(table.n_constraints() > 0, t == OP_JUMP, "only JUMP has identities");
    }
    op_start.push(op_form.len());
    acc_start.push(acc_addr.len());
    ptr_start.push(ptr_block.len());
    let n_pointers = ptr_block.len();
    // The guest weighs a table's pointer columns with one row, at the table's height: each is a block of the table's
    // height, or a q_keccak slot of KECCAK's.
    for (t, w) in ptr_start.windows(2).enumerate() {
        assert!(
            ptr_block[w[0]..w[1]].iter().all(|&b| match blocks.get(b) {
                Some(block) => block.source == verifier::layout::SizeSource::Table(t) && block.adj == 0,
                None => t == OP_KECCAK,
            }),
            "a table's pointer columns share its height"
        );
    }
    let max_shift = tables.iter().map(|t| t.links.max_shift()).max().unwrap();

    // The columns of JUMP's identities, (b + v_cond w, v_cond (b + 1), pc' + b v_pc + (b + 1) g pc,
    // fp' + b v_fp + (b + 1) fp), the successor being the state link's (`guest_jump_identities_match_native`).
    let jump = &tables[OP_JUMP];
    let named = |name: &str| jump.columns.iter().position(|c| c == name).unwrap();
    let [cond, inv, flag, dest, frame] = ["v_cond", "w", "b", "v_pc", "v_fp"].map(named);

    // Pointer chunks by width: the guest's `match` reads row `w`. Its eq tables sit at chunk 0's stride, the widest
    // chunk's from the program's width on, and a shift stays in chunk 0.
    const CHUNK_CAP: usize = 9;
    let (mut d, mut widths, mut idx, mut word) = (vec![0], vec![0; CHUNK_CAP], vec![0; CHUNK_CAP], vec![0; CHUNK_CAP]);
    assert!(max_shift < 1 << verifier::WINDOW_BITS);
    for width in 1..=verifier::MAX_POINTER_WIDTH {
        let chunks = verifier::Chunks::new(width).unwrap();
        let ws = &chunks.widths;
        assert!(ws.len() <= CHUNK_CAP);
        assert!(width < kbc || ws.iter().all(|&w| w <= ws[0]));
        d.push(ws.len());
        let (mut at_idx, mut at_word) = (0usize, 0usize);
        for i in 0..CHUNK_CAP {
            let w = ws.get(i).copied().unwrap_or(0);
            widths.push(w);
            idx.push(at_idx);
            word.push(at_word);
            at_idx += w;
            at_word += if i < ws.len() { 1 << w } else { 0 };
        }
    }
    // The guest's rounds take d >= 2 chunks a pointer (`link_row_side`), and its widths are those from the program's.
    assert!(
        (16..=verifier::MAX_POINTER_WIDTH).contains(&kbc),
        "a program of 2^16 to 2^24 instructions"
    );
    let q_vars = n_pointers.next_power_of_two().trailing_zeros() as usize;

    ph.set("LINK_N_SENT", n_sent);
    ph.set("LINK_NO_POS", NO_POS);
    // The output words then the input words, consecutive in the sent run: what `keccak_claims` reads.
    let words = &sent_pos[OP_KECCAK][KECCAK_OUT..KECCAK_IX];
    assert!(words.windows(2).all(|w| w[1] == w[0] + 1) && KECCAK_INW > KECCAK_OUT);
    ph.set("SENT_OUT_WORDS", words[0]);
    // The stacked opening batches the ring claim, the memory term, the sent columns that land, the public input's
    // three and the OOD sample, the count the native verifier caps.
    let stacked = 1 + 1 + sent_target.iter().filter(|&&t| t != NO_POS).count() + 3 + 1;
    assert!(stacked <= verifier::MAX_STACKED_CLAIMS, "too many stacked claims");
    ph.list("SENT_TARGET", sent_target);
    ph.list("FORM_START", form_start);
    ph.list("TERM_COEF", coef);
    ph.list("TERM_A", term_a);
    ph.list("TERM_B", term_b);
    ph.list("STATE_PC", pc);
    ph.list("STATE_FP", fp);
    ph.list("STATE_NEXT0", next0);
    ph.list("STATE_NEXT1", next1);
    ph.list("BC_OP_START", op_start);
    ph.list("BC_OP_FORM", op_form);
    ph.list("BC_OP_SLOT", op_slot);
    ph.list("ACC_START", acc_start);
    ph.list("ACC_ADDR", acc_addr);
    ph.list("ACC_VALUE", acc_value);
    ph.set("N_WORD_READS", wr_ptr.len());
    ph.list("WR_PTR", wr_ptr);
    ph.list("WR_ACC", wr_acc);
    ph.list("WR_SCALE", wr_scale);
    ph.list("ACC_GATE", acc_gate);
    ph.list("ACC_SHIFT", acc_shift);
    ph.set("N_ACCESSES", acc_ptr.len());
    ph.list("ACC_PTR", acc_ptr);
    ph.list("PTR_START", ptr_start);
    ph.list("PTR_BLOCK", ptr_block);
    ph.set("N_POINTERS", n_pointers);
    ph.set("LINK_Q_VARS", q_vars);
    ph.set("LINK_MAX_SHIFT", max_shift);
    ph.list("JUMP_IDS", [cond, inv, flag, dest, frame].map(|c| sent_pos[OP_JUMP][c]));
    ph.set("MAX_PTR_WIDTH", verifier::MAX_POINTER_WIDTH);
    ph.set("CHUNK_CAP", CHUNK_CAP);
    ph.list("CHUNK_D", d.clone());
    ph.list("CHUNK_WIDTH", widths);
    ph.list("CHUNK_IDX", idx);
    ph.list("CHUNK_WORD", word);
    assert!(d[kbc] >= 2, "the rounds take d >= 2 chunks a pointer");
    ph.set("LINK_D_MIN", d[kbc]);
    // 1 + g^(2^i).
    let g_squarings = std::iter::successors(Some(F192::from(F64::G)), |g| Some(*g * *g));
    ph.list("INDEX_MLE_FACTORS", g_squarings.take(34).map(|g| F192::ONE + g));
}

//! The public structure of a run, which the verifier rebuilds from the program and the announced sizes: the bus blocks
//! and the stack's placements, over the verifier's column numbering, and the prover's witness (`build`).

use super::*;
pub use crate::witness::StackShape;
use verifier::Placement;
use verifier::layout::{
    GLOBAL_COLUMN_BASES, KeccakLane, N_COLUMNS, OP_KECCAK, TABLE_WIDTHS, col_kappas, keccak_value, placements_of,
    table_log_heights,
};

// The program is public: it rides the bytecode blocks as `Coord::Public`, and only its execution counts are committed.
/// The Keccak reduction's committed states `q_keccak`, `2^(SLOT_LOG + τ)` words for `2^τ` steps: the one copy of the
/// `KECCAK` input lanes, whose columns are virtual ([`keccak_value`]).
pub use verifier::layout::QKECCAK;

// `q_keccak`'s slots as the verifier counts them: the committed states', then a spare one per riding column.
const _: () = {
    use verifier::layout::{QKECCAK_SLOTS, QKECCAK_SPARE};
    assert!(crate::keccak::SLOTS == QKECCAK_SLOTS && 1 << crate::keccak::SLOT_LOG == QKECCAK_SLOTS + QKECCAK_SPARE);
};

/// Offset a table's local flush coordinates to global column indices.
fn offset_coords(base: usize, coords: Vec<Coord>) -> Vec<Coord> {
    coords.into_iter().map(|c| offset_coord(base, c)).collect()
}

fn offset_coord(base: usize, c: Coord) -> Coord {
    match c {
        Coord::Col(i) => Coord::Col(base + i),
        Coord::GCol(i, k) => Coord::GCol(base + i, k),
        Coord::Prod(i, j, k) => Coord::Prod(base + i, base + j, k),
        Coord::Sum(cs) => Coord::Sum(offset_coords(base, cs)),
        other => other,
    }
}

/// The public proof structure: everything the verifier reconstructs from the program and the announced sizes, with no
/// witness values. The flush blocks reference columns by index ([`crate::leaf::Coord`]).
pub struct Layout {
    pub push: Vec<Block>,
    pub pull: Vec<Block>,
    /// Count channel: read-count columns whose product must be nonzero (§sec:memchan).
    pub count: Vec<Block>,
    /// Each column's placement in the stacked witness, `None` for a virtual column; from the
    /// columns' log-sizes alone, so reconstructable by the verifier.
    pub placements: Vec<Option<Placement>>,
    /// The stacked witness's shape: its announced `2^mu` size, plus how many lane
    /// blocks of it the prover actually commits (see [`StackShape`]).
    pub shape: StackShape,
    pub taus: [usize; tables::N_TABLES],
    /// Rows per table the program executed, at most `2^taus[t]`: the rest are padding
    /// rows (§sec:e2e-pad).
    pub rows: [usize; tables::N_TABLES],
}

impl Layout {
    /// Words of the committed columns, before the stack's pad to a power of two.
    pub(crate) fn committed_size(&self) -> usize {
        self.placements.iter().flatten().map(|p| 1usize << p.variables).sum()
    }

    /// Where the committed column `col` sits in the stack: its first word and its log size.
    pub(crate) fn window(&self, col: usize) -> (usize, usize) {
        let p = self.placements[col].expect("the stack holds the column");
        (p.index as usize, p.variables)
    }
}

/// The prover's witness: the stacked multilinear `q`, which holds every committed
/// column at its placed offset, plus the public [`Layout`] (and the sizes needed to
/// announce it).
pub(crate) struct Witness {
    pub(crate) q: Vec<F64>,
    /// The KECCAK output lanes' values as `(global column index, values)`. They carry
    /// data for the bus but are not committed, so they are not in `q`.
    pub(crate) virt: Vec<(usize, Vec<F64>)>,
    pub(crate) layout: Layout,
    /// What the Keccak reduction needs beside `q`, which holds the states it rebuilds its witness from.
    pub(crate) keccak_reduction: crate::keccak::Reduction,
}

impl Witness {
    /// One read-only view per column, in global column order: the window into the
    /// stack for a committed column or a KECCAK input lane (its slot of `q_keccak`),
    /// the private buffer for an output lane.
    pub(crate) fn columns(&self) -> Vec<&[F64]> {
        let (q_keccak, _) = self.layout.window(QKECCAK);
        let steps = 1 << self.layout.taus[OP_KECCAK];
        let mut cols: Vec<&[F64]> = self
            .layout
            .placements
            .iter()
            .enumerate()
            .map(|(i, p)| match (keccak_value(i), p) {
                (Some(KeccakLane::Slot(slot)), _) => &self.q[q_keccak + slot * steps..][..steps],
                (_, None) => &[][..],
                (_, Some(p)) => &self.q[p.index as usize..][..1 << p.variables],
            })
            .collect();
        for (i, buf) in &self.virt {
            cols[*i] = buf;
        }
        cols
    }
}

/// The public [`Layout`] of a run of a `2^log_bytecode`-instruction program with `2^log_mem` cells of memory and `rows`
/// rows in each table. The flush blocks reference columns only by index and the program only through its public
/// columns ([`Coord::Public`]), so this needs no committed witness: prover and verifier reconstruct the same structure.
pub fn layout_of(log_bytecode: usize, log_mem: usize, rows: [usize; tables::N_TABLES]) -> Layout {
    let heights = table_log_heights(&rows.map(|rows| rows as u64));
    let taus = std::array::from_fn(|t| heights[t]);
    debug_assert_eq!(
        taus[OP_KECCAK],
        crate::keccak::n_steps_log(rows[OP_KECCAK]),
        "the KECCAK table is the Keccak reduction's batch"
    );
    let bytecode_size = 1 << log_bytecode;

    // Derived boundary: the run starts at (pc,fp) = (0,0) and, by convention, the
    // final pc is the bytecode's last cell g^{B-1} (the compiler emits a halt jump
    // there), with fp returned to 0. All public, no trace needed.
    let final_pc = (bytecode_size - 1) as u32;

    let one = F64::ONE;

    // ---- bus blocks ----
    use Coord::{Col, Const, Index, Public};

    let mut push: Vec<Block> = Vec::new();
    let mut pull: Vec<Block> = Vec::new();

    // Shared blocks (cross-instruction infra, not owned by any single table).
    // boundary state.
    push.push(Block::full(0, vec![Const(SEP_STATE), Const(one), Const(one)]));
    pull.push(Block::full(
        0,
        vec![Const(SEP_STATE), Const(g_pow(final_pc as usize)), Const(one)],
    ));
    // memory seed + finalize (every address real, no padding). The value is the
    // full two-limb 128-bit word.
    push.push(Block::full(
        log_mem,
        vec![Const(SEP_MEM), Index, Const(one), Col(MEMORY_0), Col(MEMORY_1)],
    ));
    pull.push(Block::full(
        log_mem,
        vec![
            Const(SEP_MEM),
            Index,
            Col(MEMORY_FINAL_COUNTERS),
            Col(MEMORY_0),
            Col(MEMORY_1),
        ],
    ));
    // bytecode seed + finalize (program columns are public; padding entries
    // self-cancel at count 1, so the whole 2^log_bytecode is "real").
    let bytecode_block = |count: Coord| {
        // Each later slot is the stacked bytecode's column of that slot.
        let mut coords = vec![Const(SEP_BYTECODE), Index, count];
        coords.extend((coords.len()..1 << verifier::layout::BUS_BITS).map(Public));
        Block::full(log_bytecode, coords)
    };
    push.push(bytecode_block(Const(one)));
    pull.push(bytecode_block(Col(BYTECODE_FINAL_COUNTERS)));

    // Per-table blocks: each table declares its flushes and read-count columns in
    // local indices; offset them to the table's global columns.
    let mut count_blocks: Vec<Block> = Vec::new();
    for (t, table) in tables::tables().iter().enumerate() {
        let base = GLOBAL_COLUMN_BASES[t];
        let padding = table.padding();
        let table_block = |coords: Vec<Coord>| Block {
            kappa: taus[t],
            rows: rows[t],
            padding: coords.iter().map(|c| crate::leaf::coord_at(c, &padding)).collect(),
            coords: offset_coords(base, coords),
            owner: Some(t),
        };
        let mut fb = FlushBuilder::new();
        table.flushes(&mut fb);
        push.extend(fb.push.into_iter().map(table_block));
        pull.extend(fb.pull.into_iter().map(table_block));
        count_blocks.extend(table.count_columns().map(|c| table_block(vec![Col(c)])));
    }

    let (placements, mu) = placements_of(&col_kappas(log_mem, log_bytecode, &taus));
    let shape = witness::StackShape::new(mu, &placements);
    Layout {
        push,
        pull,
        count: count_blocks,
        placements,
        shape,
        taus,
        rows,
    }
}

/// The witness of a run: every committed column written straight into its window of the stack, at the heights the
/// layout `l` fixes.
pub(crate) fn build(program: &Program, exec: &Execution, l: Layout) -> Witness {
    let (tr, cells) = (&exec.trace, exec.mem.len());
    // Every pc, frame base, access count and frame offset a fill writes is a `g`-power below this.
    let gpow = primitives::field::g_powers(exec.mem_used.max(program.prog.len()).max(tr.counts));

    let mut q = parallel::filled(l.shape.committed_len(), F64::ZERO);
    let mut windows = witness::split_stack(&mut q, &l.placements);
    // An output lane is in neither the stack nor `q_keccak`, but the bus reads it: it has a buffer of its own.
    let steps = 1 << l.taus[OP_KECCAK];
    let mut virt: Vec<(usize, Vec<F64>)> = (0..N_COLUMNS)
        .filter(|&i| matches!(keccak_value(i), Some(KeccakLane::Output(_))))
        .map(|i| (i, vec![F64::ZERO; steps]))
        .collect();
    for (i, buf) in virt.iter_mut() {
        windows[*i] = buf;
    }
    // `q_keccak`'s window is the committed states, then a spare slot per KECCAK column riding there.
    let (states, spare) = std::mem::take(&mut windows[QKECCAK]).split_at_mut(crate::keccak::SLOTS * steps);
    windows[QKECCAK] = states;
    for (k, window) in spare.chunks_exact_mut(steps).enumerate() {
        windows[GLOBAL_COLUMN_BASES[OP_KECCAK] + verifier::layout::spare_local(k)] = window;
    }

    crate::stage!("Fill columns", || {
        for (t, table) in tables::tables().iter().enumerate() {
            let (base, n) = (GLOBAL_COLUMN_BASES[t], TABLE_WIDTHS[t]);
            let ctx = FillCtx::new(tr, &exec.mem, &gpow, &program.prog, 1 << l.taus[t], table.padding());
            table.fill(&ctx, &mut windows[base..base + n]);
        }
        // The shared columns, from one pass over the image: each cell's two limbs and final count `g^{A[i]}`, then each
        // pc's final count.
        const _: () = assert!(NUM_GLOBAL_COLUMNS == 5, "a new shared column needs a fill here");
        const CHUNK: usize = 1 << 12;
        let [lo, hi, count] = windows
            .get_disjoint_mut([MEMORY_0, MEMORY_1, MEMORY_FINAL_COUNTERS])
            .unwrap();
        assert!(
            [&lo, &hi, &count].iter().all(|w| w.len() == cells),
            "a memory column spans the image"
        );
        parallel::map_reduce_chunks_mut(
            [&mut **lo, &mut **hi, &mut **count],
            [CHUNK; 3],
            || (),
            |_, task, [lo, hi, count]| {
                for (j, ((lo, hi), count)) in lo.iter_mut().zip(hi.iter_mut()).zip(count.iter_mut()).enumerate() {
                    let cell = exec.mem.cell(task * CHUNK + j);
                    (*lo, *hi, *count) = (F64(cell.word.c0), F64(cell.word.c1), gpow[cell.count as usize]);
                }
            },
            |_, _| (),
        );
        parallel::fill(windows[BYTECODE_FINAL_COUNTERS], |i| {
            gpow[tr.bytecode_count[i] as usize]
        });
    });
    // The committed Keccak states, step `j` the `j`-th KECCAK row, its input read back from the final memory
    // image, which is write-once.
    let keccak_reduction = crate::stage!("Build q_keccak", || {
        let inputs = parallel::map_collect(tr.keccak.len(), |i| {
            let row = &tr.keccak[i];
            let op = tables::KeccakOp::of(&program.prog[row.pc as usize]);
            crate::keccak::state_of_cells(op.in_odd, |c| exec.mem.word(op.cell(row.fp, c) as usize))
        });
        crate::keccak::place(&inputs, windows[QKECCAK])
    });
    drop(windows);
    Witness {
        q,
        virt,
        layout: l,
        keccak_reduction,
    }
}

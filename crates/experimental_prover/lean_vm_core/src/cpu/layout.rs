//! The public bus layout: the flush/count blocks the verifier reconstructs from the program + announced
//! sizes and public input. Plus the prover-side witness build.

use super::*;
pub use crate::witness::StackShape;
use std::mem::MaybeUninit;
use verifier::Placement;
use verifier::layout::{
    GLOBAL_COLUMN_BASES, KeccakColumn, MEMORY_COLUMNS, MemoryPiece, OP_KECCAK, jagged_placements, keccak_column,
    spare_local, table_log_heights,
};

// The program is public: it rides the bytecode blocks as `Coord::Public`, and only its execution counts are committed.
/// The Keccak reduction's committed states `q_keccak`, `2^(SLOT_LOG + τ)` words for `2^τ` steps: the one copy of the
/// `KECCAK` input lanes, whose columns are virtual ([`keccak_column`]).
pub use verifier::layout::QKECCAK;

/// Offset a table's local flush coordinates to global column indices.
fn offset_coords(base: usize, coords: Vec<Coord>) -> Vec<Coord> {
    coords.into_iter().map(|c| offset_coord(base, c)).collect()
}

fn offset_coord(base: usize, c: Coord) -> Coord {
    match c {
        Coord::Col(i) => Coord::Col(base + i),
        Coord::Scaled(i, k) => Coord::Scaled(base + i, k),
        Coord::Prod(i, j, k) => Coord::Prod(base + i, base + j, k),
        Coord::Sum(cs) => Coord::Sum(offset_coords(base, cs)),
        other => other,
    }
}

/// The public proof structure: everything the verifier reconstructs from the
/// program, the announced sizes, and the public input, with no witness values. The
/// flush blocks reference columns by INDEX (see [`crate::leaf::Coord`]), so they
/// are pure public structure.
pub struct Layout {
    pub push: Vec<Block>,
    pub pull: Vec<Block>,
    /// Count channel: read-count columns whose product must be nonzero (§sec:memchan).
    pub count: Vec<Block>,
    /// Each column's placement in the stacked witness, `None` for a column with no block of its own
    /// ([`keccak_column`]) and for a memory column; from the columns' log sizes alone, so reconstructable by the
    /// verifier.
    pub placements: Vec<Option<Placement>>,
    /// The memory's cells and its log size rounded up, and where the memory columns' pieces sit.
    pub memory_cells: usize,
    pub log_mem: usize,
    pub memory: Vec<MemoryPiece>,
    /// A table column stacked as runs of its rows (`verifier::layout::dyadic_runs`): each run's first row and block.
    pub runs: Vec<Option<Vec<(u64, Placement)>>>,
    /// Where a column stacked as runs lies whole, padding included, in `Witness::arena`: its first word. Its runs are
    /// copied into the stack once it is filled.
    pub arena: Vec<Option<usize>>,
    pub arena_len: usize,
    /// The stacked witness's shape: its announced `2^mu` size, plus how many lane
    /// blocks of it the prover actually commits (see [`StackShape`]).
    pub shape: StackShape,
    /// Public input: the first two memory cells `m[0], m[1]` (each a 128-bit
    /// word, its top limb zero), bound to the committed memory at verification (§sec:e2e-pi).
    pub pi: [F192; 2],
    pub taus: [usize; tables::N_TABLES],
    /// Rows per table the program executed, at most `2^taus[t]`: the rest are padding
    /// rows (§sec:e2e-pad).
    pub rows: [usize; tables::N_TABLES],
}

/// The prover's witness: the stacked multilinear `q`, which holds every committed
/// column at its placed offset, plus the public [`Layout`] (and the sizes needed to
/// announce it).
pub(crate) struct Witness {
    pub(crate) q: Vec<F64>,
    /// The table columns stacked as runs, whole: what the bus and the table sumcheck read.
    pub(crate) arena: Vec<F64>,
    /// The KECCAK table's virtual columns, which the bus reads but nothing commits: the output words, then the input
    /// words.
    pub(crate) virt: (Vec<Vec<F64>>, Vec<Vec<F64>>),
    pub(crate) layout: Layout,
    /// What the Keccak reduction needs beside `q`, which holds the states it rebuilds its witness from.
    pub(crate) keccak_reduction: crate::keccak::Reduction,
}

impl Witness {
    /// One read-only view per column, in global column order: the window into the
    /// stack for a committed column or a KECCAK input lane (its slot of `q_keccak`),
    /// the private buffer for a virtual column.
    pub(crate) fn columns(&self) -> Vec<&[F64]> {
        let (q_keccak, _) = self.layout.window(QKECCAK);
        let steps = 1 << self.layout.taus[OP_KECCAK];
        let mut cols: Vec<&[F64]> = self
            .layout
            .placements
            .iter()
            .enumerate()
            .map(|(i, p)| match (keccak_column(i), p, self.layout.arena[i]) {
                (Some(KeccakColumn::Slot(slot)), ..) => &self.q[q_keccak + slot * steps..][..steps],
                (_, Some(p), _) => &self.q[p.index as usize..][..1 << p.variables],
                (_, None, Some(at)) => &self.arena[at..][..1 << self.layout.taus[table_of(i)]],
                (_, None, None) => &[][..],
            })
            .collect();
        use tables::keccakt::{V_INW, V_OUT};
        let base = GLOBAL_COLUMN_BASES[OP_KECCAK];
        let (words, inputs) = &self.virt;
        for (w, word) in words.iter().enumerate() {
            cols[base + V_OUT + w] = word;
        }
        for (v, word) in inputs.iter().enumerate() {
            cols[base + V_INW + v] = word;
        }
        cols
    }

    /// The memory columns' pieces, read in place in the stack.
    pub(crate) fn memory(&self) -> leaf::Pieces<'_> {
        let l = &self.layout;
        leaf::Pieces {
            columns: (0..MEMORY_COLUMNS).collect(),
            pieces: l
                .memory
                .iter()
                .map(|piece| (piece.first as usize, piece.variables))
                .collect(),
            words: (0..MEMORY_COLUMNS)
                .map(|column| {
                    (l.memory.iter())
                        .map(|piece| &self.q[piece.index[column] as usize..][..1 << piece.variables])
                        .collect()
                })
                .collect(),
        }
    }

    /// Committed data before the zero-pad to `2^m`: the real witness size.
    pub(crate) fn committed_size(&self) -> usize {
        self.layout
            .placements
            .iter()
            .flatten()
            .map(|p| 1usize << p.variables)
            .sum::<usize>()
            + MEMORY_COLUMNS * self.layout.memory_cells
            + (self.layout.runs.iter().flatten().flatten())
                .map(|(_, p)| 1usize << p.variables)
                .sum::<usize>()
    }
}

/// The table a table column belongs to.
fn table_of(column: usize) -> usize {
    (0..tables::N_TABLES)
        .rev()
        .find(|&t| column >= GLOBAL_COLUMN_BASES[t])
        .expect("a table column")
}

impl Layout {
    /// Where the stacked column `col` sits: its first word and its log size.
    pub(crate) fn window(&self, col: usize) -> (usize, usize) {
        let p = self.placements[col].expect("the stack holds the column");
        (p.index as usize, p.variables)
    }
}

/// Build the public [`Layout`] of a run of a `2^log_bytecode`-instruction program with `memory_cells` cells of memory,
/// `rows` rows in each table and the public input `pi`. The flush blocks reference columns only by INDEX and the
/// program only through its public columns ([`Coord::Public`]), so this needs no committed witness: both prover and
/// verifier reconstruct exactly the same structure.
pub(crate) fn layout_of(
    log_bytecode: usize,
    memory_cells: usize,
    rows: [usize; tables::N_TABLES],
    pi: [F192; 2],
) -> Layout {
    let log_mem = memory_cells.next_power_of_two().ilog2() as usize;
    let heights = table_log_heights(&rows.map(|rows| rows as u64));
    let taus: [usize; tables::N_TABLES] = std::array::from_fn(|t| heights[t]);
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
    // memory seed + finalize, of the first `memory_cells` cells, the rows past them padding. The value is the
    // full three-limb 192-bit word.
    let memory_block = |coords| Block {
        kappa: log_mem,
        rows: memory_cells,
        coords,
    };
    push.push(memory_block(vec![
        Const(SEP_MEM),
        Index,
        Const(one),
        Col(MEMORY_0),
        Col(MEMORY_1),
        Col(MEMORY_2),
    ]));
    pull.push(memory_block(vec![
        Const(SEP_MEM),
        Index,
        Col(MEMORY_FINAL_COUNTERS),
        Col(MEMORY_0),
        Col(MEMORY_1),
        Col(MEMORY_2),
    ]));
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

    // Per-table blocks: the verifier's flushes and each table's read-count columns, in local indices, offset to the
    // table's global columns.
    let mut count_blocks: Vec<Block> = Vec::new();
    for (t, (table, [table_push, table_pull])) in tables::tables().iter().zip(tables::flushes()).enumerate() {
        let base = GLOBAL_COLUMN_BASES[t];
        let table_block = |coords: Vec<Coord>| Block {
            kappa: taus[t],
            rows: rows[t],
            coords: offset_coords(base, coords),
        };
        push.extend(table_push.into_iter().map(table_block));
        pull.extend(table_pull.into_iter().map(table_block));
        count_blocks.extend(table.count_columns().iter().map(|&c| table_block(vec![Col(c)])));
    }

    let (placements, memory, runs, mu, n_lanes) =
        jagged_placements(memory_cells as u64, log_bytecode, &rows.map(|rows| rows as u64));
    let shape = StackShape { mu, n_lanes };
    let mut arena_len = 0;
    let arena = (runs.iter().enumerate())
        .map(|(column, runs)| {
            runs.as_ref().map(|_| {
                let at = arena_len;
                arena_len += 1 << taus[table_of(column)];
                at
            })
        })
        .collect();
    Layout {
        push,
        pull,
        count: count_blocks,
        placements,
        memory_cells,
        log_mem,
        memory,
        runs,
        arena,
        arena_len,
        shape,
        pi,
        taus,
        rows,
    }
}

/// `keccak_blocks` is what [`crate::keccak::while_executing`] built behind `exec`'s run.
pub(crate) fn build(program: &Program, exec: &Execution, l: Layout, keccak_blocks: crate::keccak::Blocks) -> Witness {
    // The trace was emitted in the same walk as the memory image (no re-walk).
    let tr = &exec.trace;
    let cells = l.memory_cells;
    assert!(
        exec.mem_used <= cells && cells <= exec.mem.len(),
        "the memory covers the cells the run used"
    );
    let bytecode_size = program.prog.len();

    // g^0..g^{span-1}, so a pc/frame/offset/count fill is a lookup: a frame base or a frame
    // offset is below the cells the run used (a DEREF's `o2` need not be, `FillCtx::g_at`).
    let steps = 1 << l.taus[OP_KECCAK];
    let span = exec.mem_used.max(bytecode_size).max(tr.counts);
    let gpow = primitives::field::g_powers(span);

    // `l`, the public layout (flush/count blocks, placements, boundary, taus), is a pure
    // function of the program, the announced sizes and the public input, so the prover
    // and the verifier share it; it fixes each table's height `2^tau`, which lets every
    // column be allocated at its final length in one pass.

    // The stacked witness is written exactly ONCE: allocate it, carve one window
    // per committed column, and have every fill write its column straight into
    // place. Copying columns in afterwards would move the whole witness a second
    // time for no gain: nothing folds the K-columns
    // in place, so the stack can be their only home.
    //
    // `split_stack` zeroes the pad tail and hands out windows tiling the rest;
    // `fill_table` checks that each table wrote every window it was given, and the
    // shared columns below write theirs.
    let mut q = witness::alloc_stack(l.shape);
    // An output or input word is neither in the stack nor in `q_keccak`, so its values
    // need storage of their own: it carries data for the bus. Every other column
    // `q_keccak` carries is filled through the slot window handed out below.
    let mut words: Vec<Vec<MaybeUninit<F64>>> = (0..verifier::keccak::OUTPUT_WORDS)
        .map(|_| primitives::uninit_vec::<F64>(steps))
        .collect();
    let mut inputs: Vec<Vec<MaybeUninit<F64>>> = (0..verifier::keccak::INPUT_WORDS)
        .map(|_| primitives::uninit_vec::<F64>(steps))
        .collect();
    // The memory columns' pieces get windows past the columns', piece `p` of column `c` at `N_COLUMNS + p * 4 + c`.
    let piece_placements = l
        .memory
        .iter()
        .flat_map(|piece| (0..MEMORY_COLUMNS).map(|c| Some(piece.placement(c))));
    // The table columns' runs get windows past the pieces', in column order, filled from the arena below.
    let runs: Vec<(usize, u64, Placement)> = (l.runs.iter().enumerate())
        .flat_map(|(column, runs)| runs.iter().flatten().map(move |&(first, p)| (column, first, p)))
        .collect();
    let run_placements = runs.iter().map(|&(.., p)| Some(p));
    let placements: Vec<Option<Placement>> = (l
        .placements
        .iter()
        .copied()
        .chain(piece_placements)
        .chain(run_placements))
    .collect();
    let mut stack_windows = witness::split_stack(&mut q, &placements);
    let run_windows = stack_windows.split_off(N_COLUMNS + l.memory.len() * MEMORY_COLUMNS);
    // A table column stacked as runs is filled whole into the arena.
    let mut arena = primitives::uninit_vec::<F64>(l.arena_len);
    let mut windows = stack_windows;
    {
        let mut rest = &mut arena[..];
        for (column, at) in l.arena.iter().enumerate() {
            if at.is_some() {
                let (window, tail) = rest.split_at_mut(1 << l.taus[table_of(column)]);
                windows[column] = window;
                rest = tail;
            }
        }
    }
    for (w, word) in words.iter_mut().enumerate() {
        windows[GLOBAL_COLUMN_BASES[OP_KECCAK] + tables::keccakt::V_OUT + w] = &mut word[..];
    }
    for (v, word) in inputs.iter_mut().enumerate() {
        windows[GLOBAL_COLUMN_BASES[OP_KECCAK] + tables::keccakt::V_INW + v] = &mut word[..];
    }
    // q_keccak's window is the committed states and then the spare slots, a slot per
    // KECCAK column riding them: hand each its slot, so its fill writes it where it
    // lives and the stack never holds it twice.
    let (states, spare) = std::mem::take(&mut windows[QKECCAK]).split_at_mut(crate::keccak::SLOTS * steps);
    for (k, window) in spare.chunks_exact_mut(steps).enumerate() {
        windows[GLOBAL_COLUMN_BASES[OP_KECCAK] + spare_local(k)] = window;
    }
    // The committed states q_keccak, ALWAYS in this same stack: built from the executed KECCAK rows in the table's
    // order, first, since the KECCAK table's fill reads its input lanes there.
    let keccak_reduction = crate::stage!("Build q_keccak", || { keccak_blocks.place(tr.keccak.len(), states) });
    // SAFETY: `place` wrote every word of the states' window.
    let keccak_inputs: &[F64] = unsafe { states.assume_init_ref() };

    // Each table fills its own columns from the trace (local indices, offset
    // into its global block).
    crate::stage!("Fill columns", || {
        for (t, table) in tables::tables().iter().enumerate() {
            let (base, n) = (GLOBAL_COLUMN_BASES[t], table.n_committed_columns());
            let ctx = FillCtx::new(
                tr,
                &exec.mem,
                &gpow,
                &program.prog,
                keccak_inputs,
                1 << l.taus[t],
                table.padding(),
            );
            tables::fill_table(*table, &ctx, &mut windows[base..base + n]);
        }
        // Shared columns. The 192-bit memory image splits into three K-limbs.
        // These five plus `QKECCAK` below are every shared column, and each has to
        // be written: the stack is uninitialized, so one left out would be read
        // as indeterminate bytes rather than caught by a length mismatch.
        const _: () = assert!(NUM_GLOBAL_COLUMNS == 6, "a new shared column needs a fill here");
        // One pass over the image fills all four of its columns, streamed out a
        // cache line of each at a time: nothing reads them before the commitment.
        const LINE: usize = 8;
        const BLOCK: usize = 1 << 10;
        let page_log = Memory::page_log();
        // Each piece's first cell and its window in each memory column.
        let pieces: Vec<(usize, [parallel::SendPtr<F64>; MEMORY_COLUMNS])> = (l.memory.iter().enumerate())
            .map(|(p, piece)| {
                let image = std::array::from_fn(|c| {
                    let window = &mut windows[N_COLUMNS + p * MEMORY_COLUMNS + c];
                    assert_eq!(window.len(), 1 << piece.variables, "a piece spans its cells");
                    parallel::SendPtr(window.as_mut_ptr().cast::<F64>())
                });
                (piece.first as usize, image)
            })
            .collect();
        assert!(
            pieces.len() == 1 || l.memory.iter().all(|piece| piece.variables >= BLOCK.ilog2() as usize),
            "a block of cells lies in one piece"
        );
        // The windows of the piece holding cell `at`, from that cell on.
        let image_at = |at: usize| {
            let (first, image) = &pieces[pieces.partition_point(|(first, _)| *first <= at) - 1];
            // SAFETY: `at` is a cell of the piece starting at `first`.
            image.map(|column| parallel::SendPtr(unsafe { column.add(at - first) }))
        };
        // Cell `i`'s three limbs and its count, which ended at g^{A[i]}.
        let values = |page: Option<&[Cell]>, i: usize| {
            let cell = page.map_or(&Cell::UNWRITTEN, |p| &p[i & ((1 << page_log) - 1)]);
            let [c0, c1, c2] = cell.word.to_limbs().map(F64);
            [c0, c1, c2, gpow[cell.count as usize]]
        };
        if cells < BLOCK {
            // A memory smaller than a block, cell by cell, in one piece.
            let image = image_at(0);
            let page = exec.mem.page(0);
            for i in 0..cells {
                for (column, value) in image.iter().zip(values(page, i)) {
                    // SAFETY: `i` is below `cells`, every column's length.
                    unsafe { column.add(i).write(value) };
                }
            }
        } else {
            parallel::for_each_chunk(cells / BLOCK, |first, end| {
                // SAFETY: the region drops at the end of this scope, before anything else accesses what it copies.
                let stream = unsafe { primitives::stream::Stream::new() };
                for b in first..end {
                    let at = b * BLOCK;
                    let image = image_at(at);
                    let page = exec.mem.page(at >> page_log);
                    for line in (at..at + BLOCK).step_by(LINE) {
                        let mut buf = [[F64::ZERO; LINE]; 4];
                        for j in 0..LINE {
                            for (column, value) in buf.iter_mut().zip(values(page, line + j)) {
                                column[j] = value;
                            }
                        }
                        for (column, values) in image.iter().zip(&buf) {
                            // SAFETY: block `b` owns cells `b·BLOCK..(b+1)·BLOCK` of every
                            // column, in bounds as `cells` is a whole number of blocks, all in one piece.
                            unsafe { stream.copy_uninit(column.add(line - at), values) };
                        }
                    }
                }
            });
        }
        parallel::fill(windows[BYTECODE_FINAL_COUNTERS], |i| {
            MaybeUninit::new(gpow[tr.bytecode_count[i] as usize])
        }); // … at g^{A[pc]}
    });

    // (`execute` already asserts the run halts at the sentinel (pc, fp) =
    // (g^{B-1}, 0), exactly the boundary the public layout derives.)
    drop(windows); // release the borrow of `q`, of the arena and of the virtual columns' buffers
    // SAFETY: every arena window was a table column's window, which its fill wrote whole (`fill_table` checks).
    let arena = unsafe { primitives::assume_init_vec(arena) };
    let runs = (runs.iter().zip(run_windows))
        .map(|(&(column, first, _), window)| (l.arena[column].expect("a column in runs") + first as usize, window))
        .collect();
    crate::stage!("Stack runs", || witness::copy_runs(&arena, runs));
    // SAFETY: the windows tile `q` past the zeroed tail, and the output and input words' buffers are windows too: each
    // table's fill wrote every window it was given (`fill_table` checks), the shared columns and `q_keccak` theirs
    // above.
    let (q, virt) = unsafe {
        (
            primitives::assume_init_vec(q),
            (
                words.into_iter().map(|w| primitives::assume_init_vec(w)).collect(),
                inputs.into_iter().map(|w| primitives::assume_init_vec(w)).collect(),
            ),
        )
    };
    Witness {
        q,
        arena,
        virt,
        layout: l,
        keccak_reduction,
    }
}

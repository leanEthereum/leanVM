//! The gathered pass: a few layers in one sweep of the buffer, one row group at a time.

use primitives::field::F64;
use primitives::stream::Stream;

use super::plan::Plan;
use super::scratch::{Line, with_scratch};
use super::scratch::{PREFETCH_ROWS, prefetch};
use super::source::Source;
use super::stage::{BATCH, Stage, octet_runs, octet_tasks};
use super::twiddles::AdditiveNttF64;
use super::window::Window;

/// One gathered pass: layers `layer..layer + g` in one sweep of the buffer, one row group at a time.
///
/// - It owns the geometry of the pass: the group, block and task sizes, and how a finished group drains.
/// - It owns its [`Source`] and, for a lane-major message, its [`Stage`].
/// - [`GatheredPass::new`] computes the geometry, and [`GatheredPass::run`] sweeps the buffer once.
///
/// # Row groups
///
/// - A group takes rows `r + i * step`, for `i < 2^g`, of one layer-`layer` block.
/// - Here `step = 2^(log_d - layer - g)` and the residue `r < step`.
/// - Those are exactly the rows the next `g` layers pair with each other.
///
/// ```text
///     g = 2, a 16-row block, step = 4, residue r = 1:
///
///     rows:     0  1  2  3 |  4  5  6  7 |  8  9 10 11 | 12 13 14 15
///                  ^              ^              ^              ^
///     scratch:  [ row 1, row 5, row 9, row 13 ]   ->  a 4-row transform of its own
/// ```
///
/// # Why the twiddles still match
///
/// - At layer `layer`, a row's block index is `row >> (log_d - layer)`.
/// - The residue is below `step`, so that shift drops it.
/// - The scratch transform therefore takes the same twiddles as the full one.
///
/// # Tasks
///
/// - A task takes a range of residues, each over every block the buffer holds.
/// - With a message, it gathers the message's rows once, and every block transforms a copy of them.
/// - The message may be the buffer's block 0, so block 0 goes last.
/// - Tasks own disjoint residues (of a lane-major message, disjoint octets of them), so no task reads words another
///   task writes.
///
/// # With a lane-major message
///
/// - Word `w` of message row `j` is word `j` of lane block `w`, and zero past the last lane block.
/// - A lane block's cache line holds [`BATCH`] consecutive rows, so a task takes that many residues.
/// - It goes one octet of lanes at a time, and the octet of the residues is 64 lanes of one transform.
/// - It transposes those lanes into a stage of `2^g` rows of 64 words, one line per residue.
/// - Each block transforms a copy of the stage and scatters it line by line.
pub(super) struct GatheredPass<'a> {
    src: Source<'a>,
    /// The transpose of a lane-major message, if the source is one.
    staging: Option<Stage<'a>>,
    layer: usize,
    g: usize,
    num_ntts: usize,
    /// The first block the buffer holds, and the blocks it holds from there.
    first_block: usize,
    blocks: std::ops::Range<usize>,
    /// Rows of a layer-`layer` block, and the rows between the rows of a group.
    block_rows: usize,
    step: usize,
    /// Words of a group's row.
    width: usize,
    /// Residues one task step takes, and the words of its stage and scratch buffers.
    batch: usize,
    stage_len: usize,
    scratch_len: usize,
    /// How a finished group drains: in pieces of `piece` words, `piece_stride` apart.
    piece: usize,
    piece_stride: usize,
    stream: bool,
    /// The plan, for the words of a row known zero.
    plan: Plan,
}

impl<'a> GatheredPass<'a> {
    /// The geometry of the pass over layers `layer..layer + g` of `plan`, reading `src` and writing `win`.
    pub(super) fn new(plan: &Plan, win: &Window, layer: usize, g: usize, src: Source<'a>) -> Self {
        let (log_d, num_ntts) = (plan.log_d, win.num_ntts());
        // A group is 2^g rows, `step` rows apart, of a block of `block_rows` rows.
        let log_step = log_d - layer - g;
        let (rows, step, block_rows) = (1usize << g, 1usize << log_step, 1usize << (log_d - layer));
        // The blocks the buffer holds.
        let first_block = win.first_row() / block_rows;
        let blocks = first_block..first_block + (win.len() / num_ntts) / block_rows;
        // A lane-major group is 64 lanes of a batch of residues, transposed into a stage: one line per residue in each row.
        let staged = matches!(src, Source::Lanes(_));
        let batch = if staged { BATCH } else { 1 };
        let width = if staged { BATCH * 8 } else { num_ntts };
        // A message that is not lane-major gathers into a stage of one group; replicas gather per block.
        // The last block transforms `stage` in place, so a single-block pass needs no separate scratch buffer.
        let gathers = matches!(src, Source::Rows(_) | Source::InPlace);
        let group_len = rows * width;
        let uses_stage = staged || gathers;
        let stage_len = if uses_stage { group_len } else { 0 };
        let scratch_len = if !uses_stage || blocks.len() > 1 { group_len } else { 0 };
        let staging = match src {
            Source::Lanes(lanes) => Some(Stage::new(lanes, log_step, block_rows)),
            _ => None,
        };
        // Whole aligned cache lines in every row stream out a line at a time; other rows are stored whole.
        let stream = win.streams_lines();
        let piece = if staged || stream { 8 } else { num_ntts };
        let piece_stride = if staged { num_ntts } else { piece };
        Self {
            src,
            staging,
            layer,
            g,
            num_ntts,
            first_block,
            blocks,
            block_rows,
            step,
            width,
            batch,
            stage_len,
            scratch_len,
            piece,
            piece_stride,
            stream,
            plan: *plan,
        }
    }

    /// Sweep the buffer once, one task per range of residues.
    pub(super) fn run(&self, ntt: &AdditiveNttF64, win: &mut Window) {
        let base = win.base();
        let win = &*win;
        let (batches, octets) = (self.step / self.batch, self.num_ntts / 8);
        let tasks = if self.staging.is_some() {
            octet_tasks(batches, octets)
        } else {
            batches
        };
        parallel::for_each_chunk(tasks, |lo, hi| {
            with_scratch(self.stage_len + self.scratch_len, |all| {
                let (stage, scratch) = all.split_at_mut(self.stage_len);
                // One fence at the end of the task covers all its streaming stores.
                // SAFETY: the region drops at the end of this task, before anything else accesses what it copies.
                let stream = self.stream.then(|| unsafe { Stream::new() });
                let stream = stream.as_ref();
                match &self.staging {
                    Some(staging) => {
                        // Whether `stage` holds only zeros, which every block's transform leaves as they are.
                        let mut zeroed = false;
                        for (octet, batch_range) in octet_runs(lo, hi, batches, octets, false) {
                            for t in batch_range {
                                let r = t * self.batch;
                                let zero = staging.zero(r, octet);
                                let mask = self.plan.zero_stage_words(octet);
                                if !zero {
                                    staging.fill(stage, r, octet);
                                } else if !zeroed {
                                    stage.fill(F64::ZERO);
                                }
                                zeroed = zero;
                                for block in self.blocks.clone().rev() {
                                    let dst = win.row(self.block_rows, block, r) + 8 * octet;
                                    if zero {
                                        self.drain(stage, stream, base, dst);
                                    } else if block == self.blocks.start {
                                        self.transform_and_drain(ntt, stage, None, stream, base, block, dst, mask);
                                    } else {
                                        let from = Some(&*stage);
                                        self.transform_and_drain(ntt, scratch, from, stream, base, block, dst, mask);
                                    }
                                }
                            }
                        }
                    }
                    None => {
                        for t in lo..hi {
                            match self.message_rows(base, win, t) {
                                Some(msg) => {
                                    self.gather(stage, msg);
                                    for block in self.blocks.clone().rev() {
                                        let dst = win.row(self.block_rows, block, t);
                                        if block == self.blocks.start {
                                            self.transform_and_drain(ntt, stage, None, stream, base, block, dst, 0);
                                        } else {
                                            self.transform_and_drain(
                                                ntt,
                                                scratch,
                                                Some(&*stage),
                                                stream,
                                                base,
                                                block,
                                                dst,
                                                0,
                                            );
                                        }
                                    }
                                }
                                None => {
                                    // Replicas: each block transforms its own rows of the buffer.
                                    for block in self.blocks.clone().rev() {
                                        let dst = win.row(self.block_rows, block, t);
                                        self.gather(scratch, base.0.cast_const().wrapping_add(dst));
                                        let zero = self.plan.zero_words();
                                        self.transform_and_drain(ntt, scratch, None, stream, base, block, dst, zero);
                                    }
                                }
                            }
                        }
                    }
                }
            });
        });
    }

    /// The first word of residue `r`'s rows in the message, or `None` if the blocks hold their own rows.
    fn message_rows(&self, base: parallel::SendPtr<F64>, win: &Window, r: usize) -> Option<*const F64> {
        let first = win.row(self.block_rows, self.first_block, r);
        match self.src {
            Source::Rows(msg) => Some(msg.as_ptr().wrapping_add(first)),
            Source::InPlace => Some(base.0.cast_const().wrapping_add(first)),
            Source::Replicas | Source::Lanes(_) => None,
        }
    }

    /// Copy the group's rows, `step` rows apart from `src` on, into `dst`.
    #[inline(always)]
    fn gather(&self, dst: &mut [F64], src: *const F64) {
        let (num_ntts, step) = (self.num_ntts, self.step);
        let rows = dst.len() / num_ntts;
        for (i, dst) in dst.chunks_exact_mut(num_ntts).enumerate() {
            if i + PREFETCH_ROWS < rows {
                prefetch(src.wrapping_add((i + PREFETCH_ROWS) * step * num_ntts), num_ntts);
            }
            // SAFETY:
            // - The message and the buffer both cover every row addressed here.
            // - Tasks own disjoint residues, so no other task writes these rows.
            // - Block 0 is written last, after every read of the message in it.
            dst.copy_from_slice(unsafe { std::slice::from_raw_parts(src.add(i * step * num_ntts), num_ntts) });
        }
    }

    /// Transform a group as layer-`layer` block `block` (in place in `buf`, or copying from `from`) and write it back
    /// to word `dst` on.
    #[inline(always)]
    fn transform_and_drain(
        &self,
        ntt: &AdditiveNttF64,
        buf: &mut [F64],
        from: Option<&[F64]>,
        stream: Option<&Stream>,
        base: parallel::SendPtr<F64>,
        block: usize,
        dst: usize,
        zero: u64,
    ) {
        let (layer, g) = (self.layer, self.g);
        ntt.run_layers_skipping(buf, from, layer + g, self.width, layer, layer, block, None, zero);
        self.drain(buf, stream, base, dst);
    }

    /// Write a transformed group in `buf` back to word `dst` on.
    #[inline(always)]
    fn drain(&self, buf: &[F64], stream: Option<&Stream>, base: parallel::SendPtr<F64>, dst: usize) {
        let (num_ntts, step) = (self.num_ntts, self.step);
        // Write the group back: `buf` row `i` lands `i * step` rows after word `dst`, in pieces of `piece` words
        // `piece_stride` apart. A streaming write moves whole aligned cache lines: `piece` is then 8.
        let row_stride = step * num_ntts;
        match stream {
            Some(s) => {
                let lines = primitives::cast_slice::<F64, Line>(buf);
                for (i, row) in lines.chunks_exact(self.width / 8).enumerate() {
                    let row_dst = dst + i * row_stride;
                    for (k, line) in row.iter().enumerate() {
                        // SAFETY:
                        // - The group lies inside the buffer, and every streamed line is 64-byte aligned.
                        // - Only this group's task writes these words of the buffer: its rows, of a lane-major message
                        //   its octet of them.
                        unsafe {
                            s.copy_lines(base.add(row_dst + k * self.piece_stride).cast::<Line>(), line);
                        }
                    }
                }
            }
            None => {
                for (i, row) in buf.chunks_exact(self.width).enumerate() {
                    let row_dst = dst + i * row_stride;
                    for (k, piece) in row.chunks_exact(self.piece).enumerate() {
                        // SAFETY:
                        // - The group lies inside the buffer, so every piece is in bounds.
                        // - Only this group's task writes these words of the buffer: its rows, of a lane-major message
                        //   its octet of them.
                        unsafe {
                            base.add(row_dst + k * self.piece_stride)
                                .copy_from_nonoverlapping(piece.as_ptr(), self.piece);
                        }
                    }
                }
            }
        }
    }
}

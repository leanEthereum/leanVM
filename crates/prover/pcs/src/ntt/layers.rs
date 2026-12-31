//! A range of layers run over one sub-block of the domain.

use primitives::field::F64;

use super::kernels::{
    butterfly_interleaved_block, butterfly_interleaved_fused_2layer, butterfly_interleaved_fused_3layer,
};
use super::twiddles::AdditiveNttF64;

impl AdditiveNttF64 {
    /// Run layers `first_layer..log_d` over one sub-block of the domain.
    ///
    /// - The domain has `2^log_d` rows and splits into `2^outer_log` equal sub-blocks.
    /// - The buffer is one of them; its index fixes the global block index, and so the twiddle, of each block.
    /// - Layers fuse into radix-8 sweeps, with radix-4 sweeps where a lone radix-2 would be left over.
    ///
    /// With `live` (sorted), blocks that hold none of those buffer rows are left alone.
    ///
    /// - Only those rows come out right: a block feeds only the rows inside it, in every later layer.
    /// - A fused sweep skips whole blocks of its first layer, so a sparse `live` prunes coarsely.
    ///
    /// With a `src` as long as `buf`, the layers run over a copy of it, which the first sweep makes.
    /// That sweep loads from `src` and stores to `buf`, and the blocks it skips are not copied.
    /// Later sweeps work inside the blocks of the first, so they never read a word that was not copied.
    pub(super) fn run_layers(
        &self,
        buf: &mut [F64],
        src: Option<&[F64]>,
        log_d: usize,
        num_ntts: usize,
        first_layer: usize,
        outer_log: usize,
        sub_idx: usize,
        live: Option<&[usize]>,
    ) {
        self.run_layers_skipping(buf, src, log_d, num_ntts, first_layer, outer_log, sub_idx, live, 0);
    }

    /// [`Self::run_layers`] on rows whose words `w < 64` with bit `w` of `zero` set are zero: the fused sweeps may leave
    /// them out (they stay zero, the transform being linear), writing zeros where a sweep copies from `src`.
    pub(super) fn run_layers_skipping(
        &self,
        buf: &mut [F64],
        mut src: Option<&[F64]>,
        log_d: usize,
        num_ntts: usize,
        first_layer: usize,
        outer_log: usize,
        sub_idx: usize,
        live: Option<&[usize]>,
        zero: u64,
    ) {
        if let Some(src) = src.filter(|_| first_layer >= log_d) {
            buf.copy_from_slice(src);
        }
        let mut layer = first_layer;
        while layer < log_d {
            // This layer's blocks inside the buffer: how many, and their size in rows and words.
            let num_blocks_in_buf = 1usize << (layer - outer_log);
            let block_size = 1usize << (log_d - layer);
            let block_elems = block_size * num_ntts;
            // A block's index in the whole domain, which picks its twiddle.
            let global = |block_in_buf: usize| sub_idx * num_blocks_in_buf + block_in_buf;

            let radix = match live {
                None => radix_layers(log_d - layer),
                Some(rows) => live_radix(rows, log_d, layer),
            };
            if radix == 3 {
                // One radix-8 sweep.
                let eighth = block_size >> 3;
                for_each_block(num_blocks_in_buf, log_d - layer, live, |block_in_buf| {
                    let t = self.radix8(layer, global(block_in_buf));
                    let start = block_in_buf * block_elems;
                    butterfly_interleaved_fused_3layer(
                        &mut buf[start..start + block_elems],
                        src.map(|s| &s[start..start + block_elems]),
                        &t,
                        eighth,
                        num_ntts,
                        zero,
                    );
                });
                layer += 3;
            } else if radix == 2 {
                // One radix-4 sweep.
                let quarter = block_size >> 2;
                for_each_block(num_blocks_in_buf, log_d - layer, live, |block_in_buf| {
                    let global_block = global(block_in_buf);
                    let t = [
                        self.twiddle(layer, global_block),
                        self.twiddle(layer + 1, 2 * global_block),
                        self.twiddle(layer + 1, 2 * global_block + 1),
                    ];
                    let start = block_in_buf * block_elems;
                    butterfly_interleaved_fused_2layer(
                        &mut buf[start..start + block_elems],
                        src.map(|s| &s[start..start + block_elems]),
                        &t,
                        quarter,
                        num_ntts,
                        zero,
                    );
                });
                layer += 2;
            } else {
                // One layer: a plain butterfly sweep.
                let block_size_half = block_size >> 1;
                for_each_block(num_blocks_in_buf, log_d - layer, live, |block_in_buf| {
                    let twiddle = self.twiddle(layer, global(block_in_buf));
                    let start = block_in_buf * block_elems;
                    // A lone layer is rare: its block is copied before it runs, not fused with it.
                    if let Some(src) = src {
                        buf[start..start + block_elems].copy_from_slice(&src[start..start + block_elems]);
                    }
                    butterfly_interleaved_block(
                        &mut buf[start..start + block_elems],
                        twiddle,
                        block_size_half,
                        num_ntts,
                    );
                });
                layer += 1;
            }
            src = None;
        }
    }
}

/// Call `f` with each block of `1 << log_rows` rows that holds a row of `live` (sorted).
/// With no `live`, call it with every block of `num_blocks`.
fn for_each_block(num_blocks: usize, log_rows: usize, live: Option<&[usize]>, mut f: impl FnMut(usize)) {
    match live {
        None => (0..num_blocks).for_each(f),
        Some(rows) => rows
            .chunk_by(|a, b| a >> log_rows == b >> log_rows)
            .for_each(|run| f(run[0] >> log_rows)),
    }
}

/// How many layers the next sweep fuses over the blocks of layer `layer` that hold a row of `live` (sorted): the most,
/// up to three, whose blocks at the sweep's last layer all hold one.
///
/// - A sweep runs its layers on the whole of each block it takes, so a layer whose blocks are partly dead is better
///   left to the next sweep, which skips the dead ones.
/// - The arithmetic is exact, so any grouping of the layers gives the same words.
fn live_radix(live: &[usize], log_d: usize, layer: usize) -> usize {
    let blocks = |l: usize| live.chunk_by(|a, b| a >> (log_d - l) == b >> (log_d - l)).count();
    let first = blocks(layer);
    (2..=(log_d - layer).min(3))
        .rev()
        .find(|&r| blocks(layer + r - 1) == first << (r - 1))
        .unwrap_or(1)
}

/// How many layers the next sweep fuses, with `left` layers still to run.
///
/// - Radix 8 while three or more remain, but never leave one layer for a lone radix-2 sweep.
/// - A radix-2 sweep costs more per layer than a radix-4 one, and a radix-4 sweep more than a radix-8 one.
/// - So when one layer would be left over, a radix-4 sweep goes first and another ends the run.
/// - A block of the next sweep's first layer has `2^left` rows or more, so it always fits the radix.
pub(super) fn radix_layers(left: usize) -> usize {
    if left >= 4 && left % 3 == 1 { 2 } else { left.min(3) }
}

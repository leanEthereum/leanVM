//! `K`-valued columns stacked into one committed witness (§sec:stacking): columns laid
//! end to end, largest first at aligned offsets, into one multilinear `q` over
//! `F64`. An evaluation claim on column `i` at `ζ ∈ E` becomes the claim
//! `q̂(ζ, sel_i) = c` on the stack, where `sel_i` is the high-bit selector of
//! the column's offset.

use primitives::field::F64;
use std::mem::MaybeUninit;
use verifier::Placement;

/// The committed stack's shape. `mu` is the log size everything public is derived
/// from (the claims' selector coords, the PCS level ladder), while `n_lanes` counts
/// the `2^(mu - LOG_BATCH)`-word lane blocks that actually carry data: the PCS
/// commits `committed_len()` words and never encodes or hashes the zero tail past
/// them. The level-0 openings leave out the absent lanes' zero words.
#[derive(Clone, Copy, Debug)]
pub struct StackShape {
    pub mu: usize,
    pub n_lanes: usize,
}

impl StackShape {
    /// Words actually committed: the placed columns rounded up to a whole lane.
    pub fn committed_len(&self) -> usize {
        // Both fields are `pub`, and in release the shift below would mask an
        // underflowed amount into a plausible wrong length rather than panic.
        assert!(self.mu >= crate::pcs::LOG_BATCH, "a stack is at least one lane block");
        self.n_lanes << (self.mu - crate::pcs::LOG_BATCH)
    }
}

/// Chunk width for the bulk writes below: big enough to amortize the dispatch,
/// small enough to spread one column across cores.
const FILL_CHUNK: usize = 1 << 16;

/// The uninitialized stacked witness: [`StackShape::committed_len`] slots, the
/// placed columns rounded up to a whole lane rather than all the way to `2^mu`.
///
/// [`split_stack`] hands out one window per committed column and zeroes the pad
/// tail, which together cover the whole allocation, so it is written once each
/// column's fill has written its own window.
pub(crate) fn alloc_stack(shape: StackShape) -> Vec<MaybeUninit<F64>> {
    primitives::uninit_vec::<F64>(shape.committed_len())
}

/// Carve the stack into one mutable window per committed column, in column order,
/// and zero the pad tail past the last one. A virtual column gets an empty window:
/// it is not in the stack, so its values need storage of their own.
///
/// Writing each column into its final place is what lets the whole witness be
/// written once. Copying columns in afterwards would move the entire stack a
/// second time for nothing, and allocating the stack zeroed
/// would memset all `2^m` slots only for the columns to overwrite them.
///
/// The placements tile the columns from offset 0, checked here, so consecutive
/// `split_at_mut` hands out disjoint windows covering `[0, placed)` and this zeroes
/// the rest.
pub(crate) fn split_stack<'a>(
    q: &'a mut [MaybeUninit<F64>],
    placements: &[Option<Placement>],
) -> Vec<&'a mut [MaybeUninit<F64>]> {
    let mut order: Vec<(usize, Placement)> = (placements.iter().enumerate())
        .filter_map(|(i, p)| Some((i, (*p)?)))
        .collect();
    order.sort_unstable_by_key(|(_, p)| p.index);

    let mut windows: Vec<&mut [MaybeUninit<F64>]> = Vec::with_capacity(placements.len());
    windows.resize_with(placements.len(), || &mut []);
    let mut rest = q;
    let mut placed = 0usize;
    for (i, p) in order {
        assert_eq!(
            p.index as usize, placed,
            "the stacked columns must tile from 0 with no gap"
        );
        let (window, tail) = rest.split_at_mut(1 << p.variables);
        windows[i] = window;
        rest = tail;
        placed += 1 << p.variables;
    }
    parallel::chunks_mut(rest, FILL_CHUNK, |_, pad| pad.fill(MaybeUninit::new(F64::ZERO)));
    windows
}

/// Fill each run's window of the stack, `(its first word in the arena, window)`, from the arena.
pub(crate) fn copy_runs(arena: &[F64], runs: Vec<(usize, &mut [MaybeUninit<F64>])>) {
    // In pieces of at most a fill chunk, so the cores share the large runs.
    let mut pieces: Vec<(usize, &mut [MaybeUninit<F64>])> = (runs.into_iter())
        .flat_map(|(at, window)| {
            (window.chunks_mut(FILL_CHUNK).enumerate()).map(move |(i, piece)| (at + i * FILL_CHUNK, piece))
        })
        .collect();
    parallel::for_each_mut(&mut pieces, |_, (at, window)| {
        let src = &arena[*at..][..window.len()];
        for (word, &value) in window.iter_mut().zip(src) {
            *word = MaybeUninit::new(value);
        }
    });
}

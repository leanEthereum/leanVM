//! `K`-valued columns stacked into one committed witness (§sec:stacking): columns laid
//! end to end, largest first at aligned offsets, into one multilinear `q` over
//! `F64`. An evaluation claim on column `i` at `ζ ∈ E` becomes the claim
//! `q̂(ζ, sel_i) = c` on the stack, where `sel_i` is the high-bit selector of
//! the column's offset.

use primitives::field::F64;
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
        self.n_lanes << (self.mu - crate::pcs::LOG_BATCH)
    }
}

/// Carve the stack into one mutable window per committed column, in column order, so that each column is
/// written in its final place. A virtual column gets an empty window: it is not in the stack, so its values need
/// storage of their own.
pub(crate) fn split_stack<'a>(q: &'a mut [F64], placements: &[Option<Placement>]) -> Vec<&'a mut [F64]> {
    let mut order: Vec<(usize, Placement)> = (placements.iter().enumerate())
        .filter_map(|(i, p)| Some((i, (*p)?)))
        .collect();
    order.sort_unstable_by_key(|(_, p)| p.index);

    let mut windows: Vec<&mut [F64]> = Vec::with_capacity(placements.len());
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
    windows
}

//! The guest's witness for one child proof, and the opening shapes it shares with the guest's constants.

use super::cells::count;
use super::error::AggregateError;
use super::hints::SubHints;
use fiat_shamir_prover::merkle::{hash_pair, hash_to_scalars, hash_words};
use lean_vm_core::cpu::{from_scalar, layout_of};
use lean_vm_core::leaf::{self, Block};
use primitives::field::F192;
use verifier::layout::{block_kappa_sources, column_kappa_sources};

/// The stacked WHIR opening of a `2^mu` stack at a rate: the verifier's config, then each level's message columns
/// after its folds and its Merkle tree's depth. The hint builder needs it for the real opening and the placeholder map
/// for every candidate size, so it lives here: a candidate whose shape differed from the real one would compile a
/// guest that cannot open the proof it is handed. `None` for a shape no proof has.
pub(super) fn whir_levels(mu: usize, log_inv_rate: usize) -> Option<(verifier::WhirConfig, Vec<usize>, Vec<usize>)> {
    let config = verifier::derive_config(mu, log_inv_rate).ok()?;
    let log_msg_cols: Vec<usize> = config
        .folds
        .iter()
        .scan(mu, |cols, &fold| {
            *cols -= fold;
            Some(*cols)
        })
        .collect();
    let depth = log_msg_cols
        .iter()
        .zip(&config.log_inv_rates)
        .map(|(c, r)| c + r)
        .collect();
    Some((config, log_msg_cols, depth))
}

/// The path bits a query's Merkle walk dispatches on at a time, the guest's `QW` (`walk_path`).
pub(super) const QUERY_WINDOW_BITS: usize = 6;
// `walk_path` spells its dispatches' ranges as literals: 2^6 windows, and the ties of one to four windows of 6 bits.
const _: () = assert!(QUERY_WINDOW_BITS == 6);

/// The depth of the cap a level's paths are walked into, which leaves the walked part whole windows of
/// [`QUERY_WINDOW_BITS`] bits: at least two levels deep, and from `log2(queries) - 5` to five levels below that.
pub(super) fn merkle_cap_depth(queries: usize, depth: usize) -> usize {
    let near = (queries.next_power_of_two().ilog2() as usize)
        .saturating_sub(QUERY_WINDOW_BITS - 1)
        .max(2)
        .min(depth);
    depth - (depth - near) / QUERY_WINDOW_BITS * QUERY_WINDOW_BITS
}

/// The first column of each column group: a maximal run of committed columns, in compact order, sharing one kappa
/// source. The stacked order (descending kappa, then index) keeps a group's columns consecutive, since any other
/// column of equal kappa lies outside it.
pub(super) fn col_groups(sources: &[(usize, usize)]) -> Vec<usize> {
    (0..sources.len())
        .filter(|&c| c == 0 || sources[c] != sources[c - 1])
        .collect()
}

/// The first block of each block group: as [`col_groups`], over the bus blocks, a group never crossing the start of a
/// side (`side_starts`), since a side's blocks tile its own cube.
pub(super) fn block_groups(sources: &[(usize, usize)], side_starts: &[usize]) -> Vec<usize> {
    (0..sources.len())
        .filter(|&b| side_starts.contains(&b) || sources[b] != sources[b - 1])
        .collect()
}

/// `count(g)` for each run of one group `g` in `groups`, in order. A group that came back after another would be
/// named twice, which the caller's count of runs catches.
fn group_runs(groups: impl Iterator<Item = usize>) -> Vec<F192> {
    let mut runs: Vec<usize> = groups.collect();
    runs.dedup();
    runs.into_iter().map(count).collect()
}

/// What decides the memory the guest's check of a child allocates: its memory's size, its rate and its tables' heights,
/// as one number ([`isa::Iteration::shape`]).
pub(super) fn shape(summary: &verifier::Summary) -> u64 {
    const _: () = assert!(
        verifier::MAX_LOG_INV_RATE < 8
            && verifier::MAX_TABLE_LOG < 64
            && (verifier::MAX_LOG_MEMORY as u128 + 1) * 8 * 64u128.pow(verifier::layout::N_TABLES as u32) <= 1 << 64
    );
    let heights = verifier::layout::table_log_heights(&summary.table_rows);
    (heights.iter()).fold((summary.log_memory * 8 + summary.log_inv_rate) as u64, |s, &h| {
        s * 64 + h as u64
    })
}

/// The guest's witness for verifying one child (`guests/lean_ethereum.py`), built from the layout of an execution of
/// the `2^kbc`-instruction inner program at the sizes the `summary` the `verifier` crate read out of the child's proof
/// announces, and from what its replay read: the scalars and each query's whole Merkle path. Nothing here says the
/// child verifies: the guest's run does.
pub(super) fn gen_verify(kbc: usize, summary: &verifier::Summary) -> Result<SubHints, AggregateError> {
    let rows = std::array::from_fn(|t| summary.table_rows[t] as usize);
    let layout = layout_of(kbc, summary.log_memory, rows);
    let taus = layout.taus;
    let sides = [layout.push, layout.pull, layout.count];
    // The guest's stream has a fixed capacity, so its constants do not depend on a child's shape. A child that
    // verifies fits it.
    if summary.read.scalars.len() > STREAM_CAP {
        return Err(AggregateError::InvalidChild);
    }
    let column_offsets: Vec<usize> = (layout.placements.iter())
        .map(|p| p.map_or(0, |p| p.index as usize))
        .collect();
    let mu = layout.shape.mu;
    let mut stream: Vec<F192> = summary.read.scalars.iter().copied().map(from_scalar).collect();
    stream.resize(STREAM_CAP, F192::ZERO);

    // The guest replays the proof off the same stream the native verifier reads: every transmitted scalar is already
    // there in protocol order.
    let rounds = *taus.iter().max().unwrap();
    let mut hints: SubHints = vec![
        ("stream", stream),
        // The table sumcheck's round count, which the guest certifies is the largest of the taus.
        ("zc_tau_max", vec![count(rounds)]),
        // Every table's log height, which the guest certifies against its row count.
        ("table_logs", taus.iter().map(|&t| count(t)).collect()),
        ("col_group_order", col_group_order(kbc, &column_offsets)),
        ("block_group_order", block_group_order(kbc, &sides)),
    ];
    let (config, _, depth) = whir_levels(mu, summary.log_inv_rate).ok_or(AggregateError::InvalidChild)?;
    let zeros = (1 << verifier::INITIAL_FOLDING_FACTOR) - layout.shape.n_lanes;
    hints.extend(merkle_hints(config.queries, &depth, zeros, &summary.read.openings));
    Ok(hints)
}

/// The committed columns in their stacking order (`column_offsets`, from `verifier::layout::stacked_placements`:
/// descending kappa, then index), each run of a column group ([`col_groups`]) named once. The guest certifies the order
/// before it reads claims by it.
fn col_group_order(kbc: usize, column_offsets: &[usize]) -> Vec<F192> {
    let sources = column_kappa_sources(kbc);
    // Compact index to global column.
    let committed: Vec<usize> = (0..sources.len()).filter(|&c| sources[c].is_some()).collect();
    let groups = col_groups(&sources.iter().flatten().copied().collect::<Vec<_>>());
    let mut stacked: Vec<usize> = (0..committed.len()).collect();
    stacked.sort_by_key(|&compact| column_offsets[committed[compact]]);
    let order = group_runs(
        stacked
            .into_iter()
            .map(|compact| groups.partition_point(|&start| start <= compact) - 1),
    );
    assert_eq!(order.len(), groups.len(), "a column group's columns are consecutive");
    order
}

/// Per bus side, its blocks in their stacking order (`leaf::layout`'s offsets), each run of a block group
/// ([`block_groups`]) named once. The guest certifies the native verifier's order (descending kappa, then index)
/// before it derives offsets from it.
fn block_group_order(kbc: usize, sides: &[Vec<Block>; 3]) -> Vec<F192> {
    let mut side_starts = vec![0];
    for blocks in sides {
        side_starts.push(side_starts.last().unwrap() + blocks.len());
    }
    let groups = block_groups(&block_kappa_sources(kbc), &side_starts);
    let mut stacked = Vec::new();
    for (blocks, start) in sides.iter().zip(&side_starts) {
        let offsets = leaf::layout(blocks).offsets;
        let mut order: Vec<usize> = (0..blocks.len()).collect();
        order.sort_by_key(|&i| offsets[i]);
        stacked.extend(order.into_iter().map(|i| start + i));
    }
    // A group never crosses a side, so runs never merge across one.
    let order = group_runs(
        stacked
            .into_iter()
            .map(|block| groups.partition_point(|&start| start <= block) - 1),
    );
    assert_eq!(order.len(), groups.len(), "a block group's blocks are consecutive");
    order
}

/// The stacked WHIR opening's Merkle witness, per level, as the guest walks it (`opening_queries`): every query, in the
/// order of its position and then of its index, with its path's tie to the one before, its row (at level 0 past its
/// `zeros`) and its siblings below the cap. Then the cap's nodes (zero where no query reaches) and which of them the
/// queries reach. The guest leaves unconstrained what no path needs, harmlessly: node 0 and the children of a node it
/// does not hash, and the flags of cells 0 and 1 and of an unreached cap leaf under a hashed parent, which nothing
/// reads.
fn merkle_hints(queries: &[usize], depth: &[usize], zeros: usize, openings: &[Vec<verifier::MerklePath>]) -> SubHints {
    let mut hints = Vec::new();
    let levels = queries.iter().zip(depth);
    for (level, ((&queries, &depth), paths)) in levels.zip(openings).enumerate() {
        let cap_depth = merkle_cap_depth(queries, depth);
        let path_depth = depth - cap_depth;
        // The queries by position, a stable sort keeping a position's queries in index order.
        let mut by_position: Vec<usize> = (0..paths.len()).collect();
        by_position.sort_by_key(|&query| paths[query].leaf_index);
        let mut nodes = vec![[0u8; 32]; 2 << cap_depth];
        let mut active = vec![F192::ZERO; 2 << cap_depth];
        let mut before: Option<u64> = None;
        for query in by_position {
            let opening = &paths[query];
            // The highest bit this position and the one before differ in: a walked level or one in the cap, or none at
            // the same position.
            let tie = match before.map(|before| (opening.leaf_index ^ before).checked_ilog2()) {
                None => 0,
                Some(None) => path_depth + 2,
                Some(Some(level)) if (level as usize) < path_depth => 2 + level as usize,
                Some(Some(_)) => 1,
            };
            before = Some(opening.leaf_index);
            hints.push(("merkle_slots", vec![count(query), count(tie)]));
            let leaf: Vec<u64> = opening.leaf.iter().map(|word| word.0).collect();
            // Level 0's rows are K lanes, a cell each; deeper ones the leaf's cells, two words each, three for every
            // two E lanes.
            let row = if level == 0 {
                leaf[zeros..].iter().map(|&x| F192::new(x, 0, 0)).collect()
            } else {
                leaf.as_chunks()
                    .0
                    .iter()
                    .map(|&[w0, w1]| F192::new(w0, w1, 0))
                    .collect()
            };
            hints.push(("merkle_leaf_rows", row));
            for sibling in &opening.siblings[..path_depth] {
                hints.push(("merkle_children", hash_to_scalars::<F192>(sibling).to_vec()));
            }
            let mut node = hash_words(leaf);
            let mut index = (1 << depth) + opening.leaf_index as usize;
            for (height, sibling) in opening.siblings.iter().enumerate() {
                let (left, right) = if index & 1 == 0 {
                    (&node, sibling)
                } else {
                    (sibling, &node)
                };
                if height >= path_depth {
                    // Several paths write the same cap node, and the last write wins. Nothing is lost: the paths
                    // hold identical copies, as the proof carries each shared node once and the replay gives
                    // every path that one value.
                    nodes[index] = node;
                    nodes[index ^ 1] = *sibling;
                    active[index] = F192::ONE;
                }
                node = hash_pair(left, right);
                index >>= 1;
            }
            nodes[1] = node;
        }
        hints.push(("merkle_caps", nodes.iter().flat_map(hash_to_scalars).collect()));
        hints.push(("merkle_cap_active", active));
    }
    hints
}

/// The cells of a bus GKR point row in the guest, above any bus depth: a depth is at most the stack's log,
/// [`verifier::MAX_STACKED_LOG`].
pub(super) const MU_CAP: usize = 40;
const _: () = assert!(verifier::MAX_STACKED_LOG < MU_CAP);
/// The scalars of a child's proof the guest reads, zero-padded to it: one definition, which `placeholder_map` compiles
/// in and `gen_verify` admits against.
pub(super) const STREAM_CAP: usize = 8192;

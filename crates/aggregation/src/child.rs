//! The guest's witness for one child proof, and the opening shapes it shares with the guest's constants.

use super::cells::count;
use super::error::AggregateError;
use super::hints::SubHints;
use fiat_shamir_prover::merkle::{hash_pair, hash_to_scalars, hash_words};
use lean_vm_core::cpu::from_scalar;
use primitives::field::F192;
use verifier::layout::{SizeSource, StackBlock, stack_blocks, stacked_placements, table_log_heights};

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

/// The guest's witness for verifying one child (`guests/lean_ethereum.py`), from the summary the `verifier` crate read
/// out of the child's proof: the proof stream, the shape the guest certifies against the announced sizes (each table's
/// log height, the tallest, the pointer width), the stack's placement, the split program's columns where the link reads
/// them (`split_values`, the claim the child raises) and the opening's Merkle paths. Nothing here says the child
/// verifies: the guest's run does.
pub(super) fn gen_verify(
    kbc: usize,
    summary: &verifier::Summary,
    split_values: &[F192],
) -> Result<SubHints, AggregateError> {
    // The guest's stream has a fixed capacity, so its constants do not depend on a child's shape. A child that
    // verifies fits it.
    if summary.read.scalars.len() > STREAM_CAP {
        return Err(AggregateError::InvalidChild);
    }
    let heights = table_log_heights(&summary.table_rows);
    let cycles: u64 = summary.table_rows.iter().sum();
    let bits = (u64::BITS - cycles.leading_zeros()) as usize;
    let width = verifier::pointer_width(summary.log_memory, kbc, cycles);
    let n_rows = *heights.iter().max().unwrap();
    let kappas: Vec<usize> = stack_blocks()
        .iter()
        .map(|block| {
            let base = match block.source {
                SizeSource::Memory => summary.log_memory,
                SizeSource::Table(t) => heights[t],
            };
            base + block.adj
        })
        .collect();
    let mut stream: Vec<F192> = summary.read.scalars.iter().copied().map(from_scalar).collect();
    stream.resize(STREAM_CAP, F192::ZERO);

    // The guest replays the proof off the same stream the native verifier reads: every transmitted scalar is already
    // there in protocol order.
    let link_draws = verifier::packed_challenges(&verifier::layout::tables(), n_rows, width);
    let hints: SubHints = vec![
        ("stream", stream),
        ("table_logs", heights.iter().map(|&h| count(h)).collect()),
        // The tallest table's log height, the pointer width, whether the width is the cycles' bit length, and how
        // many permutations draw the link's packed challenges.
        (
            "link_shape",
            vec![
                count(n_rows),
                count(width),
                if width == bits { F192::ONE } else { F192::ZERO },
                count(link_draws.div_ceil(verifier::PACKED_CHALLENGES)),
            ],
        ),
        ("col_group_order", col_group_order(&kappas)),
        ("split_values", split_values.to_vec()),
    ];
    let mut hints = hints;
    let (_, _, lanes) = stacked_placements(summary.log_memory, &heights);
    let (config, _, depth) =
        whir_levels(summary.stack_log, summary.log_inv_rate).ok_or(AggregateError::InvalidChild)?;
    let zeros = (1 << verifier::INITIAL_FOLDING_FACTOR) - lanes;
    hints.extend(merkle_hints(config.queries, &depth, zeros, &summary.read.openings));
    Ok(hints)
}

/// A block's kappa source in the guest's `kappa_base`: 1 for the memory, `2 + t` for table `t`.
pub(super) fn source_index(source: SizeSource) -> usize {
    match source {
        SizeSource::Memory => 1,
        SizeSource::Table(table) => 2 + table,
    }
}

/// The first block of each column group: a run of consecutive blocks sharing a source and an adjustment. A group's
/// blocks have one size, so they are consecutive in the stack's order.
pub(super) fn col_groups(blocks: &[StackBlock]) -> Vec<usize> {
    let key = |block: &StackBlock| (block.source, block.adj);
    (0..blocks.len())
        .filter(|&i| i == 0 || key(&blocks[i]) != key(&blocks[i - 1]))
        .collect()
}

/// The column groups in the stack's order (`verifier::stack_offsets`: size down, then index), which
/// `certify_placement` certifies, for blocks of log sizes `kappas` (in [`stack_blocks`] order).
fn col_group_order(kappas: &[usize]) -> Vec<F192> {
    let starts = col_groups(&stack_blocks());
    let mut order: Vec<usize> = (0..starts.len()).collect();
    order.sort_by_key(|&g| (std::cmp::Reverse(kappas[starts[g]]), starts[g]));
    order.into_iter().map(count).collect()
}

/// The stacked WHIR opening's Merkle witness, per level, as the guest walks it (`opening_queries`): the distinct query
/// positions in increasing order, each with the first query sampling it, its path's tie to the one before, its row
/// (at level 0 past its `zeros`) and its siblings below the cap. Then each other query with the one that
/// opened its position, the cap's nodes (zero where no query reaches) and which of them the queries reach. The guest
/// leaves unconstrained what no path needs, harmlessly: node 0 and the children of a node it does not hash, and the
/// flags of cells 0 and 1 and of an unreached cap leaf under a hashed parent, which nothing reads.
fn merkle_hints(queries: &[usize], depth: &[usize], zeros: usize, openings: &[Vec<verifier::MerklePath>]) -> SubHints {
    let mut hints = Vec::new();
    let levels = queries.iter().zip(depth);
    for (level, ((&queries, &depth), paths)) in levels.zip(openings).enumerate() {
        let cap_depth = merkle_cap_depth(queries, depth);
        let path_depth = depth - cap_depth;
        // The queries by position, in runs of one position: a run's first query opens it, the others repeat it.
        let mut by_position: Vec<usize> = (0..paths.len()).collect();
        by_position.sort_by_key(|&query| paths[query].leaf_index);
        let runs: Vec<&[usize]> = by_position
            .chunk_by(|&a, &b| paths[a].leaf_index == paths[b].leaf_index)
            .collect();
        // Level 0 walks two positions an iteration, after the odd one.
        hints.push((
            "merkle_distinct",
            match level {
                0 => vec![count(runs.len() / 2), count(runs.len() % 2)],
                _ => vec![count(runs.len())],
            },
        ));
        let mut nodes = vec![[0u8; 32]; 2 << cap_depth];
        let mut active = vec![F192::ZERO; 2 << cap_depth];
        let mut before = None;
        for run in runs {
            let opening = &paths[run[0]];
            // The highest bit this position and the one before differ in: a walked level, or one in the cap.
            let parting = before.map(|before: u64| (opening.leaf_index ^ before).ilog2() as usize);
            before = Some(opening.leaf_index);
            let tie = match parting {
                None => 0,
                Some(level) if level < path_depth => 2 + level,
                Some(_) => 1,
            };
            hints.push(("merkle_slots", vec![count(run[0]), count(tie)]));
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
            for &repeat in &run[1..] {
                hints.push(("merkle_repeats", vec![count(repeat), count(run[0])]));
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

/// The scalars of a child's proof the guest reads, zero-padded to it: one definition, which `placeholder_map` compiles
/// in and `gen_verify` admits against.
pub(super) const STREAM_CAP: usize = 8192;

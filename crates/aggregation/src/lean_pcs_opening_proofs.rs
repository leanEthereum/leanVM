//! The guest's shapes and witness for a raw leanPCS statement (`verify_lean_pcs_statement` in the Lean guest,
//! `formal/Proofs/lean_vm/LeanVM/Guest/Program/`) and each of its opening proofs (`lean_pcs_open`).

use super::cells::count;
use super::child::{QUERY_WINDOW_BITS, whir_levels};
use super::error::AggregateError;
use super::hints::SubHints;
use dispatch::TieredProver;
use lean_pcs::{LeanPcsClaim, MAX_VARIABLES, MIN_VARIABLES, ShakePath, shake256_320};
use lean_vm_core::cpu::from_scalar;
use primitives::field::F192;

/// One level of the opening proof of `2^n` words, as the guest runs it.
pub(super) struct LeanPcsLevel {
    pub(super) queries: usize,
    /// The bits of the grind before each of its fold challenges.
    pub(super) grind: u32,
    pub(super) folds: usize,
    /// The message's variables after its folds.
    pub(super) mu: usize,
    /// Its tree's depth.
    pub(super) depth: usize,
    /// The depth of the cap its paths are walked into.
    pub(super) cap: usize,
}

impl LeanPcsLevel {
    /// The windows of [`QUERY_WINDOW_BITS`] levels a path walks below the cap.
    pub(super) fn windows(&self) -> usize {
        (self.depth - self.cap) / QUERY_WINDOW_BITS
    }

    /// The query positions one squeezed word carries.
    pub(super) fn positions(&self) -> usize {
        192 / self.depth
    }

    pub(super) fn squeezes(&self) -> usize {
        self.queries.div_ceil(self.positions())
    }
}

/// The least depth of a cap.
const CAP_MIN: usize = 2;

/// The depth of the cap a level's paths are walked into: the least that leaves the walked part whole windows, one
/// at least. A path is hashed only up to where it meets an earlier one, so a deeper cap saves no hash.
fn cap_depth(depth: usize) -> usize {
    assert!(depth >= CAP_MIN + QUERY_WINDOW_BITS, "a path walks a window at least");
    CAP_MIN + (depth - CAP_MIN) % QUERY_WINDOW_BITS
}

/// The sizes of an opening proof, `n` from [`MIN_VARIABLES`] to [`MAX_VARIABLES`].
pub(super) fn sizes() -> std::ops::RangeInclusive<usize> {
    MIN_VARIABLES..=MAX_VARIABLES
}

/// The levels of the opening proof of `2^n` words (`lean_pcs::config`).
///
/// # Panics
///
/// If `n` is no size of leanPCS.
pub(super) fn levels(n: usize) -> Vec<LeanPcsLevel> {
    let config = lean_pcs::config(n).expect("a size of leanPCS");
    let (mus, depths) = whir_levels(&config);
    (0..config.folds.len())
        .map(|level| LeanPcsLevel {
            queries: config.queries[level],
            grind: config.fold_grinding_bits[level],
            folds: config.folds[level],
            mu: mus[level],
            depth: depths[level],
            cap: cap_depth(depths[level]),
        })
        .collect()
}

/// The levels of every size, in the order of [`sizes`].
pub(super) fn all_levels() -> Vec<Vec<LeanPcsLevel>> {
    sizes().map(levels).collect()
}

/// The variables of the final polynomial of an opening proof of `levels`.
pub(super) fn final_variables(levels: &[LeanPcsLevel]) -> usize {
    levels[levels.len() - 1].mu
}

/// The most variables of a final polynomial, over every size of `shapes`.
pub(super) fn final_variables_cap(shapes: &[Vec<LeanPcsLevel>]) -> usize {
    shapes
        .iter()
        .map(|levels| final_variables(levels))
        .max()
        .expect("a size")
}

/// The scalars an opening proof of `levels` reads: each fold round's two, and its nonce under a grind; a level's next
/// root, out-of-domain value and query nonce; the final polynomial, its query nonce and the closing rounds.
pub(super) fn stream_len(levels: &[LeanPcsLevel]) -> usize {
    let rounds: usize = levels.iter().map(|l| l.folds * (2 + usize::from(l.grind > 0))).sum();
    let yr = final_variables(levels);
    rounds + 4 * (levels.len() - 1) + (1 << yr) + 1 + 2 * yr
}

/// The most scalars an opening proof reads, which the guest's stream is padded to.
pub(super) fn stream_cap(shapes: &[Vec<LeanPcsLevel>]) -> usize {
    shapes.iter().map(|levels| stream_len(levels)).max().expect("a size")
}

/// A node of a tree as the guest holds it, in the odd layout: `(0, d0) (d1, d2) (d3, d4)`.
fn node_cells([d0, d1, d2, d3, d4]: [u64; 5]) -> [F192; 3] {
    [F192::new(0, d0, 0), F192::new(d1, d2, 0), F192::new(d3, d4, 0)]
}

/// A path's sibling as `shake_levels` pops it: its cells `(d0, d1) (d2, d3) (d4, 0)`, the last before the second.
fn sibling_cells([d0, d1, d2, d3, d4]: [u64; 5]) -> [F192; 3] {
    [F192::new(d0, d1, 0), F192::new(d4, 0, 0), F192::new(d2, d3, 0)]
}

/// The guest's ties (`LEAN_PCS_TIE_*`).
const TIE_FIRST: usize = 0;
const TIE_CAP: usize = 1;
const TIE_SAME: usize = 2;
const TIE_LEVEL: usize = 3;

/// One level's Merkle witness, as the guest walks it (`lean_pcs_tree`): the cap's nodes from the root, zero where no
/// query reaches, and the flags below the root's of those the queries reach; then every query, in the order of its
/// position and then of its index, with its path's tie to the one before, its row, and its siblings up to the level
/// where it meets an earlier path: the cap for the first path and for one that parts from the path before inside
/// the cap, none at the position of the path before, and else the level where the two part, with the owner of
/// that level, the last earlier path hashed past it, counted in the order the paths are walked.
fn tree_hints(level: &LeanPcsLevel, paths: &[ShakePath], hints: &mut SubHints) {
    let (cap, walked) = (level.cap, level.depth - level.cap);
    let mut nodes = vec![[0u64; 5]; 2 << cap];
    let mut active = vec![F192::ZERO; 2 << cap];
    let mut by_position: Vec<usize> = (0..paths.len()).collect();
    by_position.sort_by_key(|&query| paths[query].leaf_index);
    let mut before: Option<u64> = None;
    // The last path hashed at each walked level.
    let mut owners = vec![0; walked];
    let mut queries: SubHints = Vec::new();
    for (at, query) in by_position.into_iter().enumerate() {
        let path = &paths[query];
        let parted = before.map(|before| (path.leaf_index ^ before).checked_ilog2().map(|bit| bit as usize));
        // The tie, and the levels the path is hashed through.
        let (tie, hashed) = match parted {
            None => (TIE_FIRST, walked),
            Some(None) => (TIE_SAME, 0),
            Some(Some(bit)) if bit < walked => (TIE_LEVEL + walked - 1 - bit, bit),
            Some(Some(_)) => (TIE_CAP, walked),
        };
        before = Some(path.leaf_index);
        queries.push(("merkle_slots", vec![count(query), count(tie)]));
        let leaf: Vec<u64> = path.leaf.iter().map(|word| word.0).collect();
        // A row is its leaf's cells, two words each: two K lanes at level 0, two thirds of an E lane later.
        let cells = leaf.as_chunks().0.iter().map(|&[w0, w1]| F192::new(w0, w1, 0));
        queries.push(("lean_pcs_rows", cells.collect()));
        if tie >= TIE_LEVEL {
            queries.push(("lean_pcs_owners", vec![count(owners[hashed])]));
        }
        for sibling in &path.siblings[..hashed] {
            queries.push(("lean_pcs_siblings", sibling_cells(sibling.words()).to_vec()));
        }
        owners[..hashed].fill(at);
        let bytes: Vec<u8> = leaf.iter().flat_map(|word| word.to_le_bytes()).collect();
        let mut node = shake256_320(&bytes);
        let mut index = (1usize << level.depth) + path.leaf_index as usize;
        for (height, sibling) in path.siblings.iter().enumerate() {
            let (left, right) = if index & 1 == 0 {
                (&node, sibling)
            } else {
                (sibling, &node)
            };
            if height >= walked {
                // Several paths write the same cap node, each with the one value the proof gives it.
                nodes[index] = node.words();
                nodes[index ^ 1] = sibling.words();
                active[index] = F192::ONE;
            }
            node = shake256_320(&[left.0, right.0].concat());
            index >>= 1;
        }
        nodes[1] = node.words();
    }
    hints.push((
        "lean_pcs_caps",
        nodes[1..].iter().copied().flat_map(node_cells).collect(),
    ));
    hints.push(("lean_pcs_cap_active", active[2..].to_vec()));
    hints.extend(queries);
}

/// The guest's witness of `proof`, the opening proof of `claim` (`lean_pcs_open`): its scalars, zero padded, and each
/// level's Merkle witness ([`tree_hints`]).
///
/// # Errors
///
/// [`AggregateError::InvalidOpeningProof`] if `lean_pcs::verify` rejects the opening proof.
pub(super) fn opening_proof_hints(claim: &LeanPcsClaim, proof: &[u8]) -> Result<SubHints, AggregateError> {
    let replay = lean_pcs::replay(claim, proof).map_err(|_| AggregateError::InvalidOpeningProof)?;
    let mut stream: Vec<F192> = replay.scalars.iter().copied().map(from_scalar).collect();
    let levels = levels(claim.n());
    assert_eq!(
        stream.len(),
        stream_len(&levels),
        "the scalars of an opening proof of this size"
    );
    stream.resize(stream_cap(&all_levels()), F192::ZERO);
    let mut hints: SubHints = vec![("lean_pcs_stream", stream)];
    for (level, paths) in levels.iter().zip(&replay.paths) {
        tree_hints(level, paths, &mut hints);
    }
    Ok(hints)
}

/// The guest's `lean_pcs_claim` hints: the root's five lanes (`lean_pcs_root`), then `ood`, the point's coordinates and the
/// value, one entry each (`lean_pcs_elem`).
fn claim_hints(claim: &LeanPcsClaim) -> SubHints {
    let root = claim.commitment.root.words().map(|lane| F192::new(lane, 0, 0));
    let elements = std::iter::once(&claim.commitment.ood)
        .chain(&claim.point)
        .chain([&claim.value]);
    std::iter::once(("lean_pcs_root", root.to_vec()))
        .chain(elements.map(|&x| ("lean_pcs_elem", vec![from_scalar(x)])))
        .collect()
}

/// The raw leanPCS statement's witness (`verify_lean_pcs_statement`): its claims' count, then for each claim its size,
/// its bytes' hints ([`claim_hints`]) and its opening proof's ([`opening_proof_hints`]), built on the thread pool.
///
/// # Errors
///
/// [`AggregateError::InvalidOpeningProof`] if the native verifier rejects an opening proof.
///
/// # Panics
///
/// If the statement holds no claim or more than `lean_pcs::MAX_CLAIMS_PER_STATEMENT`.
pub(super) fn lean_pcs_hints(opening_proofs: &[(LeanPcsClaim, Vec<u8>)]) -> Result<SubHints, AggregateError> {
    assert!((1..=lean_pcs::MAX_CLAIMS_PER_STATEMENT).contains(&opening_proofs.len()));
    let mut hints: SubHints = vec![("lean_pcs_claims", vec![count(opening_proofs.len() - 1)])];
    // One opening proof per worker: nothing inside dispatches.
    let witnesses = TieredProver::map_collect(opening_proofs.len(), |i| {
        let (claim, proof) = &opening_proofs[i];
        opening_proof_hints(claim, proof)
    });
    for ((claim, _), opening_proof) in opening_proofs.iter().zip(witnesses) {
        // This refuses every opening proof the native verifier refuses, one of a size leanPCS has not among them, so
        // the size below is in range.
        let opening_proof = opening_proof?;
        hints.push(("lean_pcs_n", vec![count(claim.n() - MIN_VARIABLES)]));
        hints.extend(claim_hints(claim));
        hints.extend(opening_proof);
    }
    Ok(hints)
}

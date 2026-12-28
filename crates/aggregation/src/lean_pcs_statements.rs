//! The guest's witness for a statement's hash (`lean_pcs_statement` in the Lean guest,
//! `formal/Proofs/lean_vm/LeanVM/Guest/Program/`) and for a merged statement (`merge_lean_pcs_statements`): two
//! statements the children attest, by their claims' hashes.

use super::cells::count;
use super::hints::SubHints;
use super::statement::SLOT_CELLS;
use lean_pcs::{ClaimHash, STATEMENT_BYTES};
use primitives::field::F192;

/// The guest's `LEAN_PCS_PERIOD`: a statement's hash repeats its shape every `PERIOD` claims, whose hashes fill whole
/// pairs of SHAKE256 blocks.
pub(super) const PERIOD: usize = 34;
const _: () = assert!((PERIOD * STATEMENT_BYTES).is_multiple_of(2 * keccak256::RATE));

/// `lean_pcs_statement`'s witness for a statement of `k` claims: `g^m`, `k - 1 = PERIOD m + r` with `r < PERIOD`.
pub(super) fn periods_hint(k: usize) -> (&'static str, Vec<F192>) {
    ("lean_pcs_periods", vec![count((k - 1) / PERIOD)])
}

/// The witness of a merge of the statements of the claims whose hashes are `first` and `second`, each at a slot of the
/// leanPCS region with a mark (`inputs`): their counts, slots and marks, each claim hash's five lanes, then each
/// statement's witness, the first's, the second's and the merged one's.
pub(super) fn merge_hints(
    (first, second): (&[ClaimHash], &[ClaimHash]),
    [[slot_1, mark_1], [slot_2, mark_2]]: [[usize; 2]; 2],
) -> SubHints {
    let mut hints: SubHints = vec![(
        "lean_pcs_merge",
        vec![
            count(first.len() - 1),
            count(second.len() - 1),
            count(SLOT_CELLS * slot_1),
            count(SLOT_CELLS * slot_2),
            count(mark_1),
            count(mark_2),
        ],
    )];
    for hash in first.iter().chain(second) {
        let lanes = hash
            .as_chunks()
            .0
            .iter()
            .map(|&lane| F192::new(u64::from_le_bytes(lane), 0, 0));
        hints.push(("lean_pcs_merge_hashes", lanes.collect()));
    }
    hints.extend([first.len(), second.len(), first.len() + second.len()].map(periods_hint));
    hints
}

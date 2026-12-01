# Wave 8, track P2e (Merkle root and the transcript's merkle), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-partial-p2e`, base `bbe77e9f3`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p2e/DEFENCE.md`. Read `W8common.md` first, then `defences/runW8p2d.md` (its plan for `root`) and its review `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8p2d-R1.md` (R1-1: `Merkle.specR` false for want of leaf alignment), P4's `defences/runW8p4.md`, row 78 of `notes/status.md`.

## List, in order

1. Decide where the leaf alignment lives (the review's advice: an aligned `PathAt` from the decoder, once, rather than a new aligned contract at each level); state it in its own module, check it at the decoder's `alloc` (argued is acceptable for now, with the obligation recorded on `main`'s row), and write the corrected second contract of `Transcript::merkle` 78 over it.
2. `MerklePath::root` 119 against `Root.specAl` (`RootT.total`'s structure; per level a `hash_pair`, the repack by `pk_eq`, the left/right choice).
3. `Transcript::merkle` 78 against the corrected contract.
4. Whether the same gap reaches 74 and 66 through `TranscriptAt`: say so in the defence and, if it does, write their corrected statements (no proofs).

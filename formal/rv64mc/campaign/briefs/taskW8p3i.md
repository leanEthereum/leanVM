# Wave 8, track P3i (verify_whir's leaves), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t9`, branch `formal/rv64mc-partial-p3i`, base `0b4399ed7`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p3i/DEFENCE.md`. Read `W8common.md` first, then `defences/runW8p3h.md` (its plan for closure 74, batches B1 and B2, and the coordinator note), `runW8p3g.md`, the review `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8p3h-R1.md`. Build before each commit and check its exit status. Track P2h is proving `next_scalars` 44 (done, under review) and will do `sumcheck_round_poly` 107 and `sumcheck` 85 after you: `concat` 87 is yours, so they can use it.

## List, in order

1. `<[&[E]] as Concat<E>>::concat` 87 (`alloc`, then `memcpy` per slice; a spec against the Model, checked at its call sites).
2. `from_elem::<Option<E>>` 84, `multilinear_eval::<E>` 90.
3. The Model-side lemmas the plan's batch B2 lists for closure 74, as budget allows.

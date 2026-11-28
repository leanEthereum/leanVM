# Wave 8, track P2j (Keccak GKR), batch 2

Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-partial-p2j`, base `d289e478f`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p2j/DEFENCE.md`. Read `W8common.md` first, then `defences/runW8p2i.md` (with its coordinator note; plan D3) and the review `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8p2i-R1.md`. Build before each commit and check its exit status.

## List, in order

1. Proofs of the three specs batch 1 stated: `try_from_fn` 142 (`LaneWeights`, with its owned `eq_lane`, and the multiply-high index equal to `alongRust` by `decide` over 25 lanes), the `Vec<E>` `from_iter` 143, the `Vec<Option<E>>` `from_iter` 141.
2. `verify_layer` 138's `Head` and `Iota` parts (plan D3: no missing callee), then as much of 138 as its callees allow.

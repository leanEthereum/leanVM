# Wave 8, track B1d (MainSpecB: bytecode), batch 3

Worktree `/home/devops/leanEthereum/leanVM-t10`, branch `formal/rv64mc-boolb-b1d3`, base `b8551d126` (batches 1 and 2 merged). Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b1d3/DEFENCE.md`. Read `W8common.md`, `taskW8b1a.md` and `taskW8b1d.md` first, then `defences/runW8b1d.md` (all sections and the coordinator note: the doubling grows, the obligations moved to 217 and 215) and the review `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8b1d-R2.md`.

## List, in order

1. `block_members` 217 (over `groupByWordW`, `countingSortUsizeW`, the doubling grows; it carries `N ≤ 2^14` and its post gives `PosW` with `PosOwned`).
2. `Bytecode::new` 215 (over 217 and `keccak_hash`: B1c proved only `hash_leaf`, so state `keccak_hash`'s no-abort contract as a hypothesis in a small module and say so; the IV preimage's `Vec<u8>` push loop uses a doubling grow).
3. Review nit R2-2 if budget remains: split `GroupByWordLoopB.loopC` into one lemma per branch, lowering its 8M heartbeats.

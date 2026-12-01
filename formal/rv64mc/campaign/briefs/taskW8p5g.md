# Wave 8, track P5 (layout), batch 7

Worktree `/home/devops/leanEthereum/leanVM-t4`, branch `formal/rv64mc-partial-p5g`, base `77efe3ae4`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p5g/DEFENCE.md`. Read `W8common.md` and `taskW8p5.md` first, then `defences/runW8p5f.md` (with its coordinator note; its dependency analysis) and the review `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8p5f-R1.md`. Build before each commit and check its exit status.

## List, in order

1. `Vec<Form>::spec_extend` 202 functionally (the clones' `FormIn [NEXT at entry, NEXT)`, over `cloneUsizeF` 165 and `Vec<Form>::reserve` 169).
2. `<[&[Form]]>::concat` 199.
3. `Flushes::counted` 198, then `memory` 197, `memory_if` 210, `memory_cols` 196, `Flushes::bytecode` 195 (which also calls 202 directly), following `state_step`'s pattern.

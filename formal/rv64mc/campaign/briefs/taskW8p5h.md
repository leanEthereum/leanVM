# Wave 8, track P5 (layout), batch 8

Worktree `/home/devops/leanEthereum/leanVM-t4`, branch `formal/rv64mc-partial-p5h`, base `baa15a86a`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p5h/DEFENCE.md`. Read `W8common.md` and `taskW8p5.md` first, then `defences/runW8p5g.md` (with its coordinator note; its plans for 210 and 195), `runW8p5f.md`, the review `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8p5g-R1.md`. Build before each commit and check its exit status.

## List, in order

1. `memory_if` 210, `Flushes::bytecode` 195.
2. The flush builders `flushes_set` 189, `flushes_jump` 191, `flushes_deref` 190, `flushes_arith` 188, `flushes_keccak` 187 (discharging the preconditions rows 197, 199, 202, 203, 204, 207, 209 say they owe), as budget allows.

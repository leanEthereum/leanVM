# Wave 8, track B1e (MainSpecB: layout), batch 10

Worktree `/home/devops/leanEthereum/leanVM-t7`, branch `formal/rv64mc-boolb-b1e10`, base `b5a804c36`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b1e10/DEFENCE.md`. Read `W8common.md`, `taskW8b1a.md` and `taskW8b1e.md` first, then `defences/runW8b1e9.md`, the review `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8b1e9-R1.md` (R9-1: split `BytecodeB.total`'s second run to drop its heartbeat raise), P5's functional builders (`Table/LayoutP8P5i`: `flushesSetF`, `flushesJumpF`, merged; 190, 188, 187 are in progress in track P5), and the `rv_closeT` pitfall in `campaign/PROVING.md`. Build before each commit and check its exit status.

## List, in order

1. R9-1, if cheap.
2. `flushes_set` 189 and `flushes_jump` 191 with no abort (over P5's functional contracts, as `MemoryB`).
3. `flushes_deref` 190, `flushes_arith` 188, `flushes_keccak` 187 as budget allows (state P5's functional contracts as hypotheses where they have not landed, and say so).

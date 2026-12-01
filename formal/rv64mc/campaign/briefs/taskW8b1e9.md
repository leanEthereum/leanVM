# Wave 8, track B1e (MainSpecB: layout), batch 9

Worktree `/home/devops/leanEthereum/leanVM-t7`, branch `formal/rv64mc-boolb-b1e9`, base `af203d269`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b1e9/DEFENCE.md`. Read `W8common.md`, `taskW8b1a.md` and `taskW8b1e.md` first, then `defences/runW8b1e8.md` (its `MemoryB` recipe) and P5's functional `memory_if` and `bytecode` (`Table/LayoutP8P5h`, merged). Build before each commit and check its exit status.

## List, in order

`memory_if` 210, `Flushes::bytecode` 195 (over P5's functional contracts, as `MemoryB`), then the flush builders `flushes_set` 189, `flushes_jump` 191, `flushes_deref` 190, `flushes_arith` 188, `flushes_keccak` 187 as budget allows (track P5 is proving them functionally at the same time on its branch: state their functional contracts as hypotheses where you need them before they land, and say so).

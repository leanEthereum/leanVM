# Wave 8, track P5 (layout), batch 9

Worktree `/home/devops/leanEthereum/leanVM-t4`, branch `formal/rv64mc-partial-p5i`, base `740915983`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p5i/DEFENCE.md`. Read `W8common.md` and `taskW8p5.md` first, then `defences/runW8p5h.md` (its route for the builders), `runW8p5g.md`, and rows 187 to 191, 197, 199, 202 to 204, 207, 209, 210 of `notes/status.md` (what the builders owe). Build before each commit and check its exit status.

## List, in order

The flush builders: `flushes_set` 189, `flushes_jump` 191, `flushes_deref` 190, `flushes_arith` 188, `flushes_keccak` 187 (`FlushesIn` of `Flushes::default()`, `FlushesBuildT.FInv` carrying the value, the callees by their functional contracts, the static column arrays from `DataRef.InData`), as budget allows; then a plan for `tables` 175.

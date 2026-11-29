# Wave 8, track B1e (MainSpecB: layout), batch 11

Worktree `/home/devops/leanEthereum/leanVM-t7`, branch `formal/rv64mc-boolb-b1e11`, base `a9775fb94`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b1e11/DEFENCE.md`. Read `W8common.md`, `taskW8b1a.md` and `taskW8b1e.md` first, then `defences/runW8b1e10.md` (the `pair_le` recipe), P5's functional `flushes_deref` and `flushes_arith` (`Table/LayoutP8P5j`, now merged), and the pitfalls in `campaign/PROVING.md` (closed `Nat` sums, `rv_closeT`). Build before each commit and check its exit status.

## List, in order

`flushes_deref` 190 and `flushes_arith` 188 with no abort (as 189 and 191), then a plan for `tables` 175 and `build_layout` 45 with no abort (`flushes_keccak` 187 has no functional contract yet: say what its no-abort contract will need).

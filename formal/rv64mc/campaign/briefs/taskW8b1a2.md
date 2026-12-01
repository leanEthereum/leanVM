# Wave 8, track B1a (MainSpecB: allocation and iterator leaves), batch 2

Worktree `/home/devops/leanEthereum/leanVM-t7`, branch `formal/rv64mc-boolb-b1a2`, base `a21fadc5d` (batch 1 merged). Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b1a2/DEFENCE.md`. Read `W8common.md` and `taskW8b1a.md` first (same rules and deliverables), then batch 1's defence `defences/runW8b1a.md` and its review `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8b1a-R1.md` (R1-6: `sites2.py` can miss call sites; check templates), B0's `defences/runW8b0.md`, the recipe in `notes/total-correctness.md`.

## List, in order

1. The iterator adapters and the rest of the row: 183, 142, 153, 106, 143, 212, 141, 110, 87, 171, 172, 64, over batch 1's `GrowOneB`, `ReserveB`, `CloneB`, `FromElem*B`.
2. The `Form` builders (159, 160, 168, 176, 202, 199) need a budget for nested `Form` sizes (batch 1's "Not done"): propose a size measure over `FormsT`/`VecFormT` (terms times monomial lengths) and prove it for as many as budget allows; if a functional bound from the layout is needed instead, say exactly which fact, so track P5 (layout) can state it.

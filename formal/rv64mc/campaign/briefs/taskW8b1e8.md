# Wave 8, track B1e (MainSpecB: layout), batch 8

Worktree `/home/devops/leanEthereum/leanVM-t7`, branch `formal/rv64mc-boolb-b1e8`, base `baa15a86a`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b1e8/DEFENCE.md`. Read `W8common.md`, `taskW8b1a.md` and `taskW8b1e.md` first, then `defences/runW8b1e7.md` (its "Not done": `counted`'s budget needs `concat`'s Model values), and P5's functional `concat`, `spec_extend`, `counted`, `memory`, `memory_cols` (`Table/LayoutP8P5g`, merged), which a no-abort contract takes through `HoldsT.of_holds_lower` for the values its budget reads. Build before each commit and check its exit status.

## List, in order

`spec_extend` 202 and `concat` 199 with no abort (budgets over the `Form`s' Model values, `FormSizeB`), `counted` 198, `memory` 197, `memory_cols` 196, `memory_if` 210, `Flushes::bytecode` 195, as budget allows.

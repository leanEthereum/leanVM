# Wave 8, track P5 (layout), batch 14: build_layout

Worktree `/home/devops/leanEthereum/leanVM-t4`, branch `formal/rv64mc-partial-p5n`, base the P5 batch 13 merge on `formal/rv64mc-safety`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p5n/DEFENCE.md`. Read `W8common.md` (all of it, with its rules at the end), then `defences/runW8p5l.md` (its plan for 45) and `runW8p5m.md` with its coordinator note, `campaign/scope-mainspec.md` (what `MainSpec` needs of the layout: `LayoutOk` of `buildLayoutRust`, proved at the Model by `buildLayoutRust_ok`), and the pitfalls in `campaign/PROVING.md`. Build before each commit and check its exit status.

## List, in order

1. `stack` 182 and `extend_trusted` 176 functionally (the bus blocks).
2. `build_layout` 45 functionally: `BuildLayoutT`'s parts re-run with values over `tables`' `LayoutP8P5m.tablesF` (strengthen `tables`' post to `FR` where a write below `NEXT` after `tables` returns needs it, as the 175 defence warns), its post the layout in memory equal to `Model.buildLayoutRust`'s, so that `LayoutOk` follows from `buildLayoutRust_ok`. Cut into parts against fixed join invariants; you may use up to four parallel subagents for disjoint parts.
3. Row updates for 188 to 191 to name their `…N`/`…R` theorems (review R1-4).

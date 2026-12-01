# Wave 8, track P5 (layout), batch 2

Worktree `/home/devops/leanEthereum/leanVM-t4`, branch `formal/rv64mc-partial-p5b`, base `9beff5588` (batch 1 merged). Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p5b/DEFENCE.md`. Read `W8common.md` and `taskW8p5.md` first (same rules), then batch 1's defence `defences/runW8p5.md` (all three rounds; its item-3 analysis) and reviews `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8p5-R1.md`, `review-w8p5-R2.md`, P4's defect patterns (`defences/runW8p4.md`).

## List, in order

1. Functional total contracts of `qkeccak_slot` 184 and `is_output_lane` 185, by `HoldsT.of_holds` from their class-A partial contracts and their total ones.
2. `stacked_blocks` 186: `StackedBlocksT`'s push loop with the filtered range in its invariant, elements kept by `GrownWords.Grown.word` or by `reserve`'s header-only frame.
3. `column_kappas` 181: also needs `TABLE_WIDTHS`'s contents (today an environment fact about its location only: add a contents fact checked on the image, as `Final/EnvFacts.lean` does, in a new module) and `keccak_shape`'s value.
4. `Flushes::pair` 200 (`Form` values through `memcpy` and `reserve`), then as many of `Form::term` 167, `Form::add` 193, `Form::add_scaled` 163 (its post must give `FormIn` or `FormT` for its result: `verify_bus_balance` 770 needs it for `Form::evaluate`'s second contract) as budget allows.

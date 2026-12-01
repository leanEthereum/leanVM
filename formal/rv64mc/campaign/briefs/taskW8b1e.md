# Wave 8, track B1e (MainSpecB: layout), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t7`, branch `formal/rv64mc-boolb-b1e`, base `3f7fd4fc4`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b1e/DEFENCE.md`. Read `W8common.md` and `taskW8b1a.md` first (same rules and deliverables, `Table` theorems in `Table/BoolB1e*.lean`), then `scope-mainspecB.md` (row "T5 layout", the longest track and the critical path), the B tracks' defences (`defences/runW8b0.md`, `runW8b1a.md`, `runW8b1a2.md` with its coordinator note on the `Form` shape bound, `runW8b1b.md`), and the `MainSpec` layout track's defences `runW8p5.md`, `runW8p5b.md`: its functional posts (`FormIn`, `CoordsIn`, `stackedBlocksRust`, `columnKappasRust`, `FlushesRust.pair`) are the value facts this track's no-abort contracts may take from `HoldsT.of_holds` instead of re-deriving them. Track P5 is proving the `Form` builders and flushes functionally at the same time (`taskW8p5c.md`): do not duplicate them; take their contracts as stated hypotheses where you need them before they land, and say so.

## List, in order

1. The leaves with panic sites and no allocation: `Table::count_columns` 177, `keccak_shape` 180, `n_constraints` 49, `jump_constraints` 148, `constant` 162, `Form::evaluate` 146 (over B1b's sums), `stack_offsets` 174, `Table::constraints` 145, `col` 179, `prod` 192.
2. `column_kappas` 181, `stacked_blocks` 186, `stack` 182, `bus_layout` 150, using B1a's allocation contracts and P5's functional posts.
3. A plan in the defence for `LayoutOk` (`build_layout`'s output facts every later track needs: placements' `variables ≤ stack_log`, column kappas, keccak shape), stated once in its own module against the Model, as far as budget allows.

# Wave 8, track B1e (MainSpecB: layout), batch 5

Worktree `/home/devops/leanEthereum/leanVM-t7`, branch `formal/rv64mc-boolb-b1e5`, base `a88308a31`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b1e5/DEFENCE.md`. Read `W8common.md`, `taskW8b1a.md` and `taskW8b1e.md` first, then `defences/runW8b1e4.md` (its coordinator note lists the functions below `tables` with no no-abort contract), `runW8b1e3.md`, B1d's doubling grows (`Table/BoolB1d3.growOne*D`, on its branch `formal/rv64mc-boolb-b1d`, not yet merged: state what you need as a hypothesis if you need one before it lands), and the `MainSpec` layout track's functional contracts (`Table/LayoutP8P5*`: `FormIn`, `SelfV`, `CoordsIn`), which a no-abort contract may take through `HoldsT.of_holds_lower`. Track P5 is proving 211, 203, 209 and the flushes functionally at the same time: do not duplicate; take their functional facts as stated hypotheses where needed and say so.

## List, in order

`keccak_cell_lanes` 208, `Form::add` 193 and `Form::add_scaled` 163, the `Form::sum`s 204, 207, 211, 203, `layout_limb` 209, then the `Flushes::*` helpers 200, 198, 194, 205, 197, 210, 196, 195, as budget allows.

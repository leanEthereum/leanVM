# Wave 8, track P6 (bus), batch 7: verify_bus_balance

Worktree `/home/devops/leanEthereum/leanVM-t11`, branch `formal/rv64mc-partial-p6g`, base the P6 batch 6 merge on `formal/rv64mc-safety`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p6g/DEFENCE.md`. Read `W8common.md` (all of it, with its rules at the end, above all the two-sided contract rule), then `defences/runW8p6f.md` (48's corrected statement `BusBalW/Defs.FnTB`), `runW8p6e.md` (152's `GkrW.FnT`), `runW8p3p.md` (`Bytecode::evaluate`'s `EvalData` at site 344), `notes/walk-obligations.md`, the no-abort plan for 48 in `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b2c5/DEFENCE.md` (its cut points and four-way split also suit a functional re-run of `BusBalT`'s 60 parts), and the pitfalls in `campaign/PROVING.md`. Build before each commit and check its exit status.

## List, in order

1. 48's functional join invariants fixed in a definitions file (a `Rest`-style run equality against `Model.verifyBusBalanceRust`, the claims, totals and forms as Model values), and the prologue.
2. 48's parts re-run with values against them (up to four parallel subagents, disjoint parts), through 152's `GkrW.FnT`, 161's `bytecodeEvaluateF` (discharging `EvalData`), 155's, 158's, 130's and 153/154's functional contracts; `total : FnTB`, `Table` theorems, two-sided.

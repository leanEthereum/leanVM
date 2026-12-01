# Wave 8, track P6 (bus), batch 6

Worktree `/home/devops/leanEthereum/leanVM-t11`, branch `formal/rv64mc-partial-p6f`, base the P6 batch 5 merge on `formal/rv64mc-safety`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p6f/DEFENCE.md`. Read `W8common.md` (all of it, with its rules at the end, above all the two-sided contract rule), then `defences/runW8p6e.md` with its coordinator note (`GkrW.FnT`; the 54 groundwork `TableSumcheckW/Defs`, `Run`; the values each cut must carry; the `dot` finding), `runW8b2c4.md` (54's no-abort parts and join invariants, which a functional re-run can follow), and the pitfalls in `campaign/PROVING.md`. Build before each commit and check its exit status.

## List, in order

1. A second `dot` contract adding `xs.length = ys.length` to its post (or stating the Model's `none` on unequal lengths), as the 54 finding needs; the widths table equal to `tableWidthsRust`; a public `constraints` length lemma.
2. `table_sumcheck` 54 functionally: its 15 parts re-run with values against `TableSumcheckW/Defs`' `FnT` (up to four parallel subagents for disjoint parts against fixed invariants), and the bridge from `specW` to `TableSumcheck.specR`.
3. `verify_bus_balance` 48 functionally, as far as it goes, over 152's `GkrW.FnT`, 54's and the bus leaves' functional contracts (`BusR.PreR`/`specR`, two-sided).

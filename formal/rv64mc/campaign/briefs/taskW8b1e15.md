# Wave 8, track B1e (MainSpecB: layout), batch 15

Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-boolb-b1e15`, base the B1e batches 12 to 14 merge on `formal/rv64mc-safety`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b1e15/DEFENCE.md`. Read `W8common.md` (all of it, with its rules at the end), then `defences/runW8b1e12.md` (batch 12's plan for 175 and 45, batch 14's `kTC`, the coordinator note), `defences/runW8p5l.md` (`tables`' functional proof and its parts, which a no-abort re-run can follow), and the pitfalls in `campaign/PROVING.md`. Build before each commit and check its exit status.

## List, in order

1. The missing leaves: `memset` and `keccak_f` keeping `NEXT` with heap use 0 (`HoldsT.within` with budget 0 over their total contracts).
2. `tables` 175 with no abort: its budget the sum of its callees' (`setB`, `DT`, `JT`, `arT (bcA 0#64)`, `arT (bcA 1#64)`, `from_elem`, `alloc`, and 187's additive `kTC bcK`, not the vacuous `kT`), discharging the builders' `Fits` at their sites; the budget proved below `2^30` in `BoolB1eFits`.
3. `build_layout` 45 with no abort, as far as it goes (`NEXT` in both loops' invariants; its budget below `2^30`).

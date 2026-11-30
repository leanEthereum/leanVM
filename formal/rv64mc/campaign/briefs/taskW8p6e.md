# Wave 8, track P6 (bus), batch 5

Worktree `/home/devops/leanEthereum/leanVM-t11`, branch `formal/rv64mc-partial-p6e`, base the P6 batch 4 merge on `formal/rv64mc-safety`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p6e/DEFENCE.md`. Read `W8common.md` (all of it, with its rules at the end), `taskW8p6.md`, then `defences/runW8p6.md` (batch 1's plan for 54, 152 and 48), `runW8p6c.md`, `runW8p6d.md`, `runW8p3m.md` (`sumcheck`'s functional `FnT`, `TranscriptAt.reproof`), `runW8b2c2.md` (152's no-abort proof and its parts, which a functional re-run can follow), and the pitfalls in `campaign/PROVING.md`. Build before each commit and check its exit status.

`sumcheck` 85 (`Table/TranscriptP8P3m`), `eq_kernel` 137, `from_elem::<E>` 58, `stack_offsets` 174 and `bus_layout` 150 are now functional.

## List, in order

1. `verify_gkr_grand_products` 152 functionally: a spec against `Model.verifyGkrRust` if none exists (a second spec beside any existing one), then `GkrT`'s parts re-run with values. The GenericShunt monomorphs 171 and 172 functionally first if 152 needs them.
2. `table_sumcheck` 54 functionally, as far as it goes.

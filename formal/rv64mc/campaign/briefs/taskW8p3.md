# Wave 8, track P3 (field sums and small WHIR leaves), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t6`, branch `formal/rv64mc-partial-p3`, base `bff4ac1c6` (track P0's head; under review, so build on it but do not edit its files). Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p3/DEFENCE.md`. Read `W8common.md` first, then P0's defence `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p0/DEFENCE.md` (its recipe), `scope-mainspec.md` (Appendix A for each function's callees and class), `notes/status.md`'s Field and Whir families.

Each item: a spec against the Model where none exists (class D; check it at every call site with `python3 campaign/scripts/sites2.py`), or the existing class-C spec (track P4 is auditing those at the same time: if a spec does not fit the template or a call site, write a corrected second contract and say so), then the proof at the image with its `Table` theorem. The total proofs (`notes/total-status.md`'s module column) give each function's skeleton.

## List, in order

1. The `E::sum` closures whose callees are all class A: 18, 26, 27, 29, 30, 31, 33, 34 (`scope-mainspec.md` Appendix A); then 24, 32 over them.
2. `fold_row` 83, `ring_weight` 103 (then `StackWeight::evaluate` 99 and `RingWeight::evaluate` 100 hypothesis-free, with P0's `eq_above` windowed contract), `Subspace::at` 79.
3. `derive_config` 75.

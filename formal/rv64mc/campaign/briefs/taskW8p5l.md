# Wave 8, track P5 (layout), batch 12

Worktree `/home/devops/leanEthereum/leanVM-t4`, branch `formal/rv64mc-partial-p5l`, base the P5 batch 11 merge on `formal/rv64mc-safety`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p5l/DEFENCE.md`. Read `W8common.md` (with its heartbeat and ledger rules at the end), then `defences/runW8p5k.md` with its coordinator note, the review `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8p5k-R1.md`, and the pitfalls in `campaign/PROVING.md`. Build before each commit and check its exit status.

## List, in order

1. `tables` 175 functionally: `TablesT`'s run with values, over the six builders' functional contracts, `Table/FieldP8P3k.fromElemEF` for `from_elem::<E>`, `keccak_f`'s value through `memset`'s corrected contract, the `memcpy` wrapper 227, the padding lengths from `TABLE_WIDTHS`. Cut it into parts against fixed join invariants if the run is long.
2. Then what `build_layout` 45 needs functionally beyond `tables`, as a plan, or begun.

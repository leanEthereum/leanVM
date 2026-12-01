# Wave 8, track P6 (bus), batch 3

Worktree `/home/devops/leanEthereum/leanVM-t11`, branch `formal/rv64mc-partial-p6c`, base the P6 batch 2 merge on `formal/rv64mc-safety`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p6c/DEFENCE.md`. Read `W8common.md` (with its heartbeat and ledger rules at the end), `taskW8p6.md`, then `defences/runW8p6b.md` (its plans for 158, 174 and 150, and the coordinator note), the review `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8p6b-R1.md`, and the pitfalls in `campaign/PROVING.md`. Build before each commit and check its exit status. Measure heartbeats with `#count_heartbeats`, never by bisection.

## List, in order

1. The framework closure 158 functionally, per the plan: a ghost-free functional `dot` contract from `DotSafeT.PreS`, then `FrameworkT.total_raw` re-run cut at each `dot` call, each part carrying the stack arrays as Model lists; post `frameworkRust … = some fp ∧ EListAt m' ptr (fp.map limbs)`.
2. `stack_offsets` 174 functionally.
3. `bus_layout` 150 functionally, as far as it goes.

# Wave 8, track P3m (transcript), batch 2

Worktree `/home/devops/leanEthereum/leanVM-t9`, branch `formal/rv64mc-partial-p3m`, base the P3l merge on `formal/rv64mc-safety`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p3m/DEFENCE.md`. Read `W8common.md` (with its heartbeat and ledger rules at the end), then `defences/runW8p3l.md` (its routes for 85 and 61), the review `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8p3l-R1.md`, and the pitfalls in `campaign/PROVING.md` (above all the kernel deep-recursion one). Build before each commit and check its exit status. Measure heartbeats with `#count_heartbeats`.

`sumcheck` 85 is the main blocker of tracks P2 (`verify_layer`'s `PartsB`/`PartsC`) and P6 (54, 152): do it first and keep its contract in the shape those callers need (`Sumcheck.specS`'s post with values, functional total `FnT` plus windowed `specW` by `ofT`).

## List, in order

1. `sumcheck` 85 functionally against `Sumcheck.specS`, per the route: `SumcheckT` re-run with a `Total.loop` invariant carrying the fold state and the transcript state; each round through `SumcheckRoundPolyW.FnT`, `sample` (total and partial combined) and `PolyEvalOwnT`; `OffStack` from each element's `Live ∨ InStatic`. Commit it as soon as it closes.
2. `ring_switch` 61 against `switchSpecR`, by P3h's route with `TranscriptFrameW.frameO`/`frameS` (or `TrW` where a stored block intervenes).

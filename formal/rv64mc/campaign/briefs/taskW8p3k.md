# Wave 8, track P3k (transcript and field leaves), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t9`, branch `formal/rv64mc-partial-p3k`, base `4cb64be3c`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p3k/DEFENCE.md`. Read `W8common.md` first, then `defences/runW8p3j.md`, `runW8p3h.md` (74's plan; the transcript kept across allocating callees' frames), P4's `defences/runW8p4.md` (`SumcheckS`), and the `rv_closeT` pitfall in `campaign/PROVING.md`. Probes go under the scratchpad. Build before each commit and check its exit status.

## List, in order

1. `Scaled::new` 96 functionally (`Spec/Field/Scaled` `newSpec`), which makes rows 90 and 93 unconditional.
2. `sumcheck_round_poly` 107 and `sumcheck` 85 against `SumcheckS` (the transcript's `TranscriptAt` kept across `alloc` and `concat`'s frames).
3. `ring_switch` 61 against `switchSpecR`, as budget allows.

# Wave 8, track P3l (transcript sumchecks and ring switch), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t9`, branch `formal/rv64mc-partial-p3l`, base `aa1bacea7`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p3l/DEFENCE.md`. Read `W8common.md` first, then `defences/runW8p3k.md` (its route for 107 and 85: the missing lemma keeping `TranscriptAt` across a callee's `Frame`), `runW8p3h.md` (`ring_switch`'s route), P4's `defences/runW8p4.md` (`SumcheckS`, `switchSpecR`), and the `rv_closeT` pitfall in `campaign/PROVING.md`. Probes go under the scratchpad. Build before each commit and check its exit status.

## List, in order

1. A lemma keeping `TranscriptAt` across a callee's `Frame` (from `Frame.keeps_live`/`keeps_above`: the transcript is the caller's and its stream predates the call), in its own module.
2. `sumcheck_round_poly` 107 and `sumcheck` 85 against `SumcheckS`.
3. `ring_switch` 61 against `switchSpecR`.

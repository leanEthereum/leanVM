# Wave 8, track P3j (WHIR and transcript leaves), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t9`, branch `formal/rv64mc-partial-p3j`, base `e5e2e5a1e`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p3j/DEFENCE.md`. Read `W8common.md` first, then `defences/runW8p3i.md` (its routes for 84 and 90), `runW8p3h.md` (74's plan), `runW8p2h.md` (the aligned grow chain, `next_scalars`), P4's `defences/runW8p4.md` (`SumcheckS`). Probes go under the scratchpad. Build before each commit and check its exit status.

## List, in order

1. `from_elem::<Option<E>>` 84, `multilinear_eval::<E>` 90.
2. `<[Vec<E>]>::concat` 110 functionally, then `sumcheck_round_poly` 107 and `sumcheck` 85 against `SumcheckS`.
3. The Model-side lemmas of 74's plan (batch B2), as budget allows.

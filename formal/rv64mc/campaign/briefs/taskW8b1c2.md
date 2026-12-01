# Wave 8, track B1c (MainSpecB: transcript and Merkle), batch 2

Worktree `/home/devops/leanEthereum/leanVM-t8`, branch `formal/rv64mc-boolb-b1c2`, base `4861555ab`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b1c2/DEFENCE.md`. Read `W8common.md`, `taskW8b1a.md` and `taskW8b1c.md` first (same rules and deliverables), then batch 1's defence `defences/runW8b1c.md` and review `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8b1c-R1.md` (its nits R1-1 to R1-6: fold them in where they touch your work, e.g. move `StreamPlaced` to a `PreBP`), B1a's `defences/runW8b1a2.md`.

## List, in order

1. `next_scalars` 44 (the quadratic budget is acceptable: the review checked the counts), over a `next_scalar` contract without `StreamPlaced` (`NextScalarB.kept`).
2. `sumcheck_round_poly` 107 and `sumcheck` 85 (`Ground false`, `count ≥ 2`, zero grind bits).
3. `merkle` 78 (`loop3` carries `NEXT ≤ NEXT₀ + j·(32·leaf_words + 32)` across `root` calls; `coll_ok` checks `Fits`).
4. The GenericShunt adapters B1a left for want of these: 212 (over `next_scalar`), 171 (over `next_scalars`).

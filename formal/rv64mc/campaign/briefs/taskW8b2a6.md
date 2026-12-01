# Wave 8, track B2a (MainSpecB: WHIR), batch 6

Worktree `/home/devops/leanEthereum/leanVM-t8`, branch `formal/rv64mc-boolb-b2a6`, base the B2a batch 5 merge on `formal/rv64mc-safety`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b2a6/DEFENCE.md`. Read `W8common.md`, `taskW8b1a.md` and `taskW8b2a.md` first, then `defences/runW8b2a5.md` (its "Not done": what 74's parts need, in order, with every call site's step), the review `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8b2a5-R1.md`, `Proof/Whir/VerifyWhirB/Defs.lean`, and the `rv_closeT` and closed-`Nat`-sum pitfalls in `campaign/PROVING.md`. Build before each commit and check its exit status.

## List, in order

1. The sealed per-part extension of `verify_whir`'s closure 74 (`BaseB` with the budget left at the current level, `GluedB L alphas.len`, `sp_base`), fixed first as the parts' join invariants, as B2b batch 4 did in `VerifyLayerB/Defs`.
2. B twins of 74's parts, in template order, each with the `_eq` lemma of its call's registers (this checks `vwN`'s argument mapping) and `GOk` for each pushed claim (the OOD point's length from `ReadOodB.PostB`). As many as fit; you may use up to four parallel subagents for disjoint parts against the fixed invariants, each told the build rules.
3. If 74 closes: `total`, `preB_lower`, `within`, its `Table` theorems, then 66.

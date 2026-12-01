# Wave 8, track B2a (MainSpecB: WHIR), batch 5

Worktree `/home/devops/leanEthereum/leanVM-t8`, branch `formal/rv64mc-boolb-b2a5`, base the B2a batch 4 merge on `formal/rv64mc-safety`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b2a5/DEFENCE.md`. Read `W8common.md`, `taskW8b1a.md` and `taskW8b2a.md` first, then `defences/runW8b2a4.md` (its plan for 74 and 66), the review `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8b2a4-R1.md`, and the `rv_closeT` and closed-`Nat`-sum pitfalls in `campaign/PROVING.md`. Build before each commit and check its exit status. Measure every heartbeat raise (`#count_heartbeats` in a copy) and set it at about 1.5x the use; never copy a limit from the T proof unmeasured.

## List, in order

1. `read_ood` 47 with no abort, in the shape of `RingSwitchB`.
2. `verify_whir`'s main closure 74: `VerifyWhirB/Defs` (a closed-form heap budget over `derive_config`'s output, the tag and the stream carried through the level loop, a `GluedOk` invariant over the glued claims giving `GluedWeight::evaluate` 89's precondition and the `point[fold_start..]` bounds), then B twins of 74's parts, as many as fit. Note that 88 and 86 are called from 74 (steps 815 and 730), and 66 enters only through `StackClaimsOk stack_log`; `loBudget` over-counts `ext_row`'s arm by `32 len` per query, tighten only if 74's total needs it.

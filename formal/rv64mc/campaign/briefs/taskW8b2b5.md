# Wave 8, track B2b (MainSpecB: Keccak), batch 5

Worktree `/home/devops/leanEthereum/leanVM-t10`, branch `formal/rv64mc-boolb-b2b5`, base the B2b batch 4 merge on `formal/rv64mc-safety`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b2b5/DEFENCE.md`. Read `W8common.md`, `taskW8b1a.md` and `taskW8b2b.md` first, then `defences/runW8b2b4.md` (its plan for `verify_keccak` 60), the review `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8b2b4-R1.md` (R1-3: the copy is eleven words, `0x560..0x5b8 -> 0xf0..0x148`; R1-4: `step < depth` needs both the `geu` test at step 289 and the `ne x20 x26` test at step 325), and the `rv_closeT` and closed-`Nat`-sum pitfalls in `campaign/PROVING.md`. Build before each commit and check its exit status.

## List, in order

1. `verify_keccak` 60 with no abort, per the plan: `PreB` (`depth = 12` from `verify_execution`), `vkBudget`, the layer loop's invariant, `PostB` for `walk`; `total`, `preB_lower`, `within`, `Table/BoolB2b5`.
2. Then a plan for `walk`'s Keccak part, if 60 closes.

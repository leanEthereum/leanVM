# Wave 8, track P2m (Keccak GKR), batch 5

Worktree `/home/devops/leanEthereum/leanVM-t10`, branch `formal/rv64mc-partial-p2m`, base the P3m merge on `formal/rv64mc-safety`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p2m/DEFENCE.md`. Read `W8common.md` (all of it, with its rules at the end), then `defences/runW8p2l.md` and `runW8p2k.md` (`Rest`, the parts so far), `defences/runW8p3m.md` with its coordinator note (`sumcheck`'s `FnT`, `TranscriptAt.reproof`, the `.rodata` `OptionsAt` fact), the review `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8p3m-R1.md` (its Q3: `PreS` at 210 and 224), and the pitfalls in `campaign/PROVING.md`. Build before each commit and check its exit status.

`sumcheck` 85 is now functional (`Table/TranscriptP8P3m.sumcheckF`), which unblocks `verify_layer`'s remaining parts.

## List, in order

1. `verify_layer` 138: `PartsB`, `PartsC` (through `SumcheckW.FnT`), `PartsD`, then `total` and its `Table` theorems against the corrected `Check.FnTS` (with `step < 2^63`), carrying `Rest` to the return. Discharge or state as a data hypothesis the `.rodata` `OptionsAt` fact at 224, 288 and 450.
2. `open` 139 functionally.
3. `verify_keccak` 60 functionally, as far as it goes (its layer loop over 138's contract).

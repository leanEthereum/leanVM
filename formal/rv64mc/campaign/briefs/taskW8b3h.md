# Wave 8, track B3h (MainSpecB): main with no abort

Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-boolb-b3h`, base `96357f397` on `formal/rv64mc-safety`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b3h/DEFENCE.md`. Read `W8common.md` (all of it, with its rules at the end), `Final/MainSpecB.lean` (the target `MainSpecB` and `MainStopB`: `main` stops with `a0 = 2` only on an input that does not decode), `Final/HeadlineW.lean` (`rv64_boolVerdict_w` takes `MainSpecB`), `campaign/scope-mainspecB.md` (`main`'s decoder), `campaign/defences/runW8b3c.md` (the decoder lemmas `Model/Extra/MainDecode`, `Proof/MainB/DecodeAt`), `runW8b3a.md` (`Input::word`/`digest` and `shortStop`; the `main` plan), `notes/walk-obligations.md` (what `main` owes `walk`, `Bytecode::new`, `Input::digest`), the existing `main` proofs (`Proof/Main*`, `MainT`), and the pitfalls in `campaign/PROVING.md`. Build before each commit and check its exit status.

## List, in order

1. The lemma converting `Bytecode::new`'s `BPos` into `walk`'s `PosW` below `min(len, 2^14)`; `main`'s budget, proved within `heapEnd - heapStart` (not `2^30`: about 1.116e9 with `wB`).
2. `main` 7 with no abort but `MainStopB` (abort `2` only where `decodeInput words = none`): `MainT`'s cuts extended with `DecodeAt`, the `NEXT` prefix and what `walk`'s `PreB` needs; parts over the callees' no-abort contracts (`Input::digest` by `shortStop`, `Bytecode::new`'s, `verify_execution`'s `verifyExecutionB`); every abort of `main` mapped to a decoder abort (`DecodeAt.abort`). Up to four parallel subagents for disjoint parts.
3. The `MainSpecB` instance at the image, so that `rv64_boolVerdict_w`'s second hypothesis is discharged.

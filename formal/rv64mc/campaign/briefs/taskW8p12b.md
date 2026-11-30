# Wave 8, track P12 batch 2: MainSpecW restricted to the headline's inputs

Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-partial-p12` (continue it, head `f66266a49`). Defence: append to `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p12/DEFENCE.md`. Read `W8common.md`, the review `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8p12-R1.md` (F1, F2), `EndStatement.lean` (`SafeVerdict`, `BoolVerdict`: inputs of fewer than `maxInputWords = 2^16` words), `Final/End.lean`, `Final/HeadlineW.lean` (`rv64_sound_w`, `sound_of_main_w`), `Final/MainSpecBProof.lean`, and `campaign/defences/runW8b3h.md` (`main`'s no-abort cuts carry the heap budget `Tb` for inputs under `2^16` words).

**Coordinator's decision on F2.** The headline theorems only cover inputs of fewer than `2^16` words, so prove `main`'s functional contract for those inputs only: a new statement beside `MainSpecW` (no existing statement changes), with new Final glue to `SafeVerdict image` and `BoolVerdict image` (a restricted `sound_of_main_w`; `Sound` over all inputs is not this route's target).

**F1.** `verify_execution`'s functional contract needs `bc.len < 2^64` (`CtxF`); `Execution.specAlC`/`specAlCW` as copied are false. Delete the copied `Spec/Walk/ExecutionC.lean` from this branch, or leave it unused and say so; the hypothesis is now track P11's combined form (below).

## List, in order

1. `MainSpecWR`: `MainSpecW` with `words.length < maxInputWords` in its precondition; the glue `rv64_safeVerdict_wr : MainSpecWR … → SafeVerdict image` and `rv64_boolVerdict_wr` (with `mainSpecB_image`), via a restricted `sound_of_main_w`, in a new `Final/` file.
2. `main`'s proof restated for `MainSpecWR`, its hypothesis track P11's combined `verify_execution` contract: precondition `PreAl ∧ PreT ∧ CtxB ∧ CtxF` (`CtxB` is `walk`'s no-abort context: the stream `Placed`, `BytecodeAt`, `PosW`, `Fits wB`; `CtxF` is `bc.len < 2^64`). Take it as one named hypothesis with exactly P11's statement (ask the coordinator for it if P11 has not fixed it; meanwhile state it as above). At the call, discharge `PreT` (from `veSealedW`), `CtxB` (from B3h's budget: `Tb + wB ≤ 0x78000000`, `BcW.walk` for `PosW`), and `CtxF` (`Model.newRust_length`).
3. The image instances conditional on that one hypothesis; fix `notes/walk-obligations.md` and status row 7.

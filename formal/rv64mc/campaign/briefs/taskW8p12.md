# Wave 8, track P12 (MainSpecW): main functionally

Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-partial-p12`, base `be814aea5` on `formal/rv64mc-safety`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p12/DEFENCE.md`. Read `W8common.md` (all of it, with its rules at the end, including the memory rule and the two-sided contract rule), `Final/MainSpec.lean`, `Final/HeadlineW.lean` (`MainSpecW`, `rv64_safeVerdict_w`, `rv64_boolVerdict_w`), `Final/MainSpecBProof.lean` (`rv64_boolVerdict_of_w`), `campaign/scope-mainspec.md`, `campaign/scope-completeness.md` (Sections 4 and 6: `main` should be proved once with post `MainPost ∧ PostC` if it costs little), `campaign/defences/runW8b3c.md` (the decoder lemmas: `Tracks.agrees`, `done_nil`) and `runW8b3h.md` (`main`'s no-abort cuts and parts, reusable), `notes/walk-obligations.md`, and the pitfalls in `campaign/PROVING.md`. Build before each commit and check its exit status.

`walk` and `verify_execution`'s combined functional contract (`specAlCW`, two-sided) is being proved in parallel (track P11, branch `formal/rv64mc-partial-p11`); take `verify_execution`'s contract as one named hypothesis with exactly that statement until it merges.

## List, in order

1. `MainSpecW`'s proof plan and cuts: `main`'s functional run over B3h's cuts (which already carry the decoder `DecodeAt`), the decoded values at the call of `Bytecode::new` (its two-sided `ResultBytecodeAt`) and of `verify_execution`.
2. `main` 7 functionally: `MainPost` (`a0 = 0 → Verdict words`), through `Tracks.done_nil` and the decoded components, and, if cheap, also `PostC` for completeness (`a0 ≠ 0` on a decodable input implies the Model rejects).
3. The `MainSpecW` instance at the image, conditional on the named `verify_execution` hypothesis; `rv64_safeVerdict_w` and `rv64_boolVerdict_w` then conditional on that one hypothesis.

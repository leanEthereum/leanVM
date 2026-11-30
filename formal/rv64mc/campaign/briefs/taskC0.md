# Completeness, batch C0: statement, glue, bytecode validity, and the strictness survey

Worktree `/home/devops/leanEthereum/leanVM-t4`, branch `formal/rv64mc-complete-c0` (from `formal/rv64mc-safety` at `d5a2af5ea`). Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runC0/DEFENCE.md`. Read `W8common.md`, `PROVING.md`, and `campaign/scope-completeness.md` (the user chose option (a), recorded at its top).

## Where we are

`SafeVerdict image` and `BoolVerdict image` are proved with no hypothesis (`Final/MainSpecWRProof.lean`). Its `mainWRT_image` already gives the binary side of completeness: on a decodable input under `2^16` words, `main` returns with no abort, `a0 ∈ {0,1}`, and `a0 = 0 ↔ MainW.MainAcc words` (`Proof/MainW/Cuts.lean`: `decodeInput words = some (bc, pi, pf) ∧ Model.mainVerdictRust (bc.map BF64.toBitVec) (Model.digestBits pi) pf = true`). So no new machine-code contract should be needed. What is left is the Model side: the statement's `verify` accepting implies `mainVerdictRust = true` (`Model/Walk.lean`, `mainVerdictRust`, the converse of `mainVerdictRust_sound` and `walkRust_sound`).

## List, in order

1. **Trusted statement** (the user's decision (a)): add `CompleteVerdict` to `EndStatement.lean`, beside `BoolVerdict`, as in the scope's Section 1.2. Change nothing else in that file. Keep it minimal and in the file's style; a reviewer must be able to check it against `SafeVerdict`.
2. **Final glue**: in a new `Final/` file, `rv64_completeVerdict_of (hM : ModelComplete) : CompleteVerdict image`, from `mainWRT_image` and `Halts`' uniqueness/determinism (look at how `Final/HeadlineWR.lean` and `Final/EndT.lean` get `Halts` from a `HoldsT`). `ModelComplete` is one named `Prop` in Model terms only: for every `program pi pf` with `verify (bytecodeWords program) pi pf = true`, `mainVerdictRust` of the decoded objects is `true` (state it in whatever form `decodeInput`'s outputs and `digestBits` need; it must be a pure Model statement, no machine state). Pin axioms.
3. **Bytecode validity**: prove `newRust` succeeds on `bytecodeWords program` (`validEncodingRust` of it, the scope's Section 0 reading of `LeanIsa.lean`), so `mainVerdictRust` reduces to `verifyExecutionRust … isSome`. Also any length/size side condition it needs (`2^16` words bounds everything).
4. **Strictness survey and prototype** (the scope's risk 1, the most serious): `ModelComplete` is false if the Rust Model rejects anything the statement's verifier accepts. Go through `walkBodyRust` in order (`Model/Walk.lean`) against `formal/Statement/LeanVmVerifier.lean`'s verifier and list every check the Rust Model makes that the statement does not, or makes more strictly (`u64` wrap, range checks in `build_layout`/`walk`, `finish`'s consumption checks, `Sponge::absorb`'s assert, `leafIndex < 2^64` as in `mainVerdictRust_sound`'s hypothesis, the bytecode encoding). For each, say whether it is implied for inputs that decode from fewer than `2^16` words, and how. Then prove, as the prototype, the converse (`Comp`, `Model/Transcript.lean`'s pattern) of the first step, `announcedRust`/`buildLayoutRust`, against the statement. If any check is not implied (a real counterexample), stop that item and report it with a concrete witness: it decides whether `CompleteVerdict` is provable at all.
5. **Plan**: write `campaign/plan-completeness.md`: the remaining `Comp` steps in `walkBodyRust` order, each with what it rests on, its size, and how to split them into parallel tracks (two to four).

## Rules

- `EndStatement.lean` is trusted: only the one new definition. No other existing statement changes.
- Builds: changed modules only, `timeout 3600`, log, check rc; at most one heavy build at a time; check `free -g` first. No `sorry`, no axioms, no `native_decide`.
- Commit coarsely (one commit per finished item, amend your fix-ups), ending with `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`. If git lacks an identity, pass `-c user.name=scaraven -c user.email=sc4raven@gmail.com`; never change git config. Never push.
- No em or en dashes; no measurements in comments; lines at most 120 characters.

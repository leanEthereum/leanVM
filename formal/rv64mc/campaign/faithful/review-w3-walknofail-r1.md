# Review: commit 5acc638075 (walkNoFail), round 1

Scope: `git show 5acc638075`, the two new files `Rv64mcFaithful/ProofF/Walk/Obligations/NoFail.lean` and `BusNoFail.lean`, on `formal/rv64mc-faithful-ww2`.

## Verdict

No blocking or high finding. The theorems prove E's frozen propositions exactly, and B's four are typed by `Bus/Obligations/Defs.lean`'s propositions. The findings are duplication and hygiene.

## Checks run

- Build: `lake build Rv64mcFaithful.ProofF.Walk.Obligations.NoFail` is green with no warnings. Both files elaborate in about 3.5 s each under the profiler, with nothing over the 500 ms threshold reported as a hotspot.
- Fidelity probe: a scratch file holding E's `Walk/Stages.lean` verbatim from `e50c32ead9` (its definitions in namespace `Rv64mc.ProofF.Walk`), plus E's four `Bool.lean` obligation definitions verbatim, importing `NoFail`. These all typecheck:
  `example : WalkNoFailObligation := walkNoFail`, the same for `Memory0VarsObligation`/`memory0Vars`, `EvalsShapeObligation`/`evalsShape` and `ExtendColumnsObligation`/`extendColumns`, and `Bus.Obligations.{LayoutBlocks,FormsIndex,EvaluateNew,VbbNoFail}Obligation` against `layoutBlocks`, `formsIndex`, `evaluateNew` and `vbbNoFail`. So each primed proposition is definitionally E's, not a weaker one. Every dependency of Stages (the Model, `VerifyBusBalance`, `TableSumcheck/Defs`, `VerifyKeccak/Defs`, `StackedOpening/Contract`, `Shared/Contracts`, `Bus/Obligations/Defs`) is byte-identical between `e50c32ead9` and `5acc638075`. E has not changed `Stages.lean` or `Obligations/` since `e50c32ead9` (t14 HEAD `b59c2d954f`).
- Textual: `walkT0'` through `stE'` and the four obligations match E's text token for token. `claimsOf'`, `stackClaimsOf'` and `vsoRegs'` (`NotVsoFail.lean`) match too.
- Separability: the import closure of `NoFail` (217 modules) has no `Rv64mc/Model/Complete*` module, and no `Ok`, `Safe` or `Complete` module.
- Hygiene: no `sorry`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`, `set_option` or heartbeat raise. No line over 120 characters, no em or en dash, no measurement in a comment.
- Vacuity: the hypotheses (`newRust words = some bc`, `words.length < 2^24`, `buildLayoutRust … = some l` with six rows, `stE' … = some …`, `t.Inv`, ground `none`) are reachable on a real run. No conclusion is trivially true: each proof case-splits every disjunct of `walkFail'` and of `VerifyBusBalanceFail`. `walkT0_ground0` closes by `rfl` only because `SpongeRust.new` starts with no ground, which is the intended fact. `vbbNoFail` drops `t.Inv`, so it proves something stronger than asked.

## Findings

1. **medium**, `NoFail.lean:252, 280, 372, 259`, `BusNoFail.lean:455-470, 573-607`: copies of lemmas that `NotVsoFail.lean` already has, privately. That file is in this commit's import closure. The pairs, this commit's then the existing one:
   - `not_readOodFail'` / `not_readOodFail` (`NotVsoFail.lean:109`)
   - `powersM_length'` / `powersM_length` (`:867`)
   - `returns_mapM_idx'` / `returns_mapM_idx` (`:699`)
   - `returns_announced'` / `returns_announced` (`:939`; the existing one is stronger, with extra rate and `stack_log` bounds)
   - `sumcheck_len` / `sumcheck_length` (`:168`)
   - `two_pow_le_log2Ceil'` / `two_pow_le_log2Ceil` (`:353`)
   - `stackFold_snd'` / `stackFold_snd` (`:365`)
   - `le_stackOffsets'` / `le_stackOffsets` (`:374`)
   
   They add about 110 lines. Failure scenario: a later change to `stackOffsetsRust`, `powersM` or the announced step must be repaired in two places, and the two copies drift. The untracked `Walk/Obligations/LayoutColumns.lean` and `WalkBudget.lean` in the worktree carry a third copy of several of them. Fix: drop `private` in `NotVsoFail.lean`, or move these lemmas to `Shared/Lemmas/`, and reuse them.

2. **medium**, `NoFail.lean:442` and `BusNoFail.lean:472`: `mapM_option_length` and `mapM_length'` are the same lemma with the same proof, in the same namespace `Rv64mc.ProofF.Walk.Obligations.NoFail`. `NoFail` imports `BusNoFail`, so it can use `mapM_length'` directly. Failure scenario: two names for one fact in one namespace; a golf or repair touches one and misses the other. Public copies also exist outside the closure (`Layout/BuildLayout/BPL0.lean:96` `mapM_length`, `Bus/VerifyBusBalance/Children.lean:35` `mapM_len`).

3. **low**, `NoFail.lean:189-232` and `BusNoFail.lean:87-107`: overlaps among the Ground0 lemmas, checked as asked:
   - `commit_keepsG` (`NoFail:220`) duplicates `NotVsoFail.lean:88` `commit_ground0` (private).
   - `readOod_endsG` (`NoFail:229`) overlaps `NotVsoFail.lean:99` `readOod_ground0` (private; fixed bits `15`, and it also gives the point's length).
   - `walkT0_ground0` (`NoFail:211`) duplicates E's untracked `Walk/PGround.lean:21` `Rv64mc.ProofF.Walk.walkT0_ground0` in t14. That module's docstring claims "the same name and statement as track W's" lemma, but W's is stated on `walkT0'`, not `walkT0`, so the merge does not collapse them by name. After E's merge, drop W's and use E's.
   - No match on ww2 or at `e50c32ead9`, and no shared lemma in `Shared/Lemmas/TranscriptFail.lean`, for `announced_keepsG`, `vbb_ground0`, `verifyKeccak_endsG` or `keccakPhase_endsG`. `layers_ground0` (`VerifyKeccak/Fail.lean:96`) covers only the layer loop, not `verifyKeccakRust`. The `Keeps`/`EndsG`/`KeepsG` framework is new, and it is a candidate for `Shared/Lemmas/TranscriptFail.lean` next to `whenChecked_state`, `ofOption_state` and `require_state`, which it wraps.

4. **low**, `BusNoFail.lean:198-207`: `mem_insertIdx'` re-proves by a 10-line induction what `VbbPLe.lean:72` gets in three lines from core's `List.mem_insertIdx` (also private there). Failure scenario: needless proof surface. Fix: use `List.mem_insertIdx` with a `by_cases` on `i ≤ l.length`, or share the lemma.

5. **low**, `BusNoFail.lean:455-470`: `sumcheck_len`/`sumcheck_length'` restate `Bus/TableSumcheck/ModelL.lean:24` `sumcheck_foldlM_length`/`sumcheck_length` (public, not in the closure). Importing `ModelL` instead would be fine only if it pulls in no completeness module; check before switching. `gkrStep_spec`'s `r.1.length = 3` restates `Bus/VerifyBusBalance/Children.lean:45` `step_vlen`.

6. **low**, `NoFail.lean:22-23`, `NoFail.lean:4`: the module docstring cites "track E's branch (`e50c32ead9`)" and "owed by W". The rule asks docstrings to cite E's and B's constants, not branches. Failure scenario: after E merges, the commit hash and branch name are stale history in reference text. Fix: "copies of `Rv64mc.ProofF.Walk.walkFail` etc. (`Walk/Stages.lean`)", without the hash.

7. **low**, `BusNoFail.lean:10, 113`: "the reviewer's `wb2s/R2b.lean` core" points at a campaign scratch file that is not in the repository. Failure scenario: a reader cannot follow it, and it records history. Fix: drop the parenthetical.

8. **low**, `BusNoFail.lean:785-803`: axiom pins are missing for `vbbNoFail` (one of B's four closed obligations), `returns_busShape` and `vbb_ground0`, all listed under "Main results". `vbbNoFail` inherits from `not_vbbFail`, but B's other three obligations are pinned directly. Also, the pins in `NoFail` use `#guard_msgs (whitespace := lax) in` and those in `BusNoFail` use plain `#guard_msgs in`; pick one.

9. **low**, `NoFail.lean:273-276`: `announced_spec` is `returns_announced' bc t a t' h` renamed, with no other content. `keccak_depth'` (`NoFail:180`) copies E's `keccak_depth`, a theorem rather than a frozen definition; it could call `Layout.buildLayoutRust_depth` inline at its one use. Both are dead indirection.

10. **low**, `BusNoFail.lean:121-123`: `tables_core'`'s second conjunct (padding length per opcode `k < 6`) follows from `tables_core` (each table's padding is as long as its width, and `getD t.opcode` has the same width). It is a second `decide +kernel` on `tablesRust`; it is cheap, so this is minor.

No findings on (3) separability, and none on (1) fidelity beyond the docstring wording.

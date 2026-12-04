# Review: W3 `not_vsoFail'`, round 1

Scope: HEAD 3057fb0405, `Rv64mcFaithful/ProofF/Whir/StackedOpening/Obligations/NotVsoFail.lean` (1027 lines), against track E at a93027e978 (descends from 8e2f74b4c3) and the worker's disjunct table `scratchpad/w3/vsofail-disjuncts.md`.

Verdict: **no blocking finding.** The theorem is correct, faithful to `walkFail`'s innermost `vsoFail` disjunct, non-vacuous, and covers every disjunct. Two medium findings are about duplicated proof work, three low ones are hygiene.

## What was checked, and how

1. **The copies are faithful.** I printed the elaborated `claimsOf'`, `stackClaimsOf'` and `vsoRegs'` (t10) next to E's `claimsOf`, `stackClaimsOf` and `vsoRegs` (t14) in one scratch file compiled in t14. They match term for term, and `claimsOf' = claimsOf`, `stackClaimsOf' = stackClaimsOf` and `vsoRegs' = vsoRegs` all close by `rfl`. In the same scratch file I restated `not_vsoFail'`'s type as a `Prop` in t14's environment. From it I derived the unprimed conclusion `¬ vsoFail t8 root (stackClaimsOf ...) (vsoRegs l.stackLog rate)`, taking `ha` at `walkT0 bc pi pf` and the other hypotheses exactly as `walkFail`'s `Then` chain binds them. It type-checks with no bridge. The hypotheses come in `walkFail`'s order: announced, commit at `stackShape`, `readOod l.stackLog 15`, bus, table phase, public input, Keccak phase, ring switch, then `∃ q, l.committed 4 = some q`. Each takes the same arguments, with `rate = a.2.2.toNat` and `stack_log = a.1.stackLog` as in `walkFail`'s `let`s. No hypothesis is stronger than what `walk` has: `t0` is generalized, which makes the statement weaker than needed, and `ExtendClaimsFail` is not assumed. Every module the proof depends on (`Rv64mc/`, `ProofF/Shared`, `ProofF/Whir`) is byte-identical in t10 and t14, so the proof transplants unchanged.
2. **Not vacuous.** Every hypothesis is a `.run ... = some` of the actual chain, or `walkFail`'s own `committed 4` witness. They hold together on any run of `verify_execution` that gets past `ring_switch`. `Rv64mc/Final/CompleteImage.lean`'s `modelComplete` says every proof the specification's `verify` accepts is accepted by the Model, so such runs exist. Besides `_hroot`, the proof uses every hypothesis. `_hroot`'s docstring explains why it is kept.
3. **Every disjunct is covered.** I unfolded `vsoFail`, `levelsFail`, `roundsFail`, `roundFail`, `afterRoundsFail`, `finalBodyFail`, `afterMerkleFFail`, `checksFail`, `afterChecksFail`, `afterSumcheckFail`, `terminalFail`, `gluedSumFail`, `gluedFail`, `nonFinalBodyFail`, `afterReadsFail`, `glueFail`, `readOodFail`, `sumcheckFail`, `nextScalarsFail`, `nextScalarFail` and `grindFail` from source, without reading the table first. My list matches the worker's 19 rows one for one, and the proof handles each one:
   - "Ground0": the Fails `nextScalarFail`, `grindFail` and `readOodFail` (through `grindFail`/`nextScalarFail`), and `sumcheckFail` (through `roundPolyFail`), all need `ground.isSome`. The proof's chain gets `Ground0` at each Fail site from mechanized lemmas, not from the table's prose. The sites are: `sample_ground0` after `vsoFail`'s own sample and after each fold round's (`foldRound_ground0`), `nextScalars_ground0`, `commit_ground0`, `readOod_ground0` (grind 15, then `samples mu` with `mu >= 1`, then `nextScalar`), `sampleQueries_ground0` (count `>= 1`, so the first loop iteration samples), `merkle_spec` (the sponge is unchanged) and `whenChecked_state`. So "only `grindCheck` sets the ground and every Fail follows a sample" is checked in Lean, not assumed.
   - The final level's `novel_eval`: I evaluated `deriveConfigRust` over all 60 pairs. The folds are always `6 :: replicate k 4`. The final `mu` is `N mod 4 + 2`, in `2..5`, and equals 2 at N = 16, 20, 24 and 28. The last fold is 4, so `2^mu + 4 <= 2^(mu+1)` holds and is tight at `mu = 2`. `cfgOk`'s last conjunct is exactly this inequality.
   - The query counts: the minimum over the window is 14. The proof needs only `>= 1`.
   - `fold_row`'s lanes: `merkle_spec` gives leaves of `leafWords` words, and `lanes_length` gives `2^f` lanes for level 0 (`2^f` words) and for deeper levels (`2 * 2^f` words through `extRowRust`), with `rs.length = f`.
   - The terminal point: `alphas ++ tc.1` has length `N` (`sumcheck_length` gives `mu` coordinates). Rotation keeps the length. Every stack weight evaluates at any length-`N` point (`StackOk`), as follows. The OOD point has `N` coordinates (`readOod_ground0`). The ring weight's point has `logSteps + slotBits = kappa_4` coordinates (`returns_verifyKeccak`, `LayoutOk.qk`), and `kappa_4 <= N` by `hl.le 4`. Every `onStackRust` claim has `c.point.length = kappa_c <= N` (the bus's, the tables', the public input's, the Keccak outputs'). A glued `Ood` claim has `mu + foldStart = N` (`GluedOk`).
4. **Hygiene.** No `sorry`, `axiom`, `native_decide`, `bv_decide` or `implemented_by`, and no em or en dashes. Every line is at most 120 characters, counting characters rather than bytes. The axiom pin `#guard_msgs` passes (`propext`, `Classical.choice`, `Quot.sound`). No module imports this one, and the `Rv64mcFaithful.+` glob still builds it. The file compiles with `-DautoImplicit=false -DrelaxedAutoImplicit=false -DElab.async=false` (rc 0, about 15 s wall time), and `lake build` of the module succeeds.
   - `#count_heartbeats`: `kappas_table` 117k, `layoutOk` 93k (it holds the module's one slow tactic, an `omega` of about 3 s), `not_levelsFail` 6.8k, `returns_verifyKeccak` 3.4k, `cfgOk_window` 1.6k, `not_vsoFail'` 0.4k.
   - The `cfgOk_window` kernel decision is cheap: the module's type checking takes about 1 s in total. It checks the configuration's shape and the two `novel_eval` inequalities only, and it is not a budget sum, so `waves.md` section 6's closed-sum pitfall does not apply.
5. `THEOREMS=1 campaign/scripts/goal-taut-probe.sh` on the file: 16 ok, 0 tautologies, 0 inconclusive (rc 0).

## Findings

### M1 (medium): the layout facts re-prove the legacy `LayoutOkModel` (lines 386-420, 491-649)

`two_pow_le_log2Ceil`, `stackFold_snd` and `le_stackOffsets` duplicate `Rv64mc/Proof/Layout/LayoutOkModel.lean`'s `le_log2Ceil`, `stackOffsets_snd` and `stackOffsetsRust_log`. `layoutOk`'s `place` and `le` fields are `buildLayoutRust_ok`'s `kappa` and `vars` (`LayoutOkB.LayoutOk`), and its `depth` field is `buildLayoutRust_busOk`'s `push.framework`. Together, `layoutOk` and `kappas_table` are the module's two heaviest declarations, about 210k heartbeats with the 3 s `omega`.

`layoutOk` also proves, privately, E's open `PlacementsFitObligation` (`Walk/Obligations/Safe.lean`), which follows from `place` and `le`.

**Fix:** keep only the parts the legacy lemmas lack: `bus`, `qk` and `table`, which follow from `kappas_eq` and `columnKappasRust_src`. Take `place`, `le` and `depth` from `buildLayoutRust_ok` and `buildLayoutRust_busOk` if `Rv64mc/Proof/Layout` survives E4. If it does not, move `LayoutOk` and `layoutOk` to `Shared/Lemmas/LayoutBuild.lean` as public lemmas so E can discharge `PlacementsFitObligation` from them. Either way, delete the three `stack_offsets` helpers.

### M2 (medium): the `Returns` lemmas re-prove `Rv64mc/Model/Complete` (lines 653-881)

These are restated privately with the same content:
- `returns_ofOption` is `Model.Returns.ofOption` (A3.lean:77);
- `returns_sumcheck` is `Returns.sumcheck` (Invariant.lean:350);
- `returns_gkrStep`, `returns_gkrLoop` and `returns_verifyGkr` are `Returns.gkrStep`, `gkrLoop` and `verifyGkr` (A3.lean:86-117; the order of the addends differs);
- `returns_layer` and `returns_layers` are `Returns.verifyLayer` and `keccakLayers` (B6.lean:43, 57);
- `returns_open` is `Returns.keccakOpen` (B6.lean:91);
- `returns_verifyKeccak` is `Returns.verifyKeccak` at depth 12 (B6.lean:226). `buildLayoutRust_keccak` gives the layout depth 12.
- Separately, `extRow_len` (line 231) duplicates `Whir/LanesOf/Defs.lean`'s `extRow_length`.

This is about 200 lines.

**Fix:** import the `Model.Complete` modules and use their lemmas, or move them to a shared `Model` lemma module if importing `Complete` widens the rebuild cone too much. Measure both with `.lake/lake-build.tsv`.

### L1 (low): `cfgOk` duplicates VsoPLe's (lines 68-102)

`VsoPLe.lean:292` decides a sibling `cfgOk` over the same 60 pairs with other conjuncts: rates as many as the folds, the level count, folds at most 6 and the sum's bounds are shared; query counts at most 230 is VsoPLe's only. Each copy costs a cheap kernel decision, and both live in this tree.

**Fix:** sharing is cheap now: one public `CfgFacts` holding the union of the conjuncts, decided once in a small `Obligations/Ladder.lean` that both modules import. Deferring to the merge with E is acceptable, since the duplication costs only build time.

### L2 (low): the module docstring lists private results (lines 34-38)

`not_levelsFail` and `stackOk_walk` are `private` but appear under "Main results". `StackOk` and `GluedOk` are public but used only here.

**Fix:** list only `not_vsoFail'` under Main results, describe the two private theorems in the prose, and make `StackOk` and `GluedOk` private unless M1's move makes them public on purpose.

### L3 (low): the copies must not outlive E's merge (lines 50-64)

`claimsOf'`, `stackClaimsOf'` and `vsoRegs'` are `rfl`-equal to E's definitions, which is checked.

**Fix:** when `Walk/Stages.lean` lands in this tree, import it, delete the three copies, and state `not_vsoFail'` over E's names. Then E applies it without any `show`, and a later change to E's definitions breaks this file instead of silently diverging.

## Notes, not findings

- The worker's table claims more than the proof uses: non-final `mu >= 6` and query counts `>= 14`. The `deriveConfigRust` evaluation confirms both, and the module docstring correctly states the weaker `mu >= 1` and count `>= 1` the proof relies on.
- `_hroot` is unused by design: the docstring says so, and it keeps the statement in `walkFail`'s shape.

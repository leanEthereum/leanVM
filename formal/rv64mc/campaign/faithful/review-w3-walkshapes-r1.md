# Review: W3 WalkShapes, WalkOwnPLe and the Safe shape obligations, round 1

Commit `081fbdeb1c` on `formal/rv64mc-faithful-ww2`: `Rv64mcFaithful/ProofF/Walk/Obligations/{LayoutColumns,SafeShapes,WalkBudget}.lean`. Frozen sources: E's `e50c32ead9` (`Walk/Budget.lean`, `Walk/Stages.lean`, `Walk/Obligations/Safe.lean`), B's `Bus/Obligations/Defs.lean`.

What was checked:
- `lake build` of the three modules at `081fbdeb1c` (through `lean-slot.sh`): it succeeds with no messages from them, so the `#guard_msgs` axiom pins hold.
- A script diffed every copied definition against its frozen source, block by block, prime removed.
- A script computed each module's transitive import closure from the sources.

## Clean

- **Fidelity.** Every primed copy matches its frozen source verbatim, docstrings included: `walkT0'`, `reserveB'`, `pushesB'`, `tableClaimsB'`, `tableClaimsCap'`, `claimsB'`, `Announced'`, `stA'` to `stE'`, `walkOwnP'`, `ownAllow'`, `WalkOwnPLe'` and `WalkShapes'` against `Stages`/`Budget`; `BuiltFor'`, `PlacementsFitObligation'` and `TsShapeObligation'` against `Stages`/`Safe`. The imported `claimsOf'`, `stackClaimsOf'` (NotVsoFail) and `StackFits'` (VsoPLe) also match `Stages`/`Budget`. `walkShapes : WalkShapes'`, `walkOwnPLe : WalkOwnPLe'`, `placementsFit : PlacementsFitObligation'` and `tsShape : TsShapeObligation'` are typed by exactly the primed propositions. `vbbPre` is typed by B's own `Bus.Obligations.VbbPreObligation`, which is imported, not copied.
- **The 160 bound.** It is tight against the frozen limit: the bus's 4 claims (`returns_bus`), plus 153 table claims (`tableClaims_length_le`, from `returns_tablePhase`'s widths, summing `13 + 13 + 7 + 14 + 14 + 92`), plus the public input's 2, plus at most 1 Keccak output (an `Option`), gives exactly 160. It is proved for every `bc`, `pi` and `pf` with `stE' = some _`, not for one instance: `stE_shapes` is generic, and only the constant width sum is decided. The `cs.length ≤ 163` bound is proved at 162, which is below the frozen limit.
- **Vacuity.** No new hypothesis is unsatisfiable. `LayoutOk` is derived from `buildLayoutRust = some`, and `le_busDepth`'s bounds come from `buildLayoutRust_bounds`. The unused hypotheses (`newRust`, `words.length < 2^24`) are the frozen statements' own. No statement is a tautology: each one goes through `layoutOk` or the stage runs.
- **Separability.**
  - The closure of `LayoutColumns` (15 local modules, rooted at `Rv64mc.Model.Walk`) and of `SafeShapes` (156) has no `Rv64mc/Model/Complete` module and none of VsoPLe, NotVsoFail, VkPLe, RingPLe, VbbPLe, TsPLe, Ladder or `Bus/Obligations/Built`.
  - The closure of `WalkBudget` (158) has no Complete module. Its only Bool modules are NotVsoFail, VsoPLe and Ladder, which is allowed.
- **Budget.** Every allocation is charged through the frozen `alignSize`/`allocP` terms. The bounds are lemmas over variables (`tableClaimsB_le`, `pushesB_le` and `reserveB_le` over `M`, `capTo_le` over `n`). No budget sum is closed by `decide`. The final `omega` in `walkOwnPLe` works on small numerals after `alignSize_of`, as section 6 allows.
- **Hygiene.**
  - No `sorry`, `axiom`, `native_decide`, `bv_decide`, `implemented_by` or `set_option` (so every declaration runs under the default 200k heartbeats).
  - No em or en dashes.
  - No line exceeds 120 characters. `awk` flags 7 lines, but that is because it counts bytes; Python's character count finds none.
  - No measurement or margin in a comment.

## Findings

### F1 (high): WalkBudget re-proves about 20 lemmas from a module it imports
`WalkBudget.lean:170-405`

WalkBudget imports `Whir/StackedOpening/Obligations/NotVsoFail.lean`, yet it repeats NotVsoFail's private lemmas:
- verbatim: `returns_ofOption`, `returns_mapM_idx`, `le_foldl_max`, `tables_widths`, `getD_mem`, `returns_layer`, `returns_layers`, `returns_open`, `returns_verifyKeccak`, `returns_keccakPhase`, `selectorPoint_length`, `returns_announced`;
- in strengthened form: `returns_tablePhase` adds widths and heights, `returns_public` adds its length, `returns_ringSwitch` adds the coefficient count.

`returns_announced` and `returns_mapM_idx` also exist a third time in `Walk/Obligations/NoFail.lean`, as public primed copies (`returns_announced'`, `returns_mapM_idx'`). Separability does not justify any of this: WalkBudget is a Bool module and already imports NotVsoFail.

Failure scenario: a change to `Model.walkBodyRust`, `tablePhaseRust` or `verifyKeccakRust` has to be repaired three times. Two copies that start to drift each still compile, so nobody notices. Each copy is also elaborated again on every build.

Fix now: move these lemmas into `LayoutColumns`, or a neutral sibling such as `Walk/Obligations/WalkReturns.lean` importing only `Rv64mc.Model.Walk`, and make them public with the strengthened statements. NotVsoFail and NoFail import it and take the projections they need (for example `.2.2` of `returns_tablePhase`). No module's separability changes, because the host imports nothing NotVsoFail does not already import.

### F2 (medium): LayoutColumns copies NotVsoFail's layout section instead of NotVsoFail importing it
`LayoutColumns.lean:35-505`, against `NotVsoFail.lean:353-697`

These are identical to NotVsoFail's: `two_pow_le_log2Ceil`, `stackFold_snd`, `le_stackOffsets`, `tables_shape`, `kappas_eq`, `blocks_mem`, `mapM_getElem`, `placement_kappa`, `kappas_table`, `LayoutOk`, `sumcheck_length`, `returns_sumcheck`, `returns_gkrStep`, `returns_gkrLoop` and `returns_verifyGkr`. `layoutOk` differs only by factoring out `le_busDepth`, and `returns_bus` strengthens NotVsoFail's.

`Walk/Obligations/BusNoFail.lean:467-615` adds a third set (`two_pow_le_log2Ceil'`, `stackFold_snd'`, `le_stackOffsets'`, `sumcheck_length'`).

Separability justifies keeping LayoutColumns neutral. It does not justify the copy in NotVsoFail or BusNoFail: both already import `Rv64mc.Model.Walk`, and that is LayoutColumns' only import.

Failure scenario: a change to `build_layout`'s Model, `column_kappas` or the tables has to be repaired in three modules. NotVsoFail's `LayoutOk` and `Layout.LayoutOk` are different structures, so a proof cannot pass one where the other is expected. WalkBudget already has both in scope.

Fix now:
- NotVsoFail imports `LayoutColumns` and deletes lines 353-697, using `Layout.LayoutOk`, `Layout.layoutOk` and `Layout.returns_bus` (`.2.2`).
- BusNoFail drops its primed copies in favour of `Layout.le_stackOffsets`, made public, and `Layout.returns_sumcheck`.

### F3 (medium): the stage copies and `BuiltFor'` are duplicated within E's own Bool modules
`WalkBudget.lean:51-133`; `SafeShapes.lean:39-40`

`walkT0'`, `Announced'` and `stA'` to `stE'` in WalkBudget are identical to `Walk/Obligations/NoFail.lean:58-150`, which is E's previous commit on the same branch. The closure of NoFail has no Complete module, so WalkBudget could import it, or both could import one neutral copy.

`BuiltFor'` in SafeShapes is the fourth copy, not the third as its header says (`SafeShapes.lean:12`). The others are in `Bus/Obligations/Built.lean:37`, `Keccak/VerifyKeccak/Obligations/VkPLe.lean:47` and `Walk/Obligations/NoFail.lean:65`. Of these, only B's and K's are justified: SafeShapes may not import Built or VkPLe. The NoFail copy is E's own and is not.

Failure scenario: when E's `Stages.lean` lands, the primes have to be replaced in five places instead of one. A module that opens `Rv64mc.ProofF.Walk.Obligations` from inside `...Obligations.NoFail` sees two `BuiltFor'`.

Fix now:
- Define `BuiltFor'` once in `LayoutColumns`, which is neutral and imports only `Rv64mc.Model.Walk`, for SafeShapes and NoFail. Built and VkPLe can follow, since the new import adds no forbidden module to them.
- Put the stage copies in NoFail or in the shared host proposed in F1, and import them from WalkBudget.
- Correct "third copy" in the SafeShapes header.

### F4 (low): generic arithmetic lemmas restated although they are already in scope
`WalkBudget.lean:507-514, 566-574`

- `alignSize_mono` is `Rv64mc.Heap.Classes.alignSize_mono`, which is in the closure.
- `alignSize_of` is `Rv64mc.Heap.BlockMembers.alignSize_of`, in the closure, with `8 ∣ x` for `x % 8 = 0`.
- `allocP_le'` is `Multilinear.ExtendClaimsBudget.allocP_le`, and `Bus.Obligations.busAllocP_le`.
- `capTo_le` follows from the imported `Shared.Contracts.capTo_le` and `capTo_le_eq`: `capTo 1 n ≤ max (2n) 4` for `n ≥ 1`, and `capTo 1 0 = 1`.

Failure scenario: four more private lemmas to keep, each a near-duplicate that a reader has to check is the same.

### F5 (low): LayoutColumns repeats its own prelude
`LayoutColumns.lean:185-195, 355-363, 402-411, 196-221, 181-184, 345-348`

- `layoutOk`, `busDepth_le` and `buildLayoutRust_heights_le` each repeat the same opening of `buildLayoutRust`: `unfold`, `cases log2StrictRust`, `split_ifs`, `obtain ps`.
- `layoutOk` re-derives the `hrows'`/`hH` heights bound that `buildLayoutRust_heights_le` states.
- `le_busDepth` is applied twice with the same arguments: once for `LayoutOk.depth`, once in `busDepth_le`.

Failure scenario: a change to `build_layout`'s check order breaks three proofs in the same way. A single opening lemma would avoid this, in the style of `Bus/Obligations/Built.lean`'s `builtFor_eq`. `layoutOk` could also call `buildLayoutRust_heights_le` and take `depth` from `busDepth_le`.

### F6 (low): stale and plan text in reference docstrings
`LayoutColumns.lean:7, 11, 15, 24`; `SafeShapes.lean:12`; `WalkBudget.lean:639`

- The header lists `returns_busPoint`, which is not declared anywhere: its content is the first conjunct of `returns_bus`.
- "A candidate for the neutral Model module in dedup pass 2" and "which a later pass can point here" are campaign plans in reference text.
- "third copy" is wrong (F3).
- `walkOwnPLe`'s docstring restates `2^19` instead of citing `ownAllow'`.

Failure scenario: a reader searches for `returns_busPoint` and finds nothing. The plan text goes stale as soon as the pass runs.

### F7 (low): a public theorem without an axiom pin, and a spacing slip
`LayoutColumns.lean:439, 305-307`

- `returns_sumcheck` is public, listed under Main results and used by WalkBudget, but it has no `#print axioms` pin. The other four public theorems have one.
- Lines 305-307 are three blank lines where one is the file's spacing.

Failure scenario: a later edit lets `returns_sumcheck` pick up a non-standard axiom. Its users' pins catch it only indirectly.

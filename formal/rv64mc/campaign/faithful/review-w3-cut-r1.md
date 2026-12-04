# Review: W's cut Model lemmas, round 1

Branch `formal/rv64mc-faithful-ww2`, head `f359c54cca`. Files: `Rv64mcFaithful/ProofF/Walk/Obligations/CutStages.lean` (CS) and `CutCharges.lean` (CC), checked against E's `Walk/Cut.lean`, `Walk/Stages.lean` and `Walk/Budget.lean` and the consuming forms in `scratchpad/cut/e-forms.md`.

## Verdict

No blocking or high findings. Both modules build (`lake build ...CutCharges`, rc 0; `lake env lean` takes about 3 s per file with no warnings). Every pin matches. Neither file has a sorry, axiom, native_decide, bv_decide, implemented_by or set_option, a line over 120 characters, or an em or en dash. The import closure has 192 local modules, and none is `Rv64mc.Model.Complete`, `Walk/Obligations/Complete`, `Walk/Budget`, `WalkBudget`, `Bool`, `NoFail`, `BusNoFail`, or the `VsoPLe`, `NotVsoFail`, `Ladder`, `VkPLe`, `RingPLe`, `VbbPLe` or `TsPLe` modules. Separability holds.

## The cut charges, checked one by one

| transition | oc before, oc after | lemma | status |
| --- | --- | --- | --- |
| C1 (j 2, 0) to C2 (j 3, alignSize 48) | `table_rows` alloc | none | see M1 |
| C2 to C5 `charged` | `alignSize 48 ≤ walkOwnP`, no RunC | none | see M1 |
| C5 to C6 at 0 | `alignSize 48 = ocTables 0 0` | `ocTables_zero` | ok |
| C6 t to C7 t 0 | reserve, then the first clone | `ocTables_one` | ok |
| C7 t (j-1) to C7 t j | a clone | `ocTables_succ` (at `j`, `0 < j`) | ok |
| last C7 t to C6 (t+1) or CT | equality | `ocTables_next` | ok |
| C6 t with no values to C6 (t+1) | `≤` (monotone budget suffices) | `ocTables_next_le` | ok |
| CT to C8 0 | public point | `ocPub_zero` | ok |
| C8 n to C8 (n+1) / C8x | a clone, then a push at `capTo capT (lenT + n)` | `ocPub_clone`, `ocPub_push` | ok, the push's capacity matches C8's word |
| C8x to C9 | Keccak push at `capTo capT (lenT + 2)` | `ocPub_push` at p = 2 | ok |
| C9 to C10 | box, OOD push | `ocOpen_eq` | ok, but rfl (L1) |
| bounds | C6, C7, CT / C8, C8x, the clone-before-push state / C9 / C10 | `ocTables_le` / `ocPub_le` (k ≤ 2, p ≤ 3) / `ocPub_le_kc` / `ocOpen_le` | every argument pair in Cut.lean is covered |

The `walkCosts` entries 0 to 11 follow `walkCosts`' order, each at the record E named: 3 to 5 at RunA, 6 and 7 at RunB, 8 at RunC, 9 at RunK, 10 and 11 at RunR. The cuts' `j` values (2, 3, 6, 6, 8, ..., 10, 12) agree with that order. `ocPub_push`'s extra hypothesis `lenT ≤ capT` follows from the records: `lenT_le_capT (busClaims_length h).le` with RunB. `ocTables_next`'s `0 < nv` and `readOod_length_lt`'s `n ≤ 30` can both be satisfied. No hypothesis is vacuous.

## Findings

### M1 (medium): CC, no lemma for the C1 to C5 charges, file-wide (cuts at Cut.lean:404 to 489)
C2 to C5 carry `oc = alignSize 48` but have no RunC. Every bound in CC (`ocTables_le`, `ocPub_le`, `ocOpen_le`) needs RunC or a later record. So `HeapAt.charged : alignSize 48 ≤ walkOwnP` at C2, C3, C4 and C5 is covered by no lemma, and neither is `budget_own`'s `0 + alignSize 48 ≤ walkOwnP` for the `table_rows` allocation between C1 and C2. Failure scenario: E's C1 to C2 and C2 to C5 parts each inline `unfold walkOwnP; omega` (four copies), or try `ocTables_zero`/`ocTables_le` and find that RunC is not available. Fix: add `alignSize48_le_walkOwnP : alignSize 48 ≤ walkOwnP bc pi pf`, which needs no hypothesis (it is the first summand).

### L1 (low): CC:216, `ocOpen_eq` is `rfl` on `ocOpen`'s definition
The statement is the definition of `ocOpen` (Cut.lean:669) word for word, so it adds nothing over `unfold ocOpen`. The real C9 to C10 content, the OOD push as `pushesB_one` at `capTo 1 nStack`, is not stated in the C10 form. Failure scenario: none for soundness. A reader takes `ocOpen_eq` for the step lemma E asked for. Fix: drop it, or state the step E actually uses, `ocOpen v = ocPub .. + alignSize box + (if nStack < capTo 1 nStack then 0 else ..)` via `pushesB_one`.

### L2 (low): CS:161 to 218, the cost entries are in `[j]?` form, but `budget_call` (Cut.lean:75) takes `[j]'hj`
`budget_call` reads `((walkCosts ..)[j]'hj).1`. Each entry lemma gives `(walkCosts ..)[j]? = some (P, D)`. Failure scenario: every call site needs `List.getElem?_eq_some_iff` (or `List.getElem_of_getElem?`) and `walkCosts_length` to bridge. This is minor but repeated at about 9 call sites. Fix: add one `budget_call'` that takes the `[j]? = some (p, d)` form, or state the entries in the `getElem` form.

### L3 (low): CS:65 to 70, `readOod_length` duplicates `LayoutColumns.returns_readOod` (LayoutColumns.lean:710)
The proof body is the same as `returns_readOod`'s, generalised from `bits = 15` to any `bits`. Every use (RunB.ood, `OodAt`) is at 15. Failure scenario: the two proofs drift when `readOodRust` changes. Fix: `readOod_length h := returns_readOod n t ood t' h` at 15, or drop it and use `returns_readOod` directly.

### L4 (low): CS:57, CC:231, `hrows` is duplicated
`have hrows : (rowsOf v.ann).length = 6 := by simp [rowsOf, h.checks.1]` appears in both `RunA.evs_length` and `busClaims_length`, each followed by `Layout.layoutOk h.built hrows`. Failure scenario: E needs `LayoutOk v.l _` at every cut and writes a third copy. Fix: add `RunA.layoutOk : LayoutOk v.l _` (or `RunA.rows_length`) once and use it in both places.

### L5 (low): CC:197, 202, 221, speculative lemmas that no consumer uses
`ocTables_le_ocPub`, `ocPub_mono` and `ocPub_le_ocOpen` are not in E's list. Nothing in either file or on the branch uses them, and the bounds `ocPub_le` and `ocOpen_le` do not go through them. Failure scenario: dead code that must be maintained. Fix: drop them unless E names a use.

### L6 (low): CC:309, `layoutAtH_ne_buildLayoutErrTag` may duplicate `BuildLayoutPost` (Shared/Contracts/Layout.lean:277)
The frozen post already gives `m'.getMem (regs .x10) ≠ buildLayoutErrTag ∧ LayoutAtH m' (regs .x10) l ..`. If `walk` passes `sp + 0x418` as `build_layout`'s out pointer (C2's slot), E reads the inequality off the post and only needs `buildLayoutErrTag_eq` to turn it into C2's `≠ errTag`. Failure scenario: a second proof of a fact the contract states. Fix: confirm with E. If the post's pointer is the slot, drop the lemma. Otherwise keep it, but state it as `≠ errTag` (C2's form, Cut.lean:423) so that no rewrite is needed.

### L7 (low): CS:84 to 90, `run_require_pos` and `run_ofOption_some` are public but unpinned
Every other public theorem in both files has an axiom pin. Fix: make them `private` (they are only used in `RunA.stA_eq` and `RunC.tablePhase_eq`) or pin them. `run_require_pos` also repeats an inline pattern that appears at least eight times on the branch (for example `Bus/VerifyBusBalance/Wts.lean:103`). Putting it in `Shared/Lemmas/TranscriptFail.lean` next to `require_state` would be the shared home.

### L8 (low): CS:4 to 10, CC:4 to 11, the headers name the campaign track
"E's walk cuts", "E's `Walk/Cut.lean`" and "E's walk parts" name a campaign track, which goes stale at merge (CONTRIBUTING: no history or process in reference text). The definitions are already cited by name. Fix: drop "E's" and keep the module names.

### L9 (low): CC:188, `ocPub_push`'s hypothesis could be the record
`(h : lenT bus evs ≤ capT bus evs)` holds under RunB (via `busClaims_length` and `lenT_le_capT`). Every consumer (C8 to C8, C8x to C9) has RunP. Failure scenario: each call site writes `lenT_le_capT _ (busClaims_length h.c.g.b).le`. Fix (optional): add `RunB.lenT_le_capT : lenT v.bus v.evs ≤ capT v.bus v.evs`. The same fact also gives the CT to C8 0 capacity word, `capTo capT (lenT + 0) = capT` by `capTo_le_eq`, which no lemma names either.

## Checked and fine
- Budget discipline: each own allocation is charged at its alignSize: `table_rows` `alignSize 48`, the reserves and pushes inside `reserveB`/`pushesB`, the clones and the public point through `allocP` (0 for an empty point, matching the `8` dangling pointer), and the box `alignSize StackClaim.byteSize`. The bounds are over variables. No budget sum is settled by `decide`. The three `decide +kernel` proofs are word inequalities (`six_ne_errTag`, `buildLayoutErrTag_eq`).
- `ocTables_le`'s case `t = 6` correctly forces `j = 0` (`getD` past the end). `ocOpen_le` bridges `walkOwnP`'s `scs.length - 1` to `nStack`.
- `RunA.evs_length` takes RunC.ts's exact shape with `forms`, `cp`, `fp`, `ep` and `target` free, so E can use it to build `RunC.evsLen`.
- The stage equalities' right-hand sides are at V's fields, and `stE_eq` is at `V.claims` and `V.scs`.

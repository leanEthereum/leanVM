# Review of wb2's merge into faithful, group "back"

Scope: the tracked modules in `git diff 7ad3102ec4...HEAD` under `Rv64mcFaithful/ProofF/Bus/VerifyBusBalance/` named `B31*`, `Side*`, `Bf*`, `Ok*`, `SOutOk`, `Blk*` (not `BlkLoop`, `BlkBase`, `BlkGoals`): 27 modules (`B31Base`, `B31Forms`, `B31Pull`, `B31Push`, `B31Recs`, `B31Row`, `BfGoals`, `BfPad`, `BfShareK`, `BfShareM`, `BfShareV`, `BlkKeep`, `BlkModel`, `OkCopy`, `OkTail`, `SOutOk`, `SideAcc`, `SideKeep`, `SideNext`, `SideSel`, `SideSelBase`, `SideSelR1` to `SideSelR5`, `SideWts`). Head d5fd2e7a10. Untracked files (`BfAsBase`, `BfAsCall`, `BlkGoals2`, `SideFree`, `SideGrow`, `SidePush`, `SideTot`) were ignored.

## Verdict

**Merge after fixes.** No blocking finding. The fixes are to the defence and one module docstring (N1 to N3). No Lean statement or proof needs to change.

## Evidence

- `lake build --no-build` over the 27 modules, `TotalOfParts` and `BlkGoals`: "All targets up-to-date (5394 jobs)". This ran after the other workers' concurrent builds in the worktree had finished. At the start of the review `BfShareV`'s olean was older than its commit (1ef5b0e2b6), so I type-checked `git show HEAD:...BfShareV.lean` separately with `lean-slot.sh lake env lean`: rc 0, no output.
- A scratch file importing `TotalOfParts`, `BfGoals`, `BlkGoals`, `SideWts`, `SideNext`, `BfShareK` and `BfShareM` gave rc 0, and `#print axioms` gave `[propext, Classical.choice, Quot.sound]` for `side_next`, `Vx.tl_keep`, `Bf.Vx.core_call`, `Bf.caps_lt`, `Bf.asFormP_split`, `Bf.Vx.b35`, `B31.Vx.b31`, `Blk.Vx.b32_step` and `sOut`. `BfShareV`'s `formVecs_modify` and `call_perm` give the same three axioms; `call_frame` and `call_hi` give a subset of them.
- Hygiene greps over the 27 files: no `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide` or `implemented_by`. No em or en dash. No line over 120 characters (counted in characters). No trailing whitespace. No measurement in a comment. Every `maxHeartbeats` is at most 1000000; there is one `maxRecDepth 16384` (`BfPad.lean:303`).
- Axiom guards (`#guard_msgs in #print axioms`) are present on every part theorem in the group and on each run inside it: `b31_r1` to `b31_r5`, `b31_sinv`, `b31`; `b32_r1`, `b32_r2`, `b32_r3`, `b32_p4`, `b32`, `b32_step`, `binv_mk`, `sum_mk`, `wtsKept_sinv`, `dot_fail`, `side_budget`, `gs_run`, `sel_peak2`; `goalB35`; `b37a`; `sout_so1`, `okSt`, `okMc`, `okSlot`, `sOutOk`, `sOut`, `okOut`; `blocksTo_shape`, `sidesTo_succ`, `spentTo_side`; `lay_side`, `esl_evec`.

## Checks

1. **Frozen statements.** `git diff c618a9d59c HEAD` over `Cut.lean`, `Defs.lean` and `Common.lean` is not empty. `Cut.lean` changed in ec5f2e2e06: the `k = 2` arms of `RecordAt.wloc` (1211 to 1212) and `LoopAt.sw_loc` (1298 to 1300) gain `inWindow ptr 16 = true ∧ ptr.toNat % 8 = 0`, and over-long lines are wrapped. This is the amendment in `wb2-defence.md` "Side `2`'s weights are readable" (406 to 408). It was reviewed in `review-wb2-wloc3.md` and frozen again from ec5f2e2e06. `git diff ec5f2e2e06 HEAD` over the three files is empty. The amendment matches its section: `b31_sinv` derives the window from `hD` through `V.win.data_ok` (B31Recs.lean:166 to 173). `hD` is `EnvData.d16`, which `total_of_parts` already takes. The keep lemmas (`recs_wloc`, `recs_keep3`, `wtsKept_sinv`, `Vx.core_keep`) carry the new conjuncts. No proof in the group restates a frozen cut. The part theorems' premises are `Vx`, callee contracts at `0x5d0 + n ≤ need`, the entry cut and continuations, with one extra, `hD` on `Vx.b31`. `vbb_run` discharges all of them (TotalOfParts.lean:403 to 410, 375 to 377).
2. **Stop and grow sites.** Each site closes from the entry cut's `HeapAt.budget` (`τ ≤ τ0 + spentTo .. + D`) with `stop_room` and `spentTo`'s own unfolding lemmas, and the proof adds no premise. See the table below.
3. **Soundness hygiene.** See Evidence. The entry cuts of the composed parts (`Chkd`, `SInv k`, `Pw`, `BOut`, `SOut`) are frozen cuts with twins and fuzz runs. The local states (`S1` to `S4`, `Gs`, `Q0` to `Q4`, `P1` to `P4`, `So1`, `OkR`, `OkF`, `OkD`, `Core`) are produced from those cuts by the preceding runs, so each is satisfiable whenever the entry is. Continuations: `vbb_run` type-checks with `B31.Vx.b31`, `Blk.Vx.b32_step` and `sOut` composed into the side and block loops, and `goalB35` has type `GoalB35`.
4. **Model facts.** Every Model fact is derived: `b31_fail` (from `chkd_dec`), `dot_fail` (from `vbbFail_split`), `not_vbbFail` (FailSplit.lean:240, from `early` and `sides_ok`, used in `sOutOk`), `okLens` (from `chkd_dec` and `sumcheck_length`), `b31_fw_len`, `side_next`, `chkd_lens`, `sideVals_lens`, `fp_len`.
5. **Writing.** Clean apart from N3.
6. **Defence drift.** The B31 section (663 to 670) and the two weights sections (380 to 408) match the code. The other parts in the group have no section (N1), and one paragraph is stale (N2).

## Findings

**N1 (non-blocking), `campaign/faithful/wb2-defence.md`, between 663 and 672: parts B32, B35, B37a, B38 and B39 have no defence section.**
- `B32` is `SideSel`, `SideSelBase` and `SideSelR1` to `SideSelR5`; `B35` is `BfPad` and `BfGoals`; `B37a` is `SideAcc`; `B38` and `B39` are `SOutOk`, `OkCopy` and `OkTail`.
- The shared modules `SideKeep`, `BlkKeep`, `BlkModel`, `SideNext` and `BfShareK`, `BfShareM`, `BfShareV` have none either. These parts are composed into `total_of_parts` (`b32_step`, `sOut`) or instantiate a goal (`goalB35`). Their stop sites, `Model` facts and build evidence (WFcommon section 11) appear only in this review.
- Failure scenario: the final reviewer of the faithful PR has no defence to check the B32 budget arithmetic against (`sel_peak1` to `sel_peak3`, `side_budget`, `exit_heap`'s drift) or B38's `¬ Fail` derivation. A later edit to `sideP` could then drift from the defence unnoticed.
- Fix: add a section per part, in B31's form. The table below can serve as their stop-site lists.

**N2 (non-blocking), `wb2-defence.md:232`: stale plan text.** The line says "`So1` also lacks `model` ... so B38's remaining proof amends `So1` with `model`, `early` and `sides_ok`". In the code, `So1` (SOutOk.lean:31 to 42) carries `model` only, and `sOutOk` (OkCopy.lean:712 to 715) passes `okSt` its `¬ VerifyBusBalanceFail` from `not_vbbFail` over `SOut`'s `early` and `sides_ok`. Failure scenario: a reader looks for `early` and `sides_ok` in `So1` and does not find them. Fix: state what was done.

**N3 (non-blocking), `BfGoals.lean:4`: docstring.** The header reads "Parts B33 to B35 of `verify_bus_balance` as `TotalOfParts`' goals", but the module proves only `goalB35`. Fix: say "Part B35", or widen it when B33 and B34 land.

**N4 (non-blocking, about the brief), the freeze point.** The brief's reference c618a9d59c predates the reviewed amendment ec5f2e2e06 (check 1). The empty-diff check holds from ec5f2e2e06. d5fd2e7a10 changes only the fuzz contract and a mutation log.

**N5 (non-blocking), `BfShareK`, `BfShareM`, `BfShareV`: no tracked consumer.** These modules are infrastructure for B33 and B34; only the untracked `BfAsBase` and `BfAsCall` import them. They carry no axiom guard, which is acceptable since none is a part theorem; the axioms of their main lemmas were checked above. Failure scenario: none yet. If B33 and B34 are not merged with them, the merge carries unused modules. Merging them now is acceptable, since they build and B33's worker uses them.

**N6 (non-blocking), build state at review time.** The worktree was being rebuilt by other workers during the review, and `BfShareV`'s olean was stale at the start. Everything was up to date at the end (Evidence). The final full build should rerun before the merge commit, as planned.

## Stop and grow sites

The `stop_room` inequality is `τ ≤ τ0 + spent` (from the cut's `HeapAt.budget`) and `spent + P ≤ vbbP l bc`. The bound lemmas unfold `spentTo` or `sideP`, so none adds a premise.

| site | label | module, line | the entry's `spent` | the bound and its lemmas |
| --- | --- | --- | --- | --- |
| closure 2, the push side's fingerprints | 2698 | B31Push.lean:177 | `spentTo 14` (`Chkd`) | `s14 + frameworkP ≤ s15 ≤ vbbP`: `b31_spent15`, `spentTo_le 15`. `FrameworkFail` maps to `b31_fail` |
| closure 2, the pull side's fingerprints | 2716 | B31Pull.lean:146 | `s14 + fwA` (`S1`'s `HeapAt.call`) | `s14 + fwA + frameworkP ≤ s15`: `b31_spent15`, `spentTo_le 15`. Fail maps to `b31_fail` |
| `from_elem<Form>` | 2741 | B31Row.lean:81 | `s14 + 2 fwA` | `≤ s16`: `b31_spent16`, `spentTo_le 16` |
| `from_elem<Vec<Form>>` | 2747 | B31Forms.lean:104 | `s14 + 2 fwA + row` (the row moved in) | `= s17`: `b31_spent17`, `spentTo_le 17` |
| `SInv 0`'s heap | 2797 | B31Recs.lean (`b31_sinv`) | | `sideOwn` at `spentTo 17` |
| the framework's selectors (`SelectorsC`) | 2826 to 2829 | SideSelR1.lean:161 | `spentTo (17 + k)` (`Gs`, `D = 0`) | `sel_peak1`: `spentTo_side`, `spentTo_le (18 + k)` |
| the tables' selectors | 2837 to 2840 | SideSelR2.lean:221 | `+ allocP (16 * fw)` | `sel_peak2`: `spentTo_side`, `sideP` unfolded, `spentTo_le (18 + k)` |
| the shifted fingerprints (`ShiftedC`) | 2848 to 2851 | SideSelR3.lean:317 | `+ allocP (16 * fw) + allocP (16 * tables)` | `sel_peak3`: `side_budget`, `spentTo_le (18 + k)`. `fp_len` gives the fingerprints' length |
| `dot` | 2859 to 2862 | SideSelR4.lean:258 | | a stop only on the Model's failure: `dot_fail` through `vbbFail_split`. No allocation |
| the exits to `BInv 0` and `Sum` (drift) | 2863 to 2879 | SideSelR5.lean:296 to 349, 413, 527 | `+ 2 allocP (16 * fw) + allocP (16 * tables)` (`exit_heap`) | within `spentTo (18 + k)` less the blocks' and the totals' part: `side_budget` |
| `clmul` (five calls) | 3156 to 3253 | BfPad.lean (`Vx.b35`) | `Core.budget` (`τ + X ≤ τ0 + spentTo (18 + k)`) | no heap and no stop. `X` is unchanged (`ev_of`) |
| B37a | 3313 to 3319 | SideAcc.lean | `BOut`'s budget | no call: two frame stores (`blk_heapFr`) |
| the sides' iterator drop, `memcpy`, the point's free | 3395 to 3447 | SOutOk.lean, OkCopy.lean | `spentTo 20` | frees and a stack-only copy. No stop |
| the three frees and three `BusLayout` drops | 3448 to 3491 | OkTail.lean | `spentTo 20` | frees only. No stop |

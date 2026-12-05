# Review of wave B2's merge into faithful: group "front"

Scope: `git diff 7ad3102ec4...HEAD` (head `d5fd2e7a10`), the modules under `Bus/VerifyBusBalance/` of parts B1 to B30 and the `Err` paths: `Gkr*`, `Vals`, `Pulls`, `Children`, `Back`, `ScCall`, `Fin*`, `Cl*`, `Bs*` (not `BsGoal`), `Bp*`, `Bpoint`, `Err*`, `Chkd*`. That is 56 files, of which `Back`, `Children`, `Pulls` and `ScCall` change only by the `ErrL.kids` producers (17 lines). Checked against `WFcommon.md` and `wb2-defence.md`. I read the diff and ran read-only commands. I did not rebuild: other workers were rebuilding the tree on a `Cut.lean` with uncommitted changes (`Pulls.olean` was missing during the review). So the kernel's verdict rests on the builds the defence reports, and the lead's full build at the merge confirms it.

## Verdict

**Merge.** I found no blocking finding. Every stop and grow site in the group takes its room from the entry cut's `HeapAt.budget` (or `LHeap.budget` in the GKR layer) and from a `spentTo`, `layerSpent` or `gkrP` identity. Every Model fact at a stop or an `Err` exit is derived (`not_*Fail` with `Ground0`, `chk_fail`, `chk_err`, `vbb_sc`, `vbb_tail`, `rest_none`). No part adds a premise that the composition does not discharge. The non-blocking findings below can be fixed in the final golf.

## Findings

### N1 (non-blocking): `HeapAt.mono` is declared twice under one name
- **Where:** `ChkdPartBase.lean:60` and `Front.lean:528` both declare `Rv64mc.ProofF.Bus.VerifyBusBalance.HeapAt.mono`.
- **What:** `TotalOfParts` imports both, through `Front` and through `ErrChEntry` and `ChkdPartBase`.
- **Why it builds today:** Lean 4.36 accepts an imported duplicate when its type is identical. I checked this on a scratch pair of modules in `scratchpad/review-merge/dup/`: an identical type imports, a different type fails with `environment already contains`.
- **Failure scenario:** someone changes either statement, for example generalizes `own`, and every module importing both fails to import, as `esAt_keep` once did (defence, "Cut amendment: `OkOut`'s claims capacity").
- **Fix:** delete the copy in `ChkdPartBase` and import or move `Front`'s. WFcommon section 7 says "never a copied helper".

### N2 (non-blocking): `HeapAt.callP` duplicates `HeapAt.call`
- **Where:** `FinCall.lean:38`.
- **What:** it is `Common.lean:490`'s `HeapAt.call` with `live'.Perm (new ++ live)` in place of `live' = new ++ live`, and the proof body is copied.
- **Fix:** state `HeapAt.call` once, with the `Perm`. The `=` case then follows by `.of_eq`, and the copy goes.

### N3 (non-blocking): heartbeat raises above 1M with no measurement
- **Where:**
  - `BsPartD.lean:34` (`s2a1`), `BsPartF.lean:48` (`s2b1`), `BsPartN.lean:29` (`s1c`), `BsPartS.lean:207, 285` (`s1a`, `s1b`), each at 2000000;
  - `ClTailR.lean:33` (`Vx.cl_mk`), at 1600000.
- **Which rules:** WFcommon section 6 says every declaration stays under 1M, and a declaration over it is cut smaller. A raise is about 1.5 times the measured use, with the measurement in the commit message and the defence.
- **What is missing:** neither the B26 commits (`62b9b05cad`, `058629d6eb`) nor the B25 commit (`c32d67e90f`) nor the defence's B25 and B26 sections give a measurement. None of the group's roughly 80 `set_option maxHeartbeats` lines has the reason beside it that section 6 asks for.
- **Failure scenario:** CI time. A 2M limit hides a declaration that has grown, and the next change to `Cut` slows the build without warning.

### N4 (non-blocking, defence drift): B26's exits are stated at `vbbP`
- **Where:** the defence's B26 section says "Exits at `spentTo 10` (E60) or `spentTo 11` (Bs, E57, E62)".
- **What the code states:** `Bs` is at `spentTo 11` (`Cut.lean`). But `E57`, `E60` and `E62` (`ErrDrop57.lean`, `ErrDrop.lean:52, 69`) state `HeapAt … (vbbP l bc)`, reached by `e57_of`, `e60_mk` and `e57_mk` from `s ≤ vbbP l bc`.
- **Fix:** the sentence should say that the spent is `spentTo 10` or `spentTo 11` before the `Err` cuts weaken it to `vbbP`.

### N5 (non-blocking, cross-group, for the statements group): `total_image` still takes `GoalB26`
- **What:** `goalB26` (`BsGoal.lean`) proves `GoalB26` with no premise, but `TotalImage.total_image` still takes `gB26 : GoalB26`.
- **Why:** `BsPartH` imports `TotalOfParts` (for `Callees` and `EnvData`), so B26 can only be plugged in above `TotalOfParts`.
- **Failure scenario:** the image theorem keeps a discharged hypothesis, and `status.md`'s `open` column overstates what is open.
- **Fix:** `TotalImage` imports `BsGoal` and passes `goalB26`, or it is done in the final composition.

### N6 (non-blocking, docstrings)
- `Vals.lean`'s module docstring has neither "Main definitions" nor "Main results". WFcommon section 12 asks for both, and the module defines `ml_room`, `spent_nine`, `vl_a`, `vl_b`, `vl_s1` and `Vx.b21`.
- `b26c` (`BsPartH.lean:52`) takes `EnvData` and also `hD` and `hNB`, which are `EnvData.d96` and `EnvData.d96_nb`. `goalB26` passes `hE.d96 hE.d96_nb`. `b26c` could read them from `EnvData`, which would drop two binders and the docstring's "with the static data's two facts".

### N7 (observation, outside HEAD): uncommitted edits to a frozen cut
The worktree has uncommitted changes to `Cut.lean`:
- `AsForm`'s label moves from 3015 to 3014, and `EvCall`'s from 3254 to 3253;
- docstring changes;
- edits in `TotalOfParts`, `BlkLoop`, `BfPad` and `BfGoals`.

None of these modules is in this group. They are not in `d5fd2e7a10`, so they are not under review here. A frozen cut's amendment goes through its own statement review (defence, "Frozen statements changed"). The lead should check that this change has one before it is committed.

## Checks

1. **Frozen statements.**
   - `git diff c618a9d59c HEAD` on `Cut.lean`, `Defs.lean` and `Common.lean` is not empty. It holds exactly `ec5f2e2e06`: side `2`'s `inWindow … 16 ∧ % 8 = 0` in `RecordAt.wloc` and `LoopAt.sw_loc`, and four re-wrapped `loop :` lines.
   - That change matches the defence's last amendment, "Side `2`'s weights are readable", which was reviewed in `review-wb2-wloc3.md` and frozen again from `ec5f2e2e06`.
   - No module in this group mentions `RecordAt`, `RecordsAt`, `LoopAt`, `wloc` or `sw_loc`.
   - Inside this group, the diff touches `Back`, `Children`, `Pulls` and `ScCall` only to produce `ErrL.kids`. That matches the defence's producer table:
     - `errp_mk`, at 2482, from `r11`, `ChL.held` and `ChL.len`;
     - `errl_m`, at 2461, from `h.children.2.1` across `kf1 0x70`;
     - `errl_y`, through its new internal premise `h70`, which its one caller `errl_m` discharges;
     - `err_mk` and `errn_mk`, by `absurd` (`lbl ≠ 2461, 2482`).
   - No part theorem weakens a frozen cut. Each takes only:
     - `Vx`;
     - callee contracts, each with `0x5d0 + n ≤ need`;
     - its entry cut;
     - one continuation per exit;
     - environment facts that `TotalOfParts` or `TotalImage` discharges (`b26`'s `hD`, `hNB` from `EnvData`; `gkr_loop`'s `hdat`, `gkr0_mem`'s `hdat0`).
   - `b28`'s continuations into `K2` and `KX` are discharged inside `b28_e62`.
2. **Stop and grow sites:** the table below. Each `hτ` comes from the entry cut's `heap.budget`, after frame stores (`V.heap_store`) or an earlier call in the same part (`HeapAt.callP`/`call`/`grow`, whose spent is the cut's plus the callee's `D`). Each bound comes from `spentTo_le k`, from `spent_le`, or from a `spentTo_<k>` or `layerParts` identity. None comes from a premise.
3. **Soundness hygiene.**
   - There is no `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by` or `unsafe` in the 56 files.
   - Every part theorem carries an axiom guard showing `[propext, Classical.choice, Quot.sound]`, either directly or through the part theorem that composes it. The guarded part theorems are `b20`, `b20u`, `Vx.b21`, `Vx.b22`, `Vx.b23`, `Vx.b23f`, `Vx.gkr_loop`, `Vx.gkr_mem`, `gkr0_mem`, `b24g`, `b24`, `b25a` to `b25g`, `Vx.cl_mk`, `b25`, `s1`, `s2a`, `s2b0`, `s2b1`, `s2c0`, `Vx.s2c1`, `b26`, `b26c`, `b27`, `Vx.b28*`, `Vx.ec_*`, `e2355`, `e2603`, `e2461`, `e2482`, `Vx.z57`, `Vx.z60` and `Vx.z62`.
   - `q1` to `q4b`, `f1` to `f6` and the `k82*`/`k61*` pieces are composed into guarded theorems. `z66` and `z78` are used directly by `TotalOfParts`, whose own guards cover them.
   - The entry cuts of the parts are the frozen cuts (the statements group's satisfiability check). The group's local states (`N1`, `E78`, `G6`, `G65`, `K1` to `K4`, `Kb`, `EK`, `EL`, `KL`, `TF`, `TS`, `Clk`, `E57`, `E60`, `E62`, ...) are produced and consumed by proved theorems, so a vacuous one would make its producer unprovable, not the composition unsound. I saw no `False`-shaped conjunct in them.
   - Continuations: every exit's argument list is the next part's entry cut or local state with its ghosts universally quantified, and `TotalOfParts` composes them, so the kernel checks the coverage.
4. **Model facts are derived.**
   - Next-scalar stops: `not_nextScalarFail` / `not_nextScalarsFail` with `Ground0` from `nextScalar_ground0`, `mem_ground0` and `sumcheck_ground0` (`FinCall`, `FinNext`, `BsPartF`, `BsPartN`, `BsPartD`).
   - Check stops: `chk_fail` via `vbbFail_bv` (`ChkdPartModel`, from `bv_dec`, `vbb_tail`/`vbb_of_tail` and the `not_*Fail` lemmas).
   - `Err` exits: `chk_err`, `body_share`, `vbb_sc`, `vbb_share`, `rest_none` with `rest_ns`, and `tail_ns` with `vbb_tail`.
   - None is assumed.
5. **Writing.**
   - No em or en dash.
   - No line over 120 characters, counted in characters. A byte count flags lines with `τ` and `≤`, but none exceeds 120 characters.
   - No measurement in a comment.
   - No stale "not yet", "TODO" or "remaining" in the group's sources.
   - Docstrings are accurate where I read them: `FinCall`, `FinRead`, `GkrTail`, `GkrOut`, `GkrFree`, `GkrNext`, `GkrLoop`, `ErrKids`, `ErrTail`, `Bpoint`, `BsPartH`, `ChkdPartModel` and `ChkdPartEval`'s `b28_eval`. See N6 for the gaps.
6. **Defence drift.**
   - Each claim below matches the code, apart from N3's missing measurements and N4:
     - B20 to B23 and the GKR loop: the sites, `point_cap` from `ConcatVecEC`, the dead edges 2076 and 2085, and the raises `g1` 500000, `e1` 400000 and `f2a` 1000000;
     - B24 to B30's first worker: `spentTo_twelve` at 2414 and `HeapAt.free` on the `Err` paths;
     - B25's tail: `spentTo_nine` at the growth, `claimP = allocP (E logBytecode)` and `spentTo_ten` at 2273;
     - B28 and its `Err` tails: `stop_room` at part 13, `chk_fail` for `dot` and `evaluate`, `hP14` from `spentTo_fourteen` and `eqKernelP 4 = eqKernelD 4`;
     - B26: `alloc_le_sc` and `spentTo_eleven`;
     - the `kids` producers.
   - The guard counts the defence states match: 9 for B25 and 7 for B28.

## Stop and grow sites checked

| part, label | callee or site | stop or growth | `τ` from | bound and lemmas |
| --- | --- | --- | --- | --- |
| B21 `vl_a`, 1858 (`Vals.lean:397`) | `multilinear_eval` (`MultilinearEvalEC`, scoped) | `¬ Room τ mlP` | `LyK.lyk.lk.heap.budget` (`LHeap`) | `room_layer` with `ml_room` (`layerSpent 9 + mlP ≤ layerSpent 12`), `spent_le … 12`, `spent_succ 8` |
| B21 `vl_b`, values (`Vals.lean:556`) | `__rust_alloc` 64 (`RustAllocSpecT.site`) | `galloc = none` | same | `galloc_none_not_room`, `room_layer`, `spent_le … 9`, `spent_nine` |
| B21 `vl_s1`, ch[j] (`Vals.lean:750`) | `multilinear_eval` | `¬ Room` | same | `room_layer`, `ml_room`, `spent_le … 12` (scoped: `lyk_call` with `D = 0`) |
| B21, growth 1928 (`Vals.lean:915`) | values `Vec` growth | never taken | n/a | refuted by the capacity `4` |
| B22 `f2b`, concat 1972 (`GkrTail.lean:845`) | `ConcatVecEC` | `¬ Room` | `TS.tf.heap.budget` after the frees (`free_hi`) | `room_layer`, `spent_le … 13`, `spent_succ 12` (`layerSpent 12 + allocP (16 (st + plen))`) |
| B22 frees 1955 to 2058, B23 frees, the `Err` tails | `DeallocSpecTC.site` | none | n/a | `HeapAt.free` / `ts_free`, top kept by `free_hi` |
| B24 `q1`, 2133 (`FinCall.lean:350`) | `next_scalars(2)` (`NextScalarsC`) | `¬ Room ∨ Fail` | `Mem.heap.budget` after the stores at `0xf0`, `0x140` | `stop_room`, `spentTo 4 + collectP 2 = spentTo 5` (`spentTo_five`), `spentTo_le 5`; `Fail` refuted by `not_nextScalarsFail (mem_ground0 _)` |
| B24 `q4b`, 2416 (`FinNext.lean:169`) | `next_scalar` | `Fail` only | n/a | `not_nextScalarFail` with `nextScalar_ground0` |
| B24 `q3` (`FinDup.lean:166`) | `duplex` | none on the path | n/a | n/a |
| B25 `b25a`, 2228 (`ClTry.lean:294`) | `try_map` (`TryMapC`) | `¬ Room ∨ TryMapFail` | `Fin`'s `heap.budget` after the stores to 2227 (`spentTo 5`) | `stop_room`, `tryMapP ≤` part 5 (`spentTo_six`, `spentTo_le 6`); `TryMapFail` refuted by `mem.length` |
| B25 `b25b`, 2232 (`ClFrom.lean:102`) | `ClaimsFromC` | `¬ Room` | `heap.budget` (`spentTo 6`) | `stop_room`, `spentTo 6 + alignSize 96 = spentTo 7` (`spentTo_seven`), `spentTo_le 7` |
| B25 `b25c`, 2241 (`ClClaim.lean:184`) | `ClaimC`, column 1 | `¬ Room` | `heap.budget` (`spentTo 7`) | `stop_room`, `claimP = allocP (16 logMemory)` (`hDv`), `spentTo 7 + allocP ≤ spentTo_le 9` |
| B25 `b25d`, growth 2472 to 2476 (`ClTailG.lean:301`) | `grow_one` (`GrowOneSpecT.siteHdr`, element 48, capacity `2` to `4`) | `¬ Room` | `Tm3`'s `heap.budget` (`spentTo 7 + allocP (E lm)`) | `stop_room`, `spentTo_nine` (`spentTo 7 + allocP + alignSize 192`), `spentTo_le 9`; the heap after `HeapAt.grow` at `spent + alignSize (48·4)` |
| B25 2245 and 2274 | the pushes' growth edges | excluded | n/a | `ClaimsFromPost`'s capacity `2` (2245 falls through to the growth) and `x19 = 4 > x20 = 3` (2274 to 2477 dead) |
| B25 `b25f`, 2273 (`ClTailC.lean:191`) | `ClaimC`, column 3 | `¬ Room` | `heap.budget` (`spentTo 9`) | `stop_room`, `claimP = allocP (16 logBytecode)`, `spentTo_ten`, `spentTo_le 10` |
| B26 `s1a`, `s1b` (`BsPartS.lean:240, 318`) | `index_mle` | none | n/a | n/a |
| B26 `s1c`, `s2b1` (`BsPartN.lean:87`, `BsPartF.lean:90`) | `next_scalar` | `Fail` only | n/a | `not_nextScalarFail` with `nextScalar_ground0`, `sumcheck_ground0` |
| B26 `s2a1`, 2328 (`BsPartD.lean:80`) | `sumcheck(3, [None; 4])` | `¬ Room ∨ Fail` | `Ss`'s `heap.budget` (`spentTo 10`) | `stop_room`, `spentTo_eleven`, `spentTo_le 11`; `Fail` refuted by `not_sumcheckFail` with `Ground0`; drift `allocP 64 ≤ sumcheckP 3 4` (`alloc_le_sc`) into `Sk` and `E57` |
| B26 `s2c1` and the `Err` drops (`BsPartG`, `ErrDrop`, `ErrDrop57`) | `deallocate`, `drop Vec<ColumnClaim>` | none | n/a | `HeapAt.free`; `Err` cuts at `vbbP` (N4) |
| B27 `b27`, 2414 (`Bpoint.lean:136`) | `ConcatSliceEC` | `¬ Room` | `Bs`'s `heap.budget` after four frame stores (`spentTo 11`) | `stop_room`, `spentTo_twelve`, `spentTo_le 12` |
| B28 `b28_ker`, 2422 (`ChkdPartKer.lean:106`) | `EqKernelC` | `¬ Room` | `Bp`'s `heap.budget` (`spentTo 12`) | `stop_room`, `spentTo_thirteen`, `spentTo_le 13` |
| B28 `b28_dot`, 2429 (`ChkdPartDot.lean:146`) | `DotC`, `EMulC` | `Fail` only | n/a | `chk_fail` (`h.chk`, `dot = none`) from `vbbFail_bv` |
| B28 `b28_free`, 2443 | `deallocate` | none | n/a | `HeapAt.free` |
| B28 `b28_eval`, 2452 (`ChkdPartEval.lean:157`) | `EvaluateC` | `¬ Room ∨ EvaluateFail` | `K3`'s `heap.budget` (`spentTo 12 + eqKernelD 4`) | `stop_room` with `hP14` (`spentTo_fourteen`, `bpoint_length`, `eqKernelP 4 = eqKernelD 4`, `spentTo_le 14`); `EvaluateFail` to `chk_fail` |
| B28 `Err` tails (`ErrChEntry`, `ErrChTail`, `ErrChBase`) | the inlined frees | none | n/a | `spentTo 12 + eqKernelD 4 ≤ vbbP` (`spentTo_le 14`), `HeapAt.free`, `free_hi` |
| B29 and B30 (`ErrKids`, `ErrKids61`, `ErrTail`, `ErrMem`) | the inlined frees | none | n/a | `HeapAt.free` at `vbbP`; the windows of the children's records from `ErrL.kids` with `allocAt_block` |
| B10 to B13, B20 (`ScCall`, `Children`, `Pulls`, `Back`) | in faithful before this diff | unchanged | n/a | only `ErrL.kids` producers added (check 1) |

# Review: wb2 merge, parts B36 and B37b (`b36-37b`)

Delta: `bd6cc3715a` (B37b, `goalB37b` in `BlkGoals2.lean`, with `SideFree`, `SideGrow`, `SidePush`, `SideTot`, read as they are at HEAD after `0e46caadf5`'s heartbeat lines) and `9f7950f20a` (B36, `goalB36` in `BlkGoals3.lean`, with `SideBuf`, `SideDrop`, `SideEt`, `SideEv`, `SideRed`). Worktree `leanVM-t12` at `d8cf47f36f`.

## Verdict

**Merge after fixes.** No finding blocks. `goalB36 : GoalB36` and `goalB37b : GoalB37b` prove the `TotalOfParts` defs as they stand, and those defs are unchanged since the freeze. The one grow site, the totals' `grow_one` on side 0, takes its `Room` from `Sum.heap` and `spentTo_side` alone. B36 has no allocation and no growth. Its only stop is `Form::evaluate`'s failure, which `ev_fail` derives from the Model (`vbbFail_split`, `sideFail_iff`). The fixes are bookkeeping: one heartbeat raise to drop (and a second under the default), stale module docstrings, and the defence has no section for either part.

## Checks

- **Frozen statements.** `git diff 119a2e034c HEAD -- '*/VerifyBusBalance/Cut.lean' '*/VerifyBusBalance/Defs.lean' '*/VerifyBusBalance/Common.lean'` is empty. Neither commit touches `TotalOfParts.lean`. Since `119a2e034c` that file changed only in docstrings and `EnvData` (`d96`, `d96_nb`); `GoalB36` and `GoalB37b` are unchanged. Each goal theorem is stated as `theorem goalB36 : GoalB36` (or `goalB37b : GoalB37b`) with `intro`, so it proves exactly the def. No premise is added: every callee comes from `Callees` (`formEval`, `clmul`, `dealloc`, `sumChain`, `growTotals`).
- **Boundary check.** `python3 -I campaign/scripts/boundary_check.py --tmpl Rv64mc/GenF/Tmpl/Verifier/Bus/VerifyBusBalance.lean --proofs Rv64mcFaithful/ProofF/Bus/VerifyBusBalance --dead campaign/faithful/contract-fuzz/vbb_liveness.dead` reports 154 gap labels, 14 exempt, 136 files, 0 violations, rc 0. The delta's pcs are 6506 (`EvCall`, before the `set x1`), 6556, 6570, 6574, 6598, 5772, 5860, 6626 (B36) and 6640, 6680, 6700, 6730, 6750, 5588, 5594, 6790 (B37b).
- **Hygiene.** None of the 11 files contains `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide` or `implemented_by`. None has an em or en dash, a line over 120 characters (counted in characters) or trailing whitespace. Axiom guards `[propext, Classical.choice, Quot.sound]` sit on `goalB36`, `goalB37b`, `Vx.b37_sum`, `Vx.b37_push`, `Vx.b37_exit`, `Vx.b37_frc` and `Vx.b37_fsh`.
- **Vacuity.** The entry cuts (`EvCall`, `Sum`) are frozen statements that earlier reviews checked for satisfiability. The delta adds no premise to them. The sub-part premises (`hsp`, `hk1 : k ≠ 0`, `hx`, `h190`, `h188`, `hPR`) are each discharged at the call site from the cut or from the previous run, so none is `False` in disguise.
- **Continuations.** `goalB36` hands `BInv (j + 1)` (`binv_of_core`) and `BOut` (`bout_of_core`) the goal's own `k1`, `k2`. `goalB37b` hands `SInv (k + 1)` (`sinv_of_tl`) and `SOut` (`sout_of_tl`) `hk1`, `hk2`. Every ghost argument is the def's.
- **Model facts.** `ev_fail` (`SideEt.lean:36`) derives `VerifyBusBalanceFail` from `FormFail` through `vbbFail_split` and `sideFail_iff`, with block `j` among `sideArgs`' blocks (`sideVals_lens`). `model_next` uses `blocksTo_succ`. `blocks_ok_next` adds block `j`'s six checks; its `¬ FormFail` is `FormEvalPost`'s. B37b's Model step is `side_next` (from `SideNext`, outside the delta). `SInv (k + 1)` and `SOut` take `h.model.1`. No Model fact is assumed.
- **The worker's B36 claims.** These hold, with one correction in wording. B36 allocates nothing. Its only stop is `Form::evaluate`'s (`FormEvalC`'s stop `x10 = 2 ∧ FormFail`), which goes to `V.hstop` with `.inr (ev_fail ..)` (`SideEv.lean:107`). `hDe.site` is not a stop: `DeallocSpecTC.site` has none, so the three free sites (`b36_loop`, `b36_buf`) have no stop bullet. `clmul` (`ClmulC`) also has none. The budget only falls: `Vx.core_free` keeps the same `X` with `free_hi` (the top no higher), and `binv_of_core` and `bout_of_core` reuse `EvCall.budget`'s expression unchanged (`blocksP` of the remaining blocks plus 64; at `BOut` the remaining blocks are `[]`, so `HeapAt` holds at `spentTo (18 + k) - 64`).

## Stop and grow sites

| site | label | kind | inequality from | lemmas |
| --- | --- | --- | --- | --- |
| `Form::evaluate` failure | 3254 (`Vx.b36_eval`) | stop | none needed: the Model fails | `ev_fail`, `vbbFail_split`, `sideFail_iff`, `sideVals_lens` |
| `clmul` x3 | 3259 to 3277 (`Vx.b36_eval`) | none | | `ClmulC` has no stop, writes its stack only |
| monomial free | 3285 to 3298 (`Vx.b36_loop`) | free | `Core.budget`, top no higher | `deallocate_canon`, `DeallocSpecTC.site`, `Vx.core_free`, `free_hi` |
| terms' buffer free | 3299 to 3312 (`Vx.b36_buf`) | free | as above | as above |
| exits | 2929 to 2930, 3313 (`Vx.b36_red`) | drift 0 | `EvCall.budget`'s expression kept | `binv_of_core`, `bout_of_core` (`blocksP _ [] = 0`) |
| `E::sum` over the `Chain` | 3339 (`Vx.b37_sum`) | frees `selB`, drift 0 | `Sum.heap` | `ESumChainC` (post `HeapPost .. τ 0`), `heapAt_diff` |
| `tree_values[side]` bound | 3341 (`b37_push0`, `b37_push1`) | panic, dead | `Rest.values_len`, `k < 3` | |
| totals `grow_one`, side 0 | 3391 (`Vx.b37_push0`) | grow, `HeapStop` | `Sum.heap` at `spentTo 18 - 64`; `spentTo_side` (`sideP`'s last summand `alignSize (4 * 16) = 64`) gives `spent + 64 ≤ spentTo 18`; with `spentTo_side` at sides 1, 2 and `spentTo_twenty`, `≤ vbbP` | `GrowOneSpecT.siteHdr`, `stop_room`, `heapAt_grow0` |
| totals push, side `k ≥ 1` | 3350 to 3364 (`Vx.b37_push1`) | none (capacity 4) | `Nat.sub_le` | `push_tl` |
| shifted fingerprints free | 3365 to 3374 (`Vx.b37_fsh`) | free | `Tl.heap` | `DeallocSpecTC.site`, `Vx.tl_free` |
| record `k`'s free | 3375 to 3386 (`Vx.b37_frc`) | free | `Tl.heap` | as above |
| exits | 2794 to 2796 (`Vx.b37_exit`) | drift | `spent ≤ spentTo (18 + k) = spentTo (17 + (k + 1))`; at `k = 2`, `spentTo 20` | `sinv_of_tl`, `sout_of_tl` |

## Heartbeats

Measured with `#count_heartbeats in` under `set_option Elab.async false`, on scratch copies, through `lean-slot.sh --timeout 1800`, rc 0:

| declaration | file:line | limit | use | ratio |
| --- | --- | --- | --- | --- |
| `Vx.b36_loop` | `SideDrop.lean:67` | 215000 | 141866 | 1.52, under the default 200000 |
| `Vx.b37_pushRun` | `SideGrow.lean:101` | 300000 | 197682 | 1.52 |
| `Vx.b37_push0` | `SideGrow.lean:274` | 250000 | 165438 | 1.51, under the default |
| `Vx.b36_eval` | `SideEv.lean:53` | 780000 | 520667 (worker's figure, not remeasured) | 1.50 |

The other declarations in the delta run at the default: the sweep removed their raises.

## Findings

### F1 (non-blocking): `b36_loop`'s raise is under the default

- File: `SideDrop.lean` line 67, `set_option maxHeartbeats 215000 in`.
- The commit gives no measurement for it. Its use with async off is 141866, under the default 200000. The limit is about 1.5 times the use, but the heartbeat sweep (`wb2-defence.md`, "Heartbeat limits and the async sweep") removes raises that the default covers, as `review-wb2-merge-b33.md` did for `BfInLoop`'s 240000.
- Fix: delete the line.
- Failure scenario: a limit nobody needs survives the next sweep, and a later reader copies it as if it had been measured.

### F2 (non-blocking): `b37_push0`'s raise is also under the default, and the sweep's rule is applied unevenly

- File: `SideGrow.lean` line 274, `set_option maxHeartbeats 250000 in`. Its use is 165438, under the default, so by the sweep's rule the line goes. `0e46caadf5` itself set this limit, and `b37_pushRun`'s 300000, at 1.5 times the use. That sweep kept raises the default covers here, but removed them elsewhere.
- `b37_pushRun` (197682) is also under the default, but by about 1 percent. Keep its raise: removing it would leave almost no headroom.
- Fix: delete line 274, or state in the defence the rule the lead wants (remove a raise when the use is under the default, or under some margin such as 0.9 times the default). Then apply it to `b36_loop`, `b37_push0` and B33's `BfInLoop` alike.
- Failure scenario: limits stay inconsistent across files, and a later sweep cannot tell a measured limit from a copied one.

### F3 (non-blocking): the defence has no B36 or B37b section, and the commits have no measurements

- `wb2-defence.md` covers B36 and B37b only in the derivability table (lines 248 to 252) and in `total_image`'s inventory (line 669). WFcommon sections 6 and 9 ask each part for What, Why, Claims and Evidence, including every heartbeat raise's measured use. The B37b commit body has no measurement. The B36 body has none either, although the worker reports 520667 for `b36_eval`.
- Fix: add a section for each part with the measurements above, the claims checked here (B36: no allocation, one stop through `ev_fail`, frees only; B37b: one grow site, at side 0), and the module build and axiom-pin evidence.
- Failure scenario: as in B33 and B34, the next heartbeat pass has no baseline and no reviewer can check the claims against a written defence.

### F4 (non-blocking): stale module docstrings

- `SideDrop.lean` lines 4 to 11: the header describes the whole drop, from 3278 to 3312, "then the terms' buffer (3299 to 3311); to label 2886". It lists `Vx.b36_drop: labels 3278 to 3312` under main results. The file holds only `Vx.b36_loop` (3285 to 3298, exit 3299); `Vx.b36_drop` and `Vx.b36_buf` are in `SideBuf.lean`, which lists them too. Fix: restrict the header to the monomials' loop and drop the `b36_drop` entry.
- `SideTot.lean` line 18 lists `Vx.tl_of_sum`, but the theorem is `tl_of_sum` (line 180, not in the `Vx` namespace).
- `SideFree.lean` lines 8 to 11 list only `Vx.tl_free` and `Vx.b37_exit`, but the file's guarded runs `Vx.b37_frc` and `Vx.b37_fsh` (and `sinv_of_tl`, `sout_of_tl`) are not listed. `SideGrow.lean`'s `limbs_add'` (line 52) has no docstring.
- Failure scenario: a reader looking for `b36_drop` opens `SideDrop` first; the main-results lists no longer index the files.

### F5 (non-blocking): B36's runs have no axiom guard of their own

- B37b guards each run (`b37_sum`, `b37_push`, `b37_exit`, `b37_frc`, `b37_fsh`). B36 guards only `goalB36`; `Vx.b36_eval`, `Vx.b36_loop`, `Vx.b36_buf`, `Vx.b36_drop` and `Vx.b36_red` have none. `goalB36`'s guard covers them transitively, so nothing is unsound.
- Fix (optional): guard `Vx.b36_eval`, `Vx.b36_drop` and `Vx.b36_red`, as B37b does.
- Failure scenario: if one is later reused outside `goalB36`, an axiom it gains goes unpinned.

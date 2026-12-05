# Review: wb2 merge, group "statements"

Head d5fd2e7a10, diff `7ad3102ec4...HEAD`, files: `Bus/VerifyBusBalance/` `Cut`, `Defs`, `Common`, `FailSplit`, `TailModel`, `Stubs`, `BlkLoop`, `BlkBase`, `TotalOfParts`, `TotalImage`, `BsGoal`, `BlkGoals`, `BfGoals`, and `Bytecode/Evaluate.lean`. Untracked files ignored.

## Verdict

**Merge after fixes.** Nothing is unsound. `EnvData` holds only environment facts, and `total_image` discharges `d96_nb` itself, so the composition is clean. One check fails: `total_image` still takes the three goals that are already proved (S1). The fix is small and type-checks. The other findings are about wording, guards and the defence.

## Checks

1. **Frozen statements.** `Defs.lean` and `Common.lean` are unchanged in the range, and no Shared contract changed. `git diff c618a9d59c HEAD -- Cut.lean` is **not** empty: it holds ec5f2e2e06's amendment. That commit adds `inWindow ptr 16 ∧ ptr % 8 = 0` to the `k = 2` arms of `RecordAt.wloc` and `LoopAt.sw_loc`, and wraps lines in `BInv`, `BOut`, `AsForm`, `Pw` and `EvCall` with no change to their content. The defence section "Side `2`'s weights are readable" covers it, `review-wb2-wloc3.md` reviewed it, and the freeze moved to ec5f2e2e06. `git diff ec5f2e2e06 HEAD` on the three files is empty. I compared the earlier amendments in the range with their defence sections and they match: `ErrL.kids`, the `pt_mem`/`pt_bc`/`mem_len`/`eval`/`early`/`sides_ok`/`blocks_ok`/`blk_*` fields, `LoopAt.fsel_cap`/`tsel_cap`, `wloc`/`sw_loc`, and `OkOut.claims_cap`/`no_fail` (the table at defence lines 230 to 248). The new weights clause is weaker than the code's two loads need, not stronger.
2. **Stop and grow sites.** The table is below. None of this group's files has its own allocation site. The composition adds none.
3. **Hygiene.** No `sorry`, `axiom`, `native_decide`, `bv_decide` or `implemented_by`. The guards on `vbb_run`, `total_of_parts`, `callees_image`, `total_image`, `goalB26`, `goalB37a`, `goalB35`, `vbbFail_split`, the four loop theorems and `Evaluate.total`/`total_image` all show `[propext, Classical.choice, Quot.sound]`. Some results have no guard (S6).
4. **Model facts.** `FailSplit` and `TailModel` derive everything from the Model's definitions: `vbb_tail` and `vbb_of_tail` give an iff, `rest_none` concludes the contract's own `none`, and the ground facts come from `mem_ground0` and the `not_*Fail` lemmas. Nothing is assumed.
5. **`EnvData`** (`TotalOfParts.lean:140`):
   - `d5`, `d8`, `d16` and `d96` are memberships in `env.data` at link addresses.
   - `d96_nb` says the static block `d_c96`'s end lies below `env.stackLimit`. That is a fact about the environment's layout, not about the run. `total_image` discharges it from `env.stat_le_stack` under `hae`, as `VerifyKeccakImage` does (`TotalImage.lean:125-129`).
   - `d96` comes from the premise `hd96`, which states the image's 12 zero words at `0xa00012b8`.
   - No field mentions a machine state, a register or the transcript.
6. **Composition shapes.**
   - `GoalB33`, `GoalB34`, `GoalB35` and `GoalB36` have exactly the shapes of `blk_body`'s premises `b33` to `b36`, once `bL .. S` are fixed.
   - `GoalB37a` and `GoalB37b` have the shapes of `side_step`'s `b37a` and `b37b`, once `k fs ts` are fixed.
   - `GoalB26` is `b26c`'s statement without its two extra premises, which `goalB26` takes from `hE.d96` and `hE.d96_nb`.
   - `goalB35` takes `ClmulC` from `Callees`. `goalB37a` needs no callee.
   - In `vbb_run` each continuation passes every ghost argument the next part takes. The file builds, which confirms it.
7. **`total_image`'s premises.** The environment facts are `hae`, `KeccakFData`, `hsl`, `hd8`, `hd5`, `hda`, `hd16`, `hd96` and `hn`. `total_of_parts`'s link fact `hD` is discharged by `rfl`, and `Callees` by `callees_image`. The goals are still all seven (S1).

## Findings

**S1 (blocking for this merge's check; cheap). `TotalImage.lean:115-116`, `total_image`.**
- **Problem.** `total_image` takes `gB26`, `gB35` and `gB37a` as premises, but `goalB26` (`BsGoal`), `Bf.goalB35` (`BfGoals`) and `goalB37a` (`BlkGoals`) already prove them. The image theorem therefore does not state what is left open, which is `GoalB33`, `GoalB34`, `GoalB36` and `GoalB37b`.
- **Failure scenario.** A reader or the coordinator's gate counts seven open goals instead of four. If one of the proofs regressed, nothing downstream would notice, because the image theorem never uses it.
- **Fix.** Import the three goal modules into `TotalImage`, or into a small new module above it, and drop the three premises. The scratch check `review-merge/StmtOpen.lean` does exactly this: `total_image goalB26 gB33 gB34 Bf.goalB35 gB36 goalB37a gB37b ...`, over the four open goals and the same environment facts. It type-checks with rc 0 and axioms `[propext, Classical.choice, Quot.sound]`.

**S2 (non-blocking). `TotalOfParts.lean:138-139`, `EnvData`'s docstring.** The docstring lists three items: the bound, the class mask and `[1]`. It does not mention `d96` (the zero block `d_c96_2ea9ab91`, which `sumcheck`'s `InputOk` reads in B26) or `d96_nb` (that block's end below the stack limit). The docstring no longer says what the structure holds.

**S3 (non-blocking). `TotalOfParts.lean:5-6`, `TotalImage.lean:4-5, 112`.** These docstrings say "the parts still being proved" and list `GoalB26`, `GoalB35` and `GoalB37a` among them, but those three are proved. This is stale wording that goes with S1. `total_of_parts` itself may keep all seven goals as its interface, but the docstrings should say "taken as goals" rather than "still being proved".

**S4 (non-blocking). `BfGoals.lean:4`.** The module docstring says "Parts B33 to B35 ... as `TotalOfParts`' goals", but the file holds only `goalB35`.

**S5 (non-blocking). `TailModel.lean:16` (124 characters) and `:69` (121 characters).** Both lines are over 120 characters. These are the only over-long lines in the group, counted in characters, not bytes.

**S6 (non-blocking). Missing axiom guards.**
- `Stubs.lean`: only `stub3595` has a guard. The other 13 stubs do not.
- `TailModel.lean`: none of `vbb_tail`, `mem_dec`, `mem_ground0`, `mem_ptlen`, `mem_tvlen` or `rest_none` has a guard.
- `FailSplit.lean`: `sideFail_iff`, `vbb_of_tail`, `chkd_dec` and `not_vbbFail` have none. Only `vbbFail_split` does.
- Each module lists these as main results. The guard on `total_image` covers only those that some part uses.

**S7 (non-blocking, for the coordinator). The brief's freeze point is stale.** Comparing against `c618a9d59c` is not empty, as check 1 explains. The cuts are frozen from `ec5f2e2e06`, as the defence and `review-wb2-wloc3.md` record.

**S8 (non-blocking). Defence drift, `wb2-defence.md`.**
- The `total_of_parts` section (line 661) lists `EnvData` as "the masks ..., `DataWords` of `d_c16`", and `total_image`'s environment facts as ending at `hd16`. Both omit `d96`, `d96_nb` and `hd96`, which the B26 section and the code have.
- No section covers `goalB35` (`BfGoals`), `BlkLoop`'s four loop theorems, `Stubs` or `BlkBase.Sum`. `goalB37a` is mentioned only in passing.
- Line 234, "No committed part produces an amended cut", is stale: `b26` produces `Bs` and `b31` produces `SInv 0`.

**S9 (non-blocking). `BlkBase.lean:6`.** "Review N2 asks this state of whatever takes over at 3320" is history in reference text. The docstring should say what `Sum` is, without the review that led to it.

**S10 (nit, outside the group's files). `BsPartH.lean:59-61`, `b26c`.** `b26c` takes `EnvData` and also two of its fields as separate premises. It could read them from `hE`, and then `goalB26` would be `b26c` itself.

## Stop and grow sites

| site | where | inequality | from |
| --- | --- | --- | --- |
| composition | `vbb_run`, `total_of_parts` | none added | Every stop goes to `V.hstop` inside a part. `total_of_parts` builds `Vx` from the contract's `Pre` and `hstop` only (`TotalOfParts.lean:404-408`). |
| `halt` stub 3562 | `Stubs.stub3562` | `¬ Room env.alloc τ0 (vbbP l bc)` | Taken from the part that jumps there: the inlined allocation's failure, in the callers outside this group. The stub only forwards it, as `.inl`, to `V.hstop`. |
| panic stubs 3492 to 3595 | `Stubs` | `VerifyBusBalanceFail l bc t` | Taken from the caller and forwarded as `.inr`. Not a heap site. |
| `totals` growth in B37b (open) | `BlkBase.Sum.heap` | `spentTo (18 + k) - alignSize (4 * E) + alignSize (4 * E) = spentTo (18 + k) ≤ vbbP` | `vbbParts[17 + k] = sideP ..`, whose last term is `alignSize (4 * E)`, so the subtraction does not truncate. Then `spentTo_le` (`FinCall.lean:68`) with `18 + k ≤ 20` gives the bound. `SInv (k + 1)`'s budget `spentTo (17 + (k + 1))` is the same number. The inequality follows from `Sum`'s own facts. |
| B26's `sumcheck` stop and its `ReadOk` | via `goalB26` | Room: `spentTo 10 + sumcheckP 3 4 = spentTo 11 ≤ vbbP` | The Room inequality is the B26 part's own, not this group's. Here I checked only that the extra facts it needs (`d96`, `d96_nb`) reach it from `EnvData`, with nothing more assumed. |

## Commands

- Line lengths were counted in characters (Python), and dashes and forbidden tactics were found with `grep -P`, over the group's files.
- `lean-slot.sh --timeout 1800 lake env lean review-merge/StmtOpen.lean` gave rc 0 (S1's fix).

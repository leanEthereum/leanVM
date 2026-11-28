# Defence: wave 8, track P3g (WHIR weights), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t9`, branch `formal/rv64mc-partial-p3g`. Base `c51aaf0f8`. Head `231b5dba4`. Commits:

* `f5d493b0a` feat(formal): rv64mc induced_weight computes Model.inducedWeightRust, windowed (item 1, induced_weight 97)
* `f1d0b5507` feat(formal): rv64mc GluedWeight::evaluate computes its value, windowed, with no hypothesis (item 2, GluedWeight::evaluate 89)
* `231b5dba4` feat(formal): rv64mc evaluate_basis computes basisRust, windowed (item 3, verify_stacked_opening closure 88)

Paths below are relative to `formal/rv64mc/`. Logs named here are in this directory (`runW8p3g/`).

## Claims common to the batch

* Files: only new Lean files, plus `README.md` (the `Proof/` bullet, the `P8` list of the `Table/` bullet) and `notes/status.md` (rows 88, 89, 97). `git diff c51aaf0f8 --name-status` prints exactly 12 lines: `M README.md`, `M notes/status.md`, `A` for `Proof/Whir/InducedWeightW.lean`, `Proof/Whir/InducedWeightW/{Model,Inv,Inner,Outer}.lean`, `Proof/Whir/GluedWeightEvaluateW.lean`, `Proof/Whir/EvaluateBasisW.lean`, `Proof/Whir/EvaluateBasisW/{Buf,Loop}.lean`, `Table/WhirP8P3g.lean`. No trusted statement, existing spec, existing contract or existing proof changed.
* No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`, `decide +kernel`; no line over 120 characters; no U+2013/U+2014: `python3 scan.py <every changed .lean file>` prints `[]` (`scan.py` here; it skips `#print axioms` lines).
* Pins `[propext, Classical.choice, Quot.sound]` by `#guard_msgs`: `Table/WhirP8P3g.lean` (`subspaceAtFT`, `inducedWeightF`, `inducedWeightW`, `gluedWeightEvaluateF`, `gluedWeightEvaluateW`, `evaluateBasisF`, `evaluateBasisW`), `InducedWeightW.total`, `GluedWeightEvaluateW.total`, `EvaluateBasisW.total`.
* Raised `maxHeartbeats`, each with a reason comment and a measurement (logs `hb_*.log`):
  * `InducedWeightW.outerW` 1000000. With the option removed it fails `(deterministic) timeout at whnf, maximum number of heartbeats (200000)` (`hb_O200.log`), and it already failed at 200000 with every goal after the executor closed by `sorry` (the executor run alone is over budget); at 400000 the full proof times out too (seen during development). `InducedWeightT.outer`, the same run without values, fits in 200000; the difference is the executor's larger context (the value hypotheses are packed, but the `AtFT` callee's post has `SubspaceAtT.PostT` and the sealed `AtQ`).
  * `EvaluateBasisW.finW` 1000000, as `EvaluateBasisT.fin` (same reason). At 500000 it fails (`hb_L500.log`: timeout at line 81, `finW`).
  * `EvaluateBasisW.loopW` 500000 and `EvaluateBasisW.total_raw` 500000, as `EvaluateBasisT.loop` and `total`; both pass at 500000 (`hb_L500b.log`, `hb_T500.log`), not tested lower.
* Evidence, after the last edit, from `formal/rv64mc`: `timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Table.WhirP8P3g` gives `Build completed successfully (5596 jobs).` (`final.log`; it imports every new module; `grep -i warning final.log | grep -v 'Reverse\|ESumBlock' | wc -l` prints `0`). `campaign/scripts/lean-check.sh <f>` on each new file prints only its timing (`checks.log`): `InducedWeightW/Model` 2.3 s, `Inv` 2.6 s, `Inner` 6.4 s, `Outer` 19.6 s, `InducedWeightW` 11.1 s, `GluedWeightEvaluateW` 14.9 s, `EvaluateBasisW/Buf` 2.4 s, `EvaluateBasisW/Loop` 33.7 s (5.7 GB), `EvaluateBasisW` 12.8 s, `Table/WhirP8P3g` 2.4 s.

## The decision shared by all items: functional total contracts, then `holds_abort_code`

* **What**: as tracks P3 to P3f: `FnT := ∀ ghosts, HoldsT env p i need PreF Post Out (Stop := AbortStop)` with `PreF := XT.PreT ∧` the first partial contract's `Pre` and `Post`, `Out` the first contract's, unchanged; proved by re-running the total proof (same cut points, same `Total.loop` measures, every original invariant kept as the first conjunct) with values added; `specW := ∀ ghosts, HoldsW … PreF Post Out` by `ofT := (h …).holds_abort_code`. The partial `Pre` is sealed (`@[irreducible] ExtraS`) for the executor; callee value contracts are sealed too where the executor would otherwise unfold them (`AtS`/`AtQ`, `CallW`/`EvPost`, `DotS`/`DotQ`).
* **Why**: the total proofs carry every window, alignment, footprint and frame fact; the values only need contents carried and callee values read off their posts.

## D1. Item 1: `induced_weight` (97)

* **What**:
  * `Proof/Whir/InducedWeightW/Model.lean`: `step` (one factor `p * (1 + mulKE c (1 + v))`), `prod` (the first `j` factors of `point.zip what` from the weight), `qstep`, `tot` (the total over the first `k` queries); `step_limbs` (the factor's limbs are `eMul (limbs p) (baseMul c.1 (v ^ 1) ^ 1, baseMul c.2 (v ^ 1))`, the code's two `base_mul`s and `E::mul`), `prod_succ`, `tot_succ`, `rust_eq` (`inducedWeightRust ml qs qw point = some (tot s point qw qs (min |qw| |qs|))` when `|point| = ml` and `SubspaceRust.new ml = some s`), `loop_len`, `new_len` (`Subspace::new`'s two vectors are not empty).
  * `Inv.lean`: `Ins` (the three slices' contents at `a2`, `a4`, `a6`, live), `Vals` (`Ins` and `SubspaceAt` of `s` at `top - 176`), `Ins.keep`, `sub_keep`, `Vals.keep`, `vals_call` (across a call whose frame keeps the heap below `NEXT` and the stack from `sp` up except its `out`, which is at or above `top - 128`), `heapKept_stores`, `whatAt` (`s.at (ofBitVec (qs.getD k 0))`), `TotR` (the total's limbs in `s11`, `s10`), `OInvW`, `IInvW` (adds `n = min |point| |what|`, `what`'s first `n` words at `W` live, the product over the `n - e` pairs done in `s5`, `s6`), `MInvW` (halfway, instruction 154: the two `base_mul`s in `s9`, `a0`), `FinInvW`; load lemmas `what_load`, `point_load`, `elist_load`.
  * `Inner.lean`: `prod_succ_limbs`, `tot_succ_limbs`, `inner_aW`, `inner_bW`, `innerW` (`Total.loop` over `IInvW`, measure `e`, as `InducedWeightT.inner`).
  * `Outer.lean`: `AtFT` (see D1a), `atFT`, `AtS`/`AtQ`/`at_sealed`, `outerW` (`Total.loop` over `OInvW`, measure `d`, as `InducedWeightT.outer`).
  * `InducedWeightW.lean`: `finW` (stores `Ok`, `x27`, `x26`; `ResultEAt` of `rust_eq`'s value), `wvec_of_fresh`, `sub_of_fresh`, `new_okW` (over `SubspaceNewW.FnT`; `NewPost` at the model's `s` gives `FreshSubspaceAt`, hence `SubspaceAt` by `new_len`), `ExtraS`, `total_raw` (the `Err` path: `point.len ≠ message_log` gives `inducedWeightRust = none`, the slot's `1` and `0x12`), `PreF`, `FnT`, `specW`, `ofT`, `total`.
* **The subspace is fixed up front**: `total_raw` takes `s` with `SubspaceRust.new (regs .x11).toNat = some s` from `SubspaceRust.new_eq` (`message_log < 64` is in `InducedWeight.Pre`), so every invariant names the model's subspace; `new_okW` reads `NewPost` at that `s`. `new_okW`'s cut needs `R .x11 = regs .x17` (the `a1` of `Subspace::new`, set at label 23), added beside `NRegs` and closed by the executor in `total_raw`.
* **Values of the slices** are carried in the current memory (`Ins M`, with `Live M`), not read through the function's own frame: `InducedWeight.Pre` does not make the result's slot apart from the slices, and the slot is written only at the exit, so each step keeps them by the callees' frames (`HeapKept.of_frame`) and the stack stores (`heapKept_stores`).
* **Post** (`InducedWeight.Post`, unchanged): `ResultEAt m' sret (inducedWeightRust ml qs qw point)`.
* **Pre at the call site** (`python3 campaign/scripts/sites2.py inducedWeight`: one site, `GluedWeight::evaluate` (89) step 12, a tail call, `a0` unchanged, `a1 = t0` (`message_log`), `a2` the queries loaded from `a1 + 8`): discharged in Lean by `GluedWeightEvaluateW.fn_queries` (D2): `InducedWeightT.PreT` as `GluedWeightEvaluateT.total` discharges it (`hpre_16`'s two `SliceN`, the point's `OwnSlice` via the executor), `InducedWeight.Pre`'s conjuncts from `GluedWeightAt (.queries …)` (`message_log` word, the two `VecAt`s and `Live`s through `vec_fields`) and `GluedWeightEvaluate.Pre`'s `x` (`SliceArgs`, `Live`) and `Shape` (`ml < 64`).
* **Post users**: `GluedWeight::evaluate` (89): `hret2_16` is its own post (`GluedWeightRust.evaluate (.queries …) = inducedWeightRust …`).
* **Table**: `Table/WhirP8P3g.inducedWeightF` (callees `WhirP8P3f.subspaceNewF`, `subspaceAtFT`, `FieldT.baseMul`, `FieldT.eMul`; hypotheses clmul table, `hnext`, `hend`), `inducedWeightW := ofT`. Row 97 now A.

### D1a. `AtFT`: a second functional contract of `Subspace::at`

* **What**: `InducedWeightW.AtFT := ∀ s, HoldsT (SubspaceAtW.PreF env s) (fun … => SubspaceAtT.PostT … ∧ Subspace.AtPost …) (SretOut 24)`, proved by `atFT` from `SubspaceAtW.total_raw` and `SubspaceAtW.post_of` (both public), instantiated as `Table/WhirP8P3g.subspaceAtFT` with exactly `WhirP8P3c.subspaceAtF`'s callees.
* **Why**: `SubspaceAtW.FnT`'s post is `AtPost` alone; the inner loop's `IInv` needs `what`'s buffer in a window and 8-byte aligned (`InWin env W (8 n)`, `W % 8 = 0`), which only `PostT`'s `BufT` gives (`InducedWeightT.outer` reads `hret1_19`). Rejected: stating `InWin` from `Fresh` (not derivable: `Fresh` says nothing of windows).
* **Claims**: `AtFT` is stronger than `SubspaceAtW.FnT` (same precondition, post a conjunction with `AtPost`); `SubspaceAtW` is unchanged.

## D2. Item 2: `GluedWeight::evaluate` (89), with no hypothesis left

* **What**: `Proof/Whir/GluedWeightEvaluateW.lean`: `ExtraS`, `fn_ood` (callee `EqEvalOwnT.specT … pt x`, whose post is the value; `Ok` and the value stored), `fn_queries` (tail call through `InducedWeightW.FnT … qs qw x`), `PreF`, `FnT`, `specW`, `ofT`, `total` (by `cases g`, then `Isa.TContract.mono` unseals). Each variant's executor run also walks the other variant's path; those goals are closed by the niche tag (`Ood`: tag `2^64 - 1`; `Queries`: the queries `Vec`'s capacity, below `2^63`, `cap_ne_tag`), as in `GluedWeightEvaluate.ok_ood`/`ok_queries`.
* **Why**: the existing `GluedWeightEvaluate.ok` takes the windows-free `InducedWeight.spec`, which the total route cannot give; this is the windowed re-proof the P3f defence planned (`RingWeightEvaluateW`'s pattern, over `GluedWeightEvaluateT.total`'s steps).
* **Post** (`GluedWeightEvaluate.Post`, unchanged): `ResultEAt m' sret (g.evaluate x)`.
* **Pre at the call site** (`python3 campaign/scripts/sites2.py evaluate`: `verify_whir`'s closure 1 (74) step 834, `a0 = sp + 0x1e8`, `a1 = s6` the weight, `a2 = s1 + a2` the point): `GluedWeightEvaluateT.PreT` is what `VerifyWhirT`'s total proof discharges today (it takes `GluedWeightEvaluateT.specT`); `GluedWeightEvaluate.Pre` is the first contract's precondition. 74 is class C, so this is argued, not checked in Lean.
* **Post user**: `verify_whir`'s closure 1 (74), the glued claim's weight value; class C.
* **Table**: `Table/WhirP8P3g.gluedWeightEvaluateF` (callees `inducedWeightF`, `MultilinearT6e.eqEvalOwn`; hypotheses clmul table, `hnext`, `hend`), `gluedWeightEvaluateW := ofT`. Row 89 names it; `Table/Whir.gluedWeightEvaluate` (windows-free) still takes `InducedWeight.spec` and is left as it was.

## D3. Item 3: `verify_stacked_opening`'s closure 88 (`evaluate_basis`)

* **What**:
  * `Proof/Whir/EvaluateBasisW/Buf.lean`: `ev`, `cw`, `Buf cs point q j M` (where the first `j` claims' weights all evaluate at the point, `(cs.take j).mapM ev = some ws`, the block at `q` holds `ws`), `mapM_length`, `mapM_take_succ`, `buf_zero`, `buf_step` (the block kept below `q + 16 j` by the call, then claim `j`'s value stored at `x - 8`, `x`), `evec_keep`, `sw_keep` (a claim's `StackWeightAt` across a memory keeping the heap below `NEXT`, its 64 bytes live), `elemsAt_eq` (the block's elements are `ws` where it holds them).
  * `Loop.lean`: `CallW`/`EvPost`/`callW`/`callW_of`/`evPost` (`StackWeightEvaluateW.FnT` sealed), `LInvW` (`LInv ∧ Buf … (n - (k + 1))`), `FInvW` (`FInv`, the block live in `M` for `16 n` bytes, `Buf … |cs|`), `DotS`/`DotQ`/`dotW` (`DotOwnT.specT` sealed), `finW`, `loopW`.
  * `EvaluateBasisW.lean`: `ExtraS`, `total_raw` (`EvaluateBasisT.total`'s steps, the two paths into `finW`/`loopW` with `buf_zero`), `PreF`, `FnT`, `specW`, `ofT`, `total`.
* **Why `Buf` is conditional**: `StackWeight::evaluate`'s post gives the value only where `w.evaluate point = some v`; `basisRust` is `mapM` then `dotRust`, so the block's contents are needed exactly where `mapM` returns.
* **Why `dot`'s ghost is `elemsAt M q n`** (the elements the block's bytes hold, `DotSafeT.elemsAt`): `dot`'s precondition needs `SliceArgs` of some list before the call, also where some weight does not evaluate; `sliceArgs_elemsAt` gives it unconditionally, and where `mapM = some ws`, `elemsAt_eq` turns it into `ws` (`finW`'s last goal).
* **Why `DotOwnT` and not `DotSliceSafeT`**: the value needs `Dot.Post`; `DotOwnT.PreT` asks both slices `Owned` even when empty. The scales are `Live` (`BasisEnvAt`'s `EVecAt`); the block is live from the loop's `Fresh` bound, or, with no claims, the dangling `8`, live since `NEXT ≥ 0x10000000` (`Windows.next_ge`); `FInvW`'s second conjunct carries this.
* **The claims and the point** are read at the entry memory and kept to each cut by `HeapKept.of_frame` of `LInv`'s/`FInv`'s own frame `env.Frame top F m M` (no extra invariant needed).
* **Post** (`StackedOpening.BasisPost`, unchanged): `∀ v, basisRust cs scales point = some v → a0, a1 = limbs v`.
* **Pre at the call site** (`python3 campaign/scripts/sites2.py closure1`: `verify_whir`'s closure 1 (74) step 815, `a0` the captures loaded from `sp + 0x78`, `a1`, `a2` the point from `sp + 0x1d0`, `sp + 0x1d8`): `EvaluateBasisT.PreT` is what `VerifyWhirT` discharges today (it takes `EvaluateBasisT.specT`); `BasisPre` is the first contract's. 74 is class C: argued, not checked in Lean.
* **Post user**: `verify_whir`'s closure 1 (74), the basis value in the final check; class C.
* **The brief's "over 99 and 89"**: 88's callees are `alloc`, `reserve`, `handle_error`, `StackWeight::evaluate` (99) and `dot`; it does not call 89. The proof uses 99's functional contract (`WhirP8P3c.stackWeightEvaluateF`) and `dot`'s (`DotT2.dotOwn`).
* **Table**: `Table/WhirP8P3g.evaluateBasisF` (callees `RuntimeT.alloc`, `AllocT.reserveE`, `RuntimeT.handleError`, `WhirP8P3c.stackWeightEvaluateF`, `DotT2.dotOwn`; hypotheses clmul table, `hnext`, `hend`), `evaluateBasisW := ofT`. Row 88 now A.

## Not done

Nothing on the list. Not attempted beyond it: moving the class-C caller 74 (`verify_whir`'s closure 1) onto the three new contracts, which is what checks their preconditions in Lean.

## Where to look hardest

* `InducedWeightW/Outer.lean` `outerW`'s six branches: the `no pair` paths use `min |point| |what| = 0` from the branch condition (`hc_2`: `point.len = 0`, or `what.len = 0` via `hwl`), then `prod_zero`; the inner-loop paths pick `n` as `point.len` or `what.len` and prove `n = min …` from `hc_1`.
* `InducedWeightW.lean` `new_okW`: the `rw [show min |qw| |qs| = (regs .x15).toNat …] at hout` (resp. `x13`) before `refine hout`, and `hsub` from `hret1_32 s (by rw [h11]; exact hs)`.
* `InducedWeightW.lean` `total_raw`: the `Err` branch (`hne` from `hc : ¬ x17 = x11` and `hpl`), and `hIn.keep ?hk` closed by sixteen `heapKept_stores` over the prologue's stack stores.
* `EvaluateBasisW/Loop.lean` `finW`'s `DotS` goal (the scales' length equal to the claims' count through `hsl`, `hcnt`, `len_eq`) and its last goal (`elemsAt_eq` with `mapM_length`).
* `EvaluateBasisW/Buf.lean` `buf_step`: the new element read back through the two stores (`a0`, `a8`), the old ones kept by `hk` and the stores' addresses at or above `q + 16 j`.
* D1a: `AtFT` is a new contract of an existing function (79) beside `SubspaceAtW.FnT`, not a change to it.

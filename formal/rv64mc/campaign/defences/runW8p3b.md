# Defence: wave 8, track P3b (WHIR leaves with in-place buffers), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t9`, branch `formal/rv64mc-partial-p3b`. Base `9b77fa97d` (the coordinator confirmed it; the brief's text names `84a10c6bb`, its parent). Head `ce591246b`. Commits:

* `ad65ab6a1` feat(formal): rv64mc EBufW, an in-place E buffer through stores and callee frames (item 1)
* `5803121e3` feat(formal): rv64mc fold_row computes foldRowRust, windowed against FoldRow.specR (item 2)
* `ce591246b` feat(formal): rv64mc ring_weight and RingWeight::evaluate compute their values, windowed (item 3, part)

Paths below are relative to `formal/rv64mc/`.

## Claims common to the batch

* Only new Lean files, plus `README.md` (the `Proof/` bullet and the `P8` list of the `Table/` bullet) and `notes/status.md` (rows 83, 100, 103). `git diff 9b77fa97d --name-status -- Rv64mc | grep -v '^A'` prints nothing. No trusted statement, existing spec or proof changed.
* No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by` (grep over the new files: empty). No line over 120 characters (counted in characters), no en- or em-dashes.
* Every `Table` theorem (`Table/WhirP8P3b.lean`: `foldRowF`, `foldRowW`, `ringWeightF`, `ringWeightW`, `ringWeightEvaluateF`, `ringWeightEvaluateW`) and each new `total` (`FoldRowW`, `RingWeightW`, `RingWeightEvaluateW`) pins `[propext, Classical.choice, Quot.sound]` by `#guard_msgs`.
* Evidence, after the last edit, from `formal/rv64mc`: `timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Table.WhirP8P3b` gives `Build completed successfully (5230 jobs).` (it imports every new module). `campaign/scripts/lean-check.sh <f>` on each new file prints no warning and no error; the only warnings in the build log are the pre-existing `Proof/Field/Reverse.lean` / `ESumBlockT.lean` module-system notes.
* `maxHeartbeats`: `FoldRowW/Inner.lean`'s `inner` sets 250000, with a comment saying why: it fails at the default 200000 and passes at 230000 (`lean-check.sh`, measured by setting 230000 and 260000; the commit message records it), after the buffer's facts were hidden from the executor's `omega` (`True → _`) and two lemmas were moved out (`pass_reads`, `pass_store`). `RingWeightW/Inner.lean`'s `inner` keeps `RingWeightT.inner`'s 400000 and its reason (same loop body, same two calls).

## The one decision: functional total contracts, then `holds_abort_code`

* **What**: as track P3 did, for each function a total contract whose postcondition is the partial `Post` (`FnT := ∀ ghosts, HoldsT env p i need PreF Post Out (Stop := AbortStop)`), proved by re-running the existing total proof (`FoldRowT`, `RingWeightT`, `RingWeightEvaluateT`: same `rv_autoT`/`rv_symT` skeleton, same cut points and `Total.loop` measures, every original invariant kept as the first conjunct) with the values added to the invariants; the windowed partial contract `specW := ∀ ghosts, HoldsW env p i need PreF Post Out` by `ofT := (h …).holds_abort_code` (track P0's recipe step 2).
* **Why**: the total proofs already carry every window, alignment, footprint and frame fact; a separate windowed partial proof would redo the memory reasoning. The functional total contract is also what a total-style functional caller calls (`RingWeightEvaluateW` calls `RingWeightW.FnT`).
* **Claims**: `PreF` is always `XT.PreT ∧` the partial `Pre` (plus one alignment for `ring_weight`, D3); `Post`, `Out` are the first partial contract's.

## D1. Item 1: `Proof/Runtime/EBufW.lean`

* **What**: for `EListAt m a es` (element `k`'s limbs at `a + 16k`, `a + 16k + 8`): `get0`, `get1` (an element's limb at any address whose `toNat` is `a + 16k (+ 8)`), `store` (two stores of element `i`'s limbs give `es.set i v`), `nil`, `take`, `frame` (a callee's `Env.Frame` keeps the buffer when it is `Env.Owned` at the callee's stack pointer and outside the callee's `out`), `of_copy` (`memcpy`'s byte-level postcondition, both ends 8-byte aligned, gives `EListAt` at the destination; via `Transcript.getMem_of_bytes`).
* **Why this shape**: addresses as `toNat` hypotheses match the executor's address terms (`R .x24 + 18446744073709551608#64`, `R .x26`) without rewriting them; `frame` over `Env.Owned` covers both a heap buffer (`Live`) and a caller's frame slot.
* **Used by**: `FoldRowW` (`get0/1` in `pass_reads`, `store` in `step_store`, `frame` in `pass_store`, `buf_keep`, `Body`; `take`, `nil`), `RingWeightW` (`pair_reads`, `sq_store`, `elem_reads`, `of_copy` for the copy of `r`, `frame` for `r_prime` and the coefficients).

## D2. Item 2: `fold_row` (83) against `FoldRow.specR`

* **What**: `Proof/Whir/FoldRowW.lean` (`PreF := FoldRowT.PreT ∧ FoldRow.PreR`, `FnT`, `specW`, `ofT`, `total`), over `FoldRowW/Model.lean` (`cur values x rs j`: the list after `j` rounds; `part vs aff n`: a round's list after `n` pairs folded in place; `round_eq`: `foldRowRound` is `n = len / 2` pairs then the prefix; `step_store`: one pair in limbs as the code computes it; `limbs_aff`: `alpha + beta * x` as two `base_mul`s then the xor; `post_val`), `Exit.lean` (`ExitInvW`), `Inner.lean` (`LInvW`, `OInvW`, `pass_reads`, `pass_store`), `Body.lean` (`BInvW`, `round_reads`). Table: `Table/WhirP8P3b.foldRowF`, `foldRowW` (hypothesis `FieldT.ClmulTable env` only).
* **Invariants** (each the old one `∧` values): at the outer head after round `rn - (k+1)` the buffer holds `cur … (rn - k)`, as many as `x8`; at a round's head `cur … (rn - (k+1))`, as many as `x19`; in the inner loop `part (cur …) aff (h - (ki+1))` and `aff`'s limbs in `s5`, `s6`; at the final check `rs.foldl (foldRowRound x) values`, as many as `x8`. The code's in-place stores (steps 63, 64) are `step_store`; the rounds are re-read every round from memory kept since the entry (`hkeep`: the rounds are `Live` and apart from `Out`, the buffer, by `FoldRow.PreR`'s `Apart`; `roundsAt_keep`).
* **Return** (`exit_ok`): `assert_eq!(len, 1)` passes only with one value left; the header is reloaded from the caller's frame (kept: `hP`, as in `FoldRowT`), element 0 read (`get0/1`), `post_val` makes it `foldRowRust`'s value.
* **Pre conjuncts at the call sites** (`python3 campaign/scripts/sites2.py foldRow`): `verify_whir`'s closure 1, steps 501 (`a0 = sp + 0x228`) and 736 (`a0 = sp + 0x1e8`), `a2 = x26` the rounds. `FoldRowT.PreT` is what `VerifyWhirT`'s total proof discharges today. `FoldRow.PreR` is P4's corrected contract: `InFrame` (header a slot of the caller's frame), `Apart` (the row buffer allocated after the rounds' vector last grew, step 235, P4's defence D4 re-sweep row 83); `FoldRow.Pre`'s `EVecAt`, `RoundsAt`, length word: the values the caller holds. Not checked in Lean here: no caller is proved yet.
* **Post users**: `verify_whir`'s query loop (`Model.WhirQueries`' `foldRowRust (lanesOf …)`), class D; the code-map conjunct of `HoldsW` for a windowed caller's `Windows.after_frame`.

## D3. Item 3: `ring_weight` (103), and a finding against `RingWeight.spec`

* **What**: `Proof/Whir/RingWeightW.lean` (`Extra := RingWeight.Pre ∧ (n = 0 ∨ r 8-byte aligned)`, `PreF := RingWeightT.PreT ∧ Extra`, `FnT`, `specW`, `total`; `ExtraS`, `Extra` sealed `@[irreducible]` so the executor keeps it as one hypothesis), over `RingWeightW/Model.lean` (`st`: the total and the copy after `j` coefficients; `sqList t vs`: the copy with its first `t` elements squared; `prod`: the pass's product; `inner_eq` from `Model.ringWeightInner_eq`; `st_step`, `rust_eq`; `limbs_prodStep`: `ONE + value + challenge` as the code xors it), `Inner.lean` (`LInvW`, `OInvAW`, `pair_reads`, `sq_store`), `Outer.lean` (`outer`, `head`, `PInvW`, `elem_reads`, `keep2`). Table: `ringWeightF`, `ringWeightW` (hypotheses `hnext`, `hend`, clmul table).
* **Invariants**: the total in `s3`, `s2` (`limbs (st j).1`), the pass's product in `s5`, `s4` (`limbs (prod t c vs rp)`), the copy at `b` (`sqList t (st j).2`); the coefficients and `r_prime` are read from memory kept since the entry (`Live`, and every invariant's frame since has no `out`: `EBufW.frame`). At the entry the copy is `r` by `EBufW.of_copy` from `memcpy`'s `CopyPostT` (destination aligned by `alloc`'s post, source by `Extra`).
* **Finding (argued, not refuted by a run)**: `RingWeight.spec`'s `Pre` (`ESlice`: `SliceArgs EListAt` and `Live`) admits an unaligned nonempty `r`. `EListAt` then speaks of doublewords at unaligned keys, which `memcpy` (it copies bytes, `getByte` reads aligned doublewords) never reads, so the copy, and the value, need not be `r`'s. The second contract adds `(regs .x11).toNat = 0 ∨ (regs .x10).toNat % 8 = 0`. A concrete run would go through `alloc`, `memcpy`, `E::mul`, `E::square`; not done.
* **Pre conjuncts at the call site**: one site, `RingWeight::evaluate` step 9 (tail call; `sites2.py ringWeight`): discharged in Lean by `RingWeightEvaluateW.total_raw`: `RingWeightT.PreT` as in `RingWeightEvaluateT`; `RingWeight.Pre` from `RingWeightAt` (`vec_fields`); the alignment from `VecT` (`slice_of_vecT`: a nonempty vector's capacity is nonzero, so its buffer is aligned).
* **Post user**: `RingWeight::evaluate` (in Lean, the tail call's post is `hret1_16`).

## D4. Item 3: `RingWeight::evaluate` (100)

* **What**: `Proof/Whir/RingWeightEvaluateW.lean`: `PreF := RingWeightEvaluateT.PreT ∧ EvaluatePre`, `FnT`, `specW`, `total` (the tail call through `RingWeightW.FnT w.point rp w.coefficients`; `ExtraS` carries `EvaluatePre` and the point buffer's alignment, read off `PreT` in `total`). Table: `ringWeightEvaluateF`, `ringWeightEvaluateW` (no hypothesis but `hnext`, `hend`, clmul table). Row 100 now names the windowed theorem; `Table/Whir.ringWeightEvaluate` (windows-free, over `RingWeight.spec`) is untouched.
* **Pre at the call sites** (`sites2.py evaluate`): `StackWeight::evaluate` steps 28 (tail, `a0 = self + 8`, the `Ring` variant) and 63 (`Placed`, `a0 = self`, `x[..variables]`). `PreT` is what `StackWeightEvaluateT` discharges; `EvaluatePre` is what the partial `StackWeightEvaluate.ok_ring`/`ok_placed` discharge for `RingWeight.evaluateSpec` (same `EvaluatePre`). Not checked in Lean with the windowed contract (99 not done).
* **Post user**: `StackWeight::evaluate`'s `Ring` and `Placed` paths.

## Not done

* **`StackWeight::evaluate` (99) with no hypothesis left**: not attempted for budget. Obstacle: its `Table/Whir` theorem rests on the windows-free `RingWeight.spec` and `EqAbove.spec`, which the windowed contracts do not give; a windowed proof is needed. Plan: `StackWeightEvaluateT`'s proof re-run with functional callees (`RingWeightEvaluateW.FnT`, `EqEvalOwnT.specT`, `EqAboveT.specT`, `EMulT`), one variant at a time as `StackWeightEvaluate.ok_eq/ok_ring/ok_placed` do (the ghosts of each callee depend on the variant), the other paths refuted by the niche tag; the keeps across the prologue's stores are `pro_keep`, across `eq_above`'s frame `keeps_owned_frame`, the final product `ok_placed`'s last bullet.
* **`Subspace::at` (79), `derive_config` (75)**: not attempted, for budget. `Subspace::at` fills a fresh `Vec<K>`: it needs a `WordsAt` analogue of `EBufW.store` (one word per element).

## Where to look hardest

* `FoldRowW/Model.step_store` and `limbs_aff`: that the stored pair is `values[2i + 1] + affine * values[2i]` in the code's xor order and `affine = alpha + beta * x` (`Model.mulKE` is `eMulK` by `limbs_ofLimbsW`).
* `FoldRowW.lean`'s `hkeep`: the rounds kept by `Frame top Out m M` uses `FoldRow.PreR`'s `Apart` of the buffer (over `values.length`, which `Extra` equates with the header's length) from the rounds.
* `RingWeightW.Extra`'s alignment conjunct: a second contract stronger than `RingWeight.spec`; D3's finding is argued.
* `RingWeightW/Model.limbs_prodStep`: `ac_rfl` over `BitVec` xor closes the factor's first limb.
* `EBufW.frame`: `Env.Owned`'s second disjunct (at or above the callee's stack pointer) through `Frame.keeps_above`; every use here is the first (`Live`).

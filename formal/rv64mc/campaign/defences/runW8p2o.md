# Defence: wave 8, track P2o (Keccak GKR), batch 6

Worktree `/home/devops/leanEthereum/leanVM-t10`, branch `formal/rv64mc-partial-p2o`. Base `a4ba99f99`. Head `c0c216615` (one commit: `feat(formal): rv64mc open computes the mirror's open (OpenW, Table/KeccakP8P2o) (item 1, row 139)`). Paths are relative to `formal/rv64mc/`; logs are in this directory.

The parts were written by three forked workers under the same rules against interfaces fixed first in `OpenW/Defs.lean`: fork A `OpenW/Head.lean`, `Head2.lean`; fork B1 `OpenW/Loop.lean`; fork B2 `OpenW/Inner.lean`. I wrote `Spec/Keccak/Open.lean`, `OpenW/Model.lean`, `Defs.lean`, `Fin.lean`, `Outer.lean`, `OpenW.lean`, `Table/KeccakP8P2o.lean`, reviewed the forks' signatures and composed.

## Claims common to the batch

* **No existing Lean file changed.** New files: `Spec/Keccak/Open.lean`, `Proof/Keccak/OpenW.lean`, `Proof/Keccak/OpenW/{Model,Defs,Head,Head2,Loop,Inner,Outer,Fin}.lean`, `Table/KeccakP8P2o.lean`. Changed: `README.md` (Proof bullet, Table list), `notes/status.md` (row 139). No trusted statement, existing spec or contract changed; no `Core/` or `Tactic/` file.
* **No forbidden constructs**: `grep -n "sorry\|admit\|native_decide\|bv_decide\|implemented_by\|^axiom\|trace_state\|count_heartbeats\|maxHeartbeats"` over the new files prints nothing. **No heartbeat raise** anywhere (the total's prologue facts were moved into `pro_keep` to stay under the default).
* **Style**: a Python scan (characters) finds no line over 120 and no U+2013/U+2014 in the new files; each has a module docstring.
* **Axiom pins**: every theorem of every new file is pinned by `#guard_msgs in #print axioms` (at most `[propext, Classical.choice, Quot.sound]`); the four `Table` theorems `noneKeccak`, `noneBus`, `openF`, `openW`: `[propext, Classical.choice, Quot.sound]`.
* **Evidence**: from `formal/rv64mc`, `timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Table.KeccakP8P2o > bH.log; echo rc=$?` gives `rc=0`, `Build completed successfully (6242 jobs).`; `grep -i "error\|warning" bH.log | grep -v "Reverse\|ESumBlockT"` prints nothing (only the pre-existing module-system notes of those two files). `KeccakP8P2o` imports `OpenW`, which imports every part.

## D1. The contract (`Spec/Keccak/Open.lean`), two-sided

* **What.** `Pre`: transcript at `t` (`TranscriptAt`), `NextScalar.SlotArgs` for the 1064-byte result (result and transcript in caller frames, proof safe, apart), `ClaimAt` of `c` at `a4`, the claim `InFrame` and apart from both, the value's limbs in `a7`, `t3` (`limbs v`), **`depth ≤ 24`** and **`first + count < 2^32`**. `Post`: `match (openRust ⟨a2, a3⟩ c a5 a6 v).run t with | some ((slot,row,v'),t') => LiveVecAt slot at a0 ∧ EListAt row at a0+24 ∧ EAt v' at a0+1048 ∧ TranscriptAt t' | none => tag -1`. Both Model cases pin the binary: completeness-ready (the `VerifyBusBalance.Post` form). **No one-directional post** is introduced or used: callees' posts used are `Sumcheck.Post` (match), `EqKernel.Post` (exact `FreshVecE`), `FromElemOpt.Post`, `EMul.Post`, `SetPost`, `CopyPost` (all exact).
* **Why the two bounds.** `depth ≤ 24`: otherwise `segments = 0`, `slot_bits = 0`, `vec![None; 0]` has a dangling pointer, and `Sumcheck.PreS` asks `Live ∨ InStatic` of it (the same gap as P2m's D3). `first + count < 2^32`: the code computes the slot index `25 (first + segment) + lane` in a `usize`; the mirror indexes with a natural number; for a huge `first` the code's wrapped index can land inside `slots` where the mirror reads `0`, so the unbounded contract is false. Call sites: `verify_keccak` calls `open(…, first, 1, segments - 1, …)` and `open(…, claim, 0, segments, …)`, `first + count = segments ≤ 24`; its shape's depth is the one it was given (to be discharged at `verify_keccak`'s contract, see Not done).
* **Pre conjunct per site** (`python3 campaign/scripts/sites2.py open` not run: the only caller is `verify_keccak` 60, not at this stage). Each conjunct is what `verify_keccak`'s frame provides: transcript and result in its frame or its caller's, the claims (`sp + 0x98`, `sp + 0xf0`) in its frame.

## D2. The model cut (`OpenW/Model.lean`)

`run_none`/`run_some`: the run is the slot's `sumcheck` then a pure value. `openRow` folded: `openRow_succ` (a segment), `rowMid`/`rowMid_succ`/`rowMid_full` (lanes: `chunksRust 64 W` is `(range ((len+63)/64)).map chunkOf`, so lane `j` is `chunkOf W j`; after the last lane the segment is done), `rowIn`/`rowIn_succ` (weights, `elF`), lengths (always 64), `getD_elF`, `chunkOf_getD`, `openRow_nil` (no weights: zero row). General weights: no `1600` assumption, the short last chunk is the code's `min(r, 64)`. `slotBits_table` (by `decide` over `d < 25`): the code's comparison tree is `log2_ceil(25 segments)` per depth; `sb_lt`, `sb_le2` (in `OpenW.lean`) match each of the prologue's six branches (the `24 < depth` branch refuted by `depth ≤ 24`).

## D3. Interfaces and parts

* `Defs`: `FnT` (`PreT ∧ Open.Pre` to `PostT ∧ Open.Post`, `HoldsT`), `specW`, `ofT`; carried values `VS` (transcript at `t'`, slot vector at `sp+0x20`, `v'` at `sp+0x18/0x10`, `first` at `sp+0x60`), `VLoop` (segments, slots' `eq`, weights at the frame copies, live), `RowAt` (the row at `sp+0xa8`), `LaneJ`, `X19`; the handed-over predicates `S90W`, `RetW`, `S182W`, `F326V`, `OInvW`, `MInvW`, `MAW`, `M262W`, `IInvW`, `ILW`, `IXW`; `rowAt_keep/set/get`, `keep_hi`, `tr_hi`, `muW_hi`, `claimAt_keep`.
* **Interface fix found by fork B1**: the segment's `eq` address `s3` (instruction 116) was not tracked; `X19` added to the five loop predicates (last conjunct) before any composition; B1 and B2 re-proved against it.
* **Interface fix found by fork A**: `from_elem`'s element (the `None` stored at `sp+0x90`, instruction 24) is needed; `p90W` takes `S90A = S90W ∧ [sp+0x90] = 0`, which the total's prologue gives.
* Head (fork A): `e360W` (`Err` where the run fails), `p90W` (`FromElemOptW.FnT`), `p98W` (`SumcheckW.FnT`; `Err` branch gives `run = none` by `run_none`; `Ok` gives the slot with `slot.length = slot_bits` by `sumcheck_length`, so nonempty, so live), `p126W`, `p136W` (`EqKernelW.FnT` on the point's suffix; the length check makes `log_steps - 4` not wrap), `p158W`, `p172W` (memset through `MemsetSafeT` and `MemsetSpecO` combined; the bytes give a zero `RowAt`).
* Loops (B1, B2, `Outer`): the row is `openRow S Z W f s` at the segment head, `rowMid … j` at a lane head, `rowIn … j e` in a lane; the slot index without wrap by `hfc`; the code's `xor` as `eAdd`, products by `eMul_eq`.
* Fin: `p326W` (memcpy through `MemcpySpecT` and `MemcpySpec` combined; `elist_copy` turns copied bytes into `E`s), `p338W` (the five stores; `post_ok`; `run_some hrun` turns `Post` into the `some` branch), `ret_okW`.
* `OpenW.total`: the T prologue, then the composition; `hrun` (the sumcheck's run) is threaded from `p98W`'s `Ok` continuation to `p338W`.

### Pre at the callee sites (which fact discharges each conjunct)

* `from_elem` (48): `OptionEAt none` at `sp+0x90` (`S90A`), owned (frame); result slot `sp+0x78` (frame).
* `sumcheck` (57): `TranscriptAt t` carried from the entry through the prologue's frame stores (`pro_keep`, `tr_hi`) and `from_elem` (`keep_hi`); `SlotArgs` for `sp+0xa8` (frame, apart from the transcript at or above `top`); claim limbs `x17`, `x28` (`hv1`, `hv2`); `OptionsAt` of `slot_bits` `None`s and `Live` from `FromElemOpt.Post` and `ClonePostT` with `slot_bits ≠ 0` (`hd`).
* `eq_kernel` (78): the point's suffix from `ClaimAt` kept from the entry (`claimAt_keep`, needing `hS`, `hT`); slot `sp+0x78` in the frame. (85): the slot vector, fresh hence live.
* `memset` (90): row in the frame, owned. `E::mul` (136, 147): none. `memcpy` (168): `capart_of` (result owned at or above the callee's stack pointer, the row in the frame, `cpre_of` for the rest).

### Post users

`Open.Post` is for `verify_keccak` (60): the slot vector (`inst ++ slot`, `low ++ … ++ slot`), the row (`row[0] * word`, `dot(row, slices)`), the value, and the transcript at `t'`; its `Err` arm for the `?`.

## D4. Static `None`s (brief item 1)

`Table/KeccakP8P2o.noneKeccak` (site 450, `verify_keccak`) and `noneBus` (site 288, `verify_bus_balance`): `InStatic` of the 96 bytes (by `decide` after `hend`, `hnext`), and `OptionsAt M (…) (replicate 4 none)` for every `M` with `env.Static M`, from their `InData` hypothesis and `KeccakP8P2n.rodataNones` via `VerifyLayerW.optionsAt_nones`. Both tables are the same `.rodata` address.

## Not done

* **`verify_keccak` (60)**, item 2: not started. Budget went to `open` (about 3700 lines over nine files). Its total proof is about 4600 lines with 24 loops; the functional proof needs, besides `verifyLayerW.FnTP` and `openF`, its depth to satisfy `Open.Pre`'s `depth ≤ 24` (the shape's depth reaches it from `walk`; it is `KECCAK_DEPTH = 12` at the image's caller, argued, not checked) and `KeccakSized` carried through the layer loop.
* The `InData` facts of `noneKeccak`/`noneBus` stay hypotheses (as every static table), owed to `Final/EnvFacts` with `vl_check`.

## Where to look hardest

* `Spec/Keccak/Open.lean`: that `Post`'s offsets (`+24` row, `+1048` value) are the tuple's (instructions 168, 176, 178) and the bounds are the only additions.
* `OpenW/Model.lean` `rowMid_succ`/`rowMid_full`: lane `j`'s weights are `min 64 (len - 64 j)`, as the code's `min(r, 64)` with `r = len - 64 j`.
* `OpenW.lean` prologue: the six `slot_bits` branches against `slotBits_table` (in particular `sb_le2`'s `(0 <u depth - 2) + 9`).
* `Loop.p250W`: the slot index `25 (first + s) + j` equal to the code's `(s + first) * 25 + lane` without wrap.
* `Inner.p288W`: operand order of `scale * w` and of the `xor` (`row ^^^ product`).
* `Fin.post_ok`: the slot vector copied into the result's header, `Live` kept, `NEXT` unchanged by the five stores.

# P2p: `verify_keccak` (60) functionally (brief item 2)

Base `c0c216615`, head `878c19afa` (one commit: `feat(formal): rv64mc verify_keccak computes the mirror's verify_keccak (VerifyKeccakW, Table/KeccakP8P2p) (item 2, row 60)`). Diff range `c0c216615..878c19afa`. I wrote `Spec/Keccak/VerifyKeccak.lean`, `VerifyKeccakW/Model.lean`, `Defs.lean`, `VerifyKeccakW.lean` (`total`) and `Table/KeccakP8P2p.lean`, fixed the joins first, and four workers proved the ranges between them against those joins: A `Ent*` (labels 14 to 114), B `Mid*` (114 to 264), C `Lay*` (264 to 441), D `Inp*` (441 to the return). Logs are in `runW8p2p/`.

## Claims common to the batch

* **No existing Lean file changed.** 36 new Lean files (about 8500 lines); `README.md` (Proof bullet, Table list) and `notes/status.md` (row 60) changed. No `Core/` or `Tactic/` file, no trusted statement, no existing spec.
* **No forbidden constructs and no heartbeat raise**: `grep -n "sorry\|admit\|native_decide\|bv_decide\|implemented_by\|^axiom\|maxHeartbeats\|count_heartbeats\|trace_state"` over the new files prints nothing.
* **Style**: a Python scan finds no line over 120 and no U+2013/U+2014; every file has a module docstring.
* **Axiom pins**: every theorem of every new file is pinned by `#guard_msgs in #print axioms` (at most `[propext, Classical.choice, Quot.sound]`; 214 pins); `Table` theorems `verifyKeccakF`, `verifyKeccakW`: `[propext, Classical.choice, Quot.sound]`.
* **Evidence**: from `formal/rv64mc`, `timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Table.KeccakP8P2p > bF.log; echo rc=$?` gives `rc=0`, `Build completed successfully (6362 jobs).`, no error or warning from the new modules.

## E1. The contract (`Spec/Keccak/VerifyKeccak.lean`), two-sided

* **What.** `Pre`: the transcript at `t`, `SlotArgs` for the 88-byte result, `instance` (`SliceArgs`, `Live`), `output` (`EListAt`, length `25`, `Live`), **`depth ≤ 12`**. `Post`: `match (verifyKeccakRust ⟨a2, a3⟩ inst output).run t with | some (o, t') => OpeningsAt o ∧ TranscriptAt t' | none => tag -1`. `OpeningsAt`: the inputs' point (`+0`) and slices (`+24`) `LiveVecAt`; the outputs at `+48`: `some (pt, w)` a `LiveVecAt` and `EAt` at `+72`, `none` the niche `usize::MAX`. No one-directional post is introduced.
* **Why `depth ≤ 12`.** `verify_layer`'s `FnTP` needs a nonempty point: the first claim's point has `log_steps - 4 + segment_bits` coordinates, empty for `log_steps = 4` and `depth ≥ 13` (`segment_bits = 0`). At most `12`, `segments ≥ 2` and `segment_bits ≥ 1` (`Model.segments_le`), and `open`'s `depth ≤ 24` and `first + count ≤ segments ≤ 24` follow. The image's one call site (`walk`, step 540, `sites2.py verifyKeccak`) passes the layout's `KECCAK_DEPTH = 12` (argued from the template, discharged at `walk`'s proof); `MainSpecB` already asks `8 < depth ≤ 12` of the same site. Instead of `KeccakSized` (which pins the point to `log_steps - 4 + 1` and would need `9 ≤ depth`) the layer loop carries `Model.Sized` (point nonempty, `1600` weights), kept by every layer (`sized_vl`, from `shape_vl`: `sumcheck_length` and `linear_transpose`'s `1600`).
* **Why `Live` of `instance` and `output`.** The proof reads their values after calls (`concat`, `eq_kernel`, `dot`); with the result and the transcript in the caller's frame, allocated slices are kept by every call (`live_keep`, `inst_keep`, `out_keep`). At `walk` both are inside heap vectors (`total-status.md` line 111).
* **Pre at the call site** (`walk`, step 540): transcript `sp + 0x98` and result `sp + 0x2c0` in `walk`'s frame (`SlotArgs`); `instance` the words at `+0xf8`/`+0x100` of a heap object's vector, `output` `+0x280` into a heap vector of more than `0x40` elements (`Live`, values from their `VecT`s); `depth` the layout's `12`.
* **Post users**: `walk` (42): the inputs' point (`ring_switch`'s point), the slices (`ring_switch`'s `s`), the outputs (a column claim), the transcript at `t'`; the `Err` arm for its `?`.

## E2. Model cut and joins (`VerifyKeccakW/Model.lean`, `Defs.lean`)

* The model's text cut as the code runs: `afterGrind`, `afterSegment`, `afterLanes`, `afterLast`, `afterFirst`, `layersFrom`, `afterLayers`, `inputsOf`, `tailOf`; `verifyKeccakRust_eq` by `rfl` (the `do` join points kept: `afterLast` and `afterLayers` are the model's `if`s with the continuation inside each arm). `segments_table`, `segBits_table`: the code's comparison trees per depth, by `decide` over `d ≤ 24`.
* Joins: `I114W`, `J264W`, `I441W` (each `VerifyKeccakT`'s invariant and the values: `Rest`, the vectors, the claims, `committed` in `s9`/`s8`, the outputs `OutsAt`), `FInvW` (`FInv` and `Post`). **Interface fix found by workers B, C, D**: the code passes `a5` (instance's length) as the shape's `log_steps`, the model `a2`; `regs .x15 = regs .x12` is threaded by worker A from the entry check (`entW2`'s continuation) and taken as a hypothesis `hls` by `midW`, `layW`, `inpW`; `total` composes them.

## E3. Callees (which contract at each call)

`grinding_bits` `GrindingBitsT.specT`; `grind_check` `GcF`; `samples` `SamplesT.specT` with `Samples.spec` (model-guarded, but `samples` never fails: `Model.samples_some`); `concat` (three sites) `ConcatSliceEW.FnT`; `eq_kernel` (four sites) `EqKernelW.FnT`; `alloc`, `reserve` total; `base_mul` `BaseMulT.specT` (functional); `dot` (two sites) `DotOwnT.specT` (`Dot.Post` model-guarded; both sites have equal lengths, `25`/`25` and `64`/`64`, so `dotRust` is `some`; `NeSpecT` is not needed); `E::mul` `EMulT.specT`; `next_scalar` and `next_scalars` total with the partial (two-sided); `verify_layer` `VerifyLayerW.FnTP` (step `< 12`, `Sized`); `open` `OpenW.FnT` (`depth ≤ 24`, `first + count = segments ≤ 24`); `sumcheck` `SumcheckW.FnT` (static `[None; 4]` from `KeccakP8P2o.noneKeccak`); `memcpy` `MemcpySpecT` (its copied bytes); `multilinear_eval` `MultilinearEvalEW.FnT`.

**One-directional: none at the contract.** The model-guarded callee posts used (`Samples.Post`, `Dot.Post`) are discharged at sites where the model's step is `some`, so no completeness gap.

## Not done

* Nothing in 60. `depth ≤ 12` and `Live` of the slices are owed by `walk`'s functional proof at step 540 (argued above, not proved here).

## Where to look hardest

* `Spec/Keccak/VerifyKeccak.lean`: the `OpeningsAt` offsets (`+48` cap as the niche, `+72` the word: template steps 565 to 571) and `depth ≤ 12`.
* `Model.lean` `verifyKeccakRust_eq` (rfl over the model's join points) and `shape_vl`.
* `MidLoop.wlW`: the weights' values (`mulKE` of `1 << (j & 63)`).
* `LayLoop.ly_loopW`: `layersFrom` stepping with the loop counter; `LayOpen.p326W`/`p370W`: `a6 = segments - 1`.
* `InpTE.p558W`: the result's stores against `OpeningsAt`, both outputs cases.

## Coordinator note (review R1 of P2o and P2p)

Clean. `OpenW.lean:52` (141 columns) rewrapped at merge. `depth ≤ 24` in `open` is a gap in the callee contracts (an empty `vec![None; 0]`), not a property of the code, though its docstring and row 139 phrase it as one; `depth ≤ 12` in `verify_keccak` fits this image only (`verify_keccak_batch`, which allows 24, is not in it). `entW` is unused. What `walk` owes is in `notes/walk-obligations.md`.

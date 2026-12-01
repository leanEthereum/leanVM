# Defence: wave 8, track P6 (the bus), batch 4

Worktree `/home/devops/leanEthereum/leanVM-t11`, branch `formal/rv64mc-partial-p6d`. Base `3c4916b12`. Head `948854c5e`. Two commits, one per function:

* `ebbc697a6` feat(formal): rv64mc stack_offsets (174) computes stackOffsetsRust, functional and windowed
* `948854c5e` feat(formal): rv64mc bus_layout (150) computes busLayoutRust, functional and windowed

Paths below are relative to `formal/rv64mc/`.

## Claims common to the batch

* Files: `git diff --name-status 3c4916b12 948854c5e` prints `M README.md`, `M notes/status.md`, and `A` for `Rv64mc/Proof/Multilinear/StackOffsetsW.lean`, `Rv64mc/Proof/Multilinear/StackOffsetsW/Loops.lean`, `Rv64mc/Proof/Multilinear/StackOffsetsW/Vals.lean`, `Rv64mc/Table/MultilinearP8P6d.lean`, `Rv64mc/Proof/Bus/BusLayoutW.lean`, `Rv64mc/Proof/Bus/BusLayoutW/Vals.lean`, `Rv64mc/Proof/Bus/BusLayoutW/Front.lean`, `Rv64mc/Proof/Bus/BusLayoutW/Back.lean`, `Rv64mc/Table/BusP8P6d.lean`. No existing Lean file, statement, spec or proof changed (`BusLayoutT.at54` is reused as is).
* No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by` in the new files: `grep -nE "sorry|admit|axiom |native_decide|bv_decide|implemented_by"` over them prints nothing. Pinned `[propext, Classical.choice, Quot.sound]` by `#guard_msgs`: `StackOffsetsW.total`, `MultilinearP8P6d.stackOffsetsF`, `MultilinearP8P6d.stackOffsetsW`, `BusLayoutW.total`, `BusP8P6d.busLayoutF`, `BusP8P6d.busLayoutW`.
* No `maxHeartbeats` raised anywhere in the new files (every part elaborates under the default 200000), so there is no heartbeat measurement to record.
* `MultilinearP8P6d`'s theorems take only `hnext`, `hend` (exactly `Table/MultilinearT5a.stackOffsets`'s); so do `BusP8P6d`'s (exactly `Table/BusT6c.busLayout`'s).
* Evidence, after the last edit, from `formal/rv64mc`, with `LEAN_SLOTS=16 LEAN_SLOT_NOSCOPE=1 LEAN_SLOT_MIN_FREE=24 LEAN_SLOT_DIR=/tmp/rv64mc-lean-slots`: `timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Multilinear.StackOffsetsW.Vals Rv64mc.Proof.Multilinear.StackOffsetsW.Loops Rv64mc.Proof.Multilinear.StackOffsetsW Rv64mc.Table.MultilinearP8P6d > runW8p6d/build174.log 2>&1; echo rc=$?` gives `rc=0` and `Build completed successfully (5154 jobs).`; `grep -c "error\|warning" runW8p6d/build174.log` prints `0`. A Python check prints no line over 120 characters and no U+2013/U+2014 in the new files.
* Evidence for 150, after the last edit, same environment: `timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Bus.BusLayoutW.Vals Rv64mc.Proof.Bus.BusLayoutW.Front Rv64mc.Proof.Bus.BusLayoutW.Back Rv64mc.Proof.Bus.BusLayoutW Rv64mc.Table.BusP8P6d > runW8p6d/build150.log 2>&1; echo rc=$?` gives `rc=0` and `Build completed successfully (5184 jobs).`; `grep -c "error\|warning" runW8p6d/build150.log` prints `0`.

## D1. `stack_offsets` 174: the functional contract, `Proof/Multilinear/StackOffsetsW`

* **What**:
  * `PreF env ws := StackOffsetsT.PreT ∧ ws.length = (a2).toNat ∧ WordsAt m a1 ws ∧ (ws.length = 0 ∨ a1 + 8 |ws| ≤ a0 ∨ a0 + 32 ≤ a1)` (the sizes apart from the result's slot);
  * `PostF env ws := ClonePostT env 8 ∧ Spec.Multilinear.StackOffsets.Post env ws` (the class-C spec's own post: `VecAt WordsAt` of `(Model.stackOffsetsRust (ws.map toNat)).1` at `a0` with pointer `ptr` and capacity `|ws|`, fresh unless empty, and the log word at `a0 + 24`);
  * `SpecF := ∀ ws, HoldsT … PreF PostF (SretOut 32) AbortStop`, `specW` its `HoldsW` by `holds_abort_code` (`ofT`); `Table/MultilinearP8P6d.stackOffsetsF`, `stackOffsetsW`.
* **Why `ws.length = a2.toNat` rather than `SliceArgs`**: with `SliceArgs`' `a2 = ofNat |ws|`, `rv_autoT` absorbs the equation into the register file and every later goal names `ofNat |ws|` where `StackOffsetsT`'s invariants name `regs .x12`; the `toNat` form leaves `regs .x12` alone. The two are equivalent below `2^64` (`StackOffsets.Pre`'s `SliceArgs` gives it).
* **Why the apartness conjunct**: the sizes are read while the result's slot is still `out` of every intermediate frame (`MemOk`'s `Frame top (SretOut 32)`), which does not keep the slot's words; a slot overlapping the sizes would leave their words unknown. `ColumnKappasW.PreF` has the same conjunct for the same reason.
* **Steps** (`Loops`, the parts of `StackOffsetsT` with its cut points; each invariant is `StackOffsetsT`'s and new conjuncts):
  * `Sz M regs ws` (the sizes still at `a1`) in every invariant: from the entry by `Frame.getMem_below_next` (the sizes below `NEXT`, `BufT`; not in `out` by the apartness), kept by the buffer's stores (`sz_store`: at or above `NEXT` at entry);
  * maximum loop (`MInvF`, pc 56): `x11.toNat = foldl max 0 (take (j+1) (ns ws))` (`max_take`); at 66 (`Inv66F`) `x11.toNat = big ws` (`take_all`, `big_one` for one size, `[]` for none) and the buffer `WordsAt (replicate n 0)` (`wordsAt_zero` from `TryAllocSpecZT`'s `TryAllocPost` bytes, `init`);
  * outer loop (`OInvF`, pc 78, next size `k`): buffer and cursor `stF ws (k+1)`, the state after the passes over the sizes `big` down to `k+1` (`stF_top` at entry); test (`Inv74F`, pc 74) after the pass over `s`: `stF ws s` (`stF_nil` when there are no sizes);
  * inner loop (`IInvF`, pc 104, index `j`): `stIn ws s j` (the pass's fold after the indices below `j`), `x17 = 1 <<< (s % 64)` (`shl_eq`: the code's `s & 63`); a hit stores the cursor at `P + 8j` (`wordsAt_set`, `step_hit`), a miss changes nothing (`step_skip`); the size comparison is on words, `ws[j].toNat = s.toNat` by `BitVec.eq_of_toNat_eq`; leaving at `j + 1 = n` gives `stF ws s` (`stIn_all`);
  * `finF` (pc 116 to 210): the code's `log2_ceil` of the cursor, `0` when `satSubOne` is `0` (`log_zero`), else `64 - popc (smear … ^^^ -1)` (`log_pos`, over `Model.smear_eq`, `Model.popc_eq` of `Model/Extra/GrindingBits`: the executor's register is the same term up to the code's constants, closed by `exact`);
  * `exitF` (pc 210): the four header stores apart from the buffer (`wordsAt_apart`; empty buffers need no apartness), `rust_eq` (`stackOffsetsRust (ns ws) = ((stF ws 0).1, log2CeilRust (stF ws 0).2)`), lengths by `stF_len`.
* **Pre at the call sites** (`python3 campaign/scripts/sites2.py stackOffsets`: two):
  * `Verifier/Bus/BusLayout` step 63: `a0 = sp` (its frame), `a1 = x19` (the sizes' buffer `reserve` made), `a2 = x18` (`nf + nb`); `PreT` as `BusLayoutT.at118` discharges it. `ws` the sizes the buffer holds (`fs ++ log_rows`), its length `a2`; apartness: the buffer is below `NEXT`, the slot at the caller's stack pointer, at or above the callee's `top > heapEnd`, so `a1 + 8 n ≤ a0`.
  * `Verifier/Layout/Stack` step 70: `a0 = sp + 0x18`, `a1` loaded from `sp + 0x20` (the buffer `reserve` grew), `a2 = x12 + 1` (the count pushed); `PreT` as `StackT.at136` discharges it; apartness as above (heap buffer, frame slot).
  Both callers are class D (no functional spec yet): argued only.
* **Post users**: `bus_layout` (150) zips the sizes with the offsets into placements and stores the log as `depth` (`Model.busLayoutRust`: `stacked := stackOffsetsRust sizes`, `stacked.2` the depth); `stack` (182) likewise. Both read the offsets through the `VecAt WordsAt` and the log at `+24`, exactly `StackOffsets.Post`; `ClonePostT` serves the existing total chain.

## D2. `bus_layout` 150: the functional contract, `Proof/Bus/BusLayoutW`

* **What**:
  * `PreF env fw bs := BusLayoutT.PreT ∧ Ent env m regs fw bs`, `Ent`: `|fw| = a2`, unless `fw = []` the framework's words aligned and at or above the entry's `sp` or below `NEXT`, `WordsAt m a1 (fw.map ofNat)`, every `fw` value below `2^64`, `|bs| = a4`, every `log_rows` below `2^64`, and `m.getMem (a3 + 48 j + 24) = ofNat bs[j].logRows`;
  * `PostF env fw bs := BusLayoutT.PostT ∧ PlW m' (vecPtr m' a0) L.framework ∧ PlW m' (vecPtr m' (a0 + 24)) L.tables ∧ m'.getMem (a0 + 48) = ofNat L.depth`, `L := Model.busLayoutRust fw bs`, `PlW m Q ps`: placement `j` at `Q + 16 j` (`ofNat variableCount`, then `index` at `+8`), `Q + 16 |ps| < 2^64`;
  * `SpecF := ∀ fw bs, HoldsT … (SretOut 56) AbortStop`, `specW` by `holds_abort_code`; `Table/BusP8P6d.busLayoutF`, `busLayoutW` (over `MultilinearP8P6d.stackOffsetsF`).
* **Why `Ent`'s placement and alignment of the framework's sizes** (stronger than `BusLayoutT.WordsT`): `WordsT` admits words in the static region up to `stackLimit`, `NEXT`'s word included, which `alloc` changes (the copy would then read another value); and `memcpy` copies bytes, which read the aligned doubleword (`getByte`), so an unaligned `a1` would not copy the words `WordsAt` names. Both hold at every call site (below).
* **Why no apartness from the result**: `BusLayoutT.MemOk`'s frame has nothing `out` (`Tactic.F`) until the result's seven stores at the end, so every word the parts read is kept by the frames from the entry.
* **Steps** (`Front`, `Back`, at `BusLayoutT`'s cut points; `at54` reused):
  * `at74F`: the framework's words kept to the copy (`fw_keep`), then copied (`wordsAt_copy` over `GrownWords.getMem_eq_of_getByte`, `memcpy`'s byte post);
  * `loop1F` (`L1F`): `WordsAt P (fwW fw ++ (lrW bs).take j)`, each block's `log_rows` read through the frame below `NEXT` and pushed (`wordsAt_push`, `lr_take`); `at90F` enters it or skips (no blocks);
  * `at118F`: `stack_offsets`' `SpecF (sizesW fw bs)`; its new precondition conjuncts (length, words, apartness from its slot at `sp`) are closed by the executor from the context; post: the offsets' `WordsAt` at the vector's pointer (`sp + 8`) and the log at `sp + 24`, rewritten by `ns_sizesW` to `stackOffsetsRust (fw ++ bs.map logRows)`; the sizes kept through its frame (below `NEXT`, not in its slot);
  * `loop2F` (`L2F`): `PlW Q (plc.take j)` and the sizes and offsets still at `P`, `O` (new conjuncts `P + 8n ≤ Q`, `O + 8n ≤ Q`: `BusLayoutT.L2` does not carry them; from `alloc`'s freshness at `at146F`), each placement from size `j` and offset `j` (`plc_get`, `sizesW_eq`, `plW_push`); the log in `x22` (loaded at label 73, callee-saved through `alloc` and `memcpy`);
  * `at190F`: `PlW Q plc` kept through `alloc` (`plW_keep`); `at214F`: the blocks' placements copied (`plW_drop`, `plW_copy`), the framework's kept outside `memcpy`'s `CopyOut` (`plW_keep`, `copyOut_in`);
  * `finF`: `resF` (the seven stores over both blocks, `plW_apart`; the vector pointers; the depth word), then `busLayout_eq` (`Model.busLayoutRust` by `plc`, `rfl`).
* **Heartbeats**: none raised. The first `finF` with `resF`'s facts proved inline timed out at 200000 (`whnf`); moving them to the lemma `resF` brought it under the default.
* **Pre at the call sites** (`python3 campaign/scripts/sites2.py busLayout`: three, `Verifier/Bus/VerifyBusBalance` steps 30, 39, 48): `a0 = sp + 0x120`, `0x158`, `0x190` (frame slots, as `BusLayoutT.PreT` already needs); `a1 = sp + 0x108`, `a2 = 3` for the first two (three frame words `0`, `log_memory`, `log_bytecode`: aligned, at or above `bus_layout`'s entry `sp`, the caller's frame), `a1 = 8`, `a2 = 0` for the third (`fw = []`); `a3`, `a4` a side's `BusBlock` vector, whose `BlocksAt` (`Spec/Bus/Repr`, `BusBlockAt`: `log_rows` at offset 24 as `ofNat`, below `2^64`) gives `Ent`'s block conjuncts. Argued only: 48 is class C.
* **Post users**: `verify_bus_balance` (48): `Model.verifyBusBalanceRust` binds `busLayoutRust frameworkLogRows layout.push` (and `pull`, and `[] layout.count`; `Model/Bus.lean` lines 362 to 364), reads the depth (`require (depth < 64)`, `busGrindingBitsRust depth`, `verifyGkrRust depth`) and each placement of the framework and the tables (`eqAbove point`, lines 351, 352); `PostF` gives exactly those three fields of `Model.busLayoutRust fw bs`, the placements at the vectors' pointers. `PostT` serves the existing total chain.

## Not done

* Nothing of the list: both items done. Not attempted: the class-C callers' functional proofs (`verify_bus_balance` 48, `stack` 182), outside this batch.

## Where to look hardest

* `rust_eq` and `stF`: `stF ws j` folds `stackPass` over `(List.range' j (big + 1 - j)).reverse`, so `stF ws 0` is the Model's fold over `(List.range (big + 1)).reverse` (`List.range_eq_range'`).
* `step_skip`/`step_hit`: the Model compares `sizes.getD index 0 = size` as numbers; the code compares words; equal because both are below `2^64` (the pass's size is the word `x16`, its `toNat` the Model's `size`).
* `finF`'s `exact log_pos _`: the executor's term builds the masks `0x5555…`, `0x3333…`, `0x0f0f…`, `0x0101…` from `lui`/`addi`/shift pieces; `exact` accepts them as `Model.popc`'s literals by evaluation (as `GrindingBits.ok`'s `change` does).
* `PreF`'s apartness: argued at both call sites, not machine-checked (both callers class D).
* `BusLayoutW.Ent` against the call sites (argued): the framework's words at `sp + 0x108` of `verify_bus_balance`'s frame are at or above `bus_layout`'s entry `sp`.
* `loop2F`'s values: placement `j` is `⟨(fw ++ bs.map logRows)[j], offsets[j]⟩`; the sizes' word `j` is `ofNat` of that (`sizesW_eq`), the offset word read from the vector `stack_offsets` returned.
* `finF`: the twelve goals the executor leaves are closed in order by `resF`'s conjuncts (the eight of `BusLayoutT.fin`, then each `PlW`'s bound and elements); the depth goal is closed by the executor from `hdep`.

## Coordinator note (review R1)

Clean. Corrections: `StackOffsetsW`'s docstring says `SliceArgs WordsAt` but `PreF` uses `ws.length = a2.toNat` with `WordsAt`; `Post` gives some capacity (`∃ cap`), not `|ws|`. For 182's proof, the apartness at `Stack` 70 is `a1 + 8n ≤ next ≤ heapEnd < stackLimit ≤ a0`.

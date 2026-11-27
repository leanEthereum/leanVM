# Defence: wave 7, track T4 (multilinear, Keccak), batch 1

Base: 1aee1aa35b. Head: c2e052baa. Branch `formal/rv64mc-total-t4-1`, worktree `/home/devops/leanEthereum/leanVM-t4`, five commits (below), not pushed.

## Commits

- 95c6d5bd3 feat(formal): E::sum over verify_layer's outer range total (ESumRangeT) (32)
- 26ab2358e cherry-pick of T3's f3b8fdba4 (`ScalerMulSafeT`, `Table/MultilinearT7c`), as the brief says; not my work, not defended here. One conflict, in `README.md`'s `Proof/` and `Table/` lines (both sides extended them): resolved by taking T3's lines and re-adding my `ESumRangeT` segment and `SumT7d` name.

- 1ae253546 feat(formal): multilinear_eval::<E> total (MultilinearEvalET) (90)
- e46f196ae feat(formal): multilinear_eval::<K> total (MultilinearEvalKT) (59)
- c2e052baa feat(formal): GenericShunt over multilinear_eval::<E> total (ShuntEvalT) (172)

## What is done

| idx | function | contract | module | `Table` theorem | open hypotheses |
|---|---|---|---|---|---|
| 32 | `E::sum` over `verify_layer`'s outer range | `ESumRangeT.SumSafeT` (safety, `Post := True`, `Out` default, `Stop := AbortStop`) | Proof/Field/ESumRangeT | SumT7d.eSumRange | clmul table; RMFE_PROJECT table (InData) |
| 90 | `multilinear_eval::<E>` | `MultilinearEvalET.specT` (safety, `Post := True`, `Out := SretOut 24`, `Stop := AbortStop`) | Proof/Multilinear/MultilinearEvalET | MultilinearT7d.multilinearEvalE | env; clmul table; Scaled::new divisor (InData) |
| 59 | `multilinear_eval::<K>` | `MultilinearEvalKT.specT` (safety, `Post := True`, `Out := SretOut 24`, `Stop := AbortStop`; `PreT` the slot alone) | Proof/Multilinear/MultilinearEvalKT | MultilinearT7d.multilinearEvalK | env; clmul table; Scaled::new divisor (InData) |
| 172 | `GenericShunt::next` over `multilinear_eval::<E>` | `ShuntEvalT.specT` (`PostT`: `None` at the end, else the cursor `+ 24`; `Out := OutT`; `Stop := AbortStop`) | Proof/Multilinear/ShuntEvalT | MultilinearT7d.shuntEval | env; clmul table; Scaled::new divisor (InData) |

Ledger count after the batch: `awk -F'|' '$7 ~ /yes/ {n++; s+=$5} END {print n, s}' notes/total-status.md` -> `190 11485` (base `186 11121`); the summary table is left to the merge. Every `Table` theorem and every main `total` has a `#guard_msgs in #print axioms` pinning `[propext, Classical.choice, Quot.sound]`.

## Decisions

### D1. `E::sum` over `verify_layer`'s outer range (32): safety over the iterator its caller builds

- **What**: `ESumRangeT.SumPreT`: the iterator at `x10` (`[+0]` the claim's reference `P`, `[+8]` `&product`'s header `Q`, `[+16]` start, `[+24]` end) 8-byte aligned, `InWin 32`, `Owned` at the stack pointer; `P`'s first 24 bytes aligned, `InWin`, `Owned`, `mu` (`P + 8`, `P + 16`) a `TabW`; `Q`'s 24 bytes the same, `product` (`Q + 8`, `Q + 16`) a `TabW`. `Post := True`, `Out` default (writes nothing of the caller's), `Stop := AbortStop` (the inner sum's and `panic_bounds_check`).
- **Why**: class D, the same shape as wave 6f's `E::sum` closures (`runW6f.md` D1); no caller's safety reads the sum. `Owned` on the iterator, `P` and `Q`: their words are read after the prologue's 11 stores (and `mu`'s header at every inner call, after the frame stores and the calls), so the reads must be apart from the frame. Rejected: stating the sum (not needed for `MainSpecT`).
- **Proof**: `rv_autoT` to the prologue's end (instruction 24), then `entry_ok` with the memory abstract (`Mem`, `SavedT.MemOk` with the 11 slots) and the iterator's and headers' facts packed in a `PLift` while `rv_symT` runs (with them in context the run timed out at the second iterator load: the closer's `omega` splits the `Owned`/`InWin` disjunctions; bisected by `stop [26]` passing and `stop [28]` timing out, then passing with the facts packed); the words read are then rewritten to the entry's by `ESumFormT.kept` (`ko`, `kQ`). `loop_ok`: `Total.loop` at instruction 58 with `d = e - c` (indices left) as the measure (`LInv`: `x8 = c < e`, `e - c = d`, `x21 = b` with `c ≤ b ∧ (b = len ∨ c = b)`, `x23 = c <<< 4 + q + 8`, `Mem`); each pass stores the inner iterator (`[sp] = c`, `[sp+8] = sp`, `0`, `16`, `P`), calls 29 through `ESumProjectT.SumSafeT` (its `TabW` from `htP` read through the five stores, `rd5`, `rd5_ref`, and the frame, `kept`), checks `b ≠ c` (else `panic_bounds_check`), so `c < len` (`hcl`), reads `product[c]` (`TabW.entry'`), calls `E::mul` (`EMulT.specT` with its post dropped), back to the head with `d - 1` (`hd`, `hne`), or to the return. `Mem` across the five stores (`iter_ok`, `MemOk.slot`) and the two calls (`call_back`, `MemOk.call_below`). The empty range's return is `ret_ok`.
- **Measure**: at the back edge `e ≠ c + 1` and `c < e` give `c + 1 < e`, the new measure `e - (c + 1) = d - 1 < d`.
- **Claims**: `SumPreT` holds at the one call site (`cg.json`: callers of 32 are `[138]`). At `verify_layer` template step 42 (`python3 campaign/scripts/sites2.py sumMapRangeUsizeVerifyLayerClosure0`: `x10 = sp + 0xa0`), steps 36 to 39 store `[sp+0xa0] = x27` (the claim argument `x15`, step 14), `[sp+0xa8] = sp + 0x28` (`product`'s header, written at steps 30 to 32 from `next_scalars`' result at step 23), `[sp+0xb0] = 0`, `[sp+0xb8] = 47`. The iterator and `product`'s header lie in 138's frame (at or above 32's stack pointer, so `Owned`); the claim and `mu`'s `TabW`, `product`'s `TabW` (from `next_scalars`' `VecT`) are left to 138's proof: recorded as a new obligation in `notes/total-status.md`.
- **Use of `Post`**: `True`; 138 needs only the frame (`Out` default) and the return.
- **Evidence**: `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Field.ESumRangeT Rv64mc.Table.SumT7d` -> `Build completed successfully (5164 jobs).` (`ESumRangeT` 6.9 s, `SumT7d` 1.3 s); the axioms pin `[propext, Classical.choice, Quot.sound]` on `ESumRangeT.total` and `SumT7d.eSumRange`; no `sorry`, `maxHeartbeats`.
- **Ledger**: row 32 `yes`; the wave 6f obligation "29 at 32" marked discharged by `ESumRangeT`'s proof (it calls `ESumProjectT.SumSafeT` and proves its `SumPreT`); new obligation "32 at 138".

### D2. `multilinear_eval::<E>` (90): safety, writing at most the result's slot

- **What**: `PreT`: the result's slot (`a0`, 24 bytes) `InWin`, 8-byte aligned, `Owned`; the table (`a1`, `a2`) and the point (`a3`, `a4`) each `SliceE` (length `0`, or `InWin (16 len)` and 8-byte aligned). `Post := True`, `Out := SretOut 24` (the partial spec's frame), `Stop := AbortStop`.
- **Why**: class C; the functional `Spec.Multilinear.MultilinearEvalE.Post` (`Model.multilinearEvalRust`) is not needed for safety (the callers branch on the result's tag and use the value only in arithmetic). The table and point need no `Owned`: their words are only read, and no address depends on the values read. Rejected: `OwnSlice` (asks ownership the proof does not use).
- **Structure** (template labels `k` at program counter `2k`): `rv_autoT` through the prologue (pc 28), then `entry_ok` (memory abstract, `Mem` = `SavedT.MemOk` with out `SretOut 24` and 13 slots, the disjunctive facts packed in a `PLift` while `rv_symT` runs): the size check (`point.len() < 64 && mle.len() == 1 << point.len()`; on failure `err_ok`: `Err` stored, `Mem.out` twice for the frame), `alloc(16 N)` (`AllocPre` from the table's window: `16 N` below `2^63`), `handle_error` on a null pointer (dead, through `Aborts`), the header stored at `sp + 0x20`, `reserve(N)` (`ReserveSpecT 8 16`: its `VecT` and `GrowPre` closed from `hdr3` and `AllocPost`; its post's room clause keeps the capacity and pointer, `hroom`, `hptr3`, `hlen3`), `Mem` across it by `MemOk.call_at` with `reserve`'s `GrowOut` words below the slots (`grow_out`). `N ≠ 0` on the success path is `n_ne` (from the check's two `ult` bits: `mle.len() = 1 << k`, `k < 64`): the copy loop is a do-while and would read `mle[0]` otherwise. Then `copy_ok` (pc 92; `Total.loop` on the elements left; `store2` carries `Mem` across each pair of stores into the fresh buffer, `MemOk.fresh`), `after_ok` (pc 106: the buffer and the slot's address stored at `sp + 8`, `sp + 0x10`, `q + 8` at `sp + 0x18`; no point: `fin_ok`; else `body_ok` at the first coordinate), `body_ok` (pc 130: the coordinate read, `Scaler::new(sp + 0x20, r, n / 2)` through `ScalerNewT.safeT`, `ScalerOk` from its `PostS` by cases on `uses`, `Mem` across it by `MemOk.call_at` with `NewOut` the slot's 24 bytes; `n / 2 = 0`: to the point loop's head; else the inner loop's head with `t = h = n / 2`, the countdown end `x26 = c - h` by `cnt`, the branch `c < h - 1` refuted), `inner_ok` (pc 168; `Total.loop` on the pairs left `t`, `x25 = x26 + t`; reads `cur[2i]`, `cur[2i+1]` at `q + 32 i .. + 32` below `16 N` since `2 h ≤ N`; `Scaler::mul` through `ScalerMulSafeT.safeT` with `SafePre` from `ScalerOk`; `cur[i]` stored; `ScalerOk.keep` across the call and the stores), `outer_ok` (pc 124; `Total.loop` on the coordinates left `k`; `x9 + 16 = x21` ends at `fin_ok`, else `body_ok` with `k - 1` and the induction hypothesis as the inner loop's exit continuation), `fin_ok` (pc 216: the length `0` panics, else `cur[0]` read, `Ok` stored, the frame by `frame_out` three times).
- **Measures**: copy loop: elements left `t` (`x20 + 16 t` fixed; the back edge has `x20 + 16 ≠ x21`, so `t ≠ 1`); inner loop: `t` with `x25 = x26 + t` (`x25 - 1 ≠ x26` gives `t ≠ 1`); point loop: `k` with `x21 = x9 + 16 k` (`x9 + 16 ≠ x21` gives `k ≠ 1`, the body is entered with `k - 1`).
- **Claims**: `PreT` at the three call sites (`cg.json` callers of 90: `[172, 60, 74]`; `python3 campaign/scripts/sites2.py multilinearEvalE`): `sret` is `sp + 0` (172 step 19), `sp + 0x560` (60 step 522), `sp + 0x1e8` (74 step 857), frame slots, so `InWin`, aligned and `Owned` follow from the caller's frame; the table and point `SliceE`: at 172 from 172's own precondition (D3), at 60 and 74 recorded as an obligation. The `Scaler::new` obligation (93 at 90) is discharged by `body_ok` (noted in the ledger line T3 had updated).
- **Use of `Post`/`Out`**: `True`; the callers read the result from their own slot (`SretOut 24` says nothing else of theirs changes besides allocations).
- **Evidence**: `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Multilinear.MultilinearEvalET Rv64mc.Table.MultilinearT7d` -> `Build completed successfully (5344 jobs).` (`MultilinearEvalET` 25 s); axioms pinned on `MultilinearEvalET.total` (lax-whitespace `#guard_msgs`, the line exceeds 120 columns otherwise, as `Model/TestsPcs.lean` does) and on `MultilinearT7d.multilinearEvalE`; no `sorry`, no `maxHeartbeats`.
- **A kernel pitfall met**: a `simp only [GrowOut, rvCapAt, ...]` followed by `subst` and `omega` inside the `call_at` argument elaborated but the kernel reported deep recursion (151 s); replaced by the lemma `grow_out` on the plain addresses (the simp only resolves the register file).

### D3. `multilinear_eval::<K>` (59): the image's specialized copy; the slot alone

- **What**: `MultilinearEvalKT.PreT`: the slot `InWin 24`, aligned, `Owned`; nothing else. `Post := True`, `Out := SretOut 24`, `AbortStop`.
- **Why**: the template (`Gen/Tmpl/Verifier/Multilinear/MultilinearEvalK.lean`) is specialized to its one caller (`walk`): it stores `a1` and `a2` into the fresh buffer as two `K`s (`x21 = a1`, `x20 = a2`, steps L35 and L37) and passes `a3`, `a4` to `Scaler::new` as the coordinate's limbs, with a constant `alloc(32)`, `reserve(2)`, `uses = 1`, one pass of the inner loop, and no size check or point loop. So the partial contract `Spec.Multilinear.MultilinearEvalK.Pre` (slices at `a1`/`a2` and `a3`/`a4`, never proved, class C) does not describe this code; I did not use it and recorded this in the status row. Rejected: a slice precondition (it would be false at `walk`'s calls, which pass values, `x26` and `x19`/`x21`).
- **Proof**: `rv_autoT` to the prologue's end (pc 26); `entry_ok`: `alloc(32)`, the header at `sp + 8` (`top - 120`), `reserve(2)` (as D2, `hdr3`, `grow_out` at this offset), the header read back (pc 64); `mid_ok`: the four stores into the buffer (`store1`, `MemOk.fresh`), `Scaler::new(sp + 8, r, 1)` (`ScalerOk` is the `Plain` branch, `uses = 1 ≤ 255`), up to the inner loop's head (pc 118); `fin_ok`: stepped `through [118]`: every register is a literal there, so the executor takes only the branches taken (`x19 = 1`, `x23 = 0`, the back edge `0 ≠ 0` not taken) and no measure is needed; `Scaler::mul` through `ScalerMulSafeT.safeT`, `cur[0]` stored, `Ok` into the slot (`Mem.out` three times). `panic_bounds_check` is not a hypothesis: both bounds checks are on literals and never taken (the unused-variable linter flagged it, so I removed it from every part).
- **Claims**: `PreT` at `walk`'s two calls (steps 436, 484, `sites2.py multilinearEvalK`): `sret = sp + 0x2c0`, a frame slot. Recorded as an obligation.
- **Evidence**: `lake build Rv64mc.Proof.Multilinear.MultilinearEvalKT Rv64mc.Table.MultilinearT7d` -> `Build completed successfully (5346 jobs).` (`MultilinearEvalKT` 14 s).

### D4. `GenericShunt::next` over `multilinear_eval::<E>` (172)

- **What**: `ShuntEvalT.PreT`: the slot (`a0`, 24 bytes), the shunt (`a1`, 32 bytes: cursor, end, `&point`, `&residual`), the point's vector header and the residual (16 bytes) each an `Obj` (`InWin`, aligned, `Owned`); the cursor word apart from the slot and from the residual; unless the cursor is at the end, the current `Vec<E>` header an `Obj`; both vectors' elements `SliceE`. `PostT`: cursor at the end at entry -> the slot's tag `0`; else the cursor word `+ 24`. `OutT`: the slot's 24 bytes, the cursor word, the residual's 16 bytes. `AbortStop`.
- **Why**: `multilinear_eval`'s `PreT` needs the two vectors' elements `SliceE`. The caller (152) loops `next` until `None`; `PostT` is what its termination needs (the cursor's advance; `None` at the end). The disjointness conjuncts are needed for `PostT`'s cursor clause, since the slot and the residual are written after the cursor (rejected: dropping the cursor clause, which would make 152's loop unprovable).
- **Proof**: `rv_autoT` to pc 8; `entry_ok` reads the precondition's words in the prologue's memory (`hK`: equal to the entry's off the three slots), then splits on the cursor: `end_ok` and `cur_ok` are separate theorems because one theorem holding both runs exceeded the default `maxHeartbeats` (the limit is per declaration; each run alone fits; found after bisecting the second run's stops gave no single culprit). `cur_ok` steps to the tag's store (pc 66) with `multilinear_eval` through `MultilinearEvalET.specT`; `Mem` across its call by `MemOk.call_at` (its `SretOut` is 172's frame below the slots); the cursor word kept by its frame (`hx11`: not in `MayWrite`); `Mem.out` for the stores into the slot or the residual; `fin_ok` stores the tag and returns (`PostT` closed by the executor from `FInv`).
- **Claims**: `PreT` at 152 step 354 (`sites2.py genericShuntMapIterVecEVH6bb279b2_AsIterator_Next`): slot `sp + 0x120`, shunt `sp + 0x88` (copied from `sp + 0xb8` at steps 335 to 338), both 152's frame and disjoint; the rest left to 152's proof (obligation added). This discharges 90's `PreT` at 172 (machine-checked).
- **Evidence**: `lake build Rv64mc.Proof.Multilinear.ShuntEvalT Rv64mc.Table.MultilinearT7d` -> `Build completed successfully (5348 jobs).` (`ShuntEvalT` 6 s).

## Invariants of the whole change

- No existing statement changed: `git diff --stat --diff-filter=M 1aee1aa35b` lists only `formal/rv64mc/README.md` and `formal/rv64mc/notes/total-status.md`; every Lean file is new (6 mine, 2 from T3's cherry-picked commit).
- Final build of every module added: `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Field.ESumRangeT Rv64mc.Table.SumT7d Rv64mc.Proof.Multilinear.ScalerMulSafeT Rv64mc.Table.MultilinearT7c Rv64mc.Proof.Multilinear.MultilinearEvalET Rv64mc.Proof.Multilinear.MultilinearEvalKT Rv64mc.Proof.Multilinear.ShuntEvalT Rv64mc.Table.MultilinearT7d` -> `Build completed successfully (5380 jobs).`, no warning from these modules.
- `grep -nE "sorry|admit|native_decide|bv_decide|implemented_by|maxHeartbeats|^axiom"` and the two dash characters over my new files: no hits; lines at most 120 characters (checked by character count; two axiom pins use `#guard_msgs (whitespace := lax)` with the message wrapped, as `Model/TestsPcs.lean` does).
- Environment facts: no new legend entry; the `Table` theorems take `env` (`hnext`, `hend`), `FieldT.ClmulTable`, `Scaled::new`'s divisor `InData` and `ESumProjectT.Tab`, all in the legend.

## Not done

Nothing in the list: 32, 90, 59 and 172 are total. (138, 139, 60 were not in this batch.)

## Where to look hardest

- `MultilinearEvalET.PreT`'s `SliceE` at 60 and 74: a table or point in static data (not in a window) would make it false there; I did not read those callers beyond `sites2.py`.
- `ShuntEvalT.PreT`'s residual: at 152 it is `[sp + 0xa0]` (from `[sp + 0xd0]`); I assumed a frame slot of 152 apart from the shunt's first word, not checked.
- `MultilinearEvalKT`: the claim that the partial `Spec.Multilinear.MultilinearEvalK` does not describe the template rests on reading the template (`x11`, `x12` stored as values); a reviewer should confirm against `walk`'s call (`x11 = x26`, `x12 = x19`/`x21`).
- `inner_ok`'s bound `2 h ≤ N`: from `h = n / 2` and `n ≤ N` (the length never exceeds the capacity: the copy sets `n = N`, each pass sets the new length to `h ≤ n`).

- `ESumRangeT.SumPreT`'s `Owned` of the claim `P`: at 138 the claim is `verify_layer`'s `&Claim` argument; `Owned` holds if it lies below `NEXT` or in a caller's frame. Not checked beyond 138's template (138 is not total).

# Batch 1, part 2

Base: c2e052baa. Head: e7d92564e (one commit: e7d92564e feat(formal): GenericShunt over next_scalars total (ShuntScalarsT)). Same branch and worktree. Moved to T4 from T3 by the coordinator as 172's sibling.

## What is done

| idx | function | contract | module | `Table` theorem | open hypotheses |
|---|---|---|---|---|---|
| 171 | `GenericShunt::next` over `next_scalars` (`verify_gkr_grand_products`) | `ShuntScalarsT.specT` (`PostT`: transcript kept, `Adv`; `Out := OutT`; `AbortStop`) | Proof/Bus/ShuntScalarsT | BusT7d.shuntScalars | env; keccak tables (InData) |

Ledger count after part 2: 191 functions.

## Decisions

### P2-D1. 171: `ScalarsIterT`'s shape over the allocating `next_scalars`, with the post 152's loop needs

- **What**: `PreT` (as `ScalarsIterT.PreT`, the shunt now 40 bytes): the transcript `TranscriptAtT` and `OwnedT`; the shunt (40), the slot (24) and the residual (16, the shunt's fifth word) each `ObjT` (`InWin`, aligned, `Owned`, apart from the transcript and its proof), the slot and the residual apart from the shunt; the size word's address (second word) `InWin 8` and aligned. `PostT`: `TranscriptAtT`, `OwnedT`, the proof's address kept, and `Adv`: `start ≥ end` gives the slot `usize::MAX` (`None`); `start < end` gives the start word `start + 1`; a tag other than `usize::MAX` gives `VecT env m' slot 16`. `OutT`: the slot, the start word, the sponge, the stream offset, the residual.
- **Why**: 152 loops on this `next` until `None`. It needs the start's advance as its measure and the transcript for its later calls. It also needs the vector (`VecT`), because it collects these vectors and later hands their elements to 172 (`ShuntEvalT.PreT` asks each `Vec<E>`'s elements `SliceE`, which `VecT`'s `BufT` gives).
- **Back edge**: the code returns to the range check (instruction 52) when the tag is `usize::MAX - 1`. `GenericShunt`'s `try_fold` continues there, and the template still contains the edge. After `next_scalars`, the tag is the vector's capacity unless it is `Err`'s `usize::MAX`. `OkVec` then gives `VecT`, whose `cap * 16 < 2^63` excludes `2^64 - 2`. So the path is refuted (`tail_ok`'s second goal) and no `Total.loop` is needed. This is T3's observation.
- **Proof**: as `ScalarsIterT`, `kept` proves the run with `PostK` (the sponge `SpongeT` and `Adv`). `total` then obtains the transcript by `TranscriptAtT.frameS`, through `out_miss`. The run is split into separate theorems, both for the heartbeat limit (which counts per declaration) and to keep disjunctions out of the executor's context:
  - `entry_ok` (pc 24 to 52): `max(start, end)` read, both branches.
  - `body_ok` (52 to 66): the exhausted range's `None` (`ex_eq`), or the start stored.
  - `call_ok` (66 to 70): `next_scalars`, through a sealed contract.
  - `tail_ok` (70 to 98): the error into the residual, the refuted back edge, or `Some`. The vector is copied by `NextScalarsT.vecT_stores`.
  - `fin_ok` (98): the epilogue.
- **Sealed contract**: `next_scalars`' precondition is unfolded by the executor into some twenty atoms. I instead sealed it as an `@[irreducible] CallPre` (the call's stack pointer, slot, transcript and memory) and proved the real `PreT` once, in `sealed`. `sealed` is built with `Isa.TContract.mono`, and its preconditions come from `TranscriptAtT.of_get` and `OwnedT.of_next`/`mono`.
  - A first attempt started `call_ok` at the call instruction itself, without `x1 = s0.hi`. The executor stopped there, because the call is indirect through `x1`. Starting at instruction 66 fixed it.
- **`Mem` across `next_scalars`**: `MemOk.call`, with `next_scalars`' `out` (its slot below the slots, the sponge, the stream offset) inside `OutT` or the stack (`nsOut`). The start word is kept by `next_scalars`' frame (`keep1_2`).
- **Claims**: `PreT` at 152's two calls (steps 140 and 184, `sites2.py genericShuntMapRangeUsizH358d5da0_AsIterator_Next`). The slot (`sp + 0x108`, `sp + 0x120`) and the shunt (`sp + 0xb8`, `sp + 0x88`) are in 152's frame. The transcript, residual and size-word facts are left to 152; I added the obligation.
- **Evidence**: `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Bus.ShuntScalarsT Rv64mc.Table.BusT7d` gives `Build completed successfully (5260 jobs).` (`ShuntScalarsT` 10 s). The axioms pin is on `ShuntScalarsT.total` and `BusT7d.shuntScalars`. There is no `sorry`, no `maxHeartbeats`, and no line over 120 characters. `bv_omega` is used twice (`ex_eq`, and refuting `start ≥ end` when the range is not exhausted); it is `omega`-based, not `bv_decide`.

## Not done (part 2)

Nothing.

## Where to look hardest (part 2)

- 152's discharge of `ObjT` for the residual and of the transcript facts at both calls has not been read beyond `sites2.py`.
- `Adv`'s exhausted clause uses unsigned `<` on the words, as the code's `ltu` does.
- **Untracked files not from this agent**: at 17:07 two files appeared in this worktree, `formal/rv64mc/Rv64mc/Proof/Transcript/ShuntScalarsT.lean` (a separate 596-line proof of 171) and `formal/rv64mc/Rv64mc/Table/TranscriptT7d.lean`. They were written by some other process. I left them untracked and uncommitted, and I neither deleted nor read them in full.


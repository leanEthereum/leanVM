# Defence: wave 8, track P1 (copies and allocation), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t4`, branch `formal/rv64mc-partial-p1`. Base `bff4ac1c6` (track P0's head). Head `ff94dfa4f`. Commits:

* `e56f17673` feat(formal): memcpy's partial contract proved, its 19 class-A users hypothesis-free (`Proof/Runtime/CopyP.lean`, `Proof/Runtime/Memcpy.lean`, `Table/RuntimeP8P1.lean`, `Table/HashP8P1.lean`)
* `2cc344a2b` merge of track P4's `fd753e9c8` (for `Spec/Runtime/MemsetOwned.lean`, as the coordinator asked). Conflicts only in `README.md` (three bullets, merged word by word with `git merge-file`) and `notes/status.md` (row 98 taken from P4, row 101 from P0)
* `c71ef18e2` feat(formal): memset's `MemsetSpecO` proved, with its C wrapper (`Proof/Runtime/Memset.lean`, `Table/RuntimeP8P1`)
* `4d4946436` feat(formal): memmove's partial contract proved, with its C wrapper (`Proof/Runtime/MoveP.lean`, `MemmoveFwd.lean`, `MemmoveBwd.lean`, `Memmove.lean`, `Table/RuntimeP8P1`)
* `27d02ee68` feat(formal): `Vec<T>::reserve` for its seven instances (`Proof/Runtime/Reserve.lean`, `Table/AllocP8P1.lean`, `Table/MultilinearP8P1.lean`, `Table/TranscriptP8P1.lean`)
* `3350d1413` feat(formal): both `try_allocate_in`s (`Proof/Runtime/TryAllocateIn.lean`, `Table/AllocP8P1`)
* `f15ff309b` feat(formal): drops 69, 71, 72 and `drop Layout` 70 (`Proof/Runtime/DropVecs.lean`, `Table/DropP8P1.lean`)
* `ff94dfa4f` docs(formal): `notes/status.md` rows, README `Proof/` bullet and `Table/` list

Paths below are relative to `formal/rv64mc/`.

## Claims common to the batch

* No existing Lean file changed: `git diff bff4ac1c6 --name-status -- formal/rv64mc/Rv64mc | grep -v '^A'` prints nothing. Outside `Rv64mc/`, only `README.md` and `notes/status.md` changed. No statement was added or changed: every theorem proves an existing contract (`MemcpySpec`, `MemmoveSpec`, P4's `MemsetSpecO`, `ReserveSpec`, `TryAllocSpec`, `TryAllocRv64Spec`, `DropSpec`) or instantiates one.
* No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`. Every `Table` theorem (39 of them) and each proof file's main theorem has `#guard_msgs in #print axioms` pinning `[propext, Classical.choice, Quot.sound]` (`for f in Rv64mc/Table/*P8P1.lean; ...` counts 9/9, 4/4, 2/2, 1/1, 22/22, 1/1 theorems/guards).
* One raised `maxHeartbeats`: `MemmoveBwd.endB_ok` keeps `MemmoveBwdT`'s `set_option maxHeartbeats 1000000` with its comment. Measured: with it removed the file fails (`(deterministic) timeout at whnf, maximum number of heartbeats (200000)` at `endB_ok`). The other three bumps `MemmoveBwdT` has were each removed one at a time and the file still checks, so I dropped them.
* Evidence (last build after the final edit), from `formal/rv64mc`: `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Runtime.CopyP Rv64mc.Proof.Runtime.Memcpy Rv64mc.Proof.Runtime.Memset Rv64mc.Proof.Runtime.MoveP Rv64mc.Proof.Runtime.MemmoveFwd Rv64mc.Proof.Runtime.MemmoveBwd Rv64mc.Proof.Runtime.Memmove Rv64mc.Proof.Runtime.Reserve Rv64mc.Proof.Runtime.TryAllocateIn Rv64mc.Proof.Runtime.DropVecs Rv64mc.Table.RuntimeP8P1 Rv64mc.Table.HashP8P1 Rv64mc.Table.AllocP8P1 Rv64mc.Table.DropP8P1 Rv64mc.Table.MultilinearP8P1 Rv64mc.Table.TranscriptP8P1` gives `Build completed successfully (5368 jobs)`. Grepping the log for `warning|error` and leaving out the old `Reverse.lean`/`ESumBlockT` "module system" warnings prints nothing. No line is over 120 characters (checked by Python, counting characters), and there are no en-dashes or em-dashes.

## 1. The route: windows-free ports of the total proofs

* **What**: each function's partial contract is proved without `Windows`, by replaying its total proof against `rvIsa.SafeN p sp1Ctx G n Q` instead of `rvIsa.Total p stmtCtx (WinOk p) Q`. So `rv_symT` becomes `rv_sym`, `Total.loop` becomes `CopyP.SafeN.loop` (the same strong induction on a measure, for `SafeN`), the continuation `HoldsT.post` becomes `Holds.post` (no code-map conjunct), and the window side goals disappear: `rv_sym` has none, because in SP1's context an access outside the windows traps, and a trap is safe.
* **Why not P0's hybrid route (`HoldsW`)**: the brief's goal was to turn the class-A theorems hypothesis-free. Those are windows-free partial proofs that take `MemcpySpec`, `ReserveSpec` and the others as windows-free hypotheses. A windowed contract would not discharge them without re-proving every one of them windowed. The ports give exactly the windows-free contracts.
* **The one semantic replacement**: the total proofs keep the destination's stores off the static data and `NEXT` by `InWin` (the destination lies in a window). The partial preconditions give `Env.Owned` instead (`CopyApart` for `memcpy`/`memmove`, `MemsetSpecO`, `TryAllocPre`). `CopyP.InWinP env a n := (a + n ≤ heapEnd ∨ stackLimit ≤ a) ∧ a + n < 2^64`, from `Owned` (`InWinP.of_owned`, using `next ≤ heapEnd` and `stackLimit ≤ top`). `InWinP.apart` is `MemsetT.InWin.apart`'s statement: a doubleword at most 7 bytes below the range or in it is neither static nor `NEXT`. Below the heap's end that holds because the heap lies below the static data. From `stackLimit` up it holds because `nextAddr + 8 ≤ stackLimit` (`env.layout`). `Kept.setByteP`, `Kept.setMemP`, `Inv.byteP`, `Inv.wordP` are `MemsetT`/`CopyT`'s lemmas over it, with the same proofs.
* **Reuse, not copies**: window-free definitions and lemmas are opened from the total files rather than restated: `MemcpyT`'s `Regs`, `DInv`..`AInv`, `slot_addr` and others; `MoveT`'s `Regs`, `FInv`, `BInv`; the loop invariants and helper lemmas of `MemmoveFwdT` and `MemmoveBwdT` (removed from the ports by a script that drops a paragraph only if it occurs verbatim in the total file and mentions nothing window-, `SafeN`- or `FxP`-related); `MemsetT`'s `Base` and the `*Inv`s; `MemsetBytesT`'s `Fill`, `splat`; `ReserveT`'s `reserveBody`; `TryAllocateInT`/`ZT`'s `res3_cap`, `res3_ptr`, `TryAllocSafePost`, `ZeroPost`, `tryAllocPost_of`.
* **`MoveP` is declared in `MoveT`'s namespace** so that dot notation on `MoveT.FInv`/`BInv` values finds the new `byteP`/`wordP`/`slotP` lemmas. It only adds names, all with a `P` suffix: `FxP`, `FxFP`, `FxBP`, `ContP`, `ret_okP`, `ret_okP'`. Look at this in review: a reader of `MoveT` will not expect declarations of its namespace in another file.

## 2. `memcpy` 223 and its users

* **What**: `Proof/Runtime/Memcpy.ok : MemcpySpec env p i 16` (the corrected spec, with `CopyApart`). At the image: `RuntimeP8P1.builtinMemcpy` (223), `memcpy` (227), then with it `finishGrow` (41), `growAmortized` (40), `doReserve` (39) and the 13 `growOne_*` (62, 65, 81, 91, 92, 118, 125, 129, 147, 166, 201, 221, 222), and `HashP8P1.digestWords` (144), `digestHalves` (56): 19 class-A theorems besides 223, as new theorems beside the old ones.
* **Claims**: the port's parts are `MemcpyT`'s at the same program counters. The differences are listed below.
  * `Fx` drops `win`, `swin`, has `dwin : InWinP` and `sn : src + n < 2^64` (from `CopyPre`'s `NoWrap`).
  * The `hW.stack` side-goal bullets were deleted (three window goals, plus the alignment bullets of the halfword stores in `endPartial_ok`, which `rv_sym` does not ask).
  * `hE` (the first 8-byte boundary's address) moved into the two branches where `n ≥ 16`. The total proof stated it before the branch using `heapEnd_le`. Without the windows it needs `dst + 7 < 2^64`, which holds only when `n ≥ 7`.
* **Pre at the call sites**: unchanged contract. `CopyApart` is the corrected one from `runFixCopy` (scope 1.3).
* **Not proved here**: callers' `Pre` discharge is the callers' business. The A theorems above already proved it against `MemcpySpec`.

## 3. `memset` 224, 229, against `MemsetSpecO`

* **What**: `Proof/Runtime/Memset.ok : MemsetSpecO env p i 0`, and `wrapper_ok` for the C wrapper (by `Forward.tail_ok`). At the image: `RuntimeP8P1.builtinMemset` (224), `memset` (229).
* **Why `MemsetSpecO`**: per the coordinator, P4 found `MemsetSpec` false, because a destination at `NEXT` or in the static data breaks `Holds`' frame. `MemsetSpecO` adds `n = 0 ∨ Owned m sp dst n`. That is exactly what `InWinP.of_owned` needs, so the proof needs nothing more.
* **How**: `MemsetBytesT.total` is written with the total-only `tsteps`/`tcond`/`TotalRv.sb` macros, so I rewrote each part with `rv_sym` (stops at 16, 24, 46, 52, 66, 75). I kept the same invariants and `Fill` lemmas. Branch facts are BitVec comparisons, which the local macro `nat_hc` turns into `toNat` facts for `omega`. The order of `rv_sym`'s branch goals differs from `tcond`'s in `hSec2` (exit first), so the bullets were swapped.

## 4. `memmove` 225, 228

* **What**: `Proof/Runtime/Memmove.ok : MemmoveSpec env p i 16`, over `MemmoveFwd.fwd_ok` and `MemmoveBwd.bwd_ok`. At the image: `RuntimeP8P1.builtinMemmove` (225), `memmove` (228, by the existing `Table.Runtime.memmove`).
* **Where the port is not mechanical** (look here):
  * The total proofs used the windows as lower bounds on pointers (`dst, src ≥ 0x10000000`) to show `x - 8` or `x - 1` does not underflow. Without them, `MemmoveBwd` had three such facts: `loopS_ok`'s `h14'`, `loopG_ok`'s `h11'`, and `lastB_ok`'s byte arithmetic. For the first two, the fact holds only in the branch that continues the loop, where the count left gives the bound, so I moved it into that branch. For `lastB_ok`, I added a hypothesis `hoS : o ≤ src + jw % 8`. Its four callers discharge it by `omega` from their `(src + jw) % 8 = o`. This is a lemma inside the proof, not a contract.
  * `MemmoveFwd.fwd_ok`: `hE` is conditional on `7 ≤ n`, the same fix as `memcpy`'s.
  * `MemmoveBwd`: two `TotalRv` manual steps (`label`, `ld8`) and their `inWindow` facts `hwA`, `hwD`, `hwX` were deleted. `rv_sym` steps the load itself.

## 5. `reserve` 38, 115, 117, 124, 169, 173, 178 and their users

* **What**: `Proof/Runtime/Reserve.ok : ReserveSpec env align size p i need` over `ReserveT.reserveBody`, from `do_reserve_and_handle`'s partial `DoReserveSpec` (class A, now hypothesis-free modulo env via `RuntimeP8P1.doReserve`). `AllocP8P1.reserve{E,OptionE,K,U8,Form,Usize,BusBlock}`. Users: `MultilinearP8P1.selectorPoint` (102), left with `env` only; `TranscriptP8P1.samples` (132), with `memcpy` and `reserve` discharged (see Not done).
* **Pre of `DoReserveSpec` at the tail call**: `GrowPre env align size`, from `ReservePre`'s `GrowPre` after rewriting `(BitVec.ofNat 64 size).toNat = size` (from `size < 2^63`). **Post users**: `ReservePost`'s length kept from the callee's frame (`getMem_owned`, the length word is not in `GrowOut`), its "no grow" implication vacuous in the grow branch (`hc`), and `Grown` from `DoReserveSpec`'s post.

## 6. `try_allocate_in` 3 and 37

* **What**: `Proof/Runtime/TryAllocateIn.rv64_ok : TryAllocRv64Spec`, from `AllocSpec`; `ok : TryAllocSpec` (the zeroed bytes included), from `AllocSpec` and `MemsetSpecO`. At the image: `AllocP8P1.tryAllocateInRv64`, `tryAllocateIn` (the latter over `RuntimeP8P1.memset`, the wrapper).
* **What replaced `SretWin`**: `res3_next` now takes `∀ k < 24, o + k ≠ nextAddr`, given once by `slot_ne_next` from `TryAllocPre`'s `Owned` slot at entry. The address fact does not depend on the memory, so it serves after `alloc` too.
* **`memset`'s `Pre` at its call** (`TryAllocateInInVerifier` 33, `sites2.py memset`): `SetPre` and `Owned m sp ptr n`, `ptr` the block `alloc` just returned (`ptr + n = NEXT`). `rv_auto` closed both with `rv_sym.heap` on. No goal was left for them.

## 7. Drops 69, 71, 72 and 70

* **What**: `Proof/Runtime/DropVecs.vecVecForm_ok`, `vecBusBlock_ok`, `vecTable_ok : DropSpec` (pre and post `True`). At the image: `DropP8P1.dropVecVecForm`, `dropVecBusBlock`, `dropVecTable`, and `dropLayout` (70) by `Table.Runtime.dropLayout` with no hypothesis.
* **Why no precondition is needed**: each loop walks `x8` by `stride` (24, 48, 80) up to `x9 = x8 + stride * n`, wrapping. The invariant `LoopInv` carries `x9 = x8 + ofNat (stride * (k + 1))`, with measure `k`. A pass ends at `x8 + stride`, and if that is not `x9` then `k ≠ 0` and the new distance is `stride * k` (`step_eq`). At entry `n ≠ 0` and `n <<< a + n <<< b = ofNat (stride * n)` (`start_eq`). Loads of the elements' pointers may read anything, and the inner drops take any arguments. The total proofs needed `BufT` only for `WinOk` and termination of the windows' reads.

## Not done

* **`linear_transpose` 36**: its `Table/Keccak.linearTranspose` takes `MemsetSpec`, which is false (P4). Re-instantiating it against `MemsetSpecO` takes a copy of `Proof/Keccak/LinearTranspose.lean` (1033 lines) with the `memset` call's `Owned` side goal discharged. Its destination is the freshly reserved buffer, so it should follow from `ReserveSpec`'s `Grown`/`Fresh`. I did not do it. The status row now says "the false MemsetSpec". `reserve` (its other hypothesis) is proved (`AllocP8P1.reserveE`).
* **`samples` 132** keeps `hsb : MemsetSpec` (false, through `Sponge::duplex`'s proof) and `hkf` (`keccak_f`). Its new theorem is stated with them as hypotheses. Removing `hsb` takes `duplex` re-proved against `MemsetSpecO`.
* **Other users of `MemsetSpec`** (the `Table/Transcript` `Duplex` section: `duplex`, `absorb`, `sample`, ...) are untouched and still rest on the false spec. This is a finding for the coordinator: every A theorem with an `hsb`/`hms : MemsetSpec` hypothesis is vacuous at the image until re-proved over `MemsetSpecO`.
* The status summary counts are left to the merge.

## Where to look hardest

* `CopyP.InWinP.apart`'s second case: from `stackLimit ≤ a ≤ b + 7`, it concludes `b ≠ nextAddr` and `b ≥ staticHi`, using only `nextAddr + 8 ≤ stackLimit`.
* `MemmoveBwd.lastB_ok`'s new hypothesis `hoS` and its four `(by omega)` discharges (lines with `ho1 ho8 (by omega)`).
* `Memset.ok`'s `hRet`: after `rv_sym` at the return, the 13 `AbiRegs` goals are closed by `rv_sym` itself from the destructured `ha` (`obtain ... := id ha`). Without that `obtain` they are left open. With it, the `assumption` alternative is never run, which is why it is absent.
* `MoveP` adds declarations to `MoveT`'s namespace (section 1).
* `DropVecs.LoopInv` and `step_eq`: the wrapping measure argument.

## Amendments, round 1 (answers to `review-w8p1-R1.md`)

New head `c138710df`. Commits after `ff94dfa4f`: `9ae5ef48d` (R1 fixes), `6a49260ec` (sponge chain), `d5c6294e4` (`linear_transpose`), `c138710df` (R1-6).

* **R1-1 (fixed, `9ae5ef48d`, then `d5c6294e4`)**: rows 51, 52, 109, 112, 113 and 149 now list `memset (224, the false MemsetSpec); keccak_f; memcpy (223, ...)` for the old `Table/Transcript` theorems. A status note after the `memcpy`/`memmove` note says that every theorem taking `MemsetSpec` is vacuous at the image until re-proved over `MemsetSpecO`, names P4's refutation `Table/MemsetScratch.memset_next_false`, and lists the `Duplex` section and `linearTranspose`. That theorem is on P4's branch, `82a24ad86`, not merged here. In round 2 the rows also name the re-proved theorems, whose remaining hypothesis is `keccak_f` alone.
* **R1-2 (fixed, `9ae5ef48d`)**: `DropVecs.vecVecForm_ok` and `vecBusBlock_ok` are now pinned too.
* **R1-3 (fixed here)**: the full list of names `MoveP` adds to `MoveT`'s namespace:
  * the structures `FxP`, `FxFP` (extends `FxP`) and `FxBP` (extends `FxP`), with their generated projections (`FxP.room`, `al`, `dwin`, `doff`, `sn`, `soff`, `FxFP.toFxP`, `FxFP.disj`, `FxBP.toFxP`, `FxBP.disj`) and constructors;
  * the lemmas `FxP.dn`, `FxP.dtop`, `FInv.byteP`, `FInv.wordP`, `FInv.slotP`, `FxFP.src`, `BInv.byteP`, `BInv.wordP`, `BInv.slotP`, `FxBP.src`;
  * `ContP` (abbrev), `ret_okP'` and `ret_okP`.
* **R1-4 (fixed, `6a49260ec`)**: `TranscriptP8P1.samples` no longer takes `MemsetSpec`. It now rests on the `duplex` re-proved over `MemsetSpecO`.
* **R1-5 (fixed)**: row 36 names `AllocP8P1.reserveE`, and from round 2 it names `KeccakP8P1.linearTranspose`.
* **R1-6 (fixed, `c138710df`)**: `MemmoveBwd.endB_ok` passes with `maxHeartbeats 400000` (the value `MemmoveBwdT` uses for its other parts), checked by `lean-check.sh` on a copy: `time 19.29 s`, no error. It now uses 400000. 200000 fails, as measured in round 0.

## Round 2: the sponge chain and `linear_transpose` over `MemsetSpecO`

### 2a. `Sponge::duplex` 113 and its users (`6a49260ec`)

* **What**: `Proof/Transcript/DuplexO.ok : Spec.Transcript.Duplex.spec`, from `hset : MemsetSpecO`. Its proof is `Duplex.ok_at`'s with one more closer. `Duplex.lean`'s `Inv` and `tail` are opened, not copied. `Table/TranscriptP8P1` gives `duplex` (113), `absorb` (112), `sample` (52), `absorbNonce` (149), `nextScalar` (109), `grindCheck` (51), each over `RuntimeP8P1.memcpy` and `RuntimeP8P1.memset` (the wrappers), with `hkf : KeccakF.spec` as the one hypothesis. It also gives `samples` (132), from `hkf`, `hnext`, `hend`, with `AllocP8P1.reserveE`. The users' proofs (`Absorb.ok`, `Sample.ok`, ...) are unchanged and take `Duplex.spec`, so only `duplex` needed a re-proof.
* **The new side goal, and the call-site fact that closes it**: `duplex`'s fill is `memset(top - 224, 0, 128)`, the frame's base, which is the callee's stack pointer. The goal `(128#64).toNat = 0 ∨ env.Owned m1 (top - 224) (top - 224) 128` is closed by the right disjunct: `top' ≤ a` by reflexivity, and `top - 224 + 128 < 2^64` from `hsp`.
* **Post users**: unchanged, since `MemsetSpecO`'s post is `MemsetSpec`'s (`SetPost`).

### 2b. `linear_transpose` 36 (`d5c6294e4`)

* **What**: `Proof/Keccak/LinearTransposeO.ok : Spec.Keccak.LinearTranspose.spec`, from `hms : MemsetSpecO`. It contains `loop1O` (with its macro `lt_iter1O`) and `ok`, copied from `LinearTranspose.lean` with one more closer each. Every other lemma is opened from `LinearTranspose`. `Table/KeccakP8P1.linearTranspose` instantiates it with `RuntimeP8P1.memset` and `AllocP8P1.reserveE`, leaving `hnext`, `hend` and the three data facts `hpi`, `hrho`, `hmagic`, as before.
* **The two new side goals**:
  * `g`'s fill: `Owned … (top - 30816) (top - 30792) 25600`. It holds because `top - 30816 ≤ top - 30792` (`gBase_toNat`, `toNat_top`) and `top < 2^64`.
  * The column sums' fill at `loop1`'s end: `Owned … (top - 30816) (top - 5192) 5120`, by `colsBase_toNat` and the same reasoning.
* **Heartbeats**: `LinearTranspose.lean` has `set_option maxHeartbeats 4000000` on `loop1` and `ok`. The copies check without either (a copy with both removed checks: `time 5.48 s`, no error), so I dropped them.

### Evidence

From `formal/rv64mc`: `campaign/scripts/lean-slot.sh --timeout 3600 lake build` of the 16 round-0 modules plus `Rv64mc.Proof.Transcript.DuplexO Rv64mc.Proof.Keccak.LinearTransposeO Rv64mc.Table.KeccakP8P1` gives `Build completed successfully (5398 jobs)`. There are no warnings or errors except the old `Reverse.lean`/`ESumBlockT` module-system ones. After `c138710df`, `lake build Rv64mc.Proof.Runtime.Memmove Rv64mc.Table.RuntimeP8P1 Rv64mc.Table.KeccakP8P1 Rv64mc.Table.TranscriptP8P1` gives `Build completed successfully (5200 jobs)`. Every new theorem is pinned (`TranscriptP8P1` 7/7, `KeccakP8P1` 1/1, `DuplexO.ok`, `LinearTransposeO.ok`). No line is over 120 characters. `git diff bff4ac1c6 --name-status -- formal/rv64mc/Rv64mc | grep -v '^A'` is still empty: no existing Lean file changed.

### Not done in round 2

* `keccak_f` stays a hypothesis of the sponge chain (track P2).
* The old `Table/Transcript` `Duplex`-section theorems and `Table/Keccak.linearTranspose` stay as they were, vacuous. Callers should move to the `P8P1` ones.

### Where to look hardest (round 2)

* `DuplexO` and `LinearTransposeO` copy only the theorems that take `memset`'s contract. Check with `diff` that the copies differ from the originals only by the `MemsetSpecO` hypothesis, the added closers, the names (`loop1O`, `lt_iter1O`) and the dropped heartbeat options.
* The `try` closers for `Owned` are guarded by `try`, so a closer that fails would leave a goal and the build would fail. The builds pass, so each closer is used.

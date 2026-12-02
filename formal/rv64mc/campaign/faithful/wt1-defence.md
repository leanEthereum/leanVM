# Wave T1 defence: memory primitives, `keccak_f`, the panic stubs

- **Worktree** `/home/devops/leanEthereum/leanVM-t7`, branch `formal/rv64mc-faithful-wt1`, base `51668e0ce` (`formal/rv64mc-faithful`), merged with `formal/rv64mc-faithful-base1` (`48a135af9`) at `1ce890e66`.
- **Brief**: `waves.md` 3.1 wave T1 and section 4 (`MemcpyGH`, `MemsetH` proved here), `WFcommon.md`. Freeze and prove T's contracts that T1's functions give (`MemcpyGH`/`MemcpyH`, `MemsetGH`/`MemsetH`, `MemmoveGH`, `MemcmpH`, `KeccakFC`), prove `memcpy`, `memset`, `memmove`, `memcmp`, `keccak_f` and the 13 panic stubs at the image. Mid-wave from the coordinator: land `Shared/Repr/Vec.lean`; re-vet with the (fixed) capture fuzzer; apply the revised section 3 and the `DstOk` rule.
- **Commits** (first parent, oldest first):
  - `346e62c79` contracts (`Mem/Defs.lean`, `Hash/KeccakF/Defs.lean`), unit fuzz (`wt1.py`), `memset`, `memcmp`, the panic stubs, the copy wrappers
  - `c96e93d28` cherry-pick of batch I's type layouts (`36be211b6`), `f599d1f60` `Shared/Repr/Vec.lean`
  - `676be1a85`, `f2242c190` cherry-picks of batch I's ledger and capture fuzzer (identical commits on base1)
  - `e5e08df55` `MemcmpH`'s write set in `StackW`'s form
  - `f969d2273` capture fuzz of T1's contracts (pre-fix tool), `465b07d30` `keccak_f`, `1a5bf3ec0` `memcpy`, `30a4fc972` closure, `1a2bcb496` `memmove`
  - `1ce890e66` merge of base1, `94c5e32e4` capture fuzz on the fixed tool, then the `Panics` fix for `AbortsH`'s move to `CoreH` and this defence with the `status.md` rows (final commit)
- Three sub-agents proved `memcpy`, `memmove` and `keccak_f` in this worktree under my brief (`scratchpad/run-wt1/common.md`); I proved the rest, checked their builds, and committed.

## 1. The frozen contracts

**What.** In track T's own modules (batch I owns `Shared/`; they move to `Shared/Contracts/Mem.lean` and `Hash.lean` at the lead's discretion):

- `MemcpyGH` (`BytecodeNew/Cut.lean`, unchanged) and `MemcpyH` (`BytecodeNew/Defs.lean`, derived by the existing `memcpyH_of_G`).
- `Mem/Defs.lean`:
  - `MemsetGH env p i need := HoldsTH env p i need (DstOk env sp dst n) (bytes [dst, dst+n) = c.truncate 8 ∧ every byte outside the destination and the callee's stack kept) (StackW env sp [dst/8*8, dst+n))`.
  - `MemsetH` derived: `memsetH_of_G (htop : env.alloc.top % 8 = 0) : MemsetGH → MemsetH`.
  - `MemmoveGH`: `Pre` `ReadOk src ∧ DstOk dst` (no apartness); post `∀ k < n, m'.getByte (dst+k) = m.getByte (src+k)` (the source **before** the call) and every byte outside the destination and the callee's stack kept; write set as `MemcpyGH`'s.
  - `MemcmpH`: `Pre` `ReadOk a ∧ ReadOk b`; post `r' .x10 = memcmpVal (bytesFrom m a n) (bytesFrom m b n)` (legacy `Spec/Runtime/Mem`'s Env-free post); write set `fun regs _ a => StackW env (regs .x2) (fun _ => False) a`.
- `Hash/KeccakF/Defs.lean`: `KeccakFC env p i need := ∀ ws, HoldsTH … (ws.length = 25 ∧ a0 % 8 = 0 ∧ DstOk env sp a0 200 ∧ WordsAt m a0 ws) (Spec.Hash.KeccakF.Post ws) (fun regs _ a => StackW env (regs .x2) (stateW regs) a)`; the environment fact `KeccakFData env` (the round constants, `π` and `ρ` tables at the image's link addresses in `env.data`).

**Why.** Each mirrors `MemcpyGH`'s shape (heap or caller's-stack destination, byte post, write set of the destination's doublewords), so callers state one kind of fact for all four. `MemmoveGH` drops the apartness: the fixtures call it with overlapping ranges (439 of 1,984 calls at `Form::add_scaled`, 24 at `subspace_roots`). `MemcmpH` first had write set `False`; revised `WFcommon.md` section 3 asks `StackW`'s form so that `call_keep` matches, so it changed (`e5e08df55`): it is weaker (allows stack writes) and still says the memory outside the stack is kept. `KeccakFC` reuses the legacy Env-free post; the fixtures place the state only on the caller's stack, `DstOk` also allows the heap.

**Revised section 3 and the `DstOk` rule.** None of the T1 contracts has a Model mirror in `Option` or a stop (all never stop; the stubs' stop is `AbortsH`'s `a0 = 2` with post `False`), so no post became two-sided. Every pointer the code stores through has `DstOk` (`memset`, `memcpy`, `memmove` destination; `keccak_f` state); `ReadOk` alone only on read-only pointers (`memcpy`/`memmove` sources, both `memcmp` strings). No change was needed for either rule beyond `MemcmpH`'s write-set form.

**Claims.** Each `Pre` holds at every dynamic call on the fixtures, each post, frame, window and stop holds there and on random states; each contract is proved at the image.

**Evidence.**
- Unit fuzz, `campaign/faithful/contract-fuzz/run_wt1.sh` (`wt1.py`, random states, frame checked doubleword by doubleword, loads checked to lie in the source's or destination's doublewords or the callee's stack): `memset_gen 5000 seed 701` 0 failures, `memmove 3000 seed 702` 0, `memcpy_rd 3000 seed 703` 0, `memcmp 5000 seed 704` 0, `keccak_f 2000 seed 705` 0, `stubs 2000 seed 706` 0 (each stub reaches `halt` with `a0 = 2`, writing only its stack). Mutations (`run_wt1_*_mut_799.log`, 100 cases each): memset 96 FAIL, memmove 37, memcpy 90, memcmp 61, keccak_f 100, stubs 100. The first memmove run had 15 FAILs, all with the source on the callee's stack (outside `ReadOk`): a generator bug, fixed and rerun.
- Capture fuzz at every call on the 36 fixtures and one stream flip each, on the fixed `capture.py` (base1 `ade1f7dcf`: stops, `StackW` frames, windows, the `sp` convention), `run_capture_t1_712.log`: `KeccakFC 56837 calls, MemcmpH 24419, MemcpyGH 452206, MemmoveGH 41180, MemsetGH 1413928`, summary `0 failures (Pre 1411889, other 0)`, the `Pre` failures all `MemsetH`'s at the stack-destination calls (expected: `MemsetH` is only the heap case). Mutations on the pre-fix tool (`run_capture_mutation_t1_811.log`: `memmove-post-off1`, `memcmp-neg`, `keccakf-post-lane`) caught at every call they change. The fixtures reach no panic stub, so `AbortsH` (registered as `aborts`) is checked by `wt1.py` only.

## 2. `memset`, `memcmp`, the wrappers, the stubs (mine)

- **`memset`** (`Mem/Memset.lean`): the template is the legacy `compiler_builtins` memset but for the splat (`mulhu` by `0x101010100` then `<<< 32 |||`): `pat`, `extractByte_pat` (by `decide +kernel` over 256 bytes and 8 offsets, 2,567 heartbeats). Loops `TailInv` (label 33), `DwInv` (23), `HeadInv` (8), each `Total.loop` stepped by `rv_symTH`; the legacy `Fill` bookkeeping imported (`Proof/Runtime/MemsetBytesT`). `total` measured 278,611 heartbeats, raised to 420,000 (one declaration: four loops and the entry). `memset_image`, `memsetH_image` (heap end 8-aligned). Module 26.5 s.
- **`memcmp`** (`Mem/Memcmp.lean`): the legacy `MemcmpT` proof over `HoldsTH`, windows from `ReadOk` (`rd_of_readOk`). 5.1 s.
- **Wrappers** (`Mem/Wrappers.lean`): `memcpy`, `memmove` from their callee's contract (`rv_autoTH` through the tail call, `sp = top` closing the rest). 1.6 s.
- **Panic stubs** (`Runtime/Panics.lean`): 13 template theorems by `rv_autoTH … using [callee]`, 13 image theorems at the generated needs (`removeAssertFailed`, `splitOffAssertFailed` and `handleAllocError` need 48, `rdlAllocErrorHandler` and `rustAllocErrorHandler` 32, the rest any), all pinned. 4.4 s.

## 3. `memcpy`, `memmove`, `keccak_f` (sub-agents)

- **`memcpy`** (`Mem/Memcpy/`, `Memcpy.lean`, `MemcpyImage.lean`): `total (hp) (hneed : 16 ≤ need) : MemcpyGH env p i need`, `builtins_image`; `MemcpyGH` unchanged. Nine modules, 38 s; heaviest `prev_ok` 89.7k heartbeats, no raise. Executor runs near the scratch slot hung in `omega` over many `% 8` facts; fixed by division-free window facts (`Fx.swin`, `Fx.dwin`) and a `hide` macro (facts packed as `True → P` during a run).
- **`memmove`** (`Mem/Memmove/`, `Memmove.lean`, `MemmoveImage.lean`): `total (hp) (hneed : 16 ≤ need) : MemmoveGH env p i need`, `builtins_image`. The legacy forward and backward parts moved to the faithful program counters; overlap through `FxF.disj`/`FxB.disj` (the direction test keeps the source bytes still to read out of the part written). Raises: `partial_ok` 301,855 (460,000), `loopG_ok` 519,060 (780,000), `endWordB_ok` 231,379 (350,000), `halfB_ok` 158,711 (240,000; failed the build at the default), `halfLoadB_ok` 244,175 (370,000), `endB_ok` 163,954 (250,000; idem), `loopH_ok` 398,412 (600,000); `maxRecDepth 4000` for three parts at pc 500 and above. Scratch-slot stores and loads stepped by hand (`slot_store`, `slot_load`).
- **`keccak_f`** (`Hash/KeccakF/`, `KeccakF.lean`, `KeccakFImage.lean`): `total (hp) (hL) (hdata : the three tables at L's references) (hsl : env.stackLimit.toNat % 8 = 0) (hcpy : MemcpyGH …) (hset : MemsetGH …) (hneed : 640 + max needC needS ≤ need) : KeccakFC env p i need`, `keccakF_image`. Parts Entry, Theta1 to Theta3, PiLoop, Chi, Exit, the round loop over the legacy `stAt`. Raises: `entry_load` 274k (410,000), `theta2_ok` 238k (360,000), `chi_ok` 363k (550,000).

## 4. The closure (`Mem/Closure.lean`)

`memcpy_image (hn : 16 ≤ need) : MemcpyGH … GenF.Idx.Memcpy need`; `memmove_image`; `memcpyH_image (htop)`; `alloc_image_c (htop)`: `alloc_image_m` with no machine hypothesis (`waves.md` 4: "the allocator closure loses its `MemcpyH` premise in T1"); `keccakF_closed (hdata) (hsl) (hn : 656 ≤ need)`; `newContractT_image_k (hae) (htag0) (htag1) (hkec : KeccakH …) : NewContractT … (needNew 0 16 needK)`: `Bytecode::new` from `KeccakH` (T2) alone. All pinned.

## 5. `Shared/Repr/Vec.lean` (`f599d1f60`)

`BufH ptr n buf` (no block when `n = 0`, else exactly one of `alignSize n` bytes at `ptr`), `VecAtH sz ElemAt M a xs bs` (header at `GenF.Layouts.Vec`'s offsets, `cap < 2^64`, `ptr + sz cap < 2^64`, the buffer's block first in `bs`, then each element's owned blocks), `PVecAtH`, `EAtH`, `OptEAtH`, `EVecAtH`, `KVecAtH`, `U64VecAtH`, `UsizeVecAtH`, `OptEVecAtH`; `BufH.nil`, `BufH.zero`, `VecAtH.nil`, `VecAtH.cap_zero`. The empty `Vec`'s dangling pointer is not pinned (callers creating one can state it; nothing reads it). It reads the generated `Rv64mc/GenF/Layouts.lean`, which each worktree copies or regenerates.

## 6. Hypotheses and environment facts left

- `hsl : env.stackLimit.toNat % 8 = 0` on `keccak_f` (proposed to the lead): `ReadOk` asks the round constants' rounded end at or below `stackLimit`, and `env.data` only places each word's start below `staticHi`. The image's stack limit is `0xb0000000`. Any of: an aligned `stackLimit` in `EnvH`/`WindowsH`, a table-end fact in `KeccakFData`, or `ReadOk` on word addresses, would remove it.
- `htop : env.alloc.top % 8 = 0` on `memcpyH_image`, `memsetH_image`, `alloc_image_c` (`AllocEnv.image`'s, as `memcpyH_of_G` already took).
- `KeccakFData` (tables in `env.data`), and `Bytecode::new`'s `hae`, `htag0`, `htag1`.

## 7. Not done, and where to look hardest

- **`KeccakH`** (T2) is the only machine hypothesis `Bytecode::new` still takes (`newContractT_image_k`). The P1 rows of `status.md` that list `MemcpyH` open (`alloc_image_m`'s users) are the lead's to repoint to `alloc_image_c`.
- **`maxHeartbeats` near the ceiling**: `memmove`'s `loopG_ok` at 519k (780k limit). Under 1M, but the heaviest declaration of the wave.
- **Unused-tactic linter**: the `memmove` and `keccak_f` parts set `linter.unusedTactic false` / `linter.unusedSimpArgs false` at file level (shared `first` closers trip it under `warningAsError`); `memmove` writes continuations per goal in the executor's order instead, which a layout change may reorder.
- **Shared helpers proposed** for `ProofF/Shared/Lemmas/`: `memcpy`'s `hide` macro and division-free window facts, `memmove`'s `slot_store`/`slot_load`, `memset`'s `byte_ok`/`dword_ok`/`post_of`. Several tracks will meet the same executor stalls near stack slots.
- **`capture.py` edits**: `contracts/t1.py` is mine; `capture.py` only gains the four registrations (`memmove`, `memcmp`, `keccakf`, `aborts`).

## 8. `status.md` rows

The 20 wave-T1 rows are filled (all `closed`, `open` `env` with the facts of section 6 named where they apply).

## Amendment: review wt1 round 1 (`scratchpad/review/review-wt1.md`)

- **R1-1 (major), fixed.** The 14 file-level `set_option linter.unusedSimpArgs false` / `linter.unusedTactic false` lines of the seven `keccak_f` parts are deleted, and the warnings they hid are fixed: dead tactics removed (`Chi`'s `all_goals`, `Theta2`/`Theta3`'s `with_reducible rfl` arm of a `first` that never closed a goal, `PiLoop`'s `try` and `skip`, `Entry`'s `beta_reduce`), unused simp arguments removed (`Exit`'s `slotOffs`, `slotVals`; `Theta1`'s five cases each with its own simp set). No per-declaration linter option was needed. Correction to section 7: no `memmove` module set a linter option; only the `keccak_f` parts did.
- **R1-2, fixed.** `halfB_ok`'s and `endB_ok`'s raises removed: they compile at the default (the defence's "failed the build at the default" did not reproduce).
- **R1-3, fixed.** `slot_store`/`slot_load` moved to `Shared/Lemmas/` with the instruction lookup discharged without `maxRecDepth 4000` (see the helpers commit).
- **R1-4, noted, statements unchanged.** At `n = 0` with an unaligned destination, `MemcpyGH`'s, `MemsetGH`'s and `MemmoveGH`'s write set `[dst / 8 * 8, dst)` is nonempty though nothing is written: a harmless over-approximation, now said in `Shared/Contracts/Mem.lean`'s docstring.
- **R1-5, fixed.** `Shared/Repr/Vec.lean` gains `VecAtH.len_eq`, `VecAtH.header`, `PVecAtH.elem`, `PVecAtH.blocks`, `PVecAtH.nodup` (a plain `Vec`'s blocks are distinct; the docstring says a nested `Vec`'s need not be, so a consuming contract asks `bs.Nodup`), `BufH.eq_oldBlocks` (the allocator's `oldBlocks`, for `0 < sz`), and the frame lemmas `PVecAtH.keep`, `EVecAtH.keep`, `KVecAtH.keep` (kept under a `FrameW` missing the header's three words and the blocks' bytes). `U64VecAtH` is sized by `GenF.Layouts.K.byteSize`, `UsizeVecAtH` by `usizeBytes := GenF.Layouts.RawVecInner.ptr` (the header's first `usize`).
- **R1-6, fixed.**
  - T's frozen contracts are in `Shared/Contracts/Mem.lean` (`ReadOk`, `DstOk`, `MemcpyGH`, `MemsetGH`, `MemmoveGH`, `MemcmpH`) and `Shared/Contracts/Hash.lean` (`KeccakH`, `KeccakFC`, `stateW`, `DataWords`, `KeccakFData`), namespace `Rv64mc.ProofF.Shared`. `BytecodeNew/Cut.lean` no longer defines `ReadOk`, `DstOk`, `MemcpyGH`, `KeccakH`: it imports them and exports them under their first names (`Rv64mc.ProofF.BytecodeNew.*`), as `Mem/Defs.lean` (`MemsetGH`, `MemmoveGH`, `MemcmpH`, and `memsetH_of_G`) and `Hash/KeccakF/Defs.lean` do for theirs, so every existing user builds unchanged. `Shared/Contracts/Mem.lean` imports only `CoreH.HoldsT` and the legacy `Spec/Runtime/Mem`, so a consumer no longer pulls in `BytecodeNew`.
  - The shared helpers (`hide`, the division-free window facts, `slot_store`/`slot_load`, `byte_ok`/`dword_ok`/`post_of`, and those of `Fx`/`Inv`/`Cont`/`fx_facts` that coincide) are in `Shared/Lemmas/`; the restated `ofNat_add_toNat` is deleted (see the helpers commit for what stayed local and why).
  - `kf_frame`, `kf_static`, `kf_read` are `scoped` in `Rv64mc.ProofF.Hash.KeccakF`.
- **R1-7, fixed.**
  - The three T1 capture mutations rerun on the fixed `capture.py`: `run_capture_mutation_t1_812.log`, `8851 calls checked, 8080 failures (Pre 0, other 8080)`: `KeccakFC` 5535 of 5535, `MemcmpH` 561 of 1332 (the calls with a nonzero difference), `MemmoveGH` 1984 of 1984.
  - `Hash/KeccakFEnv.lean`: `envT_t1 : KeccakFData envT ∧ envT.stackLimit.toNat % 8 = 0 ∧ envT.alloc.top % 8 = 0`, by `decide`, so `hsl`, `htop` and `KeccakFData` hold of a concrete environment.
  - Every tracked faithful module (149) rebuilt after the fixes, rc 0; every line at most 120 characters.

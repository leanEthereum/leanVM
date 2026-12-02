# Review of wave T1 (rv64mc faithful image), round 1

- **Reviewed:** `51668e0ce..945546afd` on `formal/rv64mc-faithful-wt1`, read through `git show`; the merge `1ce890e66` and the batch I cherry-picks skipped. The worktree was not edited.
- **Verdict:** no critical finding. One major finding (R1-1, linters switched off at file level, hiding 38 real warnings). The frozen contracts are sound, faithful to the code, minimal enough for the fixtures' callers, and compose through `call_keep`. `Shared/Repr/Vec.lean` is right but thin. Not clean until R1-1 is fixed; the rest are nits.

## What I ran

All Lean runs were `lake env lean` on scratch copies under `scratchpad/review/wt1/` (the worktree's oleans read, nothing written there), through `lean-slot.sh --timeout`. Nothing is left running.

- **Top-level modules recheck, `-DwarningAsError=true`:** `Mem/Closure`, `Mem/Defs`, `Mem/Memset`, `Mem/Memcmp`, `Mem/Memcpy`, `Mem/MemcpyImage`, `Mem/Memmove`, `Mem/MemmoveImage`, `Mem/Wrappers`, `Runtime/Panics`, `Hash/KeccakF`, `Hash/KeccakFImage`, `Hash/KeccakF/Defs`, `Shared/Repr/Vec`: all rc 0, so every axiom pin in them passes. The seven `keccak_f` parts also compile (rc 0) with the linters back on, warnings not as errors. The memcpy and memmove part modules were not rebuilt, except `Memmove/Bwd/End`.
- **Trust grep** over the 40 T1 modules: no `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`, `unsafe`. One `decide +kernel` (`Memset.pat_bytes_lit`, a closed 256 x 8 check), which is allowed.
- **Composition probe:** `HoldsTH.call_keep` applied to `MemsetGH`, `MemmoveGH`, `KeccakFC ws`, and `call_keep_apart` to `MemcmpH`, with `Out` left to unification: all four elaborate.
- **Environment probe:** `KeccakFData envT`, `envT.stackLimit.toNat % 8 = 0`, `envT.alloc.top % 8 = 0` all close by `decide` (`envT` is `BytecodeNew/Total.lean`'s witness environment).
- **ELF check:** `out/genF.elf` holds the round constants at `0xa00013d8`, the pi table at `0xa0000818`, the rho table at `0xa00008e0` and the tag words at `0xa0000fc0`/`0xa0000fc8`, matching `GenF`'s link and words (first four and last word of each table compared).
- **Disassembly:** the 13 stubs, `halt`, `memcmp`, `memset` and the two wrappers read against the Lean statements.

## The points asked about

### 1. Frozen contracts

- **`MemsetGH`:** faithful. The code (`0x8002c7a0`) stores only bytes and aligned doublewords inside `[dst, dst + n)`; in the word-keyed memory that touches keys `[dst/8*8, dst + n)`, exactly the write set. The rounding down is needed and matches. `Pre` is `DstOk` only; `n = 0` and unaligned and stack destinations are proved (`total` has the `n < 16` and head-loop paths). 1,413,928 fixture calls, 0 `Pre` failures.
- **`MemmoveGH`:** the post reads the source in the entry memory `m`, so it is right under overlap. No apartness is needed: `Memmove.total` derives `FxF.disj`/`FxB.disj` from the code's own direction test (`dst - src` wrapping against `n`), not from `Pre`. The `n = 0` path is proved without `fx_of`.
- **`MemcmpH`:** `memcmpVal` is `u8` difference widened, which is what `sub a0, a3, a4` after two `lbu` gives. The three call sites follow with `sext.w a0, a0`, which the full-word post supports.
- **`KeccakFC`:** `Pre` (25 lanes, 8-aligned, `DstOk` 200) and the legacy Env-free post; write set stack plus the 200 bytes. 56,837 fixture calls pass.
- **`memsetH_of_G`:** correct; `htop` is needed because `DstOk` bounds the rounded end.
- **`a0` on return:** none of the memory contracts says `a0` is `dst`. I scanned the image's 45 `memcpy`, 28 `memset` and 2 `memmove` call sites: none reads `a0` before overwriting it (three end in `ret` shortly after, which I did not trace into their callers). No caller is blocked today.

### 2. `Shared/Repr/Vec.lean`

- Ownership is as asked: `BufH ptr (sz * cap) buf` gives one block `⟨ptr, alignSize (sz * cap)⟩` or none, then `ebs.flatten`. It agrees with the allocator's `oldBlocks cap ptr sz` for `sz > 0` (proved in the probe), so `GrowPreH`/`FgPreH` and `freed` line up for growth, realloc and drop.
- Offsets come from `GenF.Layouts.Vec` (`cap` 0, `ptr` 8, `len` 16), `E`, `OptionE`.
- The empty `Vec`'s pointer is unconstrained (`VecAtH.nil` takes any `ptr`), as F1 needs.
- See R1-5 for what is missing.

### 3. Image theorems and closures

`alloc_image_c` takes only `htop`; `keccakF_closed` takes `KeccakFData`, `hsl`, `656 ≤ need`; `newContractT_image_k` takes `hae`, `htag0`, `htag1` and `KeccakH` (T2, as the defence says). Needs match `GenF/Needs.lean` (656, 16, 16, 0, 0). All six are pinned. The environment facts are true at the image (ELF and `envT` checks above; stack limit `0xb0000000`, heap top `0x78000000`).

### 4. Panic stubs

`AbortsH` and every `need` match the disassembly: frames of 0x30 for the two `assert_failed`, 0x20 for `__rdl_alloc_error_handler`, 0x10 for `handle_alloc_error` on top of the 32 below it (48), `__rust_alloc_error_handler` 32 by its callee, the other eight frameless at 0. `halt` loads `a0 = 2` itself.

### 5. Fuzz

`read_ok`, `dst_ok`, the `out` sets and the posts in `contracts/t1.py`, `mem.py` and `wt1.py` match the Lean. The logs reproduce the defence's figures. The unit mutations mean what they claim; `memmove`'s (source read after the call) is the one that tests overlap, and it fails 37 of 100, the overlapping cases. Unit fuzz alone is adequate for the stubs: each is hit 130 to 172 times and their statements are trivial.

## Findings

### R1-1 (major) Linters switched off at file level in the seven `keccak_f` parts, hiding real warnings

- **Where:** `Hash/KeccakF/{Chi,Entry,Exit,PiLoop,Theta1,Theta2,Theta3}.lean`, lines `set_option linter.unusedSimpArgs false` and `set_option linter.unusedTactic false` after the imports.
- **Issue:** `formal/AGENTS.md` says every warning is an error and forbids local overrides; the tree's precedent is per declaration (`set_option linter.unusedTactic false in`, for example `Proof/Bytecode/GroupByWordB.lean:883`), never per file. The defence's reason ("shared `first` closers trip it") does not hold: with the two lines removed, every file still compiles and the linters report dead code that can simply be deleted.
- **Evidence** (line numbers are the committed files'):
  - `Chi.lean:114`: `all_goals` can be removed.
  - `Theta2.lean:66`, `Theta3.lean:89`: `with_reducible rfl` does not change the goal.
  - `PiLoop.lean:172`: `try` can be removed; `PiLoop.lean:177`: `skip` does not change the goal.
  - `Entry.lean:101`: `beta_reduce` does not change the goal.
  - `Exit.lean:38`: unused simp arguments `slotOffs`, `slotVals`.
  - `Theta1.lean:58` to `75`: 30 unused simp arguments, the same ten-name list (`s9 … c4_code`) pasted into five cases that each use about four.
- **Replace with:** delete the 14 `set_option` lines and fix the 38 warnings (remove the dead tactics; give each `Theta1` case its own simp set). If one survives because a combinator runs over goals of two shapes, use `set_option linter.unusedTactic false in` on that declaration with a one-line reason.
- **Drift:** the defence (section 7) and the brief name `memmove` too. No `memmove` module sets a linter option.

### R1-2 (nit) Two heartbeat raises are not needed, and their stated reason does not reproduce

- **Where:** `Mem/Memmove/Bwd/End.lean`, `halfB_ok` (240,000) and `endB_ok` (250,000).
- **Evidence:** with both `set_option maxHeartbeats` lines removed, the module compiles at the default with no error. The defence says both "failed the build at the default" while measuring 158,711 and 163,954.
- **Fix:** remove both raises, or record the build that fails. The other raises are per declaration, about 1.5 times the measurement, each with a reason; `loopG_ok` at 780,000 is under the 1M rule but is the one to cut if it grows.

### R1-3 (nit) `maxRecDepth 4000` on three declarations

- **Where:** `Bwd/End.lean`, `halfB_ok`, `halfLoadB_ok`, `byteB_ok`.
- **Issue:** the cause is `slot_store`/`slot_load` taking `fd.body[pc]? = some _` by `rfl` at `pc ≥ 500`. It is scoped and commented, so acceptable, but it will recur in every track that copies the helper.
- **Fix:** when `slot_store`/`slot_load` move to `Shared/`, discharge the lookup the way the executor does (or by `decide +kernel`), so no caller raises the depth.

### R1-4 (nit) Write sets are nonempty at `n = 0` with an unaligned destination

- **Where:** `MemsetGH`, `MemmoveGH` (and the existing `MemcpyGH`): `Out = [dst/8*8, dst + n)` is `[dst/8*8, dst)` at `n = 0`.
- **Issue:** the code writes nothing there, so the write set is not "exactly the code's" in this corner. A caller through `call_keep` must show those addresses miss the allocator's static and lie in a live block. That holds for a pointer into a block and for small dangling pointers, so nothing is blocked; the byte clause of the post still says nothing changed.
- **Fix (optional, a statement change for the lead):** guard `Out` with `0 < n`. Otherwise note it in the docstrings.

### R1-5 (nit, but do it before other tracks build on it) `Vec.lean` has the predicates and almost no lemmas

- **Missing, each of which every track will otherwise write for itself:**
  - a frame lemma (`VecAtH` kept under `FrameW W` when `W` misses the header and the blocks, given the same of `ElemAt`), and its `PVecAtH` form;
  - the bridge `BufH ptr (sz * cap) buf → buf = oldBlocks cap ptr.toNat sz` for `0 < sz` (four lines, in my probe);
  - accessors: the header words as `memNat`, element `k`'s predicate.
- **Distinctness:** `VecAtH` does not say `bs.Nodup`. Two inner vectors sharing a buffer satisfy `VecAtH` for `Vec<Vec<E>>` with every block in `live`. A consuming or dropping contract must add `bs.Nodup` to its `Pre`, as `DropGlueVecVecFormDefs` does; say so in the docstring or in `WFcommon.md` section 4.
- **Small:** `U64VecAtH` and `UsizeVecAtH` pass the literal `8` where the header says "never a literal"; the binder `h' : k < ebs.length` is redundant beside `ebs.length = xs.length`.

### R1-6 (nit) Helpers duplicated or left in track modules

- `Memcpy/Defs.lean` and `Memmove/Defs.lean` each define `Fx`, `Inv`, `Cont` and `fx_facts`; `Memcpy/Defs.lean` restates `ofNat_add_toNat`, which `Memmove` imports from the legacy `MoveT`.
- `hide`, `slot_store`/`slot_load`, `byte_ok`/`dword_ok`/`post_of` are proposed for `Shared/Lemmas/` in the defence but not moved. That follows `WFcommon.md` section 1 (Shared changes go through the lead); the lead should move them before F and W copy them.
- `kf_frame`, `kf_static`, `kf_read` (`KeccakF/Cut.lean`) are global macros; make them `scoped`. Two `fx_facts` macros use `set_option hygiene false`.
- The frozen contracts sit in `Mem/Defs.lean` and `Hash/KeccakF/Defs.lean`, not `Shared/Contracts/` as `waves.md` 2.3 says; the defence says so. `Mem/Defs.lean` pulls `BytecodeNew.Cut` and `BytecodeNew.Defs` into every consumer's imports.

### R1-7 (nit) Evidence gaps and drift in the defence

- The capture-fuzz mutations for T1 (`run_capture_mutation_t1_811.log`) ran on the pre-fix `capture.py` only; the clean run 712 is on the fixed tool. Rerun the three mutations on it.
- `KeccakFData` has no non-vacuity witness in the tree. `example : KeccakFData envT := by …decide` passes; add it beside `envT_ok`.
- The worktree's `Heap/Calls.olean` is dated before the merge of base1 and lacks `HoldsTH.call_keep`, so the merged tree was not fully built here. `Calls.lean` itself compiles (checked from a copy). The lead's full build at merge covers it.
- `wt1.py`'s stub mode does not check that writes stay within `need` bytes below `sp`; the Lean proof forces it through the window side goals, so this is only a fuzz gap.
- 18 Lean lines exceed 120 characters (`KeccakF/Cut` 3, `PiLoop` 3, `Exit` 1, `Theta2` 1, `Theta3` 1, `Mem/Closure` 1, `Memcpy/Defs` 5, `Memcpy/Loop` 1, `Memcpy/Words` 2).

## Claims of the defence, checked

| claim | result |
| --- | --- |
| contracts as stated in section 1 | match the code |
| `MemcmpH`'s write set in `StackW`'s form composes | confirmed by probe |
| every `Pre` holds at every fixture call; 0 other failures | logs agree (run 712) |
| unit fuzz counts and mutation counts | logs agree |
| needs of the 13 stubs | match disassembly and `GenF/Needs.lean` |
| closure theorems take only environment facts (plus `KeccakH`) | confirmed; pins pass |
| environment facts true at the image | confirmed (ELF, `envT`) |
| `memmove` parts switch linters off | false: only the `keccak_f` parts do |
| linter switch needed for shared `first` closers | false: dead tactics and unused simp arguments (R1-1) |
| `halfB_ok`, `endB_ok` fail at the default heartbeats | not reproduced (R1-2) |
| heartbeat measurements | not re-measured |

# Round 2

- **Reviewed:** `9cc4ae39f..9d6564b5a` (`975768fde`, `86e8ac796`, `ebf7e0a7d`, `9d6564b5a`), read through `git show`; the worktree was not edited.
- **Verdict:** clean enough to merge into the faithful branch. Every round 1 finding is resolved or, for R1-4, noted as agreed. No new defect found; three small nits below, none blocking.

## What I ran

- **Rebuild from an archive copy** of `9d6564b5a` (`git archive`, the generated `Gen`/`GenF`/`out` and the build cache copied in, the oleans of `Shared/`, `Mem/`, `Hash/`, `Runtime/` and `BytecodeNew/Cut` deleted first): `lake build Rv64mcFaithful` under `lean-slot.sh --timeout 5400`, rc 0, `Build completed successfully (5779 jobs)`, with the lakefile's `warningAsError`. 46 modules were built fresh (Shared 6, Mem 24, Hash 14, Runtime 1, `BytecodeNew/Cut`); the other 103 faithful modules were replayed from the worker's cache, so they were checked against their source hashes but not re-elaborated by me. Log kept at `scratchpad/review/wt1/r2-build.log`; the copy is deleted and nothing is left running.
- **Statement comparison by script:** the eleven definitions `ReadOk`, `DstOk`, `MemcpyGH`, `MemsetGH`, `MemmoveGH`, `MemcmpH`, `KeccakH`, `stateW`, `KeccakFC`, `DataWords`, `KeccakFData` are textually identical between `945546afd` (old modules) and `9d6564b5a` (`Shared/Contracts/`).
- **Greps at `9d6564b5a`** over `Mem/`, `Hash/`, `Shared/`, `Runtime/`: no `set_option linter`, no `maxRecDepth`, no `hygiene false`, no `sorry`, `axiom`, `native_decide`, `bv_decide`. The remaining `set_option`s are `rv_sym.heap` and nine per-declaration `maxHeartbeats`, each with its reason.

## Dispositions

| finding | state | check |
| --- | --- | --- |
| R1-1 (major) linters off per file | **resolved** | The 14 lines are gone and no per-declaration override replaced them. The fixes are tactic-only: `Chi`'s `all_goals (…)` became the two tactics on the one remaining goal; `Theta2`/`Theta3`'s `first \| with_reducible rfl \| exact xor_comm` became `exact xor_comm`; `PiLoop`'s `try simp only`/`first … \| skip` became `simp only`/`try first …`; `Entry`'s `beta_reduce` and `Exit`'s two simp arguments removed; `Theta1`'s five cases each got its own simp set. No statement in the seven files changed, and all seven rebuilt under `warningAsError`. |
| R1-2 heartbeat raises | **resolved** | `halfB_ok`'s and `endB_ok`'s raises removed; `Bwd/End` rebuilt at the default. |
| R1-3 `maxRecDepth` | **resolved** | `body_at` (`Shared/Lemmas/Exec.lean`) builds the lookup proof from `Tactic.drop_get` and an `Eq.refl` on the body's suffix, as the executor does; the kernel checks the term, so a wrong lookup cannot pass. Ten call sites in `Bwd/End`, `Bwd/Mis`, `Bwd/Tail` use it and no `maxRecDepth` remains. |
| R1-4 write set at `n = 0` | **noted, as agreed** | Statements unchanged; the over-approximation is stated in `Shared/Contracts/Mem.lean`'s header. |
| R1-5 `Vec.lean` lemmas | **resolved** (one gap, N2-1) | `BufH.eq_oldBlocks` is the bridge to `Alloc.Hyps.oldBlocks` for `0 < sz`. `PVecAtH.keep` asks the frame to miss the three header words and every byte of every block, and each element kept where its `sz` bytes are missed; `EVecAtH.keep` and `KVecAtH.keep` discharge that. `PVecAtH.nodup` is right (at most one block), and its docstring says a nested `Vec` needs `bs.Nodup` in `Pre`. `VecAtH.len_eq`, `.header`, `PVecAtH.elem`, `.blocks` are the accessors. `U64VecAtH` is sized by `Layouts.K.byteSize`, `UsizeVecAtH` by `usizeBytes`. |
| R1-6 helpers and contract location | **resolved** | Contracts are in `Shared/Contracts/Mem.lean` and `Hash.lean`; `BytecodeNew/Cut.lean`, `Mem/Defs.lean` and `Hash/KeccakF/Defs.lean` `export` them under the old names, and every old user rebuilt or replayed unchanged. `Shared/Contracts/Mem.lean` imports only `CoreH.HoldsT` and `Spec/Runtime/Mem`. `kf_*` are `scoped`; `copy_facts` no longer needs `hygiene false`; the restated `ofNat_add_toNat` is gone. |
| R1-7 evidence gaps | **resolved** | `run_capture_mutation_t1_812.log` on the fixed tool: 8851 calls, 8080 failures (`KeccakFC` 5535 of 5535, `MemcmpH` 561 of 1332, `MemmoveGH` 1984 of 1984). `Hash/KeccakFEnv.lean`'s `envT_t1` proves `KeccakFData envT`, the stack limit and the heap top 8-aligned, pinned. The whole faithful library builds from the archive, so the stale `Heap/Calls.olean` is no longer an issue. |

## The points asked about

- **`Copy.lean`'s claim that memcpy's and memmove's `Inv`/`Cont` coincide:** true. The old `Memcpy.Inv` was `(FrameW … ∧ Static ∧ code) ∧ copied ∧ kept`, the old `Memmove.Inv` was `Kept ∧ copied ∧ kept` with `Kept` that same triple over the same write set; `CopyInv` is that. Both old `Cont`s quantified `HoldsTH.post` over the same post and write set, now `CopyPost`/`CopyWr`. What differs stayed local: memcpy's `Fx` extends `CopyFx` with apartness, memmove's `FxF`/`FxB` with their direction facts, and `FInv`/`InvB`/`BInv`, `Regs`, the slot-copy lemmas. `CopyFx` drops memmove's `n0 : 0 < n` field; the parts rebuilt without it.
- **Top-level statements:** `Memcpy.total`, `Memmove.total`, `KeccakF.total`, the image theorems and `Mem/Closure.lean` differ from round 1 only in `open` lines and docstrings.

## A correction to round 1

R1-7's "18 Lean lines exceed 120 characters" was wrong: I counted bytes, not characters. By characters only one line was over (`Mem/Closure.lean`), and none is at `9d6564b5a`.

## New nits (none blocking)

- **N2-1** `Vec.lean` has frame lemmas for plain vectors only. A `VecAtH.keep` for elements that own blocks (`Vec<Vec<E>>`) is still to be written by the first track that needs it; say so in the header so it lands in `Shared/`.
- **N2-2** `usizeBytes := GenF.Layouts.RawVecInner.ptr` reads a size off a field offset. It is correct while `cap` is the first field, and the comment says why, but a regenerated layout that reorders `RawVecInner` would silently change it. A `usize` entry in `layoutsF.txt` would be sturdier.
- **N2-3** `Shared/Repr/Vec.lean` now imports `Alloc/Hyps.lean` (for `oldBlocks`), so every user of the representations pulls in the allocator's contract definitions. Moving `oldBlocks` next to `alignSize`, or `eq_oldBlocks` into `Alloc/`, would keep `Repr` light.

Not re-measured: the heartbeat figures in the helpers commit. Not rerun: the fuzzers (logs read only).

# Review: `LoopAt.fsel_cap`, `LoopAt.tsel_cap` (commit 0b3278cfa8)

Scope: the diff of 0b3278cfa8 under `Rv64mcFaithful/` and `contract-fuzz/contracts/`, plus the three named logs. I formed the view below from the listing, `Cut.lean`, `Selectors/Defs.lean`, `Shared/Repr/Vec.lean`, `Shared/Contracts/Field.lean`, the heap invariants (`Canon`, `AllocEnv.Ok`, `EnvH.layout`) and the callee contracts, before reading `wb2-defence.md`.

## Verdict

**Merge.** The two fields are derivable at the hand-over, survive the whole block loop, are the weakest missing fact, and are the only capacity gap I found. No blocking findings.

## Checks

1. **Derivability from `SelectorsPost`.** At 2829 (`a0 = sp + 0x4d8`) and 2840 (`a0 = sp + 0x4f0`), `SelectorsPost` gives `pls.mapM (·.eqAbove pt) = some vs` and `EVecAtH m' a0 (vs.map limbs) bs`. `VecAtH` states the word at `a0 + Vec.cap` (`Vec.cap = 0`) is `ofNat cap` with `|vs| ≤ cap < 2^64`, so `(getMem (sp + 0x4d8)).toNat = cap ≥ |vs|`. `BInv.model` fixes `S` by `sideVals V.mid.pt L fp sb = some S`, so `S.fsel = L.framework.mapM ...` and `S.tsel = L.tables.mapM ...`. These are the same `vs` once `pls` and `pt` are identified with `L.framework`/`L.tables` and `V.mid.pt`. The existing `fsel`/`tsel` fields already need that identification, so the new fields add no obligation. `SelectorsPost`'s extra pin `cap word = ofNat |pls|` makes it an equality, which the fields do not ask.
2. **No intermediate writes.** In the listing from 2840 to 3339, the only accesses to `sp + 0x4d8`/`sp + 0x4f0` are the out pointers (2826, 2837) and the loads at 3321 and 3324. Every store that is not relative to `x2` (2967 to 2973, 3297, 3311) goes to the fresh heap block or the allocator's static through `x26`. The callees and what they may write:
   - 2840 `SelectorsOut`: `[sp + 0x4f0, +24)`, which leaves 0x4d8 alone.
   - 2851 `ShiftedOut`: `[sp + 0x508, +24)`.
   - 2860 `DotC`, the `ClmulC` calls and 3254 `FormEvalC`: `StackW`, below `sp` only.
   - 3003 and 3015 `AddScaledC`: `[a0, a0 + 24)`, with `a0` either `sp + 0x520` or a heap form.
   - 2960 `allocateFirstFit` and the 3294/3308 `deallocate`s: the allocator and its holes.

   `ContractTH`'s `HeapW`/`MayWriteH` adds only the callee's stack, the allocator and owned heap blocks, and `EnvH.layout` puts the heap below the stack. So every path `BInv j` to `BInv (j+1)` (through `AsForm`, `Pw`, `EvCall`, 2886 to 2929) and `BInv j` to `BOut` (2929 to 3313) to 3339 keeps both words. Stub exits stop. `Cut.lean` builds (rc 0, at HEAD 657e91560f, whose `Cut.lean` is unchanged from 0b3278cfa8).
3. **Weakest form, other `IntoIterEAtH` conjuncts.** At 3339, each `IntoIter` has `buf = ptr` (from 0xf8 or 0x178), `cap` (from 0x4d8 or 0x4f0) and `end = ptr + 16 * len` (from 0xe8 or 0xc8; `LoopAt.fsel`/`tsel` give `ofNat |sel|`). With `buf = ptr`, the bound `ptr + 16|es| ≤ buf + 16 cap` is exactly `|es| ≤ cap`, so the field is the weakest form. The fields are not redundant: `EsAt`, `eBuf` and `HeapAt` say nothing relating length to capacity. The other conjuncts follow from what is already carried:
   - `BufH (ofNat buf) (16 cap) bs` with `bs = eBuf ptr cap` from `loopOwn`. `vBuf` gives `[]` iff `cap = 0`, else the block `{ptr.toNat, alignSize (16 cap)}`, which matches `BufH`.
   - `buf + 16 cap < 2^64` is trivial when `cap = 0`. When `cap > 0`: the block is in `live` (`HeapAt.perm`), `Canon.block` gives `stop ≤ top`, and `top ≤ staticLo.toNat < 2^64` (`EnvH.layout`).
   - `buf ≠ 0` and `ptr % 8 = 0` when the list is nonempty: then `cap ≥ len > 0`, so the block exists, and `Canon.block` gives `8 ∣ addr` and `bottom ≤ addr` with `0 < bottom` (`AllocEnv.Ok`).
   - Not asked, but checked: `(ba ++ bb).Nodup` and ownership follow from `loopOwn` in the perm and `Canon.disj` with `minSize > 0`.

   No other gap.
4. **Completeness of the sweep.** Spot-checked:
   - The skip edge 2869 to 3320 (`n = 0`) has no `LoopAt`. There `x11` is still the tsel length loaded from 0x500 at 2863 (0xc8 is written only at 2870). 0xf8/0xe8 are written at 2856/2857, 0x178 at 2868, and 0x4d8/0x4f0 come straight from the two `SelectorsPost`s, which hold through 2851 and 2860 as in check 2. So the bound is derivable on that path without a cut.
   - Frees: 3371 (`shifted`) uses `0xd0`/`0x508`, which `loopOwn` names. 3382 (fingerprints) uses `0xd8`/`0xe0`, which `LoopAt.fp` and `loopOwn`'s record buffer name. The 3362 push into totals relies on `TotalsAt`'s `EVecAtH` (`len ≤ cap`) and the `len = cap` test at 3349, with `GrowOneSpecT` behind 3391.
   - Bound check 3340 uses `Rest.values_len`.
   - `AddScaledPre` (`FormAtH`, a `VecAtH`) and `FormEvalPre` read forms and padding columns already carried.
   - `DotC` at 2860 (`ESliceH`) is local to B32's posts.
   - B38's sides-iterator drop is already proved (`SOutOk.lean`).

   I found no further capacity or bound gap.
5. **No collateral change.** The Lean diff adds the two fields and a docstring clause, nothing else. No Shared contract, `SelectorsPost` or other structure changed. No committed proof constructs or destructs `LoopAt`.
6. **Twins.**
   - `loop_fields` inserts `fsel_cap` and `tsel_cap` right after `tsel`, matching the structure's order. Both compare `len + cut_mut('selcap') <= peek(...)`, which is the unsigned word against `toNat`.
   - `cut-selcap` asks `len + 1 ≤ cap`. The mutation log fails all five `LoopAt` cuts (as-form, binv, ev-call, pw 147 each; bout 3) with the reasons `fsel_cap,tsel_cap` only, rc 1.
   - The fibonacci fuzz has 28 patches, 0 failures, rc 0.
   - The 9931 capture has 72 runs, 0 failures, 0 cut failures, `vbb-binv` held 147 and `vbb-bout` held 3 per run.

## Findings

**N1 (non-blocking). The defence's sweep places `shifted`'s free in B32.** File: `campaign/faithful/wb2-defence.md`, the sweep bullet "the shifted fingerprints (`sp + 0xd0`, capacity `sp + 0x508`) are made and freed within B32". Edge: 3365 to 3371, in B37. `shifted` is made in B32 (2851) but freed in B37 at 3371, after `BOut`. Its buffer is carried across the loop by `loopOwn`'s `eBuf (0xd0) (0x508)`, and nothing states a capacity relation for it. The free reads only the capacity word and the matching block, so this is not a gap. Failure scenario: a reader trusting the bullet drops `0xd0`/`0x508` from `loopOwn` as B32-local, and B37 then cannot discharge `DeallocSpecTC` at 3371. Fix: reword the bullet ("made in B32, carried by `loopOwn`, freed at 3371").

**N2 (non-blocking). The run description does not match the capture log.** File: `wb2-defence.md`, "Runs", third bullet. The defence names `capture_b2_cuts.py --contracts vbb --cut vbb-all`. The log's header shows `capture.py ... --cut vbb-as-coord ... --cut vbb-ys` (the explicit list), 72 runs, 24 calls, which looks like the same set expanded. Failure scenario: someone re-running the quoted command gets a different invocation if `vbb-all` ever diverges from the list. Fix: quote the log's command, or say it is `vbb-all` expanded.

**N3 (non-blocking, coverage). The twins never exercise the skip edge 2869 to 3320.** `vbb-bout` held 3 per call in every run, so every side of every fixture entered the block loop (`min(|tsel|, |blocks|) > 0`). This leaves the `n = 0` path, whose capacity facts must come from the `SelectorsPost`s directly, without fuzz evidence. It is outside this amendment, since no `LoopAt` sits there, but it is where a B32 proof might reach for a cut field that does not exist. Failure scenario: B32's part over the skip path assumes the bound via `LoopAt` and stalls. Suggest a patch with an empty `tables` side or zero blocks, if the guest admits one.

**N4 (informational).** `cut-selcap` can only show that the fields are checked: `cap = len` always (from `SelectorsPost`'s pin), so `len + 1 ≤ cap` fails at every capture. It cannot tell `≤` from `=`. That is acceptable for a mutation whose purpose is to show the twin reads the field.

## Comparison with the defence

The defence matches my independent derivation on every point: the `VecAtH` source of the bound, the equality left unstated, the write-free window, the skip edge needing no `LoopAt`, and the derivation of `BufH`, `< 2^64`, `≠ 0` and alignment from `loopOwn` and the heap invariant. The only drifts are N1 and N2.

# Wave F3 defence (in progress): F's remaining contracts, `powers`, `ScalerNew.unrolled`'s split

Worktree `leanVM-t9`, branch `formal/rv64mc-faithful-wf3`, from `d96fc00ea`, with the faithful branch (`f05762829`) and `formal/rv64mc-faithful-wf2` (the F2 review fixes, `d40eb6a705`) merged.

## 1. Frozen contracts (commit `0cd273a88b`)

`StackOffsetsC`, `PowersC`, `EqKernelC` (alloc, `ContractTH`), `EqAboveC`, `MultilinearEvalEC` (scoped, `ScopedTH`), over the new `Shared/Repr/Multilinear.lean` (`PlacementAtH`, `StackWeightAtH`, `StackClaimsAtH`, `UsizeSliceH`, `KeptH`, `SlotH`, `SlotOut`, `FreshBufs`) and `Shared/Lemmas/MultilinearArgs.lean` (`KeptH.zero`, `KeptH.of_block`, the bridge `UsizeSliceH.of_usizeVecAtH`). Capture (`capture_f3.py`, seed 9709, 72 runs): 4,636 calls, 0 failures; one mutation caught per contract (seeds 9702 to 9706); the Model route agrees for `stackOffsetsRust`, `powersM`.

Checked against `WFcommon`'s rules up to `dddf962725`: pointer conditions only in the nonempty case; doubleword reads aligned; every region read across allocations `KeptH` (OffFree, off the callee's stack and the allocator's static) and, for loads, a window fact (`ESliceH`/`UsizeSliceH`'s `inWindow`, `ReadOk` on the placement); loops test before reading; re-passed inputs restated in each post. Two Rust panics the Model does not have are excluded in `Pre`, not stated as `Fail`: `eq_above` at `variables > len`, `eq_kernel` at 64 coordinates or more.

**`StackOffsetsC` is false as frozen** (found by the proof worker, a hand argument): `StackOffsetsPre` does not keep the 32-byte result slot apart from the sizes slice; both may lie in the caller's stack, the code stores the header after its last read of the sizes, and the post's `UsizeSliceH … m'` then fails (`ns = [5]`, slot and slice both at `a`). Proposed fix, `EqKernelPre`'s shape: add `ns = [] ∨ a0 + (Vec.byteSize + usizeBytes) ≤ a1 ∨ a1 + usizeBytes * |ns| ≤ a0`. Callers pass a heap buffer and a stack slot. Awaiting the lead's decision.

## 2. Proofs

- `powers` (`9c35ba1f04`): `Field.Powers.total_image env hae hd (hn : 384 ≤ need) : PowersC …`, closed (open: `env.alloc = AllocEnv.image`, `clmul`'s mask). Heartbeats: `entry` 127,177; `entryT` 329,875 (raised to 500,000: one run over the inlined allocation, 2 calls); `step123` 71,948; `fin130` 155,795; the rest under 13,000. New `Shared/Lemmas/StackWords.lean` (`gsn`, `getMem_setMem_below`, `VecAtH.move`); `ScalerNew/Cut.lean`'s `gsn` duplicates it.
- `ScalerNew.unrolled` split (`d76389af93`, cherry-picked to `wf2` as `d2d3da7d24`): `part57` 185,601, `part137` 445,995, `part180` 421,447 heartbeats, over the cuts `C137`, `C180`.

## 3. Not done

`stack_offsets` (blocked on the statement fix), `drop<Vec<(StackWeight, E)>>`, `Placement::eq_above`, `Placement::stack_point`, `extend_desugared`; wave F4's `eq_kernel`, `multilinear_eval<E>`.

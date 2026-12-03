# Wave F3 defence (in progress): F's remaining contracts, `powers`, `ScalerNew.unrolled`'s split

Worktree `leanVM-t9`, branch `formal/rv64mc-faithful-wf3`, from `d96fc00ea`, with the faithful branch (`f05762829`) and `formal/rv64mc-faithful-wf2` (the F2 review fixes, `d40eb6a705`) merged.

## 1. Frozen contracts (commit `0cd273a88b`)

`StackOffsetsC`, `PowersC`, `EqKernelC` (alloc, `ContractTH`), `EqAboveC`, `MultilinearEvalEC` (scoped, `ScopedTH`), over the new `Shared/Repr/Multilinear.lean` (`PlacementAtH`, `StackWeightAtH`, `StackClaimsAtH`, `UsizeSliceH`, `KeptH`, `SlotH`, `SlotOut`, `FreshBufs`) and `Shared/Lemmas/MultilinearArgs.lean` (`KeptH.zero`, `KeptH.of_block`, the bridge `UsizeSliceH.of_usizeVecAtH`). Capture (`capture_f3.py`, seed 9709, 72 runs): 4,636 calls, 0 failures; one mutation caught per contract (seeds 9702 to 9706); the Model route agrees for `stackOffsetsRust`, `powersM`.

Checked against `WFcommon`'s rules up to `dddf962725`: pointer conditions only in the nonempty case; doubleword reads aligned; every region read across allocations `KeptH` (OffFree, off the callee's stack and the allocator's static) and, for loads, a window fact (`ESliceH`/`UsizeSliceH`'s `inWindow`, `ReadOk` on the placement); loops test before reading; re-passed inputs restated in each post. Two Rust panics the Model does not have are excluded in `Pre`, not stated as `Fail`: `eq_above` at `variables > len`, `eq_kernel` at 64 coordinates or more.

### Frozen statement changed: `StackOffsetsPre` (approved by the coordinator)

**What.** `StackOffsetsC` was false as frozen at `0cd273a88b` (found by the proof worker, a hand argument, then a run): `StackOffsetsPre` did not keep the 32-byte result slot apart from the sizes slice; both may lie in the caller's stack, the code stores the header and the `log2` after its last read of the sizes, and the post's `UsizeSliceH … m'` then fails. Before:

```lean
def StackOffsetsPre (env : EnvH) (ns : List Nat) (live own : List Hole) (_τ : Nat) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  own = [] ∧ SlotH live own (regs .x2) (regs .x10) (GenF.Layouts.Vec.byteSize + usizeBytes) ∧
    UsizeSliceH env (regs .x2) (regs .x11) (regs .x12) ns m ∧
    KeptH env live own (regs .x2) (regs .x11) (usizeBytes * ns.length)
```

After (one conjunct added, `EqKernelPre`'s shape; nothing else in the file changed but the docstring):

```lean
def StackOffsetsPre (env : EnvH) (ns : List Nat) (live own : List Hole) (_τ : Nat) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  own = [] ∧ SlotH live own (regs .x2) (regs .x10) (GenF.Layouts.Vec.byteSize + usizeBytes) ∧
    UsizeSliceH env (regs .x2) (regs .x11) (regs .x12) ns m ∧
    KeptH env live own (regs .x2) (regs .x11) (usizeBytes * ns.length) ∧
    (ns = [] ∨ (regs .x10).toNat + (GenF.Layouts.Vec.byteSize + usizeBytes) ≤ (regs .x11).toNat ∨
      (regs .x11).toNat + usizeBytes * ns.length ≤ (regs .x10).toNat)
```

**Why.** Callers pass a heap buffer for the sizes and a stack slot for the result (`capture.py`'s call sites: `BusLayout`, `BuildLayout`), so the conjunct costs them an `omega` over the heap/stack split. Rejected: stating the post's slice only when apart (it would make the post conditional for every caller), or stating it over `m` (a caller chaining calls needs it at `m'`).

**Claims.** (1) With the conjunct, the counterexample's states are excluded and no caller's state is. (2) The Python `pre` checks every Lean conjunct: `own = []` (capture has no owned blocks for this contract; `slot_h` is `SlotH` at `own = []`), `SlotH` (`slot_h`), `UsizeSliceH` (`usize_slice`: alignment, window, below the stack limit or at or above `sp`, all in the nonempty case; the length word is `a2` itself and the elements are read words, so `len = |ns|` and `ns[k] < 2^64` hold by construction, and `ptr + 8 |ns| < 2^64` follows from the window), `KeptH` (`kept_h`), the new apartness (`apart`, 32 bytes for `Vec.byteSize + usizeBytes`).

**Evidence.**

- Unit negative control, `contract-fuzz/stack_offsets_unit.py`, which calls `StackOffsetsC.pre` and `post` of `contracts/field_f3.py` on states built over a fresh image heap and runs the image's `stack_offsets` (log `run_stack_offsets_unit_9801.log`): `python3 -I campaign/faithful/contract-fuzz/stack_offsets_unit.py $PWD/campaign/faithful/contract-fuzz out/genF.elf`, rc 0:

  ```
  overlap (same address): frozen Pre holds; fixed Pre slot overlaps the sizes slice; run ret; post sizes changed
  overlap (slice inside the slot): frozen Pre holds; fixed Pre slot overlaps the sizes slice; run ret; post sizes changed
  apart: frozen Pre holds; fixed Pre holds; run ret; post holds
  summary: as expected
  ```

- Capture on all twelve fixtures (honest, flipped, truncated, and one random flip each, 72 runs, with the fixed `pre`), `python3 -I campaign/faithful/contract-fuzz/capture_f3.py --contracts stack_offsets,powers,eq_above,eq_kernel,mle_e --flips 1 --seed 9802 --jobs 8 <the 36 fixture files>` (log `run_capture_f3_9802.log`), rc 0, last line: `summary: … 72 runs, 4937 calls checked, 0 failures (Pre 0, other 0), 0 shadow/ABI errors, … StackOffsetsC 120 calls, Pre fails 0, other failures 0)`. The callers' sites (`BusLayout`, `BuildLayout`: slot in the caller's stack, sizes in a heap block) all meet the new conjunct.
- `lake build Rv64mcFaithful.ProofF.Shared.Contracts.Multilinear`: rc 0, no warning from the module.

## 2. Proofs

- `powers` (`9c35ba1f04`): `Field.Powers.total_image env hae hd (hn : 384 ≤ need) : PowersC …`, closed (open: `env.alloc = AllocEnv.image`, `clmul`'s mask). Heartbeats: `entry` 127,177; `entryT` 329,875 (raised to 500,000: one run over the inlined allocation, 2 calls); `step123` 71,948; `fin130` 155,795; the rest under 13,000. New `Shared/Lemmas/StackWords.lean` (`gsn`, `getMem_setMem_below`, `VecAtH.move`); `ScalerNew/Cut.lean`'s `gsn` duplicates it.
- `ScalerNew.unrolled` split (`d76389af93`, cherry-picked to `wf2` as `d2d3da7d24`): `part57` 185,601, `part137` 445,995, `part180` 421,447 heartbeats, over the cuts `C137`, `C180`.

## 3. Not done

`stack_offsets`, `drop<Vec<(StackWeight, E)>>`, `Placement::eq_above`, `Placement::stack_point`, `extend_desugared`; wave F4's `eq_kernel`, `multilinear_eval<E>`.

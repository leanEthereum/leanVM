# Review of wave F3's frozen statements (adversarial, statements only)

Worktree `leanVM-t9`, branch `formal/rv64mc-faithful-wf3`, head `c3bb430bba`. Scope: `StackOffsetsC`, `EqAboveC`, `EqKernelC`, `MultilinearEvalEC` (`Rv64mcFaithful/ProofF/Shared/Contracts/Multilinear.lean`), `PowersC` (`Shared/Contracts/Field.lean`), their representations (`Shared/Repr/Multilinear.lean`), bridges (`Shared/Lemmas/MultilinearArgs.lean`), the Python mirror (`contract-fuzz/contracts/field_f3.py`) and the defence (`wf3-defence.md`). Nothing edited or committed but this file.

**Verdict: not fit. One statement must change before a proof or a caller depends on it: `MultilinearEvalEC` is false as frozen (C1). `StackOffsetsC` (with the fix of `3c23e7f477`), `PowersC`, `EqAboveC` and `EqKernelC` are fit.**

## What was checked

- Each `Pre`/`Post`/`Out`/`P`/`D` against `crates/verifier/src/multilinear.rs` and `field.rs`, the Model mirrors (`Model.stackOffsetsRust`, `powersM`, `PlacementRust.eqAbove`, `eqKernelRust`, `multilinearEvalRust`), `CoreH/Contract.lean` (`ContractTH`, `ScopedTH`, `HeapW`), `Heap/Frame.lean` (`MayWriteH`, `Room`, `HeapStop`), and every rule of `WFcommon.md` sections 2 to 4.
- `lake build` of `Shared.Contracts.Multilinear`, `Shared.Contracts.Field`, `Shared.Lemmas.MultilinearArgs`: rc 0.
- The committed logs (`run_capture_f3_9802.log`, `_9709`, mutations `9702` to `9706`, model `9708`, `run_stack_offsets_unit_9801.log`) against the defence's quotes: they match.
- Reviewer's unit states on the image (`out/genF.elf`, `emu_fast.FastEmu` with `windows = True`, a fresh image heap, the contracts' own `pre`/`post` from `field_f3.py`), 32 states in `unit.py`, 18 no-`Room` states in `stops.py`, two dumps in `cex.py`. Scripts and logs are in the session scratch directory `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/wf3/` (`unit.py`, `unit.log`, `stops.py`, `stops.log`, `cex.py`, `cex.log`); it is not durable, so the states that matter are written out below. Command: `python3 -I <script> $PWD/campaign/faithful/contract-fuzz out/genF.elf` from `formal/rv64mc`, each under `timeout 600`, rc 0.

## Critical

### C1. `MultilinearEvalEC` is false: the result slot may overlap the table or the point, and the post restates both

`Shared/Contracts/Multilinear.lean:243-249` (`MultilinearEvalEPre`), `:253-256` (`MultilinearEvalEPost`), `:261-264`.

`MultilinearEvalEPre` asks `SlotH` of the 24-byte slot at `a0`, and `ESliceH` and `KeptH` of the table `(a1, a2)` and the point `(a3, a4)`. Nothing keeps the slot apart from either slice: `SlotH` admits the caller's stack or a block in use, `KeptH` (taken with `Out = False`) admits exactly the same places, and `SlotOut` is in the write set. The code stores the `Result` (tag, then the limbs or the error) at the slot on return; `MultilinearEvalEPost` then claims `ESliceH … mle m'` and `ESliceH … pt m'`. This is the defect fixed in `StackOffsetsPre` by `3c23e7f477` and already excluded in `EqKernelPre` (its fifth conjunct); it was not carried to the fourth contract with a slot and slices.

Counterexample states (fresh image heap: `live = []`, `own = []`, the one hole the whole heap; `sp = 0xbffff000`; function at `0x80002404`):

- **A (Ok path).** `a0 = a1 = 0xbffff040`, `a2 = 1`, `a3 = 8`, `a4 = 0`; `m[0xbffff040] = 5`, `m[0xbffff048] = 7`, so `mle = [e]` with limbs `(5, 7)`, `pt = []`. Every `Pre` conjunct holds: the slot is 8-aligned, in the stack window, at or above `sp`; `ESliceH` (aligned, in a window, at or above `sp`); `KeptH` (not below `sp`, not the allocator's static, not the heap); the empty point asks nothing. The run returns (`Model.multilinearEvalRust [e] [] = some e`). On exit `m[0xbffff040] = 0` (the `Ok` tag), `m[0xbffff048] = 5`, `m[0xbffff050] = 7`. `ResultEAtH` holds; `ESliceH env sp a1 a2 [e] m'` needs `m'[0xbffff040] = 5` and `m'[0xbffff048] = 7`: false.
- **B (Err path).** Same registers with `a2 = 3`, words `5, 7, 1, 2, 3, 4` from `0xbffff040` (`mle` of three elements, `pt = []`, the Model `none`). The run returns with `m[0xbffff040] = 1` (the `Err` tag), `m[0xbffff048] = 0`: the first element is no longer `(5, 7)`.
- **C (the point).** `mle` two elements at `0xbffff140`, `pt = [(11, 13)]` at `0xbffff040`, slot `0xbffff040`: `pre` holds, the run returns, `post` reports `table or point changed`.
- Control: the same with table, point and slot apart: `post` holds.

`unit.log`: `mle_e slot=table, mle=[(5,7)], pt=[]: Pre holds; run ret; a0 0; post table or point changed`, likewise for B and C; `mle_e apart: Pre holds; run ret; a0 0; post holds`. By the statement alone (not run), the same overlap is admitted with slot and slice inside one block in use (`SlotH`'s second case, `KeptH.of_block`).

**Why capture missed it.** `field_f3.py:330-334` mirrors the Lean `Pre` faithfully, defect included, and all 538 dynamic calls have the slot in the caller's stack and both slices in heap blocks.

**Fix** (`EqKernelPre`'s shape, one conjunct per slice, pointer conditions only in the nonempty case):

```lean
    KeptH env live [] (regs .x2) (regs .x13) (GenF.Layouts.E.byteSize * pt.length) ∧
    (mle = [] ∨ (regs .x10).toNat + GenF.Layouts.ResultE.byteSize ≤ (regs .x11).toNat ∨
      (regs .x11).toNat + GenF.Layouts.E.byteSize * mle.length ≤ (regs .x10).toNat) ∧
    (pt = [] ∨ (regs .x10).toNat + GenF.Layouts.ResultE.byteSize ≤ (regs .x13).toNat ∨
      (regs .x13).toNat + GenF.Layouts.E.byteSize * pt.length ≤ (regs .x10).toNat)
```

with the two checks added to `MultilinearEvalEC.pre` in `field_f3.py`, states A to C committed as a unit negative control beside `stack_offsets_unit.py`, and a second review round of the changed statement (`WFcommon` section 13). All four call sites (`verify_whir` in `VerifyStackedOpening`, `VerifyKeccak`, two in `VerifyBusBalance`) pass a slot in their own frame and heap slices, so the conjuncts cost them an `omega`.

## Major

### M1. The fuzz evidence does not meet `WFcommon` sections 3 and 5, in the ways that let C1 through

- **No mutation touches a `Pre` or a stop** (`WFcommon` section 3, the K2 rule). The five mutations change a reference value (`f3-so-log`, `f3-eqa-sel`, `f3-mle-ref`) or a peak (`f3-pow-P`, `f3-eqk-P`, caught by the top bound, not by a stop). `stack_offsets_unit.py` is the only `Pre` control, for one contract.
- **No stop was ever visited**: `run_capture_f3_9802.log` reports `0 in flight at the stop` for all five contracts, so `stop_exact` (`field_f3.py:176`) has never run on a state. Unit states are owed. The reviewer's `stops.log` (a heap whose only hole is its last `room` bytes) gives `a0 = 2` at the halt wherever the first or a later allocation fails and a return otherwise, for all five functions, including the mid-run failures (`eq_kernel` `n = 9` with room for the result but not the `Scaler` table; `multilinear_eval` `t = 1024` likewise): consistent with `HeapStop`, but it does not evaluate `Room` at `τ`, which the committed harness should.
- **Unreached paths**: every `multilinear_eval<E>` call in the log is `sizes ok` (the `Err` exit is never taken); no `stack_offsets` or `powers` call is empty; no `eq_above` call has `d = 0`. The reviewer's `unit.log` covers them and they pass (`mle_e` with `n = 64, t = 1` and with `t = 0, n = 0`; `stack_offsets []` with pointer `8` and `3`; `eq_above` with `d = 0`, with an empty point at pointer `8`, with `variables = 70 ≥ 64` and with `d = 70 > 64`; `stack_offsets` with sizes `65, 64, 130` for the masked shift; `eq_kernel` `n = 0`; `powers` `count = 0`). Commit an equivalent.
- **No random-state mode** (section 5: 2,000 cases where the function has a leaf's interface). All five do; a mode that draws the slot and the slices from the caller's stack and the blocks in use, overlaps included, finds C1 at once.

Fix: before the second round, add the `Pre` and stop mutations, the unit states above, and the random-state mode for the five contracts; state in the defence which Python line checks which Lean conjunct for all five (it does so only for `StackOffsetsPre`).

### M2. Callers hold the statement from before the fix; the defence's "no caller's state is excluded" is true but no caller's contract has been updated

`formal/rv64mc-faithful-wb2:Rv64mcFaithful/ProofF/Bus/Pending.lean:255-259` is `StackOffsetsPre` copied at `0cd273a88b`, four conjuncts, without the apartness that `3c23e7f477` added (`Shared/Contracts/Multilinear.lean:144-145`). `BusLayoutC`'s proof on that branch composes the old statement. At the merge the lead must re-point it at F's and `BusLayout` must discharge the new conjunct (its slot is in its frame, the sizes in a heap block: an `omega` over `env.layout`). The same will hold of every copy of `MultilinearEvalEPre` once C1 is fixed (tracks B, K, W per `waves.md:88`), and K2's own `Pending.EqKernelC` is already known to differ from F's (`review-wk2-statements.md:123`). Tell tracks B, K, L and W of both changes now; a caller's `Pre` that admits the slot inside a block shared with the slice would be unprovable against F's contract.

## Minor

1. **Panics excluded in `Pre` have no recorded discharge.** `EqAbovePre`'s `pl.variableCount ≤ pt.length` (`Multilinear.lean:181`) and `EqKernelPre`'s `pt.length < 64` (`:216`) exclude Rust panics the Model does not have (`eqAbove` gives `some 1`, `eqKernelRust` masks). That is the preferred form (`WFcommon` section 2), and the statements are true (`unit.log`: `eq_above v=4 n=3` and `eq_kernel n=64` halt, outside `Pre`). But `WFcommon` section 11 asks the defence which call-site fact discharges each `Pre` conjunct, and it does not say. `< 64` is immediate at every site (`Bytecode::evaluate`'s `require`, constant lengths in `keccak.rs` and `bus.rs:173`). `variables ≤ len` is not: B4 owes it for the pull and count layouts (`review-wb2-statements.md` R1-5), and W owes it at `StackWeight::evaluate` (`lib.rs:163`, the `QKECCAK` placement of `lib.rs:385` against the opening's point), where the Model's `x.take` also hides the following slice panic. List both as Model lemmas owed, in `status.md`, as the Rust-only-panic rule does for the `Fail` form.
2. **`status.md:56,58,62,63`** still say `(planned, waves.md 2.3)` and `todo` for the four frozen, fuzzed contracts.
3. **Defence drift.** The header says "in progress" and gives no head and no commit list (`WFcommon` section 11); section 1 quotes seed 9709 and "commit `0cd273a88b`" as the frozen state while the statement changed at `3c23e7f477`; section 2 says `ScalerNew/Cut.lean`'s `gsn` duplicates `Shared/Lemmas/StackWords.lean`'s, which head `c3bb430bba` removed; "re-passed inputs restated in each post" is claimed as checked for all five and is what C1 breaks.
4. **`Shared/Contracts/Field.lean:4-5`**: the module docstring says none of the file's contracts reaches the allocator and each never stops; `ESumChainC` and `PowersC` do.
5. **Capacity overflow and `Room`.** `PowersC`'s docstring (`Field.lean:22`) says `capacity_overflow` "has no `Room` either". That needs `env.alloc.top < 2^63` (for `count` in `[2^59, 2^60)` the byte size is below `2^64`), which `EnvH.layout` does not give; it holds at `AllocEnv.image`, which `Field.Powers.total_image` assumes. The same hypothesis will be needed by `eq_above` and `eq_kernel` (`n = 59`); say "at the image's allocator" in the docstrings.
6. **Bridges.** `KeptH` and `SlotH` ship `KeptH.zero` and `KeptH.of_block` only. Callers also need `KeptH` of their own frame (`sp ≤ a`, below the stack's top) and its monotonicity in the live set and in a lower `sp` (`review-wb2-statements.md:130` relies on it). Add `KeptH.of_stack`, `KeptH.mono`, `SlotH.mono` to `Shared/Lemmas/MultilinearArgs.lean` rather than let each track write its own.
7. **`StackOffsetsPost`'s tuple offset** (`Multilinear.lean:154`, the `usize` at `Vec.byteSize`) is read from the code, not from `GenF.Layouts`; true on this image (`unit.log`, capture) but a regenerated image can reorder the tuple silently. A `GenF.Layouts` entry for `(Vec<u64>, usize)` would pin it.

## Per contract

| contract | verdict | notes |
| --- | --- | --- |
| `StackOffsetsC` | fit (after `3c23e7f477`) | Fix verified: both overlap states meet the old `Pre`, fail the post, and are excluded by the new conjunct. Model agrees at sizes at and above 64. Empty slice asks nothing of its pointer (pointer `3` passes). `PanicBoundsCheck` is in the code and unreachable (`index < len`). |
| `PowersC` | fit | Proved (`Field.Powers.total_image`). No slice argument, so no overlap. Minor 5. |
| `EqAboveC` | fit | `Out = False`, so the restated placement and point follow from `KeptH`. Two-sided (`∃ v`, always `some` under `Pre`). Peak exact at `d = 0`. Minor 1. |
| `EqKernelC` | fit | Slot apart from the point in `Pre`. `eqKernelP`'s table term (`9 ≤ n`) matches `Scaler::new(r, 1 << k)` at `k = 8` and `scalerP`; one table live at a time. Minor 1, 5. |
| `MultilinearEvalEC` | **false** | C1. Otherwise sound: two-sided by `ResultEAtH`, `P = 0` exactly on the `Err` path (no allocation before `require`), table term `256 ≤ t / 2` is the first pass's. |

## Must change before proofs depend on the statements

1. `MultilinearEvalEPre`: add the slot/table and slot/point apartness conjuncts (C1), in Lean and in `field_f3.py`, with the unit negative control; second review round for that statement.
2. Fuzz obligations of M1 for all five contracts.
3. Notify tracks B, K, L, W of `StackOffsetsPre`'s fifth conjunct and of the coming change to `MultilinearEvalEPre` (M2).

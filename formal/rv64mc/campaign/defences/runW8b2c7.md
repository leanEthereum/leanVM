# Defence: wave 8, track B2c batch 7 (verify_bus_balance's third no-abort contract)

- Worktree `/home/devops/leanEthereum/leanVM-t7`, branch `formal/rv64mc-boolb-b2c7`.
- Base `50e72d618`. Head `635cf5bca`. Diff `50e72d618..635cf5bca`.
- Commit `635cf5bca`: `feat(formal): rv64mc verify_bus_balance's point and totals with no abort (wave 8 track B2c batch 7)`.

Paths are relative to `formal/rv64mc/`.

## Summary

| what | where |
| --- | --- |
| the third contract `specBX`, its post `PostBX := PostB ∧ PostXX`, the new joins `OInvBX`, `FInvBX`, the parts' statements over them, `pDepth_unique`, `ptTot_of` | `Proof/Bus/BusBalBX/Defs.lean` |
| the side loop to `OInvBX` (`eeBX`, `tailBX_ok`, `partCX`) | `Proof/Bus/BusBalBX/PC.lean` |
| the error paths to `FInvBX` (`err_*BX`, `errBX`) | `Proof/Bus/BusBalBX/Err.lean` |
| the result's stores (`okBX`, `ok_pt`, `ok_tot`), the epilogue (`finBX`), parts A and B over `FInvBX` (`partAX`, `partBX`), `totalBX`, `withinX` | `Proof/Bus/BusBalBX/Total.lean` |
| `Table` theorems | `Table/BoolB2c7.lean`: `partAIX`, `partBIX`, `partCIX`, `verifyBusBalanceBX`, `verifyBusBalanceWX` (and `BusBalB.bbB_lt` pinned) |

The exact new post conjuncts (`BusBalBX.PostXX`, at the entry's `regs`, `m` and the return's `m'`):

```lean
def PostXX (env : Env) (regs : Reg → Word) (m m' : MachineState) : Prop :=
  m'.getMem (regs .x10) ≠ 18446744073709551615#64 →
    (∀ l bc, Spec.Bus.LayoutAt env m (regs .x11) l bc → (vecLen m' (regs .x10 + 48#64)).toNat = pDepth l) ∧
      (vecLen m' (regs .x10 + 96#64)).toNat = 3
```

with `pDepth l := (Model.busLayoutRust [0, l.logMemory, l.logBytecode] l.push).depth` (the same as `WalkB.Defs.pDepth` on the B3d branch).

## Decisions

### D1. The contract: same pre and budget, post adds `PostXX`

- **What.** `specBX := HoldsT env p i need (PreB env) (PostBX env) Out`, `PostBX := PostB ∧ PostXX`. `PreB`, `Out` and `bbB` are `BusBalB`'s, unchanged; `withinX` gives `NEXT' ≤ NEXT + bbB` through `BusBalB.PD.preB_lower`.
- **Why `∀ l bc, LayoutAt … → … = pDepth l`, not `∃`.** `walk` holds its own `l` (`LayM`'s `BuiltLayoutAt`), and `PreB`'s `CtxB.lay` is an existential the parts destruct, so the `l` the proof carries is not `walk`'s. The universal form is what `walk` can apply to its `l` directly. It is provable because the depth is read alike by every Model layout of the same memory (`pDepth_unique`: `log_memory`, `log_bytecode` from their words and `< 2^64`; the push blocks' `log_rows` element by element from `BlocksAt`, the vector's pointer and length; `depth_congr`: `busLayoutRust`'s depth reads only the sizes).
- **Why not `PostB` changed.** No existing statement changes; the new contract sits beside `BusBalB.specB` (`Table/BoolB2c6C.verifyBusBalanceB`).

### D2. What is restated, and why parts A and B are restated as statements only

- **Where the facts are at hand.** At side 2's push (`BusBalB.PC.eeB`, labels 836 to 842), `pushB` gives `PushX` at the exit's memory: `PtLenW` (the point's length word `sp + 0xe8` equals the depth word `sp + 0x150`), `LayW 3` (a Model layout `l` of the entry's `Layout`, `LayoutOkI l`, `BLM top l`: the depth word `= ofNat (pDepth l)`; `Pieces … 3`: `TotOk`'s totals length `3`). `ptTot_of` turns these into `PtTot` (the depth `< 64` from `LayoutOkModel.LayoutBounds.busLayoutOk`'s `push.depth`, so the word's `toNat` is the depth). `OInvB` drops them, so the exit's join is `OInvBX := OInvB ∧ PtTot`.
- **What is re-run.** `eeBX` is `eeB`'s run with the exit branch adding `ptTot_of`; `tailBX_ok` and `partCX` are `tailB_ok`'s and `partC`'s compositions with it (the head, the block loop and the tail's other parts, `edB`, `eaB`, `ebB`, `ecB`, `headB_ok`, `bloopB`, are reused). `okBX` is `okB`'s run carrying `PtTot`, and the result's words read through `OkMem` (`ok_pt`: result `+ 64` is the frame's `sp + 0xe8`; `ok_tot`: result `+ 112` is the frame's `sp + 0x290`, the totals header's length). `finBX` is `finB` with `PostXX` read from `FInvBX` (the epilogue stores nothing).
- **Why the error paths and parts A and B are restated.** Every part's statement takes the epilogue's continuation `Cont 138 (FInvB …)`, and `FInvB` does not imply `FInvBX`, so the old statements cannot be fed the new continuation. The error paths (`errBX`) are `PDErr`'s runs with the macro proving one more vacuous conjunct from the niche tag. `partA` and `partBM` never read the epilogue's continuation (`_` in their proofs), so `partAX` and `partBX` are their bodies verbatim under the new statements (no new run): the same chains of `bl_okB` to `pe_okB` and `bs1B_ok` to `fw3B_ok`.
- **Why not a wrapper.** A post strengthening that the frame cannot give (the result's vectors are written by the function) cannot be added to a `HoldsT` after the fact; the CPS joins are the only carrier.

### D3. Budget and satisfiability

Unchanged: `bbB = 850000000 < 2^30` (`BusBalB.bbB_lt`, pinned again in `BoolB2c7`). It is part of `walk`'s `Fits` (`WalkB.Defs`' `wB`, `bbB` its 48 allowance on the B3d branch). The precondition is `PreB`, so the satisfiability argument of batch 6 holds as it is.

## New `Pre` conjuncts: which call-site fact discharges each

None: the precondition is `BusBalB.PreB`, owed by `walk` as for `verifyBusBalanceB` (`notes/walk-obligations.md`, the 48 bullet). `python3 campaign/scripts/sites2.py verifyBusBalance`: one site, `Verifier/Walk` 133, `a0 = sp + 0x2c0` (`WalkB.slot top`), `a1 = sp + 0x200` (`WalkB.lay top`), `a2 = sp + 0x98`.

## New `Post` conjuncts: which caller uses each

- `PostXX`'s point length: `walk`'s `P48B` for `I138B`'s `BusX` conjunct `(vecLen M (a + 48)).toNat = pDepth l` (`a = slot top`, `l` `LayM`'s, whose `BuiltLayoutAt` gives `Spec.Bus.LayoutAt` at `lay top = a1`); then 54's `Shape.hEq` through `LayoutOkI.height_le_depth`.
- `PostXX`'s totals: `BusX`'s `(vecLen M (a + 96)).toNat = 3`, for `dot` at `walk`'s label 526 (equal lengths).
- `PostB` (ground tag, `FormsOut`): as before.

The `Table` theorems' hypotheses are `BoolB2c6C.verifyBusBalanceB`'s (`hnext`, `hlo`, keccak and clmul tables, four InData words), all in the legend's kinds.

## Evidence

```
export LEAN_SLOTS=16 LEAN_SLOT_NOSCOPE=1 LEAN_SLOT_MIN_FREE=24 LEAN_SLOT_DIR=/tmp/rv64mc-lean-slots
timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Bus.BusBalBX.Defs \
  Rv64mc.Proof.Bus.BusBalBX.PC Rv64mc.Proof.Bus.BusBalBX.Err Rv64mc.Proof.Bus.BusBalBX.Total Rv64mc.Table.BoolB2c7 \
  > runW8b2c7/final.log 2>&1; echo rc=$?
rc=0
Build completed successfully (7428 jobs).
```

- Per-module times from the first builds (`pc.log`, `tot.log`, `tab.log`): `Defs` 1.4 s, `PC` 2.4 s, `Err` 8.1 s, `Total` 17 s, `BoolB2c7` 1.6 s.
- `lean-check.sh Rv64mc/Proof/Bus/BusBalBX/Defs.lean 900 16` (warnings as errors): rc 0, 2.43 s, peak 3.98 GB.
- Warnings in `final.log`: only the existing `Proof/Field/Reverse` and `ESumBlockT` module-system notes.
- Forbidden constructs: `grep -nE "sorry|admit|native_decide|bv_decide|implemented_by|^axiom|maxHeartbeats"` over the five new files is empty; no heartbeat raise, so nothing to measure.
- Lines at most 120 characters and no en or em dash in the new Lean files and the added notes lines (Python `len` and a character search).
- Axioms pinned with `#guard_msgs`: `[propext, Classical.choice, Quot.sound]` on `ptTot_of`, `eeBX`, `partCX`, `errBX`, `okBX`, `partAX`, `partBX`, `totalBX`, `BoolB2c7.partAIX`, `partBIX`, `partCIX`, `verifyBusBalanceBX`, `verifyBusBalanceWX`, `BusBalB.bbB_lt`; `[propext, Quot.sound]` on `pDepth_unique`.
- Ledger: one row, the last of the "No-abort contracts" table in `notes/total-status.md`. README: `Proof/` bullet and `BoolB2c7` in the `Table/` list. `notes/walk-obligations.md`: a bullet for `P48B`.

## Not done

- **The claims (`BusX`'s `ClaimsFit … 4`: at most four claims, each `ClaimOk` in the `Layout`).** Not in `PostXX`. Obstacle: `ClaimOk` reads each claim's column word (`c + 24`) and point length (`c + 16`). Those are written in part A (`Cl1`, `Cl2a` to `Cl2e`: `try_map`/`From` for columns 0 and 1, the closure and `grow_one` for 2 and 3) and no join from `C2InvB` (pc 532) on carries them: `C2Inv`, `BInv`, `LInv`, `OInv` hold only `ClaimsT` (the vectors' shapes), and `LInv`'s snapshot `M0` (with `Since M0 M`) is an existential chosen inside part B, unrelated to the memory at 532. So the column words would have to be threaded through every cut of parts B and C (about 7500 lines of runs: `PB*`, `PCH*`, `PCB*`, `PCT*`), not just the exit, which is beyond this batch (the 45-minute rule; I judged it before starting rather than after). The cheaper route, recorded in `notes/walk-obligations.md`: 48's functional total contract (`BusBalW/Defs.FnTB`, statement only, its post two-sided on `Model.verifyBusBalanceRust`, whose claims are columns `0` to `3` at `point[..log_memory]` three times and `point[..log_bytecode]`), combined with `verifyBusBalanceWX`, plus a Model lemma on `buildLayoutRust`'s placements of columns `0` to `3` (`kappas` `log_memory` three times and `log_bytecode`, at most `stack_log`). Also `ClaimOk` reads the `Layout`'s placements (`la + 104`, `la + 112`, `la + 168`), which `PreB`'s `LayoutAt` does not cover, so even with the column words 48's post could state `ClaimOk` only under a new precondition on the placements or leave the step to `walk`.
- No `walk` work (`P48B` itself is B3d's).

## Where to look hardest

1. **`pDepth_unique`** (`Defs`): that `BlocksAt`'s `ArrayAt` really fixes each block's `log_rows` word at the same address for both values (`hv.ptr_eq` for both, the lengths from `len_eq` and `cap < 2^63`), and that `busLayoutRust`'s depth reads only `fw ++ bs.map logRows` (`depth_congr` by `simp only [Model.busLayoutRust, h]`).
2. **`ptTot_of`'s offsets**: `BLM`'s push `BLOne` at `sp + 0x120`, its depth word at `+ 48` = `sp + 0x150` (`DepthW`'s and `PtLenW`'s word), rewritten by `BitVec.add_assoc`; the point's length word `sp + 0xe8`.
3. **`ok_pt`, `ok_tot`** against `BusBalT.OkMem`: the result's `+ 64` from `top + …696` (`sp + 0xe8`) and `+ 112` from `top + …1120` (`sp + 0x290`, the totals header `sp + 0x280`'s length).
4. **`partAX`, `partBX`**: the claim that the old proofs ignore the epilogue's continuation (`PA.lean` and `PB.lean` bind it as `_`); the new bodies are character for character theirs.

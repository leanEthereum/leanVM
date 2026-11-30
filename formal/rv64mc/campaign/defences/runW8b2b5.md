# Defence: wave 8, track B2b (MainSpecB: Keccak), batch 5

- Worktree `/home/devops/leanEthereum/leanVM-t10`, branch `formal/rv64mc-boolb-b2b5`.
- Base `2145d3d93`. Head `e4e815b50` (R1-1 fixed and squashed into the last commit; it was `30b20062d`).
- Commits:
  - `ff10454ff` feat(formal): rv64mc's verify_keccak no-abort definitions: budget, callee forms, joins
  - `8abd49c51` feat(formal): rv64mc's verify_keccak no-abort head: checks, grind, challenges, weights, last
  - `caaaff8cb` feat(formal): rv64mc's verify_keccak no-abort layers and committed outputs
  - `1c911e484` feat(formal): rv64mc's verify_keccak no-abort inputs' opening and result
  - `e4e815b50` feat(formal): rv64mc's verify_keccak with no abort (with R1-1's fix)

Paths are relative to `formal/rv64mc/`.

## Summary

Item 1 is done: `verify_keccak` (function 60) never aborts under `VerifyKeccakB.PreB` and returns `PostB` (`Proof/Keccak/VerifyKeccakB.totalB`); at the image `Table/BoolB2b5.verifyKeccakB`, with its heap use `vkBudget` in `verifyKeccakW` (`HoldsT.within`, `preB_lower`). Item 2, the plan for `walk`'s Keccak part, is at the end.

`git diff 2145d3d93..HEAD --stat`: twelve new Lean files (`VerifyKeccakB/Defs`, `Entry`, `Weights`, `Last`, `Layers`, `Outputs`, `TailCalls`, `Inputs`, `Tail`, `Tail2`, `VerifyKeccakB.lean`, `Table/BoolB2b5`), `README.md` (the `Proof/` bullet, the `Table/` list) and one row appended at the end of `notes/total-status.md` ("No-abort contracts"). No trusted statement, existing spec or proof changed.

I wrote `Defs`, `VerifyKeccakB.lean` and the `Table` file; three parallel workers ported the T parts against the joins fixed in `Defs` (A: Entry, Weights, Last; B: Layers, Outputs; C: Inputs, Tail). Their files clashed on six local names; I renamed the Layers/Outputs copies (`EkPreM`, `ek_sealedM`, `CcPreM`, `cc_sealedM`, `OpPreM`, `OpPostM`) and the TailCalls ones (`tag_callC`, `DtPreC`, `DtPostC`, `OpPreC`, `OpPostC`).

## Decisions

### D1. `PreB`
- **What.** `VerifyKeccakT.PreT ∧ m[a1] = 0 ∧ StreamPlaced ∧ 8 < depth ∧ depth ≤ 12 ∧ Fits vkBudget`, with `vkBudget = vkB (log_steps - 3) depth` over `a2` (review R1-1).
- **Why.** Tag `0` and `StreamPlaced`: `grind_check`'s `PreBP`, and every later transcript callee's (`next_scalar`, `verify_layer`, `open`, `sumcheck`, `next_scalars`) through the tag carried in `XK` and `sp_at`. `8 < depth ≤ 12`: `verify_layer`'s and `open`'s `PreB`, and it refutes every rung of the code's `segments()` ladders but the one of two segments (entry, `last`'s dispatch, the outputs' and the inputs' ladders). `Fits`: allocation (D2).
- **Not asked.** `instance.len = log_steps`, `output.len = 25`, `4 ≤ log_steps` are the code's own `require` (its `Err` path); `step < depth` is the loop's.

### D2. The budget `vkB n d` (`Defs`)
- **What.** `n = log_steps - 3` in `vkBudget` (the parts read `nK = instance.len - 3`, equal on the path that allocates), `d = depth`. The allocating calls in program order: `samples(1)` 224, the point's `concat` `bCc n 2`, `samples(5)` 480, `eq_kernel(5)` `bEq5`, `alloc(0x6400)` 25607, `reserve(0x640)` on `(0x640, block, 0)` 76935, `eq_kernel(segment)` `eq1B`, `eq_kernel(&instance[..4])` `bEq4`, `d · vlB n`, `open` `bOp`, the outputs' `concat` `bCc (n+9) 2`, `sumcheck` (4 rounds of 3) `bSc4`, `open` `bOp`, `next_scalars(64)` `bNs64`, `multilinear_eval` `bMl`, the inputs' `concat` `bCc (n+9) 3`. The running bounds `kA`..`kO` are the partial sums; `k_vals` states each in closed form (`vkB n d = 2904384 + 1328 n + d · vlB n`), with `d · vlB n` generalized (omega does not take the product). Constants checked by `#eval` and by `k_vals`.
- **`log_steps` in the statement, `instance.len` in the parts (R1-1).** `walk` knows `log_steps`, not the point's length. The parts' invariants name `nK regs = instance.len - 3` and `PostX` in `instance.len`; `totalB` splits on `instance.len = log_steps`:
  - equal: `CtxB.fit` is `Fits vkBudget` rewritten, and `postXL_of` turns the parts' `PostX` into the statement's `PostXL`;
  - not equal: `ent_ne` runs from the prologue's stores (label 14) to the shape's check (template items 33 to 43, `x11 = (x15 ^^^ x12 ≠ 0) ∨ x12 < 4`), whose taken branch stores the `Err` and goes to the epilogue before any call (no heap); the fall-through is refuted by `chk_ok` (it gives `x15 = x12`). `PostXL` is vacuous on the `Err` (`postXL_err2`).

### D3. Carried words and joins
- `XK c := NEXT M ≤ NEXT m + c ∧ M[a1] = 0`. Joins in `Defs`: `EInvB` (`XK 0`), `I214B` (`XK kG`, point `n` at `sp + 0x78`, weights `1600`), `I326B`, `I441B` (`XK kK`, last claim `ClaimOk`, outputs' point `n + 9` unless `None`), `I512B` (`XK kN`, `ClaimOk`, outputs, `low` 4, slot 6, scalars 64 unless `Err`), `FInvB` (`FInv ∧ PostX`).
- Internal joins (workers): A `I81B` (adds `R.x8 = 0x3f`, which T dropped and which fixes `samples`' count), `J103B` (segment 1, point `n`), `I114B` (lanes 32), `LInvB`/`W162B` (weights `1600`), `D191B` (kernel length 2, index 1); B `J264B`, `L293B k` (`XK (kH n + k · vlB n)`, both claims `ClaimOk`), `J371B`, `K415B`; C `J480B`, `J488B` (tag conditional on `open`'s `Ok`), `TBB`, `T558B`.
- The tag: set by `grind_check` (zero bits: `grinding_bits(6) = 0` by `decide`), `samples`, `next_scalar`, `verify_layer`/`open`/`sumcheck` (on `Ok`), `next_scalars`; kept by frame stores (`tag_store`), heap stores (`tag_fresh`), result stores (`tag_res`), and other calls (`keep<k>_2` with `tag_lt`/`tag_notIn`, or the workers' `tag_call`).

### D4. Callee forms (`Defs`, checked by `Table/BoolB2b5.calleesW`)
`GbW`, `GcW` (reused from `VerifyLayerB`), `SasW`, `NxW`, `CcW`, `AlW`, `BmW`, `DtW`, `VlW`, `OpW`, `McW`, `MlW`, plus `OpenB.EkW`, `OpenB.ScW`, `VerifyLayerB.NsW`, `SumcheckRoundPolyB.MulW`, `ReserveB.ReserveSpecBW env 8 16`. `calleesW` proves each from the existing `Table` theorem, so the forms match the image. `dot` now takes `DotSafeT.PreS` (one length), not `DotOwnT` with `NeSpecT`: both its calls have equal lengths (`25 = 25`, `64 = 64`).

### D5. `PostB`
- `PostB = PostT ∧ PostXL`, `PostXL regs m' := m'[a0] ≠ -1 → m'[a1] = 0 ∧ len(inputs' point) = log_steps + 6 ∧ len(slices) = 64 ∧ (m'[a0 + 48] ≠ -1 → len(outputs' point) = log_steps + 6)`. The parts prove the same with `instance.len` (`PostX`, in `FInvB`), turned into `PostXL` by `postXL_of`.
- Ok exit: `p558B` from the eight stores into the result (`postX_st8`): the point `nK + 9 = L + 6` (from the inputs' `concat` `lenSum = 4 + (L - 4) + 6`), slices `64` (`LenEq`), outputs `L + 6` (`[instance, slot]`, `L + 6`), tag kept from `next_scalars`. Error exits: `-1` in the first word makes it vacuous (`postX_err2/3`, `px_errA`, `postX_err`).

### D6. Aborts and branches refuted
| What | Where | By |
| --- | --- | --- |
| the four other `segments()` rungs at entry | `Entry.ent_okB` | `exfalso`, `BitVec.le_def`, `hCB.d1/d2` |
| `alloc` null to `handle_error` | `Weights.pa_okB` | executor pruning: `AllocPost`'s block at or above `NEXT ≥ 0x10000000` |
| `lanes[j >> 6]` | `Weights.wl_loopB` | lanes 32, `j < 1600` |
| depth ≥ 25 panic, wrong rungs in `last` | `Last` | `exfalso; bv_omega` (bv_omega, not bv_decide) |
| `eq_kernel(segment)[1]`, `lanes[..25]` | `Last.pd_okB` | kernel length 2, lanes 32 |
| `dot`'s asserts | `Last`, `Tail.pDB` | `PreS`'s `a3 = a1` (25, 64) |
| one-layer branch (label 740) | `Layers.p264B` | `8 < depth` |
| loop `step < depth` | `Layers` | `L293`'s `k < d` with the `ne x20 x26` test; first entry `geu` at step 289 (review R1-4) |
| outputs' ladder (one segment, `depth ≤ 8` rungs) | `Outputs` | `hCB.d1/d2` |
| inputs' ladder (8 paths) | `Inputs.i441B` | local `dpth` macro, `hCB.d1/d2` |
| the inputs' `slice_index_fail` | `Tail2.pCB` | point length `L - 3` vs `pack_bits = L - 4` |

Kept, not refuted: `p214`'s `next_scalar` skip on `12 < depth` (worker B): it passes `I214B` unchanged to label 462, losing nothing; refuting it would need `R.x10 = 12` in `I214B`.

### D7. Heartbeats
One raise: `Tail.pAB`, 700000, measured `#count_heartbeats` use 466936 (ratio 1.50), reason comment above it. Everything else at the default limit.

## New `Pre` conjuncts: which call-site fact discharges each
`sites2.py verifyKeccak` lists one site: `walk` step 540 (`a0 = sp + 0x2c0`, `a1 = sp + 0x98` the transcript, `a2`/`a3` the shape from `sp + 0x2b0`/`0x2b8`, `a4`/`a5` `evaluations[OP_KECCAK]`'s point, `a6 = values + 0x280` after the `geu 0x40` check). `walk`'s no-abort contract is not yet written; the discharge is the plan below.

## New `Post` conjuncts: which caller uses each
`PostX` is for `walk`: the tag for its next transcript call, the inputs' point and slices' lengths for `ring_switch(point, &slices, ..)`, the outputs' point length for the `QKECCAK` claim pushed into `claims`. `verifyKeccakW`'s bound is for `walk`'s running bound.

## Evidence
```
export LEAN_SLOTS=16 LEAN_SLOT_NOSCOPE=1 LEAN_SLOT_MIN_FREE=24 LEAN_SLOT_DIR=/tmp/rv64mc-lean-slots
campaign/scripts/lean-check.sh Rv64mc/Proof/Keccak/VerifyKeccakB/Defs.lean -> time 3.73 s, peak 4.2 GB, no message
workers' lean-checks (9 GB cap): Entry 6.1 s, Weights 6.5 s, Last 5.3 s, Layers 13.1 s, Outputs 11.9 s,
  TailCalls 3.9 s, Inputs 6.7 s, Tail 25-28 s (peak 6.8 GB), Tail2 4.7 s
campaign/scripts/lean-slot.sh --timeout 3000 lake build Rv64mc.Proof.Keccak.VerifyKeccakB -> rc=0
campaign/scripts/lean-slot.sh --timeout 3000 lake build Rv64mc.Table.BoolB2b5 -> rc=0, Build completed successfully (6062 jobs)
```
- The only warning in the logs is the pre-existing `Proof/Field/Reverse.lean` module-system note.
- A Python scan of the twelve files: no line over 120 characters, no em- or en-dash, no `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`, `trace_state`.
- `#guard_msgs in #print axioms` pins `[propext, Classical.choice, Quot.sound]` on `headB`, `midB`, `tailB`, `totalB`, `BoolB2b5.calleesW`, `verifyKeccakB`, `verifyKeccakW`.

## Not done
- Nothing of item 1. `walk`'s Keccak part is a plan only (item 2).

## Plan: `walk`'s Keccak part (the call at step 540)
- **Shape.** `LayoutOkB.keccak` gives `l.keccak = keccakShapeOf ..` (`depth = 12`, so `8 < 12 ≤ 12`) and `9 ≤ log_steps ≤ 30`.
- **Tag `0` and `StreamPlaced`.** From the transcript call just before (step 5's `sample` and the public `multilinear_eval`s leave the tag `0`; `stream_offset` is a read); `StreamPlaced` from `walk`'s own, kept through its frame as here (`sp_at`).
- **`PreT`.** As `WalkT/S6` discharges it for `VerifyKeccakT.specT`.
- **`Fits vkBudget`.** `vkBudget = vkB (log_steps - 3) 12 ≤ vkB 27 12` from `log_steps ≤ 30`: a constant to add to `walk`'s budget. The point's length (`a5`) needs no tracking (R1-1's fix).
- **After.** `PostXL` gives the inputs' point `log_steps + 6` and `64` slices for `ring_switch`'s no-abort precondition, and the outputs' claim's point length for the `QKECCAK` `ColumnClaim`; `verifyKeccakW` gives `NEXT' ≤ NEXT + vkBudget` for `walk`'s running bound.

## Review R1

- **R1-1 (fixed):** `vkBudget` and `PostB` in `log_steps`; `ent_ne`, `postXL_of`, `postXL_err2` (D2, D5). `lake build Rv64mc.Table.BoolB2b5 Rv64mc.Proof.Keccak.VerifyKeccakB` -> rc=0, only the `Reverse.lean` note.
- R1-2 (the ledger's broken table): pre-existing, for the merge. R1-3: no change.

## Where to look hardest
0. `ent_ne` and the split in `totalB` (R1-1's fix).
1. `Defs`' joins against the parts: `I214B`'s point length at `sp + 0x78` and weights `R.x21`; `I441B`/`I512B`'s outputs disjunct (`R.x8` vs `sp + 0x38`).
2. The tag through `grind_check` (zero bits from `grinding_bits(6)`, `decide`) and the conditional tag in `J488B` (only after `open`'s `Ok`).
3. `PostX`'s lengths in `Tail2.p558B` (`postX_st8`): the eight stores into the result and `nK + 9 = L + 6` from `4 ≤ L`.
4. `Layers`' loop bound `kH n + k · vlB n` and its exit `kI` at `d = k + 1`.
5. The kept `p214` skip branch (D6).

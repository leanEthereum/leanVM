# Defence: wave 8, track B2b (MainSpecB: Keccak), batch 3

- Worktree `/home/devops/leanEthereum/leanVM-t10`, branch `formal/rv64mc-boolb-b2b3`.
- Base `a96782b85`. Head `c1b3e03ae`.
- Commits:
  - `6a2700312` feat(formal): rv64mc's keccak::open with no abort
  - `c1b3e03ae` refactor(formal): drop an unused lemma of rv64mc's OpenB.Defs

Paths are relative to `formal/rv64mc/`.

## Summary

Item 1 is done: `keccak::open` (function 139) never aborts under `OpenB.PreB`, returning `OpenB.PostB` (`Proof/Keccak/OpenB.totalB`), at the image with its heap use (`Table/BoolB2b3.openB`, `openW`, budget `opBudget`). Item 2 (`verify_layer` 138) is not started (see "Not done").

| idx | function | proof | `Table` |
| --- | --- | --- | --- |
| 139 | `verifier::keccak::open` | `Proof/Keccak/OpenB.totalB` (`specB`: `PreB` to `PostB`), parts in `OpenB/Defs`, `Head`, `Head2`, `Fin`, `Loop` | `BoolB2b3.openB`, `openW` |

`git diff a96782b85..HEAD --stat`: five new proof files (`OpenB.lean`, `OpenB/Defs`, `Head`, `Head2`, `Fin`), one new `Table` file (`BoolB2b3`), `OpenB/Loop.lean` changed (D3), `README.md` (the `Proof/` bullet, the `Table/` list), `notes/total-status.md` (one appended row of "No-abort contracts"). No trusted statement, no existing spec, no `OpenT` or other existing proof changed.

## Decisions

### D1. `PreB`: what the code reads, and nothing more

- **What.** `PreB := OpenT.PreT ∧ m[a1] = 0 ∧ StreamPlaced ∧ 8 < a3 ∧ a3 ≤ 12 ∧ 4 ≤ a2 ∧ point.len + 3 = a2 ∧ weights.len = 1600 ∧ a5 + a6 ≤ 2 ∧ Fits opBudget` (`a2 = log_steps`, `a3 = depth`, `a5 = first`, `a6 = count`; `point.len` is the claim's word `+ 0x28`, `weights.len` its `+ 0x40`).
- **Why each.**
  - Ground tag `0` and `StreamPlaced`: `sumcheck`'s second contract asks both (`SumcheckB.PreB`); `open` calls it first, after only `from_elem`.
  - `8 < depth ≤ 12`: the inlined `slot_bits` ladder (template instructions 22 to 44) sets `a2 = 6` exactly then (`24 < d`: 0; `12 < d`: 5; `8 < d`: 6). `totalB`'s `rv_autoT` produces the six ladder paths; the five others are closed by contradiction with `hpre_51`, `hpre_52` (`pick_goal 3` then `exfalso`). I took the interval rather than the plan's `depth = 12`: it costs nothing and is exactly the code's condition.
  - `4 ≤ log_steps` and `point.len = log_steps - 3`: instruction 65 compares `point.len` with `log_steps - 4` (`slice_index_fail` at 198); with `4 ≤ log_steps` there is no wrap and the check passes. The equality (not `≥`) fixes the first `eq_kernel`'s length to `1` (`len1`), hence its budget; a `≥` would leave the budget unbounded.
  - `weights.len = 1600`, `first + count ≤ 2`: the loop nest's `FW` (batch 2, D5).
  - `Fits opBudget`: `opBudget = feoB + scB + eq1B + eq6B`, the four allocating callees' budgets at the values the code passes (`vec![None; 6]`, `sumcheck` of six rounds of count `3`, `eq_kernel` of `1` and of `6` coordinates).
- **Not asked (the plan's "point's buffer `Placed`").** The first `eq_kernel`'s second contract asks its point (`claim.point[pack_bits..]`) `Placed` at its entry; that follows from the claim's `VecT` (its buffer `Live` at `open`'s entry, so below `NEXT`) by `suffix_placed`. The second's (the slot's challenges) from their `HdrV` by `hdr_placed`.
- **Claims.** `preB_lower` re-establishes `PreB` at `env.lowerHeap (NEXT + opBudget)`: the transcript (`TranscriptAtT.lower`), the result (`InWin.lower`) and the claim (its window and three vectors, `VecT.lower`, the headers `Placed` by `claim_placed` from the claim owned) by ownership; the rest reads no heap end.

### D2. The head's parts: `OpenT.Head`'s with `HW`, the running `NEXT` bound and the lengths

- **What.** `p90B`, `p98B`, `p126B`, `p136B` (`OpenB/Head`), `p158B`, `p172B`, `e360B`, `ret_okB` (`OpenB/Head2`), `p182B`, `p194B`, `p326B`, `p338B` (`OpenB/Fin`): copies of `OpenT`'s parts with the stop `False` and the callees' second contracts (`FeoW`, `ScW`, `EkW`, `OpenB/Defs`: the forms `BoolB1a3.fromElemOptionEW`, `BoolB1c4.sumcheckW`, `BoolB1bI.eqKernelW` give, preconditions unfolded). Each invariant `S*B` is `OpenT`'s `S*` and:
  - `HW`: `first` (`a5`, stored at `sp + 0x60` by the prologue) and the ground tag `0`;
  - `NEXT ≤ NEXT₀ + (budgets so far)` until the last allocation (`S90B` `0`, `S98B` `feoB`, `S126B`/`S136B` `feoB + scB`, `S158B` `+ eq1B`), from which each callee's `Fits` follows with `CtxB.fit`;
  - the lengths later parts read: `vec!`'s `6` at `sp + 0x88` (`sumcheck`'s round count `a6`, so `scBudget = scB`), the slot's `6` in `s2` (the second `eq_kernel`'s length, so `eq6B`; stored at `sp + 0x30`, read by `PostX`), the segments' `2` at `sp + 0x88` and the slots' `64` at `sp + 0xa0` (copied to `sp + 0x50` and loaded into `s6` by `p194B`, giving `FW`'s `count ≤ 2` and `LW`'s `64 ≤ x22`).
- **Why.** `OpenT`'s invariants track none of these, and every part's continuation must carry them, so the parts are copied, not reused. `StreamPlaced` is not threaded: `sp_at` derives it at any part's memory from the entry's through `BaseM`'s frame (`open` writes neither the proof's address nor the stream's words).
- **Claims.** The ground tag is kept by calls through their `keep1_2` (`tag_lt`: the transcript below `NEXT` or above `top`; `tag_notIn`: not in a frame slot) and by frame stores (`tag_store`); after `sumcheck` it is `ScW`'s post on its `Ok` branch (`hret1_31 hc`). The aborts refuted: `slice_index_fail` (`p126B`, by the executor's own `omega` once `hpl : point.len + 3 = log_steps` and `4 ≤ log_steps` are in context), the two `panic_bounds_check`s (batch 2's loop nest), `from_elem`'s, `sumcheck`'s and both `eq_kernel`s' (their second contracts have no stop). `p172B` (`memset`), `E::mul` and `memcpy` have total contracts with no stop.

### D3. The loop nest's `FW` carries two more words to the exit (`OpenB/Loop` changed)

- **What.** `FW` gains `M[sp + 0x30] = 6` (the slot's length) and `M[a1] = 0` (the ground tag); `fw_keep` takes `hg` (the tag read as before); `p210B`, `p262B`, `p288B` discharge it (`tag_store`, `keep1_2`, the row's stores at frame words); `p314B`'s, `middleB`'s and `outerB`'s exit continuation takes the new `F326B := F326 ∧ M[sp + 0x30] = 6 ∧ M[a1] = 0` instead of `F326`.
- **Why.** `PostB`'s `PostX` reads both after the loops; the loops do not write them, but nothing in batch 2's invariants said so. The file is this track's own unfinished no-abort proof (batch 2), with no consumer outside `OpenB`; no trusted or existing total statement changed. The alternative (a separate walk joined by `HoldsT.and_post`) would re-walk the whole function.
- **Claims.** `lean-check.sh Rv64mc/Proof/Keccak/OpenB/Loop.lean` passes (6 s).

### D4. `PostB` and the return's curried continuation

- **What.** `PostB := OpenT.PostT ∧ PostX`, `PostX regs m' := m'[a0] ≠ -1 → m'[a0 + 16] = 6 ∧ m'[a1] = 0`. `ret_okB` takes `hk : ∀ r' m', HoldsT.post env (OpenT.PostT env) .. → PostX regs m' → Total ..`; `totalB` builds it from its `PostB` continuation (`hk'`).
- **Why.** With `hk` over `PostB`, `rv_symT` tried the postcondition at the return, failed on `PostX`, left the whole `Holds.post` goal, and the declaration then failed in the kernel (`(kernel) unknown constant 'Rv64mc.Proof.Keccak.OpenB.ret_okB._proof_1_30'`, reproduced once): the `rv_closeT` pitfall in `PROVING.md`. Curried as in batch 2's D3, the executor leaves the return's `Total` goal and the post is proved by `refine hk _ _ ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ hx` and `rv_closeT` (no `try`), with `hT.1.2.2.2` for the sponge's ground disjunction.
- **Claims.** `PostX` is what `verify_keccak` reads after each `open` (see "Post conjuncts").

### D5. Two raised heartbeat limits

- **What.** `set_option maxHeartbeats 300000` on `p126B` and `p136B` only.
- **Why / measurement.** Both fail at the default `200000` (`(deterministic) timeout at whnf`, inside `rv_symT`) and pass at `300000` (`lean-check.sh Rv64mc/Proof/Keccak/OpenB/Head.lean`: `22.46 s, peak 5917312 KB`). `p158B` was raised while exploring and passes at the default (`Head2`: `5.72 s`); its raise is removed. In `p136B` the facts `hl1 : (x11 - x10).toNat = 1` and the point's `Placed` must be hidden in the `PLift` before `rv_symT`: visible, even `400000` timed out.

## New `Pre` conjuncts: which call-site fact discharges each

`open` has two sites, both in `verify_keccak` 60 (`VerifyKeccak` template instructions 380 and 487: `a0 = sp + 0x560`, `a1 = s11` the transcript, `a2 = s3` `log_steps`, `a3 = s4` `depth`, `a4 = sp + 0x98` the first claim resp. `sp + 0xf0` the last layer's claim, `a5 = 1, a6 = segments - 1` resp. `a5 = 0, a6 = segments`). `verify_keccak`'s second contract is this track's next item; each conjunct is owed by it as follows:

- `OpenT.PreT`: as `VerifyKeccakT` discharges it.
- Ground tag `0`: site 1 after the layer loop (`verify_layer`'s owed `PostB`, plan of batch 1); site 2 after `sumcheck` (`SumcheckB.PostB` on `Ok`).
- `StreamPlaced`: `verify_keccak`'s own precondition, kept by its frame (as `sp_at`).
- `8 < depth ≤ 12`: `verify_keccak`'s planned `depth = 12`; then `segments = 2`, so the sites pass `(1, 1)` and `(0, 2)`: `first + count ≤ 2`. (For `depth ≤ 8`, `segments ≥ 3` and site 1's `first + count ≥ 3`: `open`'s slots index would leave `2^6`, a real constraint, not an artefact.)
- `4 ≤ log_steps`: `verify_keccak`'s `require` (`log_steps ≥ PACK_BITS`).
- `point.len = log_steps - 3`: site 1, `point = [&instance[4..], &segment].concat()` with `instance.len = log_steps`, `segment.len = segment_bits = 1`; site 2, `verify_layer` keeps the point's length (its planned `ClaimOk`).
- `weights.len = 1600`: site 1, `(0..BITS).map(..).collect()`; site 2, `linear_transpose`'s `1600` (batch 1).
- `Fits opBudget`: `verify_keccak`'s accounting (`vkBudget`'s `2 opBudget`).

## New `Post` conjuncts: which caller uses each

- `PostX`'s ground tag `0`: `verify_keccak` calls `next_scalar` after site 1 and `next_scalars(64)` after site 2 (`NextScalarB.PreB`, `NextScalarsB.PreB` ask it).
- `PostX`'s slot length `6`: the budgets of `[instance, &slot].concat()` (site 1) and `[&low, &claim.point[..pack_bits], &slot].concat()` (site 2).

## Evidence

```
export LEAN_SLOTS=16 LEAN_SLOT_NOSCOPE=1 LEAN_SLOT_MIN_FREE=24 LEAN_SLOT_DIR=/tmp/rv64mc-lean-slots
campaign/scripts/lean-check.sh Rv64mc/Proof/Keccak/OpenB/Loop.lean   -> time 6.05 s, no message
campaign/scripts/lean-check.sh Rv64mc/Proof/Keccak/OpenB/Defs.lean   -> time 2.62 s, no message
campaign/scripts/lean-check.sh Rv64mc/Proof/Keccak/OpenB/Head.lean   -> time 22.46 s, peak 5917312 KB, no message
campaign/scripts/lean-check.sh Rv64mc/Proof/Keccak/OpenB/Head2.lean  -> time 5.72 s, no message
campaign/scripts/lean-check.sh Rv64mc/Proof/Keccak/OpenB/Fin.lean    -> time 9.61 s, no message
campaign/scripts/lean-check.sh Rv64mc/Proof/Keccak/OpenB.lean        -> time 4.58 s, no message
campaign/scripts/lean-check.sh Rv64mc/Table/BoolB2b3.lean            -> time 2.19 s, no message
campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Keccak.OpenB.Loop Rv64mc.Proof.Keccak.OpenB.Defs \
  Rv64mc.Proof.Keccak.OpenB.Head Rv64mc.Proof.Keccak.OpenB.Head2 Rv64mc.Proof.Keccak.OpenB.Fin \
  Rv64mc.Proof.Keccak.OpenB Rv64mc.Table.BoolB2b3
-> rc=0, Build completed successfully (5952 jobs)
```

The only warning in the build log is the pre-existing `Proof/Field/Reverse.lean` module-system note. A Python scan of the new and changed files: no line over 120 characters, no em-dash or en-dash, no `sorry`, `admit`, `native_decide`, `bv_decide`, `trace_state`. `#guard_msgs in #print axioms` pins `[propext, Classical.choice, Quot.sound]` on `OpenB.totalB`, `BoolB2b3.openB` and `BoolB2b3.openW`.

## Not done

- **`verify_layer` 138 with no abort** (obstacle: budget). Not started. Batch 1's plan stands, with this batch's lessons: copy each part with its extra facts hidden in the `PLift` (a visible length fact made `rv_symT` time out, D5); thread the ground tag and the running `NEXT` bound as `HW` and `S*B` here; carry the words the postcondition reads through the loops (D3); give the return a curried continuation (D4). Its five part files are 3649 lines, about four times `open`'s head.
- **`verify_keccak` 60**: not in this batch's list; the discharge of `open`'s `PreB` at its two sites is laid out above.

## Where to look hardest

1. D1: that `PreB`'s conjuncts are exactly the code's conditions (the ladder for `8 < depth ≤ 12`, instruction 65's comparison with `log_steps - 4`), and that each is dischargeable at `verify_keccak`'s sites as listed.
2. D3: the change to batch 2's `OpenB/Loop` (`FW`, `fw_keep`'s new hypothesis, `F326B` at the exit), that it alters no statement outside this track's unfinished proof.
3. `p194B`: `FW` established from the stores of instructions 97 to 104 (`sp + 0x50` from `sp + 0x88 = 2`, `sp + 0x58` from the claim's `1600`) and `64 ≤ x22` from `sp + 0xa0 = 64`.
4. `p338B`: `PostX`'s `m'[a0 + 16] = 6`, the third of the result's stores (its value read from `sp + 0x30` after `OpenT.rd_S`).

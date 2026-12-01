# Defence: wave 8, track B1b (MainSpecB: field and multilinear), batch 2

- Worktree `/home/devops/leanEthereum/leanVM-t7`, branch `formal/rv64mc-boolb-b1b2`.
- Base `4861555ab`. Head `c18045cc4`.
- Commits (oldest first):
  - `7997bd9c0` feat: `powers` with no abort, at the image
  - `f6e67461e` feat: `concat` of two `Vec<E>` (110) with no abort, at the image
  - `5f2741a1a` feat: `concat` of `&[E]` slices (87) with no abort, at the image
  - `2c1f391db` feat: `Placement::stack_point` (131) with no abort, at the image
  - `f47f414ca` feat: `verify_layer`'s projected `E::sum` (32) with no abort, at the image
  - `9213aa3cb` feat: `verify_layer`'s bit-position `E::sum` (27) with no abort, at the image
  - `1443a403a` feat: the `multilinear_eval` collect's `GenericShunt::next` (172) with no abort, at the image
  - `c18045cc4` docs: rows in `notes/total-status.md`'s "No-abort contracts", `README.md`

Paths are relative to `formal/rv64mc/`.

## Summary

Second contracts with no stopping set (B0's recipe), each proved by copying the total proof, with a `Table` theorem in `Table/BoolB1b3.lean` and a `within` corollary (heap use). Every `Table` theorem is over every `env` with open hypotheses that do not read `heapEnd` (`hnext`, the clmul table, static tables); no `hend`; no stated-but-unproved callee contract (all callees are merged B1a/B1b theorems).

| # | function | proof | budget (`Fits`) / extra precondition | `Table` theorems |
| --- | --- | --- | --- | --- |
| 53 | `powers` | `Proof/Field/PowersB.total` | `powBudget = 16 n + 7` | `BoolB1b3.powersB`, `powersW` |
| 110 | `<[Vec<E>]>::concat` | `Proof/Runtime/ConcatVecEB.total` | `cvBudget = 144 n + 544` | `concatVecEB`, `concatVecEW` |
| 87 | `<[&[E]]>::concat` | `Proof/Runtime/ConcatSliceEB.total` | `csBudget = 16 S + 7 + n Q`, `Q = 2^(n+1) (S + 8) 16 + 7` | `concatSliceEB`, `concatSliceEW` |
| 131 | `Placement::stack_point` | `Proof/Multilinear/StackPointB.total` | `stBudget = 400 (k + point.len()) + 2300`, `k = stack_log - variables` (word) | `stackPointB`, `stackPointW` |
| 32 | `E::sum` (projected term) | `Proof/Field/ESumRangeB.total` | `Room`: end within `product`, `mu` at least `16`, buffers `Placed`; budget 0 | `eSumRangeB`, `eSumRangeW` |
| 27 | `E::sum` (bit-position sum) | `Proof/Field/ESumLaneB.total` | `LaneOk`: `c n <= v.len`, `eq_z.len = c`, `eq_lane` `Placed`; budget 0 | `eSumLaneB`, `eSumLaneW` |
| 172 | `GenericShunt::next` (`multilinear_eval` collect) | `Proof/Multilinear/ShuntEvalB.total` | `shBudget` (`mleBudget` at the current vector and the point, `0` at the end); buffers `Placed` | `shuntEvalB`, `shuntEvalW` |

Not done: `64` (`extend_desugared` over `on_stack`): `on_stack` has no no-abort contract (no `OnStackB` in the tree).

## Decisions

### D1. `powers` needs no `grow_one` (`PowersB`)

- **What.** `PreB = PowersT.PreT ∧ Fits powBudget`, `powBudget = 16 n + 7` (`alloc`'s `allocBudget` of the `16 n`-byte block). `total` is `PowersT.total` with `alloc` through the heap-use shape (`BoolB1a.allocW`), the `handle_error` goal refuted by `SelectorPointB.no_ovf` (`Fits` gives `n < 2^27`), and one new goal, `alloc`'s `Fits`. `PowersT.loop` and `exit` are reused unchanged (they take no stop).
- **Why.** The brief says "over B1a's `grow_one`; the loop carries the heap bound through the doubling". That is not what the code does: the capacity is `n` and the loop stops at `n`, so the `grow_one` call (instruction 96) is refuted inside `PowersT.loop` (`rotate_left; exact absurd ...`). No heap bound through the loop is needed, and the budget is the one block.
- **Evidence.** `campaign/scripts/lean-check.sh Rv64mc/Proof/Field/PowersB.lean` -> `time 5.35 s`, no message.

### D2. `concat` of two vectors (`ConcatVecEB`)

- **What.** `cvBudget = 144 (n0 + n1) + 544`. Cut invariants `Inv72B = Inv72 ∧ NEXT M <= NEXT m + 16 n + 7` and `Inv90B = Inv90 ∧ NEXT M <= NEXT m + 64 n + 142 ∧ cap M <= 2 n + 8`. `tailB` (72 to 90): the first `spec_extend`'s `Fits` at capacity `n`, length `0`, count `n0` (`(2 n + n0 + 8) 16 + 7 <= 48 n + 135`); after it `NEXT` from `SpecExtendB.within`'s post and the capacity from `CapB` (each disjunct is at most `2 n + 8`). `tail2B` (90 to 102): the second extend's `Fits` and bound `(2 cap + n0 + n1 + 8) 16 + 7 <= 80 n + 391`. `total`: `alloc`'s `Fits`, `handle_error` refuted by `no_ovf`, `saved_next` (the seven stack saves keep `NEXT`).
- **Why.** As B1a batch 2 proposed (its budget `144 n + 544`): `CapB` is what bounds the second budget. Arithmetic: `16 n + 7 + 48 n + 135 + 80 n + 391 = 144 n + 533`.
- **Evidence.** `lean-check.sh Rv64mc/Proof/Runtime/ConcatVecEB.lean` -> `time 16.59 s`, no message; no heartbeat option.

### D3. `concat` of slices (`ConcatSliceEB`): a budget exponential in the slice count

- **What.** For `n` slices of lengths' sum `S`: `csBudget = 16 S + 7 + n Q`, `Q = csQ S n = 2^(n+1) (S + 8) 16 + 7`. The second loop's invariant `L2B` (and `MidB` after each call) adds the capacity after `d = n - 1 - k` slices, `cap <= cb S d = (2^(d+1) - 1) (S + 8)`, and the room `NEXT M + (k + 1) Q <= heapEnd` for the slices still to extend. `cb_succ` (`cb S (d+1) = 2 cb S d + S + 8`), `cb_le` (`cb S d 16 + 7 <= Q` for `d <= n`), `cap_step`, `room_step` keep the arithmetic linear for `omega`. `L1B`, `Inv32B` (`NEXT` kept through the first loop, which stores nothing), `Inv82B` (`NEXT <= NEXT m + 16 S + 7`), `at32B` (`alloc`'s `Fits`; the null block and `handle_error` refuted), `at82B` (`hdr_cap`, `hdr_next`).
- **Why.** `SpecExtendB.PostB`'s `CapB` bounds the capacity after a `spec_extend` only by `max(2 c, len + k, 8)`; it does not say that a `reserve` with room keeps the capacity (the reserve's `k <= cap - len -> unchanged` is used inside `SpecExtendB` but not exported). So, from `CapB` alone, the capacity can double per slice; the bound `cb` is what `CapB` gives. Alternative rejected: a third `spec_extend` contract exporting "room keeps the capacity" (reproving the 341-line `SpecExtendB`, `1000000` heartbeats). At the call sites `n` is `2` or `3` (`verify_keccak` x3, `verify_bus_balance`, `stack_point`, the WHIR stacked opening's closure x2), so `Q` is `128 (S + 8) + 7` or `256 (S + 8) + 7`.
- **Claims.** `loop2B` carries `maxHeartbeats 400000`: the copied script with the extra facts exceeds the default cumulatively (measured: at `200000`, `timeout at whnf` at the continuation's `x16` line, then `tactic execution`). The executor slowed on the heap facts (as batch 1's D4): they are packed in a `PLift` across `rv_symT`, and the arithmetic goals use `clear * - ...` before `omega`.
- **Evidence.** `lean-check.sh Rv64mc/Proof/Runtime/ConcatSliceEB.lean` -> `time 14.65 s`, no message.

### D4. `stack_point` (`StackPointB`)

- **What.** `stBudget = 400 (k + point.len()) + 2300`, `k = (stack_log - variables).toNat` (`x15 - x11`). `selector_point` through `BoolB1bI.selectorPointW` (its `Fits` of `64 k + 160` is a new first goal, from the entry's `Fits`), `concat` through `concatSliceEW`, its sealed precondition now `CatPreB = ConcatSliceEB.PreB`: `PreT` as before, and `Fits csBudget` at `n = 2`, `S = point.len() + k` (the two slices' lengths read back as in the original second bullet), `NEXT` after `selector_point` from its heap use. `336 k + 272 point.len() + 2229 <= stBudget`.
- **Why.** `k` is a word subtraction: where `variables > stack_log` it wraps and no heap holds the budget, so the caller must know `variables <= stack_log` (scoping 1.2's fact). `maxHeartbeats 400000` on `total`: at `200000` it times out at `whnf` in `concat`'s `Fits` bullet (measured).
- **Evidence.** `lake build Rv64mc.Proof.Multilinear.StackPointB` passes; `#guard_msgs` on `total`.

### D5. The projected `E::sum` 32 (`ESumRangeB`)

- **What.** `Room`: the range's end at most `product`'s length, `mu` at least `16` long, `mu`'s buffer `Placed`, `product`'s buffer empty or `Placed`. `LInvB = LInv ∧ b = lw` (the bound `max(start, len)` is `len`). The inner sum (29) through `ESumProjectB.SumSafeB`, its part beyond `SumPreT` sealed (`Extra`, `inner_sealed`); the `Extra` goal: the range `(0..16)` stored at `top - 104`, the iterator and `c` in the frame (`Placed.of_stack`), the claim `Owned`, `mu`'s buffer `Placed` (`placed_mono`, `five` for the five stores' reads and `NEXT`). The `panic_bounds_check` goal: `x8 < e <= lw = b` against `b = x8`. In `entry_ok` the `max = start` branch is refuted (`len < start < e <= len`).
- **Why.** The total `LInv` allowed `R .x8 = b` (the bound equal to the index), under which the panic would be reachable: `LInvB` drops it.
- **Evidence.** `lean-check.sh Rv64mc/Proof/Field/ESumRangeB.lean` -> no message.

### D6. The bit-position `E::sum` 27 (`ESumLaneB`)

- **What.** `LaneOk`: unless the zip is empty, `c n <= v.len`, `eq_z.len = c`, `eq_lane`'s `n` elements `Placed`. `dotAnyB` (from `DotB.specB`, at slices of one length) with the equality sealed (`EqLen`, `dotAny_sealed`). In the loop, the chunk's length is `min(remaining, c)`: in the `remaining < c` branch the `EqLen` goal is refuted (`remaining = v.len - c (n - k) >= c k >= c`), in the other `eq_z.len = c`.
- **Why.** `dot` asserts equal lengths; this is the weakest condition that keeps every chunk at `c` and matches `eq_z`. At the one call site (`VerifyLayer` 309) `v = claim.weights` (`BITS = 1600 = 25 * 64`), `c = 64`, `n = 25`, `eq_z = eq_kernel(&local[..6])` of `64`.
- **Claims.** With `hfull`, `hzc` in the context `rv_symT` timed out; packed in a `PLift` across it, default heartbeats suffice.
- **Evidence.** `lean-check.sh Rv64mc/Proof/Field/ESumLaneB.lean` -> no message.

### D7. The shunt 172 (`ShuntEvalB`)

- **What.** `shBudget = if cursor = end then 0 else mleBudget(current vector's length, point's length)`. `cur_ok` takes `hfit` conditional on `cursor ≠ end` and closes `multilinear_eval`'s `Fits` with the branch hypothesis; `entry_ok` derives `hfit` from the entry's `Fits` and `NEXT M = NEXT m` (the prologue writes only its three slots, `nextAddr` is off them).
- **Why.** The final call (cursor at the end) must also satisfy `Fits`, and the header behind the cursor is then not a vector's: the conditional budget avoids reading it.
- **Evidence.** `lean-check.sh Rv64mc/Proof/Multilinear/ShuntEvalB.lean` -> `time 7.06 s`, no message.

## New `Pre` conjuncts: which call-site fact discharges each

(`python3 campaign/scripts/sites2.py <field>` and `grep -rln "<Idx>," Rv64mc/Gen/Link/`; owed by the callers' second contracts unless the caller is in this batch.)

- **53 `powers`** (`VerifyStackedOpening` 70, `Walk` 251, the WHIR stacked opening closure 342): `Fits` of `16 n + 7`, `n` the powers asked (the stacked opening's sizes, bounded by the layout).
- **110** (`sumcheck_round_poly` x2, `verify_gkr_grand_products`): `Fits` of `144 (n0 + n1) + 544` from the caller's heap accounting.
- **87** (`verify_keccak` 102, 438, 557 with `n = 2, 2, 3`; `verify_bus_balance` 317 with `n = 2`; `stack_point` (discharged in `StackPointB`); the WHIR closure x2): `Fits` of `csBudget` at that `n`.
- **131** (`ColumnClaim::on_stack` 26): `Fits` of `stBudget`, which needs `variables <= stack_log` (scoping 1.2).
- **32** (`VerifyLayer` 42): `Room`: the range `0..PRODUCT_BITS` with `product` of `PRODUCT_BITS = 47` entries (`e <= len`), `mu` of `PACK = 16` (`instance_weights` / `eq_kernel(&instance[..PACK_BITS])`), both vectors allocated earlier (`Placed`).
- **27** (`VerifyLayer` 309): `LaneOk` as in D6.
- **172** (`verify_gkr_grand_products`' collect): `Fits` of `shBudget` per call, the vectors' and the point's buffers `Placed` (allocated earlier).

## New `Post` conjuncts: which caller uses each

None beyond the total contracts' posts; every `...W` corollary's `NEXT' <= NEXT + B` is for the callers' heap accounting (`StackPointB` uses `selectorPointW`'s and `concatSliceEW`'s; `ShuntEvalB` uses none, since `multilinear_eval` is its last call; `ConcatVecEB`, `ConcatSliceEB` use `allocW`'s and `specExtendEW`'s, the latter's `CapB` too).

## Evidence (final)

```
campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Field.PowersB Rv64mc.Proof.Runtime.ConcatVecEB Rv64mc.Proof.Runtime.ConcatSliceEB Rv64mc.Proof.Multilinear.StackPointB Rv64mc.Proof.Field.ESumRangeB Rv64mc.Proof.Field.ESumLaneB Rv64mc.Proof.Multilinear.ShuntEvalB Rv64mc.Table.BoolB1b3
-> Build completed successfully (5664 jobs).
```

No warning in the log but the pre-existing `Proof/Field/Reverse.lean` module-system note. `grep -nE "sorry|admit|native_decide|bv_decide|implemented_by|^axiom|run_tac"` over the new files: empty. No line over 120 characters (Python `len`), no em-dash or en-dash. `#guard_msgs` pins `[propext, Classical.choice, Quot.sound]` on every `Proof/*B.total` and every `Table` theorem (14 in `BoolB1b3`). `maxHeartbeats 400000` twice (D3, D4), each measured failing at `200000`. `git status` clean.

## Not done

- **64 `extend_desugared` of `(StackWeight, E)`**: its callee `on_stack` has no no-abort contract yet (no `OnStackB`); `on_stack`'s would go over `StackPointB` (this batch) and its own column-past-placements check.

## Where to look hardest

1. `ConcatSliceEB`: that `cb`/`csQ` bound each `seBudget` (`hkey`), and `room_step` re-applies the room for the memory after the call (`hnB1` is `SpecExtendB.within`'s post at that call).
2. `ESumRangeB.LInvB` (`b = lw`): established at entry only in the `max = len` branch, the other refuted; and `Extra`'s range end read as the stored `16#64`.
3. `ESumLaneB`: the `remaining < c` branch refuted from `c n <= v.len` (`Nat.mul_le_mul_left`, `Nat.mul_succ`).
4. `ShuntEvalB.shBudget`'s `if` and `hnM` (the entry's `NEXT` at the call).
5. The two raised heartbeat limits.

## Coordinator note (merge)

Review: `concat` of slices (87) is charged `272 S + 2069` at `n = 2` and `784 S + 6172` at `n = 3` (`keccak.rs:287`, the only three-slice site); its sites are `bus.rs:174`, `keccak.rs:258`, `287`, `299`, `whir.rs:317`, `319`, `multilinear.rs:124`. `ConcatSliceEB.loop2B` and `StackPointB.total` fail at 200000 heartbeats (timeout at `whnf`), hence 400000.

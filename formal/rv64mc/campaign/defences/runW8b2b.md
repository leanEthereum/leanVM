# Defence: wave 8, track B2b (MainSpecB: Keccak), batch 1

- Worktree `/home/devops/leanEthereum/leanVM-t10`, branch `formal/rv64mc-boolb-b2b`.
- Base `ccfe355ab`. Head `9b81276e1`.
- Commits:
  - `2a7c6ec91` feat(formal): rv64mc's linear_transpose with no abort, at the image
  - `cc5b81650` feat(formal): rv64mc's instance_weights with no abort, at the image
  - `9b81276e1` feat(formal): rv64mc's try_from_fn (lane weights) with no abort, at the image (also shortens a docstring line of `InstanceWeightsB` that `cc5b81650` left at 147 columns)

Paths are relative to `formal/rv64mc/`.

## Summary

The three Keccak leaves of the list have no-abort second contracts (B0's recipe: `HoldsT` with no stop, `Fits env B` where they allocate, `Placed` for heap inputs, a `preB_lower`, a `within` corollary), each at the image over environment facts that do not read the heap's end, with its heap use:

| idx | function | proof | `Table` |
| --- | --- | --- | --- |
| 36 | `linear_transpose::<E>` | `Proof/Keccak/LinearTransposeB.total` (`SpecB`, budget `ltBudget = 25607 + 76935`) | `BoolB2b.linearTransposeB`, `linearTransposeW` |
| 140 | `instance_weights` | `Proof/Keccak/InstanceWeightsB.total` (`specB`, budget `iwBudget = 263 + 903`) | `BoolB2b.instanceWeightsB`, `instanceWeightsW` |
| 142 | `try_from_fn` (lane weights) | `Proof/Keccak/TryFromFnB.total` (`SpecB`, budget `0`) | `BoolB2b.tryFromFnLanesB`, `tryFromFnLanesW` |

No existing statement or proof changed: `git diff ccfe355ab..9b81276e1 --stat` lists three new proof files, one new `Table` file, `README.md` (two lines) and `notes/total-status.md` (three appended rows of the "No-abort contracts" table). Then the plan for `verify_layer` 138, `Keccak::open` 139 and `verify_keccak` 60 (section "Plan").

## Decisions

### D1. An allocation-free prefix runs at the heap end `NEXT` (LT, IW)

- **What.** In both allocating functions, the code before `alloc` calls only callees that allocate nothing (`memset`, `E::mul`) inside loops whose total proofs (`LinearTransposeT.loop2`, `InstanceWeightsT.loopA`) are reused unchanged, instantiated at `env.lowerHeap N`, `N` the entry's `NEXT`. The frame such a loop returns at the lower end bounds `NEXT` by `N` (`LinearTransposeB.Base.raise`, `InstanceWeightsB.memOk_raise`: a `Frame` at `env.lowerHeap N` is one at `env` with `NEXT ≤ N`), which with the entry's `Fits` gives `alloc`'s and `reserve`'s `Fits` in `midB`. The reverse direction (`Base.lower`, `memOk_lower`, `heapEnd_ge`) puts the loop's initial invariant at the lower end.
- **Why.** `Env.Frame` lets `NEXT` grow arbitrarily, so after the loops nothing bounds `NEXT` at `alloc`. The alternative, a `NEXT` conjunct added to the loops' invariants, means re-proving `loop2` (and `loopA`) to carry it; the lowering re-uses them as they are. The machine (`rvIsa`, `stmtCtx`, `WinOk p`) does not depend on `env`, so the loop's `Total` at the lower end is the same statement. The technique is track B1e's (`Proof/Layout/AddScaledLowerB`, `AddScaledB`); the lemmas here are local copies for `LinearTranspose.Base` and `SavedT.MemOk`.
- **Claims.** (a) The callee contracts the lowered loops need are families over every heap end: `hms : ∀ hE, MemsetSpecT (env.lowerHeap hE) ..`, `hpb : ∀ hE, Aborts (env.lowerHeap hE) ..` (LT), `hmul : ∀ hE, EMulT.specT (env.lowerHeap hE) ..` (IW), discharged at the image by the existing `Table` theorems at `env.lowerHeap hE` (`Table.VecT.memset`, `RuntimeT.panicBoundsCheck`, `FieldT.eMul _ hd`). (b) The data hypotheses (`InData`, `RhoAt`) are passed at the lower end unchanged (definitionally equal; `lowerHeap` keeps `data` and `Static`). (c) LT's prologue `memset` (before the loops) keeps `NEXT` by its byte postcondition (`LinearTransposeB.memsetN`, the `memset` analogue of `MemcpyNextB.keepsNext`).
- **Evidence.** `campaign/scripts/lean-check.sh Rv64mc/Proof/Keccak/LinearTransposeB.lean 600` -> `time 9.43 s, peak 3732136 KB`, no message; `... InstanceWeightsB.lean 600` -> `time 9.87 s, peak 3677652 KB`, no message.

### D2. `linear_transpose` (`LinearTransposeB`)

- **What.** `PreB = PreT ∧ ws.length = 1600 ∧ Fits ltBudget`; post `PostT` unchanged. `loop1B` is `LinearTransposeT.loop1` with a stop of type `False`: its one new goal, the bounds check `1600 ≤ 64 π(lane)`, is refuted by `pi_lt`. `midB` is `LinearTransposeT.mid` with `alloc` through its heap use (`allocW`'s shape) and `reserve` through `ReserveSpecB`; `alloc`'s null check (`handle_error`) is pruned by `rv_symT` from `AllocPost`. `total` refutes `assert_eq!` from the length, runs the prologue `memset` with `memsetN`, `loop1B` and `loop2` at the lower end (D1), then `midB`, and `loop3`, `fin` unchanged.
- **Why.** `ltBudget`: the block `1600 · 16 + 7`, and `ReserveB.reserveBudget 16` at the header `(1600, ptr, 0)` with `additional = 1600`, `(2·1600 + 0 + 1600 + 8)·16 + 7 = 76935`, which `reserve` charges though it finds the room.
- **Claims.** The diff to `mid`'s script is the two `Fits` blocks and the code hypotheses' indices (`hret1_20`, `hret3_26`: the heap-use conjunct and `ReservePostB`'s capacity bound each add one).

### D3. `instance_weights` (`InstanceWeightsB`)

- **What.** `PreB = PreT ∧ Fits iwBudget`; post `PostT` unchanged. `midB` as in D2 (`iwBudget = 263 + 903`: the `256`-byte block, `reserve`'s stated budget at `(16, q, 0)` with `16` more). `loopBB` is `InstanceWeightsT.loopB` over the bit-filtered sum's no-abort contract (`ESumEmbedBitsB.SumSafeB`, track B1b), its `SumPreB` (range end `24`, the iterator, `e`, `powers` on the stack, `Placed`) discharged inside `rv_symT`; its stop hypothesis is gone (no callee stops). `total` runs `loopA` at the lower end (D1), then `midB`, `loopBB`, `fin_ok` unchanged.
- **Claims.** The initial `MemOk` at the lower end comes from `memOk_lower` with `NEXT` after the prologue's stack stores at most the entry's, closed by `rv_closeT`.

### D4. `try_from_fn` (`TryFromFnB`): the shifted lanes

- **What.** `PreB = PreT ∧ 25 ≤ len ∧ Placed slice`; post `True`, `OutT`. `LInvB`/`BInvB` extend `LInv`/`BInv` by `x21 = x22` (the second counter, B1a's analysis) and `x23 = 0x3333333333333334` (the magic word, loaded before the loop; `LInv` did not track it, so `mulhu x22 x23` was unconstrained). `bodyB` is `TryFromFnT.body` carrying both (`E::mul` and `memcpy` keep `x21`, `x23`, callee-saved). `loopB` is `TryFromFnT.loop` with the five bounds-check failures refuted by `shift_lt`: for `w < 25`, with the code's residue `resid w = w - q - 4q` (`q` the multiply-high, `w / 5`) and `negResid w` (the same on the second counter's low byte), the lane before (`resid + (-1) + w + negResid`, or `w + 4 + negResid` when the residue is `0`) and the lane after (`w + 3` or `w - 2` by the residue's comparison with `2`) are below `25`. `shift_lt` is `decide +kernel` over the 25 lanes; `le_lt` turns `n ≤ x`, `x < 25 ≤ n` into `False`. The lane's own check `len = lane` closes by itself.
- **Why.** The shifted-lane index is a closed function of the lane once `x21 = x22` and `x23` are known, so deciding it over 25 values is shorter and more robust than `bv_omega` (which failed on the wrapped subtractions) or an algebraic proof of `x / 5`. The five goals are dispatched positionally (`on_goal`) by the case of `shift_lt` they need: trying all four cases on each goal by `first` hit `maximum recursion depth` (not caught by `first`/`try`) when unifying a wrong case's branch fact.
- **Claims.** `bodyB` takes `maxHeartbeats 500000` (its copy `TryFromFnT.body` has `400000`): measured, `400000` fails with `(deterministic) timeout at «tactic execution»` at the `tail` branch; `500000` and `600000` pass. The only difference to `body` is the destructuring of `BInvB` and two extra goals closed by `simp only [Tactic.rf, hX.1]`/`hX.2`.
- **Evidence.** `campaign/scripts/lean-check.sh Rv64mc/Proof/Keccak/TryFromFnB.lean 600` -> `time 18.30 s, peak 4834492 KB`, no message.

## New `Pre` conjuncts: which call-site fact discharges each

(`python3 campaign/scripts/sites2.py <name>`; all three have one site, in `verify_layer` 138, whose second contract is owed by this track's next batch, see Plan.)

- `linear_transpose` (`linearTransposeE`): `VerifyLayer` 420, `a0 = x23 + 0x30` (the result `Claim`'s `weights` field: the result slot is verify_layer's `a0`, owned and in a window by its `PreT`), `a1 = x13` (the `weights` vector's buffer from `from_iter` (143), allocated earlier, so `Live` and `Placed`), `a2 = [sp + 0x240]` (its length). `ws.length = 1600`: `FromIterEB`'s post, length `count` of the range `0..BITS`. `Fits ltBudget`: verify_layer's accounting.
- `instance_weights` (`instanceWeights`): `VerifyLayer` 177, `a0 = sp + 0x40` (a slot of verify_layer's frame, `Owned` by the stack disjunct). `Fits iwBudget`: verify_layer's accounting.
- `try_from_fn` (`tryFromFnNeverShortCircuHc949fc7d`): `VerifyLayer` 375, `a0 = sp + 0xa0` (verify_layer's frame), `a1 = x13` (`eq_lane`'s buffer, from `eq_kernel(&local[6..])`, allocated earlier: `Placed` by the left disjunct), `a2 = [sp + 0x98]` (its length `2^5 = 32`, `EqKernelT.PostT`'s `1 <<< len` with `local.len() = LOCAL_BITS = 11` from the second `sumcheck`'s `PostT` length `x16`): `25 ≤ 32`.

## New `Post` conjuncts: which caller uses each

None new: each post is the total contract's (`LinearTransposeT.PostT`, `InstanceWeightsT.PostT`, `True`). verify_layer uses `LinearTransposeT.PostT`'s `VecT` and `Post`'s functional value (`Model.linearTransposeRust_some`: length `1600`) for the next claim's `weights.len() = 1600`, and `InstanceWeightsT.PostT`'s length `16` for the next claim's `mu.len() = 16` (the next layer's `ESumRangeB.Room` asks `16 ≤ mu.len()`). The `...W` corollaries' `NEXT' ≤ NEXT + B` feed verify_layer's heap accounting.

## Plan: `verify_layer` 138, `Keccak::open` 139, `verify_keccak` 60

### Callees: every one now has a no-abort contract, with one gap

From `campaign/cg.json` and `notes/total-status.md`: verify_layer's callees all have `Table` theorems with no abort (`nextScalars` `BoolB1c3`/`BoolB1c4`, `ESumRangeB` 32 and `ESumLaneB` 27 in `BoolB1b3`, `eqKernel` `BoolB1bI`, `eSumRcBits`, `eSumCopiedW`, `eMulW`, `grindCheck`, `sample`, `sumcheck`, `polyEvalW`, `fromIterOptionE`, `fromIterE` `BoolB1a4`, and this batch's three); `grinding_bits`, `memset`, `memcpy`, `base_mul` have total contracts with no stop (heap use `0` by `within` or by bytes). open's and verify_keccak's likewise (`fromElemOptionE`, `concat` 87 `ConcatSliceEB`, `samples`, `nextScalar`, `dot`, `multilinearEvalE`, `reserveE`, `allocW`).

**Gap (a finding, not a false spec).** `NextScalarsB`'s length post is `LenOk`: on `Ok` the length is **at most** `count`. Three call sites need it **equal**: verify_layer's `product = next_scalars(47)` (`ESumRangeB.Room` asks the range end `47` within `product.len()`), `t = next_scalars(3)` (`t[0..2]` are bounds-checked), verify_keccak's `slices = next_scalars(K_BITS = 64)` (`dot(&weights, &slices)` asserts both `64`). It is true of the binary (`(0..n).map(|_| next_scalar()).collect()` through the `GenericShunt`, `n` elements on `Ok`); a second post `len = count` beside `specBL` is owed (T3, or first item of the next batch: `NextScalarsB`'s loop already counts the elements pushed).

### Shape facts and where they come from

The constant shape: `LayoutOk`'s keccak shape (track B1e's `Proof/Layout/LayoutOkB`): `depth = 12`, so `segments() = 2` (the code's `take_while` loop), `segment_bits = 1`, `slot_bits = log2_ceil(50) = 6`, `pack_bits = log_steps - 4`, `log_steps ∈ [9, 30]`. A `ClaimOk n` predicate over a `ClaimT`: `mu.len() = 16`, `point.len() = n`, `weights.len() = 1600`, each buffer `Placed`.

- **verify_layer** (481 instructions, 4 loops). `PreB = PreT ∧ ClaimOk (pack_bits + 1) claim ∧ step < depth = 12 ∧ Ground none ∧ StreamPlaced ∧ Fits vlBudget`. Aborts and what refutes each:
  - `claim.point[pack_bits..]` (`slice_index_fail`): `pack_bits ≤ point.len()`.
  - `KECCAK_RC[depth (segment + 1) - step - 1]` (`panic_bounds_check`, `Iota`): `segment < 2`, `step < 12`, so the index is in `[0, 23]` with no wrap.
  - `ESumRangeB.Room`: `47 ≤ product.len()` (the gap above), `16 ≤ mu.len()`; `ESumRcBitsB`: `64 ≤ weights.len()`.
  - `&local[..6]`, `&local[6..]` (`slice_index_fail`): `local.len() = 11` from the second `sumcheck`'s `PostT` (`vecLen = x16 = LOCAL_BITS`).
  - `t[0], t[1], t[2]`: `t.len() = 3` (the gap).
  - `ESumLaneB.LaneOk`: `weights.len() = 1600 = 25 · 64`, `eq_z.len() = 64`, `eq_lane` `Placed`.
  - `try_from_fn`: `25 ≤ eq_lane.len() = 32`; the weights' `from_iter` closure reads `lane_weights[j / 64]` (`j < 1600`) and `eq_z[j % 64]` (`64`): `FromIterEB`'s precondition.
  - The transcript: `Ground none` at entry (next_scalars), the grind of `grinding_bits(46) = 3` bits followed by `sample` (ground cleared, `SampleB`), the first `sumcheck` asks `none` (its post gives `none` unless `Err`), `grinding_bits(2) = 0` keeps `none` (`GrindCheckB`), `sample` leaves `none`.
  - `PostB`: on `Ok`, `ClaimOk (claim.point.len())` of the result (`mu` from `instance_weights` (16), `point` from the first `sumcheck` (`x16 = equalities.len() = point.len()`), `weights` from `linear_transpose` (1600)) and `Ground none`; the transcript's `StreamPlaced` kept.
  - `vlBudget`: `nsBudget(47) + eqBudget(1) + iwBudget + fioBudget(n) + 2 scBudget + nsBudget(3) + eqBudget(6) + eqBudget(5) + fieBudget(1600) + ltBudget` with `n = pack_bits + 1 ≤ 27`; a closed form over `n` (about `1.1` MB, dominated by `11 scaledBudget` from the three `eq_kernel`s).
  - **Proof shape.** The parts interleave allocations, so D1's lowering does not cover them; follow B0's recipe step 3: `BaseMB = BaseM ∧ NEXT ≤ NEXT₀ + cum_k` (a closed cumulative budget per part boundary), one `base_callB` lemma for a callee with heap use `b` (from `base_call` and the `...W` post). Re-prove the five part files (`Head`, `Iota`, `PartsB`, `PartsC`, `PartsD`, 3649 lines, 50 `hstop` uses, 17 bounds/slice-check uses) by copy, each callee through its `...W` contract, each abort refuted from the shape facts above. Estimate: 8-12 h.
- **Keccak::open** (208 instructions, 3 loops). `PreB = PreT ∧ ClaimOk (pack_bits + 1) claim ∧ first + count ≤ 2 ∧ slot_bits = 6 ∧ Ground none ∧ StreamPlaced ∧ Fits opBudget`, `opBudget = feoBudget(6) + scBudget + eqBudget(1) + eqBudget(6)`. Aborts: `claim.point[pack_bits..]` as above; `segments[segment]` (`segment < count ≤ 2 = 2^1`); `slots[25 (first + segment) + lane]` (`≤ 25 · 1 + 24 = 49 < 64 = 2^6`); the chunks of `weights` (`lane < 25` from `1600 / 64`); `vec![None; slot_bits]` (`FromElemOptB`, the element on the stack). `PostB`: on `Ok`, `slot.len() = 6` (the `sumcheck`'s `x16`), `row` 64 elements (an array in the result), `Ground none`. The loops allocate nothing (`memset`, `E::mul`, `memcpy`): after the two `eq_kernel`s, D1's lowering applies to the loop nest (`OpenT/Loop`, `Inner`). Estimate: 3-4 h.
- **verify_keccak** (626 instructions, 24 loops). `PreB = PreT ∧ depth = 12 ∧ log_steps ≤ 30 ∧ Ground none ∧ StreamPlaced ∧ Fits vkBudget`; the code's own `require` gives `instance.len() = log_steps`, `output.len() = 25`, `log_steps ≥ 4` (the `Err` branch is `AnnouncedTableSizes`). Aborts: `instance[PACK_BITS..]`, `instance[..PACK_BITS]` (`log_steps ≥ 4`); the inlined `Vec<E>` of `1600` weights (`alloc` + `reserve(1600)` with the room, as in D2; `lanes[j / 64]` with `lanes.len() = 32`); `eq_kernel(&segment)[segments - 1]` (`1 < 2`); `&lanes[..25]` and `dot`'s assert (`output.len() = 25`); the layer loop (`step < 12`, `verify_layer`'s `ClaimOk` carried: the first claim's `point` from `concat` has `log_steps - 4 + 1` elements, `mu = eq_kernel(&instance[..4])` 16, `weights` 1600); `open` twice (`first = 1, count = 1` and `first = 0, count = 2`); `dot(&weights, &slices)` (`64 = 64`, the gap); `multilinear_eval(&claim.mu, &low)` returns `Err` on a mismatch. `grinding_bits(segment_bits + 5) = grinding_bits(6) = 0` keeps `Ground none`. `vkBudget = 12 vlBudget + 2 opBudget + ...` (`samples`, `concat`s `csBudget`, `eq_kernel`s, the weights' block, `mleBudget`), about `15` MB, far inside the heap. `PostB` (for walk's `StackClaimsOk`, T6/T9): on `Ok`, `outputs` (if any) a point of `log_steps + 6` elements and `inputs` a point of `4 + (log_steps - 4) + 6 = log_steps + 6` elements with `64` slices, the `QKECCAK` placement's variables. Proof: the layer loop (`VerifyKeccakT/Layers`) carries `ClaimOk` and `NEXT ≤ NEXT₀ + c + step · vlBudget` in its invariant; the other parts by B0's recipe. Estimate: 8-12 h.

### Order

1. `NextScalarsB` with `len = count` (the gap). 2. `Keccak::open` (smallest, exercises `ClaimOk`). 3. `verify_layer` (the five parts; `ClaimOk` in and out). 4. `verify_keccak` (needs both, and `LayoutOkB`'s keccak shape at its caller `walk`).

## Evidence (final)

```
export LEAN_SLOTS=16 LEAN_SLOT_NOSCOPE=1 LEAN_SLOT_MIN_FREE=24 LEAN_SLOT_DIR=/tmp/rv64mc-lean-slots
campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Keccak.LinearTransposeB Rv64mc.Proof.Keccak.InstanceWeightsB Rv64mc.Proof.Keccak.TryFromFnB Rv64mc.Table.BoolB2b
-> rc=0, Build completed successfully (5524 jobs).
```

No warning from these modules (the only warning in the log is the pre-existing `Proof/Field/Reverse.lean` module-system note). `grep -n "sorry\|admit\|native_decide\|bv_decide\|trace_state"` over the new files: empty. No line over 120 characters (Python `len`), no em-dash or en-dash. Every `Table` theorem and every `total` carries `#guard_msgs in #print axioms` pinning `[propext, Classical.choice, Quot.sound]`. `git status` clean.

## Not done

- **`verify_layer` 138, `Keccak::open` 139, `verify_keccak` 60**: plan only, as the brief asks (above).
- **`next_scalars` with `len = count`**: found missing (the gap above), not written.

## Where to look hardest

1. D1's lowering: that `Base.raise`/`memOk_raise` really give `NEXT ≤ N` from a frame at `env.lowerHeap N` (the `if` in `lowerHeap` when `N` is above the heap's end: then `N > heapEnd ≥ NEXT`), and that the families `hms`, `hpb`, `hmul` are discharged at the image at `env.lowerHeap hE` (`Table/BoolB2b`).
2. `TryFromFnB.shift_lt`: that `resid`/`negResid` are exactly the code's expressions after `x21 = x22`, `x23` rewritten (they are matched by `exact` against `rv_symT`'s branch facts, so a mismatch would not compile), and that `25 ≤ eq_lane.len()` holds at the site (`32`).
3. The budgets' constants `76935` and `903` against `ReserveB.reserveBudget` at the headers `(1600, ptr, 0)` and `(16, q, 0)` (the `Fits` goals close by `omega` from the header reads, so a wrong constant would not compile).
4. `bodyB`'s `maxHeartbeats 500000`.

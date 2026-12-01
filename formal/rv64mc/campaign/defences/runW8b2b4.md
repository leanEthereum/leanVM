# Defence: wave 8, track B2b (MainSpecB: Keccak), batch 4

- Worktree `/home/devops/leanEthereum/leanVM-t10`, branch `formal/rv64mc-boolb-b2b4`.
- Base `654872d65`. Head `a3013378c`.
- Commits:
  - `bb4dc0cbc` feat(formal): rv64mc's verify_layer no-abort definitions and callee forms
  - `a3013378c` feat(formal): rv64mc's keccak::verify_layer with no abort (its message misspells `VerifyLayerT` once)

Paths are relative to `formal/rv64mc/`.

## Summary

Item 1 is done. `keccak::verify_layer` (function 138) never aborts under `VerifyLayerB.PreB` and returns `PostB` (`Proof/Keccak/VerifyLayerB.totalB`). At the image it is `Table/BoolB2b4.verifyLayerB`, with its heap use `vlBudget` in `verifyLayerW`. Item 2, the plan for `verify_keccak` 60, is at the end.

| idx | function | proof | `Table` |
| --- | --- | --- | --- |
| 138 | `verifier::keccak::verify_layer` | `Proof/Keccak/VerifyLayerB.totalB`; parts in `VerifyLayerB/Defs`, `Head`, `Iota`, `PartsB`, `PartsC`, `PartsD` | `BoolB2b4.verifyLayerB`, `verifyLayerW` (and `gbW`, `calleesW`) |

`git diff 654872d65..HEAD --stat` shows:
- eight new Lean files: seven proof files and `Table/BoolB2b4`;
- `README.md`: the `Proof/` bullet and the `Table/` list;
- `notes/total-status.md`: one row appended to "No-abort contracts".

No trusted statement, existing spec or existing proof changed.

The parts were written by four parallel workers (Head with Iota, PartsB, PartsC, PartsD). Each copied its `VerifyLayerT` file against the interface fixed in `Defs`: the join invariants `G1B`, `G3B`, `G6B`, the return's `RetB`, and the callee forms. I wrote `Defs`, `VerifyLayerB.lean` and the `Table` file.

## Decisions

### D1. `PreB`: what the code and its callees read

- **What.** `PreB` is `VerifyLayerT.PreT` with these conjuncts added:
  - `m[a1] = 0` (no ground challenge waiting);
  - `StreamPlaced`;
  - `8 < depth ≤ 12` (`a3`);
  - `step < depth` (`a4`);
  - `4 ≤ log_steps` (`a2`);
  - `ClaimOk m a5 (log_steps - 3)`, which says the lengths at `a5 + 0x10`, `+ 0x28`, `+ 0x40` are `16`, `log_steps - 3`, `1600`;
  - `Fits env vlBudget`.
- **Why each conjunct.**
  - **Tag `0` and `StreamPlaced`:** the first call is `next_scalars(47)`, and its second contract (`NextScalarsB.PreB`) asks for both.
  - **`8 < depth ≤ 12` and `step < depth`:**
    - The inlined `segments()` ladder (template instructions 56 to 86) gives a count of `2` exactly on this interval. `Iota.p112B` refutes the five other ladder paths from `hCB.d1`/`d2` (`pick_goal 3`, then `exfalso`, as `OpenB.totalB` did).
    - The loop head's bounds check on `KECCAK_RC[depth (segment + 1) - step - 1]` (`l200B`) is refuted by `IxOk regs k R := x22 + depth (k - 1) ≤ 23`. This holds at entry: `x22 = depth - step - 1`, with no wrap because `step < depth`, and `2 depth - step - 1 ≤ 23`. It is kept by `x22 += depth`, `k -= 1`.
    - This interval matches `OpenB.PreB`'s.
  - **`4 ≤ log_steps` and the point of `log_steps - 3` elements:**
    - Instruction 46 compares `point.len` with `log_steps - 4` (`slice_index_fail`). The comparison does not wrap, and the check passes (`Head.p86B`; the executor prunes the branch, as in `OpenB.p126B`).
    - The equality fixes the first `eq_kernel` at one coordinate (`OpenB.len1`), which fixes its budget.
    - The same `n` is the length of the equalities and the first `sumcheck`'s rounds, so it appears in the budget.
  - **`mu` 16:** needed by `ESumRangeB.Room` (16 ≤ `mu.len`).
  - **Weights 1600:** needed by `ESumRcBitsB` (64 ≤ len) and by `ESumLaneB.LaneOk` (`25 · 64`).
  - **`Fits vlBudget`:** allocation (D2).
- **Claims.** `preB_lower` re-establishes `PreB` at `env.lowerHeap (NEXT + vlBudget)`, as `OpenB.preB_lower` does: the transcript, the result and the claim are owned, so they are `Placed`. `VerifyLayerB.claim_placed` is a local copy of `OpenB`'s, which lives in a module `Defs` does not import.

### D2. The budget `vlB n` and the running bounds (`Defs`)

- **What.** `vlB n` is the sum of the eleven allocating calls' budgets at the values the code passes:

  | call | budget |
  | --- | --- |
  | `next_scalars(47)` | `ns 47` |
  | `eq_kernel` (1 coordinate) | `OpenB.eq1B` |
  | `instance_weights` | `iwBudget` |
  | the equalities' `from_iter` | `96 n + 224` |
  | `sumcheck`, `n` rounds of count 3 | `16 n + 7 + n · srpS 3` |
  | `sumcheck`, 11 rounds of count 4 | `16 · 11 + 7 + 11 · srpS 4` |
  | `next_scalars(3)` | `ns 3` |
  | `eq_kernel` (6 coordinates) | `OpenB.eq6B` |
  | `eq_kernel` (5 coordinates) | `bEq5` |
  | the weights' `from_iter` | `64 · 1600 + 160` |
  | `linear_transpose` | `ltBudget` |

  The running bounds `cA` to `cJ` are the partial sums. `c_vals` states each in closed form (`vlB n = 1439476 + 2083 n`), and `srpS3`/`srpS4` are proved by `decide`.
- **Why.** `n` is linear in `log_steps`, so `verify_keccak` can carry `depth · vlB n` in its layer loop. A constant budget would need a bound on `log_steps` at every caller.
- **Claims.**
  - Every part's `Fits` is closed by `omega` from the running bound, `hCB.fit` and `c_vals`.
  - The unchecked branch reaches `G1B` with `cA ≤ cB` (`xb_mono`).
  - A wrong constant would not compile.

### D3. The carried words: `XB` and the join invariants

- **What.** `XB env regs m c M := NEXT M ≤ NEXT m + c ∧ M[a1] = 0`. Every B invariant is the `VerifyLayerT` one plus `XB` plus the lengths later parts read:
  - **Product's 47** at `sp + 0x38`, from `p40B` to `p68B`, taken from `NextScalarsEB.LenEq`.
  - **`G1B`**: `G1 ∧ XB cB`.
  - **`G3B`**: `G3`, `XB (cE n)`, the point length `n` in `s1`, and `mu`'s 16 at `sp + 0x50`.
  - **`G6B`**: `G6`, `XB (cI n)`, the point length at `sp`, `mu` 16, `eq_z` 64 at `sp + 0x80`, `eq_lane` 32 at `sp + 0x98`, and `t`'s 3 in `s8`.
  - **Between `grind_check` and `sample` the tag is not carried** (`PartsB.H1N`, `PartsD.G6D` before `p724B`). `grinding_bits(46)` is three bits, so `GrindCheckB.PostB` says nothing about the tag. `SaW`'s post (`SampleB.PostB`) gives the tag `0` back.
- **Why.** `VerifyLayerT`'s invariants track none of these, and every part's continuation must carry them. So the parts are copied rather than reused, as in `OpenB`.
- **Claims.**
  - The tag is kept:
    - across calls by `keep1_2` with `tag_lt`, plus `tag_notIn` where the callee writes a frame slot;
    - across frame stores by `tag_store`/`xb_store`;
    - after `next_scalars` and `sumcheck`, by their posts on `Ok`.
  - `NEXT` advances by each callee's W post (`xb_call`).
  - `StreamPlaced` is not threaded: `sp_at` derives it at any part from the entry's, through `BaseM`'s frame.

### D4. The callee forms (`Defs`, checked by `Table/BoolB2b4.calleesW`)

- **What.** `NsW`, `SrW`, `RbW`, `GbW`, `GcW`, `SaW`, `IwW`, `PeW`, `FoW`, `SlW`, `TfW`, `FiW`, `LtW` are the existing `Table` statements' forms, over generic `p i need`. `OpenB.EkW`, `ScW`, `SumcheckRoundPolyB.MulW` and `SumW` are reused.
- **Why.** `calleesW` proves each form by the existing `Table` theorem. A mismatch would not compile, so the forms match the image exactly.
- **`gbW`.** It is new: `grinding_bits`' total contract, put through `HoldsT.within` with budget `0`. Its precondition is `True`, so lowering it is trivial. The total contract alone lets `NEXT` grow without bound across the call.

### D5. `PostB` and the return

- **What.**
  - `PostX regs m m' := m'[a0] ≠ -1 → ClaimOk m' a0 (nP regs m) ∧ m'[a1] = 0`.
  - `PostB := VerifyLayerT.PostT ∧ PostX`.
  - `ret_okB` takes `PostX` in a curried continuation (the `rv_closeT` pitfall in `PROVING.md`, as in `OpenB.ret_okB`).
  - `RetB` asks for `PostX` beside the `ClaimT` implication.
- **Claims.**
  - **Error exits.** At `e148B`, `e328B`, `e548B`, `e560B`, `e570B`, `e578B`, `e718B`, `e856B` and `e858B` the stored tag `-1` makes both implications vacuous.
  - **The `Ok` exit (`PartsD.p846B`).** It gives:
    - `mu`'s 16, copied at `p814B` from `G6B`;
    - the point length `n`, copied at `p842B` from the length `G6B` holds at `sp`;
    - the weights' 1600, from `LinearTransposeT.PostT`'s `Post` through `Model.linearTransposeRust_some` (`PartsD.lt_len_pd`, `ltSafeD`), with `ws.length = 1600` from the weights' `from_iter` count;
    - the tag `0`, from `SaW`'s post (the sponge is not written after it).

### D6. Aborts refuted

| Abort | Instr. | Refuted by |
| --- | --- | --- |
| slice check | 46 | `p86B`: the executor's `omega`, from `hpl`, `hl4` |
| round-constant index | 100 | `l200B`: `exfalso` from `IxOk` |
| `t[0]`, `t[1]`, `t[2]` | PartsC `p620B`, `p638B`; PartsD `p772B` | the executor, once `(R .x24).toNat = 3` is visible (from `LenEq`) |

Each callee's no-abort precondition is discharged where it is called:
- `Room` (`p68B`).
- `RbW`'s `64 ≤ len` and `Placed` (`l206B`).
- `EkW`'s `Fits` and `Placed`: `OpenB.suffix_placed` at `p98B`, and the local buffer's by `vec_placed` in PartsC.
- `FoW`'s `Fits` and `Placed` (`p392B`; `nP ≥ 1`).
- `ScW`'s tag, `sp_at`, `2 ≤ 3` and `2 ≤ 4`, and `Fits` (`p404B`; the sealed second call `sc_sealedB`).
- `NsW`'s tag (from `ScW`'s post).
- `SlW`'s `LaneOk` (`lane_zip`).
- `TfW`'s `25 ≤ 32` and `Placed`.
- `FiW`'s range end ≤ 1600, `64 ≤ eq_z.len`, `Fits` and the stack array.
- `LtW`'s length 1600 and `Fits`.

### D7. Raised heartbeat limits

Each raise carries a one-line comment with the reason.

| Part | Limit | Measurement |
| --- | --- | --- |
| `Head.p68B` | 600000 | fails at 400000 (whnf timeout in `rv_symT`) |
| `Head.p98B` | 400000 | fails at 300000; `hl1`, `hfit`, `c_vals` hidden in the `PLift` |
| `Head.p86B` | 300000 | fails at 200000; `hpl`/`hl4` must stay visible for the pruning |
| `PartsB.p392B` | 300000 | fails at 200000 whether the extra conjuncts are visible or sealed; passes at 300000 |
| `Iota.p264B`, `p286B`, `p294B` | 400000 | copied from `VerifyLayerT`'s raises with their comments; not re-measured |

PartsC, PartsD, `p112B` and `l206B` pass at the default limit.

## New `Pre` conjuncts: which call-site fact discharges each

`sites2.py verifyLayer` lists two sites, both in `verify_keccak` 60 (`VerifyKeccak` template steps 263 and 300). Both set `a0 = sp + 0x560`, `a1 = s11` (the transcript), `a2 = s3` (`log_steps`) and `a3 = s4` (`depth`).
- **Site 1:** `a4 = 0`, `a5 = sp + 0x98` (the first claim).
- **Site 2:** `a4 = s10` (the loop's step), `a5 = sp + 0xf0`. That is the previous result, copied word by word from `sp + 0x560..0x5b0` to `sp + 0xf0..0x140` after the `Err` check.

`verify_keccak`'s second contract is owed (its plan is below). Each conjunct is discharged as follows:

| Conjunct | Site 1 | Site 2 |
| --- | --- | --- |
| `PreT` | as `VerifyKeccakT` discharges it | as `VerifyKeccakT` discharges it |
| tag `0` | the `committed = next_scalar()` just before (`segments() = 2 > 1`), `NextScalarB`'s ground post; `eq_kernel(&instance[..4])` after it does not touch the transcript | `PostX` of the previous layer |
| `StreamPlaced` | `verify_keccak`'s own precondition, kept by its frame | same |
| `8 < depth ≤ 12` | `verify_keccak`'s planned `depth = 12` (`LayoutOk`) | same |
| `step < depth` | `0 < 12` | the loop's `geu x26 x20` exit test |
| `4 ≤ log_steps` | `verify_keccak`'s `require` | same |
| `ClaimOk` | `mu = eq_kernel(&instance[..4])` (`EqKernelT.PostT`'s `1 <<< 4 = 16`); `point = [&instance[4..], &segment].concat()` with `(log_steps - 4) + 1` elements; the inlined weights vector with its `reserve(1600)` | `PostX`, read through the copy |
| `Fits vlBudget` | `verify_keccak`'s accounting (below) | same |

## New `Post` conjuncts: which caller uses each

- **`PostX`'s `ClaimOk` and tag:**
  - the next layer's `PreB` (site 2);
  - after the last layer, `keccak::open`'s `PreB` at its second site, which takes the point length `log_steps - 3` and the weights' 1600 (`OpenB.PreB`);
  - the inputs' `sumcheck`, whose `SumcheckB.PreB` asks for the tag;
  - `multilinear_eval(&claim.mu, &low)`, which asks for `mu`'s 16 against `low`'s 4 variables.
- **`verifyLayerW`'s `NEXT' ≤ NEXT + vlBudget`:** `verify_keccak`'s layer-loop bound.

## Evidence

```
export LEAN_SLOTS=16 LEAN_SLOT_NOSCOPE=1 LEAN_SLOT_MIN_FREE=24 LEAN_SLOT_DIR=/tmp/rv64mc-lean-slots
campaign/scripts/lean-check.sh Rv64mc/Proof/Keccak/VerifyLayerB/Defs.lean      -> time 4.35 s, no message
campaign/scripts/lean-check.sh Rv64mc/Proof/Keccak/VerifyLayerB/Head.lean 1200 -> time 33.28 s, peak 7502620 KB, no message
campaign/scripts/lean-check.sh Rv64mc/Proof/Keccak/VerifyLayerB/Iota.lean 1200 -> time 22.73 s, peak 7843572 KB, no message
campaign/scripts/lean-check.sh Rv64mc/Proof/Keccak/VerifyLayerB/PartsB.lean 1200 -> time 16.31 s, peak 5880952 KB, no message
campaign/scripts/lean-check.sh Rv64mc/Proof/Keccak/VerifyLayerB/PartsC.lean 1200 -> time 16.34 s, peak 5498356 KB, no message
campaign/scripts/lean-check.sh Rv64mc/Proof/Keccak/VerifyLayerB/PartsD.lean 1200 -> time 14.77 s, peak 4791920 KB, no message
campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Keccak.VerifyLayerB.Defs \
  Rv64mc.Proof.Keccak.VerifyLayerB.Head Rv64mc.Proof.Keccak.VerifyLayerB.Iota Rv64mc.Proof.Keccak.VerifyLayerB.PartsB \
  Rv64mc.Proof.Keccak.VerifyLayerB.PartsC Rv64mc.Proof.Keccak.VerifyLayerB.PartsD Rv64mc.Proof.Keccak.VerifyLayerB \
  Rv64mc.Table.BoolB2b4
-> rc=0, Build completed successfully (5998 jobs)
```

- The only warning in the log is the pre-existing `Proof/Field/Reverse.lean` module-system note.
- A Python scan of the eight new files finds no line over 120 characters, no em-dash or en-dash, and no `sorry`, `admit`, `native_decide`, `bv_decide`, `implemented_by` or `trace_state`.
- `#guard_msgs in #print axioms` pins `[propext, Classical.choice, Quot.sound]` on `VerifyLayerB.totalB`, `BoolB2b4.gbW`, `calleesW`, `verifyLayerB` and `verifyLayerW` (and, in the part files, on `partsBB` and `partsDB`).
- Head's `lean-check` line above was measured with `p98B` at 300000; the committed file has 400000 and passes the build above.

## Not done

- **`verify_keccak` 60:** plan only, as the brief asks.

## Plan: `verify_keccak` 60 with no abort

- **`PreB`.** `VerifyKeccakT.PreT` plus:
  - tag `0` and `StreamPlaced`;
  - `8 < depth ≤ 12`, matching the callees and given by `LayoutOkB`'s `depth = 12` at its caller `walk`;
  - `Fits vkBudget`.

  The code's own `require` gives `instance.len = log_steps`, `output.len = 25` and `log_steps ≥ 4`; its `Err` is `AnnouncedTableSizes`.
- **Budget.** `vkBudget` is a function of `log_steps` (`n = log_steps - 3`):

  `vkBudget = samples·2 + concat (point) + eq_kernel(5) + weights block (alloc + reserve(1600)) + eq_kernel(1) + eq_kernel(4) + depth · vlB n + 2 · opBudget + concat (outputs) + sumcheck(4 rounds, count 3) + nextScalars(64) + mleBudget + concat (inputs)`.

  It is linear in `log_steps`, with `depth ≤ 12`.
- **Aborts and what refutes each.**

  | Abort | Refuted by |
  | --- | --- |
  | `instance[PACK_BITS..]`, `instance[..PACK_BITS]` | `log_steps ≥ 4` |
  | the inlined weights' `lanes[j / 64]` | `lanes.len = 32` (`eq_kernel` of 5) |
  | `eq_kernel(&segment)[segments - 1]` | `1 < 2` |
  | `&lanes[..25]` and `dot`'s assert | `output.len = 25` |
  | `open` at its two sites | its `PreB` (batch 3's defence lists the discharge) |
  | `dot(&weights, &slices)` | `NextScalarsEB.LenEq` gives 64 |
  | `multilinear_eval` | returns `Err` on a mismatch (`MultilinearEvalEB`) |

  The layer calls are discharged by `verifyLayerW` (table above), with tags `0` from `grinding_bits(segment_bits + 5) = grinding_bits(6) = 0` and from `next_scalar`.
- **Proof shape.**
  - The layer loop (`VerifyKeccakT/Layers`, the loop at template step 300) carries `ClaimOk n` of the claim at `sp + 0xf0`, the tag `0`, `step ≤ depth`, and `NEXT ≤ NEXT₀ + c₀ + step · vlB n` in its invariant.
  - The other parts follow this batch's recipe: copy each `VerifyKeccakT` file with `XB`-like running bounds and the callees' W forms, and seal the large preconditions.
  - The 15 part files hold 4675 lines. Split by file across workers as here, with the join invariants fixed in a `Defs` first.
- **`PostB`** (for `walk`'s `StackClaimsOk`). Unless `Err`:
  - the inputs' point has `log_steps + 6` elements (`low` 4, `pack_bits`, slot 6), with 64 slices;
  - the outputs' point (unless `None`) has `log_steps + 6` elements (`instance`, slot 6).

## Where to look hardest

1. **D1's `IxOk` (`Iota.l200B`, `l236B`, `p174B`'s `ix0_hd`).** Check that the round-constant index stays at most 23 over both segments: `(step ^^^ -1) + depth` must equal `depth - step - 1` with no wrap under `step < depth`. Also check that `p112B`'s ladder gives `x27 = 2` only on `8 < depth ≤ 12`.
2. **D3's dropped tag between `grind_check` and `sample`** (`PartsB.H1N`, `PartsD.G6D`). Check that nothing between them asks for the tag.
3. **D5's weights length** (`PartsD.lt_len_pd`): 1600 taken from `linear_transpose`'s functional post.
4. **`calleesW`** fixes the callee forms to the image; and the `PreB` discharge at `verify_keccak`'s two sites (the table above), especially site 2's claim copied from `sp + 0x560` to `sp + 0xf0`.

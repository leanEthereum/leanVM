# Wave B2 defence (track B)

Wave B2 freezes and proves `verify_bus_balance`'s callee contracts, and freezes `verify_bus_balance`'s own contract and cut predicates. The statements went through their own review rounds (`review-wb2-statements.md`, `review-wb2-capacity.md`, `review-wb2-vbb.md`). This file is the defence for the proofs' review. Sections are added as functions close.

## Frozen statements changed

### `ClaimsFromPost` pins the claims' capacity (wave B1's contract, changed in wave B2)

`verify_bus_balance` grows `claims` with `push` after `From` (labels 2245 and 2246). Its allocation check `vbb_allocs.py` excludes the growth edge on the first push because the capacity is 2. Before this change, the capacity of 2 followed only from `BufH`'s buffer size together with `ClaimsFromC`'s drift `alignSize 96`, which is indirect. This was round 5's open item 1, and the coordinator asked for the conjunct to be stated.

Before:

```lean
  ∃ bf : Hole, live' = bf :: live ∧ bf ∉ live ∧ ColumnClaimsAtH m' (regs .x10) [c0, c1] (bf :: (b0 ++ b1))
```

After:

```lean
  ∃ bf : Hole, live' = bf :: live ∧ bf ∉ live ∧
    m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = 2#64 ∧
    ColumnClaimsAtH m' (regs .x10) [c0, c1] (bf :: (b0 ++ b1))
```

The statement only gets stronger: the new conjunct is the header word the code stores at `a0` (`fin`'s second store). The proof (`Bus/ClaimsFrom.lean`) closes it from `fin`'s stores in five lines. No Lean module other than `ClaimsFrom` reads `ClaimsFromPost`.

The Python twins already compared the capacity with 2 inside one combined check. They now test it as a separate check with its own failure message:
- `contracts/bus_b1.py` returns `capacity`;
- `fuzz_b1.py` fails with `capacity`.

Each has a mutation that must be caught: `b1-claims-cap` in capture, and `cap-off` in the unit fuzzer.

`Claim` and `TryMap` are left unchanged. Their outputs are a claim's point vector and an array of claims. `verify_bus_balance` never grows either one. They are freed by `drop<Vec<ColumnClaim>>`, whose contract reads each buffer's size from memory. So no caller needs their capacities pinned.

## Proofs at the image

Every image theorem below carries the axiom pin `propext, Classical.choice, Quot.sound` (`#guard_msgs in #print axioms`), and its module built with rc 0 on the commit named. Heartbeats are measured with `set_option Elab.async false in #count_heartbeats in` on a scratch copy; every executor-run declaration is under 1M.

### The three drops (`58ae644e7a`, `9ba8413d6a`, `6bf4320e43`)

**What.** `DropBusLayoutC`, `DropVecColumnClaimC`, `DropSidesC` over any program holding the template (`Drop.Bus.total`, `Drop.ColumnClaims.total`, `Drop.Sides.total`) and at the image (`Drop.Bus.busLayout_image`, `columnClaims_image`, `sides_image`), in the `DropSpecT` shape of the finished drops. **Why.** `drop_glue::<BusLayout>` reuses `drop_glue::<keccak::Claim>`'s frame state, free step and header-keeping lemma rather than restating them; the two loops (`Vec<ColumnClaim>`'s points, the iterator's remaining tuples) are bottom-tested, and `Sides` takes the early return when `start = end` separately, which is the case `verify_bus_balance` reaches at 3400 (`SOut`'s `iter_end`, review R5-2). **Claims.** Hypotheses are only `env.alloc = AllocEnv.image` and the generated need; `deallocate` is `Deallocate.total_image`. **Evidence.** Heartbeats: `Drop.Bus.total` 110,396; `ColumnClaims.total` 149,192 (`cc_free` 23,041); `Sides.total` 59,284 (`sd_free` 19,592).

### `FromElemFormC` (`15800e6538`)

**What.** `Bus.FromElemForm.total`, `total_image`. The run splits at label 166: `total` runs the prologue, the inlined `allocate_first_fit` (`AffSpecT.site`; `halt` on `Err` refuted by `galloc_none_not_room`, so the stop is exactly `HeapStop`), `used` raised and the element's length test (the nonzero branch is dead by `FormAtH`); `tail` takes the facts at 166 (`AllocNew` of the block, the saves, the element's words, the frame) and runs the block stores, the header and the epilogue. **Why.** The single piece measured 1,033,479 heartbeats. **Claims.** The post's terms capacity (`0` in a clone, the element's own in the last row, review of the capacities R1) is the header the code stores. **Evidence.** `tail` 597,995, `total` 342,354; module build rc 0, 54 s. A kernel deep recursion from `omega` on `toNat` sums with constants near `2^64` in the prologue's frame was removed by routing those bounds through `toNat_neg`.

### `SelectorsC` (`a9dee01eba`)

**What.** `Bus.Selectors.total`, `total_image`: `from_iter` over the placements with closure 3 (`eq_above` on each). Split at the loop head (`Inv`, label 40) and after the call (`Mid`, label 45). **Claims.** `total_image` takes one hypothesis beyond the environment: F3's `EqAboveC`, closed since the merge of faithful `bed49be498` by F3's `Multilinear.EqAbove.total_image`, so `total_image` takes only `hae` and `eq_eval`'s class-mask word in `env.data`. The stop facts are named lemmas (`stop_alloc`, `stop_call`); the `Ok` path uses no `Room` (rule 18). **Evidence.** `run` 282,178, `step` 85,630, `after` 60,170, `exitT` 73,571.

### `FrameworkC` (`443c30225e`)

**What.** `Bus.Framework.total`, `total_image`: closure 2, split by its three `dot` calls (`run`: prologue, allocation, `weights[..3]`'s bound; `first`, `second`, `third`; `exitT`). **Claims.** No `Pending` hypothesis: `dot` is F's `Multilinear.Dot.total_image`; the hypotheses are `env.alloc = AllocEnv.image` and clmul's class-mask word in `env.data`. Stop lemmas: `stop_alloc` (`Err` only without `Room`), `fail_dot1/2/3` and `dot_short` (the slice bounds and `dot`'s own stop are exactly the Model's failure, `FrameworkFail`); `memory`'s bounds checks are refuted by `Pre`. The `Ok` paths use no `Room`. **Evidence.** `run` 328,545, `first` 183,276, `second` 627,479, `third` 251,077, `exitT` 321,457.

## Review round 5 of `verify_bus_balance`'s statements (`review-wb2-vbb.md`)

### R5-1, R5-2: the layouts and the records iterator's end

**What.** `layouts : LayoutsAt l (spOf R0) m bL` in `Mem`, `Fin`, `Cl`, `Bs`, `Bp`, `Chkd`, `SOut`, `OkOut`; `iter_end : m.getMem (spOf R0 + 0x3c8#64) = 3#64` in `SOut`; the twins check both (`layouts_fields`' verdict is no longer dropped). **Claims.** Every cut from which a path reaches `dropGlueBusLayout` (3484 to 3490) or an `Err` exit states the layouts; `SOut` gives `DropSidesC`'s `Pre` its empty case. **Evidence.** `Cut` builds with rc 0. Mutations: `cut-layouts` fails the layouts at every cut that states them (`run_fuzz_b2_cuts_mutation_cut-layouts.log`, 742 failures), `cut-iter` fails `SOut: iter_end` (`run_fuzz_b2_cuts_mutation_cut-iter.log`).

### R5-3: the liveness tool

**What.** `vbb_liveness.py` now (1) counts what a callee reads through a frame-pointer argument (`ARG` per callee and argument, `OBJ` per object, a forward pass for the registers and slots holding `sp + c`, after L's `liveness.py` rule), and (2) covers a live word only when the twin pins it: changing it makes a field fail, so a word read for a dropped verdict no longer counts. Refinements found necessary on the rerun, each printed under its rule in the log: two narrower frame-read rows (`sp + 0x567`, which `try_map`'s closure never loads; the empty iterator at 3400, `SITE`); visits sampled through each constructed state, not only its first (the totals' pointer is dangling on side 0 and pinned on sides 1 and 2); `empty-ptr` for a word that is `8` at every perturbed visit; `MlCall`'s `x11`, `x13` dead on purpose (an auxiliary cut over the slices they name). The readers refuse a header length past `2^22`, so a perturbed pointer cannot make a twin walk memory. **Claims.** At all 51 cuts every live register and slot is pinned, or dead with a stated reason, or an empty buffer's pointer. **Evidence.** `vbb_liveness.py --save-reads pinned.json fibonacci-rate4.words`: `summary: 51 cuts, 0 not ok; 0 unjustified failure-path reads; 0 undeclared frame reads` (`run_vbb_liveness_fibonacci.log`). The first rerun without the narrower rows and the sampling reported 29 cuts not ok; each was one of the classes above, checked by hand against the listing and by direct perturbation (the `small` patch has no tables: the four table pointers hold 8).

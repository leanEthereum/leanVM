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

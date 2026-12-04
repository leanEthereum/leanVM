# W2 (VSO) cut review, round 6

Commit reviewed: d041a88bce. c075d81e19 (the A3 refit) is used only as build evidence. I read the diff of `Cuts.lean`, `PA2.lean`, `capture.py`, `contracts/common.py`, `whir2.py`, `whir2_cuts.py` and `fuzz_vso.py`, defence sections 13 and 14, and the 6113 to 6116 logs.

## Verdict

**Frozen.** Nothing blocks. One non-blocking note concerns the bound-carrying twin's charge rule (N6-1).

## Checks

1. **R5-1 is fixed.**
   - `Gl` ends with `∧ R.queries.length = cfg.queries.getD ℓ 0`, which covers both C9 and C10.
   - A11 discharges it from `NF`'s R4-1, since `R` is the same ghost from C8 to C9.
   - A12 carries it from C9's `Gl` into C10's `GluedFits` of the queries claim. That claim's other clauses come from C9 as shown in round 5.
   - `w2-gl-q-off` was caught in 8 of 16 cases, which are the cases that reach C9 (the others are `ground` runs ending in `Err 3` earlier).
   - Rows A11 and A12 are corrected.
2. **N3, the bound-carrying twin, is sound as a refuter and useful.**
   - The structure matches the proof's. For each frame it keeps one record, keyed on the cut. It restarts from the stated `τ + δ` at each `Hp` cut. Each call returning to the frame is added. At the next cut in the same frame it checks `previous top + charges ≤ stated top`. A callee's own record is dropped on return.
   - Neither the stated bound nor the charges credit frees, which matches `Hp`.
   - It raises no false alarms: 720 main cases and 96 stopsite cases, all with `--bound`.
   - It now catches `w2-hp-nogrow` in 12 of 16 cases:
     - At C3c, the charge is 64 = `alignSize (16·4)`, alphas' first buffer.
     - At C9, it is 320 = `alignSize (80·4)`.
     - The 4 cases not caught end before C3c.
   - For whether it could mask a gap, see N6-1.
3. **N1, N2 and N4 are fixed.**
   - **N1.** The A1 row no longer credits the 129/134 guards to `VsoPre`. A new row gives them correctly: `with_capacity(f_0)` on `x27 = folds[0]`, refuted by `foldOf_mem` (`1 ≤ f ≤ 6`) after the post at 96.
   - **N2.** `PA2.foldsSum_le` states `L ≤ Σ folds ≤ logN ≤ 30` from `LvOk`, through `Model.ladder_facts`. It is proved, and it is cited in rows A5, A11 and A12 for `collectCap`'s side conditions and the word-to-`Nat` readings at 545, 956 and 1047.
   - **N4.** The clean-checkout note names `scripts/regen.sh` and `scripts/type-layouts.sh` (each also with `--legacy`).
4. **Nothing else changed.** In sections 13 and 14, the only other changes are rows A1, A5, A11 and A12 and the new evidence. `Contract.lean` is unchanged, and so is every other cut.

## Build

- I built in a clean scratch `git worktree` at c075d81e19. It reused leanVM-t10's `.lake/packages` and `.lake/build` and copied the generated `Gen`/`GenF`; `crates`, `guests`, `guest` and `scripts` are identical across 4cd9ed2292, d041a88bce and c075d81e19.
- The command was `lean-slot.sh --timeout 3600 lake build …PA2 …PA3 …PA19 …PDrops`, with `LEAN_SLOTS=12 LEAN_SLOT_MIN_FREE=40 LEAN_SLOT_NOSCOPE=1`. It returned rc 0.
- `PA3.lean` has no `sorry` and carries the `a3_proof` axiom pin. `PA2`'s pin passes.
- The worktree is removed.

## Non-blocking

**N6-1. The twin's charge is the observed spend, which can be less than the proof's.**
- **What it charges.** `bound_charge` adds `max(peak − τ_entry, Σ raw sizes of blocks still held)`, all observed values. A proof charges the callee contract's `D` (drift), or `alignSize` of an allocation. The contract checks already pin those to at least the observed values (`peak ≤ P`, new blocks `≤ τ + D`, capture.py around line 735). So the twin's charge is a lower bound on what the proof spends.
- **How that can mask a gap.** A cut whose stated `δ` covers what the run spent but not what the contract charges would pass the twin and fail in Lean. Two cases show it:
  - A `grow_one` that the allocator serves in place: the old block keeps its sequence number, so `keep` is 0 and the rise is only the increment. Meanwhile `collectP` and `growGluedP` charge the whole new buffer.
  - A `collect` whose intermediate buffers are reused.
- **Why it does not block.** At W2's cuts, every stated `δ` charges whole contract terms (`collectP`, `growGluedP`, `allocP`, the callee `P` functions). So no current statement sits in that gap, and the Lean proofs decide in any case.
- **Suggested fix.** For reuse in other tracks, charge `con.D(c)` (or `alignSize` for `alloc`) where the callee has a contract, and fall back to the observed value only where it has none. That makes the twin follow the proof's bound exactly, not just from below.

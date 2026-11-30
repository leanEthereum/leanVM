# Defence: wave 8, track P6 (the bus), batch 2

Worktree `/home/devops/leanEthereum/leanVM-t11`, branch `formal/rv64mc-partial-p6b`. Base `6d0d62866`. Head `aff954f36`. Commits:

* `47b93963e` feat(formal): `OnStackW.Bound` from `LayoutOk.vars`, so of every layout `buildLayoutRust` returns (item 1, 130)
* `9244e3dec` feat(formal): `try_map` (153) builds the two column claims, windowed (item 2)
* `aff954f36` feat(formal): the first `StackPoint.spec` is false at the image, machine-checked (item 4, 131)

Paths below are relative to `formal/rv64mc/`.

## Claims common to the batch

* Files: `git diff 6d0d62866 --name-status` prints `M README.md`, `M notes/status.md` and `A` for `Proof/Bus/OnStackBound.lean`, `Proof/Bus/TryMapW.lean`, `Proof/Bus/TryMapW/Fin.lean`, `Proof/Bus/TryMapW/Mid.lean`, `Table/BusP8P6b.lean`, `Table/MultilinearP8P6b.lean`. No existing Lean file, statement, spec or proof changed.
* No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by` (`git diff 6d0d62866 | grep '^+'` for them hits only the `#print axioms` pins and their docstrings). Pinned `[propext, Classical.choice, Quot.sound]` by `#guard_msgs`: `OnStackBound.of_buildLayout`, `TryMapW.total`, `BusP8P6b.tryMapF`, `tryMapW`, `MultilinearP8P6b.stackPoint_spec_false`.
* `BusP8P6b`'s theorems' only hypotheses are `hnext`, `hend`. `stackPoint_spec_false` has none (at `Rv64mc.env`).
* Evidence, after the last edit, from `formal/rv64mc`: `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Bus.OnStackBound Rv64mc.Table.BusP8P6b Rv64mc.Table.MultilinearP8P6b` gives `Build completed successfully (7122 jobs).`, exit status 0; `grep -c 'warning: Rv64mc/(...new modules...)'` over the log prints `0`. A Python check of character length over the new files prints no line over 120; no U+2013/U+2014 in the added lines.

## D1. `Bound.of_layoutOk` (item 1, row 130), `Proof/Bus/OnStackBound`

* **What**: `of_layoutOk : LayoutOk l → OnStackW.Bound l` (the review's probe `w8p6/BoundProbe2.lean`, verbatim), and `of_buildLayout : buildLayoutRust len lm rows = some l → rows.length = 6 → Bound l` through `LayoutOkModel.buildLayoutRust_ok`.
* **Why a new file**: keeps `OnStackW` (and `BusP8P6`) free of `LayoutOkModel`'s import.
* **Row 130** now says `Bound` is discharged by `of_buildLayout` and that what remains is the link from `on_stack`'s caller's memory to `buildLayoutRust`'s value, owed through `extend_desugared` and `walk` anyway (the same `l` `OnStack.Pre` names).
* **Evidence**: `lake build Rv64mc.Proof.Bus.OnStackBound`: `Build completed successfully (4777 jobs).`, exit 0.

## D2. `try_map` (item 2, row 153), `Proof/Bus/TryMapW` (+ `TryMapW/Fin`, `TryMapW/Mid`)

* **What**: `FnT := ∀ pt vs, HoldsT … (PreF pt vs) (PostF pt vs) Out AbortStop` with
  * `PreF := TryMapT.PreT ∧ SliceArgs EListAt m (m[f+8]) (m[f+16]) (pt.map limbs) ∧ SliceArgs EListAt m (m[V+8]) (m[V+16]) (vs.map limbs)`, `f = a1` the closure, `V = m[f+24]` the values' `Vec<E>`;
  * `PostF := TryMapT.PostT ∧ ArrayAt 48 ColumnClaimAt m' a0 (claimsOf pt vs)`, `claimsOf pt vs = [⟨0, pt, vs.getD 0 0⟩, ⟨1, pt, vs.getD 1 0⟩]`, literally `Model.verifyBusBalanceRust`'s `[0, 1].map fun column ↦ ⟨column, memoryLow, memory.getD column 0⟩`.
  * `specW` by `holds_abort_code` (`ofT`); `Table/BusP8P6b.tryMapF`, `tryMapW` at the image.
* **Steps**: `TryMapT`'s three parts re-run (`total_raw` from the entry, `mid` from pc 96, `fin` from pc 134) to `PostR := PostT ∧ ClaimR … a0 0 ∧ ClaimR … (a0 + 48) 1`. `ClaimR` (sealed): `j < len(values)`, the claim's pointer below `NEXT` when the point is empty, the claim's buffer's bytes equal the closure's point's bytes in the entry memory, the value words equal `m[P + 16j]`, `m[P + 16j + 8]` (`P = m[V+8]`). Each clone is carried as `CloneW` (`CloneBufT` plus its bytes and the empty-pointer bound). The scripts are `TryMapT`'s; what is new:
  * `fin`: the extra values `w0..w3` in the register hypothesis, the facts as `True → …` (kept from the executor); the two `ClaimR` goals the executor leaves are closed by `claims_of_stores`, a pure lemma over the twelve stores (reads by `getMem_setMem_off'` with `simp (disch := decide)`, bytes kept by `getByte_setMem_off`: each clone fresh above `NEXT` at entry, the result `Owned`, so apart; `NEXT` kept by `next_setMem_win`).
  * `mid`: the second value's words are already rewritten to entry memory by the executor (`hKeep`); `2 ≤ len` from the bounds check `‹2#64 ≤ m[V+16]›`; the second clone's bytes from `memcpy`'s `CopyPostT` (`hret1_17`) and the source kept by `alloc`'s and the entry's frames (`getByte_below`); the first clone's bytes kept by `memcpy` (outside its destination, `OffStack` since heap) and `alloc` (below `NEXT`).
  * `total_raw`: the first value's words are loads through the prologue's saves, read back by `hsv.1.getMem_below_next` (the values' buffer below `NEXT`, `val0_live`); the first clone's bytes as in `mid`.
  * `post_of`/`claim_at`: `ColumnClaimW.post_of`'s argument per claim (`EBufW.of_copy`, `EBufW.nil`), the value by `EBufW.get0`/`get1` at index `j < vs.length` and `List.getD` at an index in range.
* **Why `getD`**: on a return the code checked `values.len() ≥ 2`, so `getD` is the element; it is the Model's own form, so the caller's `BusResultAt.claims` needs no rewriting.
* **Why `SliceArgs` for the values**: the closure holds `&Vec<E>`; the code reads `ptr` and `len` from it, so the slice at those words is exactly what it reads. A caller with a `VecAt`/`LiveVecAt` of `memory` gets it from `ptr_eq`, `len_eq`.
* **Pre at the call site** (`python3 campaign/scripts/sites2.py tryMapNeverShortCircuitCH2be087e3`: one, `Verifier/Bus/VerifyBusBalance` step 177): `a0 = sp + 0x2c8`, `a1 = sp + 0x3d0`; the closure's words stored just before: `+8 = x9` (the GKR point's buffer, reloaded from `sp + 0xf0`), `+16 = x19` (`log_memory`), `+24 = sp + 0x1e0` (the `memory` vector from `next_scalars(2)`). So `pt` is `point.take log_memory` (as D1 of batch 1: `EBufW.take` after the bounds check) and `vs` is `memory`. `TryMapT.PreT` is what `BusBalT` already discharges. Class C (48).
* **Post users**: `Vec<ColumnClaim>::from` (154) at `verify_bus_balance` instruction 182: `ClaimsFromW.PreF` asks `ArrayAt 48 ColumnClaimAt m (sp + 0x2c8) [c0, c1]`, exactly `PostF`'s with `c_j = ⟨j, pt, vs.getD j 0⟩`. `TryMapT.PostT` serves the existing total chain.

## D3. The first `StackPoint.spec` refuted (item 4, row 131), `Table/MultilinearP8P6b`

* **What**: `stackPoint_spec_false : ¬ StackPoint.spec env (liftProg fns) Idx…StackPoint Needs…StackPoint`, as the review's R1-4 proposed: `HoldsT.of_holds (BoolB1b3.stackPointB env rfl) (hs [])` at `CopyScratch.entryM (fun _ => 0)` with `entryRegs digestAt (2^64 - 1) 0` (`a0 = 0x10000000`, `variables = 2^64 - 1`, `index = 0`, `pt` at `0` with length `0`, `stack_log = 0`), then `DigestScratch.total_false`. The posts disagree: `StackPointT.PostT` gives length `0 + (0 - (2^64-1)).toNat = 1`, `StackPoint.Post`'s `FreshVecE` of `[] ++ selectorPointRust _ (0 - (2^64-1)) = []` gives `0`.
* **Preconditions met at the entry**: `SretPre`/`Owned` (`0x10000000 + 24 ≤ heapStart`), `InWin`, alignment, `OwnSlice` (length 0), `Fits stBudget` (`heapStart + 2700 ≤ heapEnd`), `SliceArgs` and `Live` of the empty point, `Windows` (`DigestScratch.windows0`'s proof), all by `decide` after `entryM_next`.
* **Consequence**: unchanged from batch 1 (row 130's first `Table/Bus.onStack` is vacuous; `StackPointW` is the corrected contract), now a theorem. Row 131 updated.

## Plan refresh (batch 1's blocker table, R1-2)

`from_elem::<E>` 58 (`Table/FieldP8P3k.fromElemEF`) and `eq_kernel` 137 (`Table/MultilinearP8P2k.eqKernelF`) are merged: drop them from "missing" for 54 and 48. With this batch, 153 is functional too. Remaining for 48: 152, 150, 158, 85, 161, 159, 160; for 54: 85; for 152: 85, 171, 172.

## Not done

* **Framework closure 158 (item 3)**: not started, for budget, after item 2 took the batch's main effort; I took item 4 before it because it was small. Plan, refined from batch 1: (1) a ghost-free functional `dot` contract, `HoldsT (DotSafeT.PreS) (fun regs m r' m' => Dot.Post (elemsAt m a0 n) (elemsAt m a2 n) regs m r' m')`, by `DotSafeT.dotSafe`'s proof with `preT_of_preS` (ten lines); (2) re-run `FrameworkT.total_raw` with it, cut at each `dot` call (the single run is already `1600000` heartbeats), each part's invariant carrying the stack array's `elemsAt` as Model lists (`[1, pc, gpow 0]`, `[gen, mi, mc, mem0, mem1]`, `[sep, bi, bc]`) and the dots' values so far; (3) post `frameworkRust ws mem mi bi bs pc mc bc = some fp ∧ EListAt m' ptr (fp.map limbs)`, `some` because the code checked `weights.len() ≥ 5`, `memory.len() ≥ 2`.
* **`stack_offsets` 174, `bus_layout` 150 (item 5)**: not started (budget).

## Where to look hardest

* `ClaimR`'s value equations are in terms of entry memory `m[m[m[f+24]+8] + 16j]`; check that `claim_at` reads them as `vs[j]` only under `j < vs.length` (from `ClaimR`'s first conjunct, which `mid` takes from the code's bounds check).
* `claims_of_stores`' apartness: a clone `q` with `next m ≤ q`, `q + 16n ≤ next M ≤ heapEnd`, and the result `Owned` (`a + 96 ≤ next m` or `top ≤ a`); `heapEnd < stackLimit ≤ top`.
* `PreF`'s values as a slice of the words at `V + 8`, `V + 16`: at the call site `V = sp + 0x1e0`, the `memory` vector.
* `stackPoint_spec_false`'s use of `BoolB1b3.stackPointB env rfl`: `hnext` is `rfl` at `Rv64mc.env`, as everywhere.

## Coordinator note (review R1)

`TryMapW.fin` uses 347590 heartbeats by `#count_heartbeats`; its limit is 520000 (fix 604809779). At 48's site, the point is read by `EBufW.take` and the memory slice by the vector's `VecAt`.

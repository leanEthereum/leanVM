# Defence: wave 8, track P5 (layout), batch 11

Worktree `/home/devops/leanEthereum/leanVM-t4`, branch `formal/rv64mc-partial-p5k`. Base `a9775fb94`. Head `02977320c`. Commits:

* `e7743c5a5` feat(formal): rv64mc flushes_keccak's functional parts up to the inner loop's branch
* `02977320c` feat(formal): rv64mc flushes_keccak (187) returns Model.flushesKeccakRust, at the image

Paths below are relative to `formal/rv64mc/`.

## Summary

| idx | function | proof | `Table` (in `Table/LayoutP8P5k`) | hypotheses |
| --- | --- | --- | --- | --- |
| 187 | `flushes_keccak` | `Proof/Layout/FlushesKeccakF.totalF` (parts in `FlushesKeccakVals`, `FlushesKeccakPushF`, `FlushesKeccakBcF`, `FlushesKeccakBodyF`, `FlushesKeccakStepF`) | `flushesKeccakF`, `flushesKeccakW` | env, clmul table, data: its table of four words, `bytecode`'s bound, isize::MAX / 24, / 40 |

Not done: 175 `tables` (see "Not done").

## Claims common to the batch

* Files: `git diff a9775fb94 --name-status` gives `A` for `Proof/Layout/FlushesKeccakVals.lean`, `FlushesKeccakPushF.lean`, `FlushesKeccakBcF.lean`, `FlushesKeccakBodyF.lean`, `FlushesKeccakStepF.lean`, `FlushesKeccakF.lean`, `Table/LayoutP8P5k.lean`, and `M` for `README.md` (the `Proof/` bullet, the `Table/` list) and `notes/status.md` (row 187). No existing Lean file changed; no statement, spec, `Core/` or `Tactic/` file touched.
* Forbidden tokens: a grep of the seven new files for `sorry`, `admit`, `axiom `, `native_decide`, `bv_decide`, `implemented_by`, `maxHeartbeats`, `maxRecDepth` finds nothing outside `#print axioms`. No line over 120 characters (Python `len`), no en- or em-dashes.
* Axioms: `#guard_msgs in #print axioms` pins `[propext, Classical.choice, Quot.sound]` on `FlushesKeccakF.totalF`, `LayoutP8P5k.flushesKeccakF` and `flushesKeccakW`.
* Evidence, from `formal/rv64mc` with `LEAN_SLOTS=16 LEAN_SLOT_NOSCOPE=1 LEAN_SLOT_MIN_FREE=24 LEAN_SLOT_DIR=/tmp/rv64mc-lean-slots`:
  * before `e7743c5a5`: `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Layout.FlushesKeccakVals Rv64mc.Proof.Layout.FlushesKeccakPushF Rv64mc.Proof.Layout.FlushesKeccakBcF Rv64mc.Proof.Layout.FlushesKeccakBodyF`: exit 0, `Build completed successfully (4921 jobs).`
  * before `02977320c`: `... lake build` of all six proof modules and `Rv64mc.Table.LayoutP8P5k`: exit 0, `Build completed successfully (5804 jobs).`; after the line-length fixes `lake build Rv64mc.Proof.Layout.FlushesKeccakF Rv64mc.Table.LayoutP8P5k`: exit 0, `Build completed successfully (5804 jobs).` (`FlushesKeccakBodyF` 12 s, `FlushesKeccakStepF` 3.1 s, `FlushesKeccakF` 12 s, `LayoutP8P5k` 1.4 s). No warning from these modules (the only warnings are the existing `Proof/Field/Reverse.lean` module-system notes). `lean-check.sh` peaks at most 4.8 GB.

## D1. The contract (`FlushesKeccakF`)

* **What.** `PostF := FlushesKeccakBaseT.PostT ∧ FlushesIn env m' (regs .x10) Model.flushesKeccakRust`; `SpecF := HoldsT … (FlushesSetT.PreT) PostF OutT AbortStop` (pre and out are the total contract's); `specW`, `ofF` as in batches 9 and 10.
* **Sites** (`python3 campaign/scripts/sites2.py flushesKeccak`): one, `Tables` 9, `x10 = sp + 0x20`, a frame object. `PreT` is unchanged from `FlushesKeccakBaseT.SpecT`, which `TablesT` already discharges in Lean.
* **Post users:** `tables` (175, not done): `FlushesIn` of the keccak table's `flushes`.

## D2. The Model's value at the loop heads (`FlushesKeccakVals`)

* `fl0 = stateStep {} 0 1`; `ops` the Model's operand list (`ops_get`: element `j` is `col(j + 2, 0)`); `flB = bytecode fl0 0 91 5 ops` (registers of the `bytecode` call: `x11 = 0x5b`, `x12 = 5`); `cellF j = keccakCellRust j (lanesOf j) (flagOf j) (missOf j)` with `(15, 10, some 14)` and `(40, 11, none)`; `flS 0 = flB`, `flS 1 = foldl (cellF 0) flB (range 13)`; `flC j k = foldl (cellF j) (flS j) (range k)`.
* `flC_succ`, `flS_one` (`flS 1 = flC 0 13`, by `rfl`), `fl_eq : flC 1 13 = Model.flushesKeccakRust` (unfold, `foldl_cons`, then `rfl`).
* `cellF_mem`: on pass 0, or pass 1 cell 0, a cell is `memory fl (addrF j k) (65 + 13 j + k) (limbs j k)`; `cellF_mi`: pass 1 cell `k ≠ 0` is `memoryIf fl (if k = 1 then 12 else 13) (prod 1 9 k) (78 + k) (limbs 1 k)`. `limbs j k = [limbA j k, limbB j k]` are the Model's two `layout_limb` values.
* Template registers (`Gen/Tmpl/Verifier/Layout/FlushesKeccak.lean`): the pass words stored at pc 397 to 417 (`[0, 15, x18 = 10, 1, 14]`, `[1, 40, x19 = 11, 0, unset]`, `x18`/`x19` set at pc 269 and 293 of pushes 8 and 9), the counter `x26 = side * 13 + 0x41`, `x21 = x26 + x9`, the flag `x22 = 12` at `k = 1` (pc 601) else 13, the seven address paths at labels 302 to 337 (`prod(1, D[k], 0)`, `prod(1, 6, k - 4)`, `prod(1, 7, 0)`, `prod(1, 8, k - 9)`, `prod(1, 9, 0)`; `prod(1, 9, k)` before `memory_if`), `KeccakCol` (`oM = [2, 3, 4, 5]`, ..., `outAll = 13`).

## D3. `self`'s value and the frame's data

* **What.** `SelfIn env top M fl := ∃ N, FlIn env N M self fl ∧ N ≤ NEXT M`; `.keep`, `.call` (a call from at most `self` writing at or above its stack pointer outside `self`), `.store`, `.step` (from the step's `FlushesFormT` and `FlushesIn`), `.get`. `FD M top`: `LanesAt (top - 1152) false`, `LanesAt (top - 736) true`, `PassAt` (the nine pass words); `FD.congr` keeps it by agreement on `[top - 1152, top - 232)`.
* **Why.** During the pushes the block below `NEXT` is written, so there the proof carries `FlIn` at `KInv`'s `N ≤ B` (`PMemF`); from `bytecode` on, `SelfIn` hides `N`. The tables are written by the two `keccak_cell_lanes` calls before the loops and read by every `layout_limb`.

## D4. The pushes and `bytecode` (`FlushesKeccakPushF`, `FlushesKeccakBcF`)

* `push_okF`: the `col`'s value (already in `ColAlT`'s total post) lowered to `[B + 288, NEXT)`, moved into `B + 24k` by `cp3` (`formIn_move`), earlier elements kept (`formIn_call`, `formIn_keep'`), `FlIn` kept (`N ≤ B`). Twelve parts `push0F`..`push11F` re-run `FlushesKeccakPushT`'s, the last ones carrying `x18 = 10`, `x19 = 11`, `x22 = 13` in `PContF`'s register predicate.
* `pResF` (`reserve` keeps `self`, `res_keep`); `bc_preF` (`BytecodeF.PreF`: `self` holding `fl0`, the twelve values in the block as `SliceV`, widened to `lo = 0`); `bc_postF` (`self` holding `flB`); `keccak_cell_lanes` by `KeccakCellLanesW.CellLanesF` through `HoldsT.exists_ghost` (`CLPre`, `CLPost`), `odd` recovered from `a1` (`cl_odd`, `cl_at`); `arr_okF` (`FD` after the pass words' stores); `pBCF` gives `OMemF 0`.

## D5. The body (`FlushesKeccakBodyF`, `FlushesKeccakStepF`)

* `IMemF j k`: `IMem`, the side word `j` at `top - 1208`, `SelfIn (flC j k)`, `FD`. `IRegsF`: `IRegs`, `x24 = lanesOf j`, `x18 = flagOf j`, `optW x19 x20 = missOf j`, `x19 ∈ {0, 1}`, `x26 = 13 j + 65`.
* `pB1F`, `pB2F`: `layout_limb` by `LayoutLimbF` (`LLPre`, `LLPost`); its tags are the tables' (`tag_of`), its value `limbA j k` / `limbB j k` from the cursor reads (`cur_eq`, `limb_valA`, `limb_valB`, `optW_lane`, `lanes_lt`); `cpv_okF` moves both values to `values` (`VMemF`).
* `pB3F`: the seven paths for each `j`; infeasible ones closed from the side word, the address from `addrA`..`addrE` (path A reads `D[k]` through `DataRef.Words.get`), the counter by `cnt_val`.
* `pMIF`, `pMF`: `prod_okF`, then `memory_if` / `memory` by `MemoryIfF` / `MemoryF` instantiated at `(flC j k, flag, address, counter, limbs j k)` (the part is generic in `j`, `k`, so no ghost is needed), the result rewritten to `flC j (k + 1)` (`mi_res`, `m_res`, `flC_succ`, `cellF_mi`, `cellF_mem`); `IMemF.flush` keeps the side word and `FD` (`flush_keep`: the step writes only `self` and spare slots below `NEXT`).

## D6. The loops and the return (`FlushesKeccakF`)

* `pOF`: per `j`, the pass words loaded into `IRegsF`, the side word and the flag stored. `innerF`, `outerF`: `Total.loop` as the total proof. `pTF`: `IMemF 0 13` gives `OMemF 1` (`flS 1 = flC 0 13`). `finF`, `fin_val`: `self` copied to `sret` (`flushesIn_move`), `fl_eq`. `totalF`: `state_step` by `StateStepF` at `{}` (`SSPre`, `ss_preF` from `Flushes::default()`'s zeros), `FlIn` from its post, kept by `alloc`.

## Pitfalls met

* `omega` hit "maximum recursion depth" in some contexts (`arr_okF`, `IMemF.call`) on goals like `top - 1248 ≤ x` from `top - 1152 ≤ x`; solved with a separate lemma (`self_out`) or `Nat.sub_le_sub_left`. A max-recursion error escapes `first`, so the closers in `pOF` use `rw` rather than `exact` on mismatching goals.
* Multi-line `exact` arguments after `all_goals try (` need the `exact` on its own line (column rule).

## Not done

* **175 `tables`.** Not started (budget). The coordinator's plan in `runW8p5i.md` applies; all six builders now have functional contracts (`flushesKeccakF` this batch). Still owed: a functional `from_elem` over `E`, `keccak_f`'s value through `memset`'s corrected contract, the `memcpy` wrapper 227, the padding lengths from `TABLE_WIDTHS`, and `TablesT`'s run (about 1680 lines) with values.

## Where to look hardest

1. `FlushesKeccakBodyF.pB3F`: each of the seven paths' address (`addrA`..`addrE`) against `keccakAddressRust`, and the closers of the infeasible paths.
2. `FlushesKeccakVals.cellF_mem`, `cellF_mi`: the count `65 + 13 j + k` and the flag against `keccakCellRust`.
3. `limb_valA`, `limb_valB` and `cur_eq`: the cursor offsets (`x25 = top - 1136 + 32k`, `x8 = top - 720 + 32k`) against the tables at `top - 1152` (odd = false) and `top - 736` (odd = true).
4. `pOF`: the second pass's `missing` value word `top - 232` is never stored; only its tag `0` is used (`optW 0 _ = none`).
5. `IMemF.flush`/`flush_keep`: the side word and `FD` kept across `memory`/`memory_if`, using `KInv.slot` for the spare slots.

## Coordinator note (review R1)

`from_elem::<E>` is not owed for `tables`: `Table/FieldP8P3k.fromElemEF` (P3k) gives `n` copies of `(c0, 0)`, the shape of `tables`' call to function 58. The no-abort 187 re-runs this batch's part invariants (`OMemF`, `IMemF`, `IRegsF`), since the post gives only the final value.

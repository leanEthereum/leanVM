# Defence: wave 8, track P5 (layout), batch 12

Worktree `/home/devops/leanEthereum/leanVM-t4`, branch `formal/rv64mc-partial-p5l`. Base `5e3cf1b66`. Head `48c2c3dbd`. One commit (the per-part commits were squashed into one, as the coordinator's new rule asks):

* `48c2c3dbd` feat(formal): rv64mc tables (175) returns Model.tablesRust, over its builders' robust contracts

Paths below are relative to `formal/rv64mc/`.

## Summary

| idx | function | proof | `Table` (in `Table/LayoutP8P5l`) | hypotheses |
| --- | --- | --- | --- | --- |
| 175 | `tables` | `Proof/Layout/TablesF.totalF`. Its parts are in `TablesVals`, `FlushesRobust`, `TablesLoopF`, `TablesTV`, `TablesMidF`, `TablesRoundsF`, `TablesCopyF`, `TablesTailF` and `TablesHeadF`. | `tablesF`, `tablesW` | env; clmul table; keccak tables; `flushes_keccak`'s four data words; **the four builders' robust contracts `FlushesRobust.SpecR` (188, 189, 190, 191), which are owed** |

**Finding (D0).** The builders' functional contracts cannot be carried through `tables`. `tables` writes into its block below `NEXT` after the builders return, and their posts do not rule out that their values live in that block. `tables` is therefore proved over a corrected second contract for each builder (`SpecR`), taken as a hypothesis.

Item 2 (`build_layout`): a plan only (see "Not done").

## Claims common to the batch

* **Files.** `git diff 5e3cf1b66 --name-status` shows:
  * `A` for the eleven new files above;
  * `M` for `README.md` (the `Proof/` bullet and the `Table/` list) and `notes/status.md` (row 175).
  * No existing Lean file changed. No statement, spec, `Core/` or `Tactic/` file was touched.
* **Forbidden tokens.** A grep of the new files for `sorry`, `admit`, `native_decide`, `bv_decide`, `implemented_by`, `maxHeartbeats`, `maxRecDepth`, `axiom ` and `trace_state` finds nothing outside `#print axioms`. No line is over 120 characters (Python `len`), and there are no en- or em-dashes.
* **Axioms.** `#guard_msgs in #print axioms` pins `[propext, Classical.choice, Quot.sound]` on `TablesT.totalF`, `LayoutP8P5l.tablesF` and `tablesW`.
* **No heartbeat raise.**
* **Evidence.** Commands run from `formal/rv64mc` with `LEAN_SLOTS=16 LEAN_SLOT_NOSCOPE=1 LEAN_SLOT_MIN_FREE=24 LEAN_SLOT_DIR=/tmp/rv64mc-lean-slots`:
  * `timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Layout.TablesF Rv64mc.Table.LayoutP8P5l`: exit 0, `Build completed successfully (6026 jobs).` Times: `TablesF` 7.1 s, `LayoutP8P5l` 1.4 s.
  * The parts were built before it with exit 0, each under 12 s: `TablesTailF` about 11 s, `TablesRoundsF` about 9 s, the others under 5 s.
  * No warning comes from these modules. The only warnings are the existing module-system notes in `Proof/Field/Reverse.lean` and `ESumBlockT.lean`.
  * `lean-check.sh` peaked at 4.3 GB.

## D0. The finding: `FlushesIn` is not carried across `tables`' copies

* **What.** `PairW.FlushesIn env m a fl` states each held `Vec<Form>` through `HeldIn`, which has regions `[lo, hi)` with `hi ≤ NEXT` and **no lower bound** on `lo`.
* **The order of writes in `tables`.**
  1. It allocates its 480-byte block `B` at label 57.
  2. It then calls `flushes_arith` (twice), `flushes_set`, `flushes_deref` and `flushes_jump`, whose `NEXT` at entry is at least `B + 480`.
  3. Only after all of them, at labels 165 to 184, it writes `B` by `memcpy` and the tag stores, which is below every builder's `NEXT`.
* **Why no lemma over `FlushesIn` can keep the values.**
  * A builder's post `FlushesIn env m' sret fl` could, as far as the contract says, be witnessed by regions that contain `B`'s bytes. The post's other half does not help:
    * `FFoot ≥ NEXT at entry` covers the `Vec<Form>` buffers and the `Form` term buffers, counted by `len`;
    * it does not cover the monomials' `Vec<usize>` buffers, which `TermIn` reads.
  * So no lemma can carry the five builders' values across those writes.
* **What the binary does.** It allocates every buffer fresh, so the property holds of the binary. The contracts are only too weak for this caller.
* **The correction.**
  * `FlushesRobust.FR env S N M a fl`:
    * the 48 bytes at `a`, copied to any `d` of any memory that agrees with `M` on `S` below `N`, hold `fl`;
    * it is kept and moved by agreement on `S` below `N` alone (`FR.keep`, `FR.move`);
    * it gives `FlushesIn` back (`FR.get`);
    * `FlIn` gives `FR` on `[0, N)` (`FR.ofFlIn`, used for `flushes_keccak`, whose value lies below the block).
  * `PostR`: the builder's value `FR` on `Above m` (`[NEXT at entry, ...)`) below `NEXT at exit`.
  * `SpecR := HoldsT Pre (PostF ∧ PostR) Out AbortStop`. It is the builder's functional contract with `PostR` added.
* **What is owed.** The four builders' `SpecR` (`flushes_arith` with `flA` read from `a1` and `a2`; `set`, `deref` and `jump` at their constants). Proving them needs the same robust form through `pair`, `state_step`, `bytecode`, `memory`, `memory_if`, `memory_cols` and `counted`. Each of them allocates its values fresh above its own `NEXT` at entry, so the property is true, but each F proof must carry a lower bound that it now drops.
* **Sites** (`python3 campaign/scripts/sites2.py tables`): one, `BuildLayout` 184, with `x10 = sp + 0x40`, a frame object. `PreT` is unchanged from `TablesBaseT.SpecT`, so the caller's existing discharge serves.

## D1. The contract (`TablesCopyF`)

* `PostF := PostT ∧ ∀ i < 6`, at `q + 80 i` with `q = vecPtr m' sret`:
  * `vecLen = (tablesRust.getD i default).padding.length`;
  * `EListAt (vecPtr …) (padding.map Model.limbs)`;
  * `FlushesIn env m' (q + 80 i + 24) flushes`.
* `PostT` already gives the length 6, the tag `i` at `+ 72` (which equals `tablesRust[i].opcode`, by `TablesVals.tab_eq` and `tab5_eq`) and freshness.
* `SpecF` and `specW` follow the pattern of the earlier `ofF` contracts.
* **Post users.** `build_layout` (45, class C). Its trusted `Bus.TableAt` needs the opcode, the padding as `EListAt` and liveness. The flushes feed its bus blocks.

## D2. The Model's values (`TablesVals`)

* `outW := keccakFRust (replicate 25 0)`.
* `padW j`: 92 pairs `(0, 0)` with lanes `40 + k` set for `k < j`. `padW_succ` gives one more lane.
* `padW_25 = keccakPaddingRust.map limbs`. It is proved by induction with `List.map_set`, `limbs_eNew` and `limbs_zero`, not by evaluating `keccakFRust`.
* `widthW = [13, 13, 7, 14, 14]` matches the `from_elem` lengths in the template (`x12` at the calls).
* `tab_eq` and `tab5_eq` state `tablesRust`'s six elements.
* `outW.length = 25` comes from `KeccakHashP.length_keccakFRust`. A `rfl` here hits the recursion limit.

## D3. The values carried (`TablesTV`)

* **`TV env B M T pad fl`.** The `Table` at `T` has:
  * its `Vec<E>` holding `pad` in a buffer below `NEXT`, off `[B, B + 480)`;
  * its `Flushes` at `T + 24` held as `FR` on some `S` that avoids the block below its bound `N ≤ NEXT`.
* **Lemmas.**
  * `TV.keep`: kept by agreement on the 72 bytes and below `NEXT` off the block, which is exactly what `G.agree`'s hypothesis gives.
  * `TV.move`: moved by nine copied words.
  * `TV.get`: gives the length, the list and `FlushesIn` at the end.
* **`GF` and `BTF`** are `G` and `BT` with a `TV` at the Model's value (`padOf`, `flOf`) for every `Table` built so far.

## D4. The parts

* **`TablesHeadF`.**
  * `zero_state`: `memset`'s `SetPost` bytes give the zero words.
  * `kf_state`: `keccak_f`'s functional post at the zero state.
  * `kept_cp`: every write from the header copy to the loop's head lies in `[top - 848, top - 400)` or above `NEXT`.
  * `head_valsF`: `KV` with no lane stored. It uses `from_elem`'s replicate, the header copy to `top - 920`, and `flushes_keccak`'s `FlushesIn` as `FlIn` at `NEXT` after it.
  * `state_copy`: the `memcpy` bytes, then the two stores past the state.
  * `ptr64_kept` and `kpost_of` are small helpers.
* **`TablesLoopF.loopF`.**
  * `LInvF` is `LInv` plus the state words, `KV (25 - k)` and `x10 = P + 1472`.
  * `kv_step` stores lane `25 - k` as element `40 + 25 - k`, using `EqKernelW.elist_set`.
  * The exit through `x11 = x10` after the stores is infeasible (`16 (26 - k) ≠ 832`).
* **`TablesMidF`.**
  * `tv_new`: the builder's `FR` at `d` is moved into `T + 24` by `chain6` (`chain6_words`). `from_elem`'s buffer is fresh, hence past the block.
  * `ccoreF`: a round's agreement, chained over the builder's frame, `from_elem`'s frame and `chain6_keep`.
  * `round_okF`, `round4_okF`, `al_okF`. At the allocation, the `KECCAK` table's `FlIn` bound `N0` and its buffer lie below `B`.
* **`TablesRoundsF`.**
  * `p55F` to `p145F` are the T parts again, with `BPostR` (`BPost ∧ PostR`, sealed) and `EPostV`.
  * `flA R3` reduces to `flOf 0` and to `flOf 1` by defeq at the concrete registers. Both were checked by the kernel when the round lemmas were applied.
* **`TablesCopyF`.**
  * `mstepF`: `mstep`, and the values kept or moved.
  * `fin_okF`: `fin_ok`, and `PostF`.
* **`TablesTailF`.** `p165F` and `p184F`.
* **`TablesF.totalF`.**
  * `rv_autoT` as in `total`, with:
    * `memset` by `MemsetSafeT.of_holds MemsetSpecO`;
    * `keccak_f` by `KeccakFSafeT.of_holds (spec (replicate 25 0))`.
  * The tactic left four goals:
    1. `keccak_f`'s state words, from `zero_state`;
    2. `memcpy`'s precondition, as in `total`;
    3. the exit to label 55 with no lane stored, which is infeasible: `vecLen = 92`, so `92 <<< 4 ≠ 640`;
    4. the loop, by `loopF`, entering the chain `p55F` to `p184F`.

## Callers and callees at the image (`tablesF`)

* `LayoutP8P5k.flushesKeccakF`;
* `FieldP8P3k.fromElemEF`;
* `RuntimeT.memset` and `RuntimeP8P1.memset` (both at `Idx.Memset`, 229);
* `HashT.keccakFT` and `HashP8P2b.keccakF`;
* `RuntimeT.memcpy`, `sliceIndexFail`, `alloc` and `panicNounwindFmt`;
* `hfa`, `hfs`, `hfd`, `hfj`: the `SpecR` hypotheses.

## Not done

1. **The four builders' `SpecR`** (see D0). Until they are proved, `tablesF` is class A only conditionally: its row lists them as remaining hypotheses.
2. **`build_layout` (45): plan.** The status row is C (`BuildLayout.spec`, `specR`). Its 19 call sites include `tables`, `count_columns` (A), `column_kappas` (A, functional `columnKappasF`), `keccak_shape` (A), `stack` (182, D), `Vec<BusBlock>::extend_trusted` (176, D), `vec_usize` and `vec_bus_block` (`from_elem`s), `clone` and the drops. The plan:
   * Take `tables` by `TablesT.SpecF`.
   * `Bus.TableAt` follows from `PostF`:
     * the opcode is the tag `i` (by `TabT`);
     * the padding is `EListAt`;
     * liveness comes from `VecT`.
   * The flushes feed the bus blocks. That needs functional contracts for `extend_trusted` (176) and `stack` (182), both class D, and `Model.busBlocksRust`'s fold over the six tables.
   * Writes below `NEXT` after `tables` returns would again need `FR`. `tables`' post could be strengthened to `FR` on `[NEXT at entry, ...)` once the builders give it.
   * Re-run `BuildLayoutT`'s 25 parts (5335 lines) with `ResultLayoutAt`'s values. This is several batches; begin with `stack` and `extend_trusted`.

## Where to look hardest

1. **D0's argument.** Does any existing lemma keep `FlushesIn` across writes below `NEXT` off the value's real footprint? I found none, because the monomial buffers are outside `FFoot`.
2. **`FR`'s definition and `FR.ofFlIn`.** Check that `FR` is not vacuous: `FR.get` takes `M2 = M` and `d = a`.
3. **`tv_new`.** The robust value is moved from `M3` at `d` to `chain6 …` at `T + 24`. The agreement on `Above M` below `NEXT M3` combines `chain6_keep` and `from_elem`'s frame.
4. **`head_valsF`.** The `KECCAK` table's pointer and length at `top - 920` are read through the header copy `cp`. The `FlIn` 48 bytes at `top - 896` are kept by `from_elem` (out `[top - 64, top - 40)`).
5. **`PostF`.** It should be the statement `build_layout` needs: the padding as limbs at `vecPtr`, and the flushes at `q + 80 i + 24`.

## Coordinator note (review R1)

The gap is real and no shortcut exists (the monomial buffers are allocated inside the callees; the T footprint omits them). Route for the builders: thread a lower bound `N ≤ lo` (a `FlushesIn` variant with all regions above `N`) through second F contracts of the seven callees, then the four builders at `N` = their entry `NEXT`, then one generic lemma to `SpecR` via `coordsIn_move` and the T post's `FFoot`. Row 175 is "A (conditional)" until then.

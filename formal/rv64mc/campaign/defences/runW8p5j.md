# Defence: wave 8, track P5 (layout), batch 10

Worktree `/home/devops/leanEthereum/leanVM-t4`, branch `formal/rv64mc-partial-p5j`. Base `1613ddd02`. Head `a56381c87`. Commits:

* `fb0f3335b` feat(formal): rv64mc flushes_deref (190) returns Model.flushesDerefRust, at the image
* `a56381c87` feat(formal): rv64mc flushes_arith (188) returns Model.flushesArithRust, at the image

Paths below are relative to `formal/rv64mc/`.

## Summary

| idx | function | proof | `Table` (in `Table/LayoutP8P5j`) | hypotheses |
| --- | --- | --- | --- | --- |
| 190 | `flushes_deref` | `Proof/Layout/FlushesDerefF.totalF` (parts in `FlushesDerefTailF`, shared lemmas in `FlushesDerefVals`) | `flushesDerefF`, `flushesDerefW` | env, clmul table, data: its two column arrays, `bytecode`'s bound, isize::MAX / 24, / 40 |
| 188 | `flushes_arith` | `Proof/Layout/FlushesArithF.totalF` (shared lemmas in `FlushesArithVals`) | `flushesArithF`, `flushesArithW` | env, clmul table, data: its four tables, the sum's two tables, `bytecode`'s bound, isize::MAX / 24, / 40 |

Not done: 187 `flushes_keccak` (see "Not done").

## Claims common to the batch

* Files: `git diff 1613ddd02 --name-status` gives `A` for `Proof/Layout/FlushesDerefVals.lean`, `FlushesDerefTailF.lean`, `FlushesDerefF.lean`, `FlushesArithVals.lean`, `FlushesArithF.lean` and `Table/LayoutP8P5j.lean`, and `M` for `README.md` (the `Proof/` bullet, the `Table/` list) and `notes/status.md` (rows 188, 190 new; rows 193, 195, 196, 197, 203, 204, 205, 207 say which callers now discharge their preconditions in Lean). No existing Lean file changed. No statement, spec or `Core/` file touched.
* Forbidden tokens: a grep of the six new files for `sorry`, `admit`, `axiom `, `native_decide`, `bv_decide`, `implemented_by`, `maxHeartbeats` finds nothing outside `#print axioms`. No line over 120 characters (Python `len`), no en- or em-dashes.
* Axioms: `#guard_msgs in #print axioms` pins `[propext, Classical.choice, Quot.sound]` on `FlushesDerefF.totalF`, `FlushesArithF.totalF` and the four `Table` theorems. No `maxHeartbeats` or `maxRecDepth` option.
* Evidence, from `formal/rv64mc` with `LEAN_SLOTS=16 LEAN_SLOT_NOSCOPE=1 LEAN_SLOT_MIN_FREE=24 LEAN_SLOT_DIR=/tmp/rv64mc-lean-slots`:
  * `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Layout.FlushesDerefVals Rv64mc.Proof.Layout.FlushesDerefTailF Rv64mc.Proof.Layout.FlushesDerefF Rv64mc.Table.LayoutP8P5j` before the commit: exit 0, `Build completed successfully (5672 jobs).` (`FlushesDerefVals` 3.0 s, `FlushesDerefTailF` 15 s, `FlushesDerefF` 16 s, `LayoutP8P5j` 1.4 s). No warning from these modules; the only warnings are the existing `Proof/Field/Reverse.lean` module-system notes.
  * `campaign/scripts/lean-check.sh Rv64mc/Proof/Layout/FlushesDerefF.lean`: 14 s, peak 4.9 GB.
  * At the head, `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Layout.FlushesDerefVals Rv64mc.Proof.Layout.FlushesDerefTailF Rv64mc.Proof.Layout.FlushesDerefF Rv64mc.Proof.Layout.FlushesArithVals Rv64mc.Proof.Layout.FlushesArithF Rv64mc.Table.LayoutP8P5j`: exit 0, `Build completed successfully (5680 jobs).` (`FlushesArithVals` 6.1 s, `FlushesArithF` 31 s), no warning from these modules. `lean-check.sh` on `FlushesArithF.lean`: 27 s, peak 5.1 GB; on `FlushesArithVals.lean`: 6.4 s, 4.2 GB. The same build preceded the second commit.

## D1. The contract (`FlushesDerefF`)

* **What.** `PostF := FlushesDerefBaseT.PostT ∧ FlushesIn env m' (regs .x10) Model.flushesDerefRust`; `SpecF := HoldsT … (FlushesDerefBaseT.PreT env) (PostF env) OutT AbortStop`; `specW` and `ofF` as in batch 9. The precondition is the total one (the builder takes no input value).
* **Model.** `FlushesDerefTailF.fl_eq : memoryCols fl3 (prodRust 1 4 0) 12 (d_c16_5ec0616d_words.map toNat) = Model.flushesDerefRust`, by `unfold Model.flushesDerefRust; rfl`, with
  * `fl0 = stateStep {} 0 1`, `ops = [col 2 0, col 3 0, col 4 0, col 5 0, col 6 0]`, `fl1 = bytecode fl0 0 13 3 ops`,
  * `fl2 = memoryCols fl1 (prod 1 2 0) 10 [7]`, `fl3 = memory fl2 (prod 7 3 0) 11 [s0, s1]`,
  * `s0 = formSumRust (fs1 ++ fs2)`, `fs1 = [col 8 0, prod 5 8 0, prod 6 8 0]`, `fs2 = [prod 5 0 2, prod 6 1 0]`, `s1 = formSumRust [col 9 0, prod 5 9 0, prod 6 9 0]`.
  * Each register was read from `Gen/Tmpl/Verifier/Layout/FlushesDeref.lean`: the first five builders (labels 9 to 40: `col(8, 0)` at `sp + 0x138`, `prod(5, 8, 0)`, `prod(6, 8, 0)`, `prod(5, 0, 2)`, `prod(6, 1, 0)`), the second three (labels 69 to 85: `col(9, 0)`, `prod(5, 9, 0)`, `prod(6, 9, 0)`), the five operand `col`s (labels 103 to 127: 2 to 6), `bytecode` (`x11 = 13`, `x12 = 3`), the three products (`(1, 2, 0)`, `(7, 3, 0)`, `(1, 4, 0)`), the counts 10, 11, 12 and the arrays `[7]`, `[8, 9]`.
  * `layout.rs:259-276` gives the same: `store = [sum(gated(V3[0]) ++ [prod(F_PC, PC, 2), prod(F_FP, FP, 0)]), sum(gated(V3[1]))]`, `operands = [col(O1), col(O2), col(O3), col(F_PC), col(F_FP)]`, `bytecode(PC, CNT_BC, OP_DEREF = 3, …)`, then `memory_cols(prod(FP, O1, 0), CNT_PTR, &[PTR])`, `memory(prod(PTR, O2, 0), CNT_TARGET, &store)`, `memory_cols(prod(FP, O3, 0), CNT_LOCAL, &V3)`.
* **Sites** (`python3 campaign/scripts/sites2.py flushesDeref`): one, `Tables` 127, `x10 = sp + 0x118`, a frame object, 8-aligned. `PreT` is unchanged from `FlushesDerefBaseT.SpecT`, which `TablesT` already discharges in Lean (`TablesT.lean` 47, `TablesT/Rounds.lean` 154).
* **Post users:** `tables` (175, class D, not done): `FlushesIn` of each builder's result.

## D2. The first sum: values through `memcpy` and the stores (`FlushesDerefF`)

* **What.** `totalF` runs the prologue and the five builders as `FlushesDerefT.total`, and takes each builder's value from its post (`FormIn (NEXT before) (NEXT after)`, widened to `lo = 0`), kept across the later builders by `FlushesDerefVals.fv_call`. `p41F` re-runs `FlushesDerefT.p41`: from `cp_mem`'s outputs (`kH`: the heap below `NEXT` kept; `rA`: the copied words; the iterator words) the three copied values move to `top - 408`, `top - 384`, `top - 360` (`mvA`, the brief's "lemma moving a `Form`'s value through `memcpy`'s post") and the two stored to `top - 312`, `top - 288` (`mvB`, `st2_rd`'s words). `tag1` reads the first iterator's tag (`st1`'s word, kept by `memcpy` since `CopyOut` is `[top - 408, top - 336)`, and by `st2`), `tag2` the second's.
* **Why.** `SumChainF.PreF` needs `ValC` (both arrays' values in `[lo2, hi2)`, `hi2 ≤ NEXT`, indices below `2^64`); its post sums `chainV fs1 fs2 m a1`, which `chain_eq` evaluates to `fs1 ++ fs2` from the two tags `1` (the binary's `x20`, set at label 38), the ranges `0..3` and `0..2` (`cp_mem`'s `s0`, `s1`; `st2_rd`'s `u0`, `u1` with `x19 = 2`).
* **Claims.** `sc_preF` gives `SumChainF.PreFS env fs1 fs2 0 (NEXT at p41's entry) R' Mf` from `FlushesDerefT.cp_sc`'s total precondition and the five moved values; `hi2 = NEXT at p41's entry ≤ NEXT Mf` (`cp_mem`). The indices are concrete (`colRust`, `prodRust` with indices below 10), closed by `simp` and `omega`.
* **Evidence.** The module compiles; `chain_eq` closes by `rfl` after rewriting the six words.

## D3. The second sum (`p65F`, `p86F`)

* **What.** `p65F` (pc 131 to 173): the chain sum by `SumChainF` (instantiated after the part's intros at `hi2`, so `rv_symT … using` names one local contract), then `col` and two `prod`s into `top - 432` to `top - 384`, the first sum's value (`SelfV.1` rewritten by `chain_eq`) kept by `fv_call`. `p86F` (pc 173 to 181): `<Form>::sum::<[Form; 3]>` by `SumArr3F` at `lo2 = 0`, `hi2 = NEXT at p86's entry`; `s3_preF` gives its `ArrV`.
* **Why the split.** `SumArr3F.SpecF` quantifies `hi2`, and the run names its callee contracts once at the start of a part; the array's three values have regions ending at `NEXT` after the last `prod`, which is only a fixed term at a part starting after it. pc 173 (label 86) is the instruction after the last `prod`'s return.
* **Claims.** At pc 181 the continuation gets `Sums` (as the total proof) and `SV top (NEXT M) M s0 s1` (both sums' values, buffers below `NEXT`).

## D4. The sums' values to `memory` (`FlushesDerefVals.SV`)

* **What.** `SV top n M s0 s1 := FormIn 0 n M (top - 480) s0 ∧ FormIn 0 n M (top - 456) s1`, `n = NEXT` at `Flushes::default()` (`ds` keeps `NEXT`). `keepH`: a call from the stack pointer keeps the headers `[top - 480, top - 432)` and the heap below `n` when its out set lies at or above `top - 432` or in `[n, top - 480)`. Instances: `sv_fl` (a `Flushes` step: `pout`, its out set `self` or a spare slot in `[NEXT m0, N)` by `FInv.slot`), `sv_b` (a builder into a slot at or above `top - 432` or a word at or above `n`), `sv_alloc`; `ds` and `cpb` by their own store lemmas (`p90F`, `p128F`).
* **Why.** `memory`'s `SliceV` at `top - 480` needs both values with buffers below the current `NEXT` (`mem_preF`, `formIn_mono`). The total proof's `Sums` carries only `FormT` and `Below`; the same agreement facts give the values.
* **Claims.** `n ≤ N ≤ NEXT` throughout (`FInv`'s bounds), so no step writes below `n`.

## D5. The tail (`FlushesDerefTailF`), as batch 9's `flushes_set`

* `p90F`: `Flushes::default()` holds `{}` (`ssPreF_ds`, `flushesIn_default` at `self + 16`, `self + 40`), `state_step` by `FlushesSetF.SSPreF`/`SSPostF`, `FlIn.of` at `N = NEXT` after it, kept across `alloc` (`keep_call`).
* `p103F`: `FlIn` kept by the five `col`s (`fl_call`: the block word at or above `N`, the frame slots at or above `top - 264`); the operands' values (`fv_call`); `SV` (`sv_b`).
* `p128F`: `cpb_vals` (as `FlushesBuildF.cpb_vals` over this frame: header `(5, B, 5)` at `top - 216`, the region `[lo, NEXT)` with `B + 120 ≤ lo`), `bytecode` by `BytecodeF`, `prod`, `fl_keepP`.
* `p167F`, `p193F`: `memory_cols` by `MemoryColsF` and `MemoryColsFootT` (`FlushesBuildF.mc_specF`, `mc_preF` with `FlushesDerefBaseT.mc_pre`), the columns in the static data (`hck8`, `hck16`); `p181F`: `memory` by `MemoryF` and `MemoryFootT` (`MPreF`, `MPostF`, `mem_preF`); `p193F` moves the result to `sret` (`fin_flushes` over `FlushesDerefBaseT.cpo`).
* **New hypotheses `hck8`, `hck16`** (`heapEnd ≤ D ∧ D + 8 · len ≤ nextAddr`): as batch 9's `hck`, `ColsKept`'s third disjunct; at the image `by rw [hend, ← hnext]; decide`, so the `Table` theorem keeps no new hypothesis.

## D6. 188 `flushes_arith` (`FlushesArithF`, `FlushesArithVals`)

* **Contract.** `PostF := FlushesArithPartsT.PostT ∧ FlushesIn env m' (regs .x10) (Model.flushesArithRust (regs .x11).toNat (regs .x12 != 0#64))`, pre `FlushesArithPartsT.PreT` (unchanged). The flag is a word; the binary branches on `x9 = 0` (`x9 := x12` in the prologue, `Lcond eq x9 0`), so "`multiply`" is `x12 ≠ 0`. `cols2F`'s two branch goals carry `hc : R .x9 = 0#64` and `hc : ¬R .x9 = 0#64`, turned into `(regs .x12 != 0#64) = false` / `= true` with `h9 : R .x9 = regs .x12`.
* **Model.** `FlushesArithVals.fl_eqS opc : memory (fl3 opc) (prod 1 4 0) 11 resS = flushesArithRust opc true` and `fl_eqA` (`false`), by unfolding and `rfl` after `z = 0`, with `fl1 opc = bytecode fl0 0 12 opc ops`, `ops = [col 2 0, col 3 0, col 4 0, constant z, constant z]`, `fl2`/`fl3` the two `memory_cols` (`prod(1, 2, 0)`, count 9, `[5, 6]`; `prod(1, 3, 0)`, count 10, `[7, 8]`), `resS` the two `SumMapF.mapF` sums over `TOWER_LANES` (whose `T0`, `T1` are the same words `[5, 6]`, `[7, 8]`), `resA = [add(col 5 0, col 7 0), add(col 6 0, col 8 0)]`. Registers from `Gen/Tmpl/Verifier/Layout/FlushesArith.lean`: `bytecode`'s `x11 = 12`, `x12 = x18 = opcode`; the table addresses `x12 = x11 + 0x30` (two triples) and `+ 0x48` (three). `layout.rs:230-247` agrees: `memory(prod(FP, O_C, 0), CNT_C, result)`, `CNT_C = 11`.
* **Proof.** `FlushesArithT`'s parts re-run, each keeping `Base`, plus:
  * the `Flushes`' value as `FlIn` at `N = NEXT` after `state_step` (to `bytecode`, `bcF` through `cpB_vals`) and after the second `memory_cols` (to `memory`, `fin_okF`); `fl_out` keeps it across any call from `top - 384` whose writes lie at or above `self`'s end (`top - 328`) or in `[N, top - 384)`; `add_out` gives that for `add` (its buffer fresh since `lo ≥ N` by `Fresh40`); between the two `memory_cols`, `FlushesIn` across `prod` by `fl_keepB`;
  * the five operands into the block: `cpB_vals` reads the copied words from the memories the template loads them from (`M` before the constants, `m1`, `m2`), the regions kept by the two `constant`s' frames (`kM`, `k1`);
  * the multiplying branch: each sum by `SumMapF` (sealed `SMPre`/`SMPost`), its slice by `lane_sv` from the table's `DataRef.InData` (`ws[3n]? = some (ofNat lane[n].1)` etc., checked by `rfl`), its value moved to `top - 160` / `top - 136` by `shf_mv`; the first kept across the second sum (`fv_call`) and its stores (`keep_shf`);
  * the adding branch: each `col` by `ColAF` (`LayoutLimbF.colAF_of` of `colAl` and `colSelfF`), `add` by `FormAddG` at `lo = NEXT` at the part's entry (`exA`, as batch 9's `exJ` over this frame: `self` at `top - 64` kept across the second `col`, `other` at `top - 304`), its value moved by `sha_mv`; the first half's value kept across the second half (`colv_keep`, `addv_keep`, `keep_sha`);
  * the join: `cpv_mv` moves both values to `top - 304`, `top - 280`; `prod_keep` across `prod`; `mem_preF` gives `memory`'s `SliceV`; `fin_flushes` moves the result through `cpS`.
* **Why the splits.** `rv_symT … using` names one contract per callee per part; the two `memory_cols` (different `fl`, `addr`, count, columns) and the two sums (different lanes) are split at the instruction after the first call (labels 96 and 132, pc 192 and 264). The add parts were already split (`addA`, `addB`).
* **New hypotheses `hck0`, `hck1`** (the two column tables between the heap's end and `NEXT`'s word): as in D5, discharged at the image by `decide`.
* **Sites** (`python3 campaign/scripts/sites2.py flushesArith`): two, `Tables` 64 (`x11 = 0`, `x12 = 0`: `flushesArithRust 0 false`) and 87 (`x11 = 1`, `x12 = 1`: `flushesArithRust 1 true`), matching `tablesRust`'s first two tables; `x10 = sp + 0x118`. `PreT` unchanged, discharged by `TablesT`.
* **Post users:** `tables`.
* **A pitfall met.** `omega` hit "maximum recursion depth" when a fact's atom was a register file term (`(R .x10).toNat` with `R` an `updReg (rf …)` chain): `tout rfl` without `(d := …)` leaves `d := R .x10` unreduced. Every `tout` whose slot is a frame address names `d`; for the block address `r2 .x10` the proof passes `(by rfl)` so that `hx` fixes the register file first. Value bookkeeping that needs many `omega` calls sits in small lemmas outside the executor's context (`prod_keep`, `sum_step`, `add_step`).

## Not done

* **187 `flushes_keccak`.** Not started (time and context budget). Its total proof (`FlushesKeccakT` and six parts, about 2300 lines) has two nested loops by `Total.loop` (13 cells, 2 passes) whose bodies call `layout_limb` twice, `prod`, then `memory_if` or `memory`; the twelve `col` pushes into a reserved `Vec<Form>`; `bytecode` over it; two `keccak_cell_lanes` tables in the frame. A functional version needs: a loop invariant `FlushesIn self (foldl (keccakCellRust side lanes flag missing) f (range k))` over `KInv`'s bound (carried like `FlIn` across the body's builders), `layout_limb`'s and `memory_if`'s functional contracts (`LayoutLimbF`, `MemoryIfF`) instantiated per call (the parts call each at one instantiation, but the instantiation depends on the loop index, so the ghost must be chosen by the state or the body split per branch as `pB3` already is), `keccak_cell_lanes`' value (`KeccakCellLanesW`) for the lane cursors, and the twelve pushes' values (`SpecExtendFormF`-style `AccV`).

## Where to look hardest

1. `FlushesDerefF.p41F` and `mvA`: the three values moved through `memcpy`'s post use only `cp_mem`'s `kH` (heap below `NEXT` kept) and `rA` (copied words); check the 240-byte offset and the `% 8` side conditions.
2. `FlushesDerefF.chain_eq` and `tag1`: the tags are `x20 = 1` (label 38) and the ranges come from `st1`/`st2`; `tag1` relies on `CopyOut` being `[top - 408, top - 336)`.
3. `FlushesDerefVals.keepH` and `sv_fl`: the out set's second case must lie below `top - 480` as well as at or above `n`.
4. `p86F`'s split: `hi2 = NEXT at pc 173`, the three values' regions ending there.
5. `fl_eq`: the binary's registers against `DerefCol` (`fPc = 5`, `fFp = 6`, `v3 = [8, 9]`, `ptr = 7`).
6. `FlushesArithF.PostF`'s `regs .x12 != 0#64`: the Model's `multiply` as the flag word's being nonzero, from the binary's `beq x9, 0` (the tables pass `0` and `1`).
7. `FlushesArithVals.fl_out`'s side condition and `add_out`: `add`'s buffer write lies at or above `N` because `self`'s block is fresh since `NEXT` at the add part's entry, and that entry is after the second `memory_cols`.
8. `cpB_vals`: the three source memories of the copied words (`M`, `m1`, `m2`), as the executor's store chain reads them.

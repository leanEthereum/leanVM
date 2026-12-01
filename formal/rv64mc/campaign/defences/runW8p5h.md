# Defence: wave 8, track P5 (layout), batch 8

Worktree `/home/devops/leanEthereum/leanVM-t4`, branch `formal/rv64mc-partial-p5h`. Base `baa15a86a`. Head `fdbddedcc`. Commits:

* `68971d9cd` feat(formal): rv64mc Flushes::memory_if (210) returns Model.FlushesRust.memoryIf, at the image
* `fdbddedcc` feat(formal): rv64mc Flushes::bytecode (195) returns Model.FlushesRust.bytecode, at the image

Paths below are relative to `formal/rv64mc/`.

## Summary

| idx | function | proof | `Table` (in `Table/LayoutP8P5h`) | hypotheses |
| --- | --- | --- | --- | --- |
| 210 | `Flushes::memory_if` | `Proof/Layout/MemoryIfF.totalF` | `memoryIfF`, `memoryIfW` | env, clmul table, data: isize::MAX / 24, / 40 |
| 195 | `Flushes::bytecode` | `Proof/Layout/BytecodeF.totalF` | `bytecodeF`, `bytecodeW` | env, clmul table, data: its bound, isize::MAX / 24, / 40 |

Not done: the flush builders 189, 191, 190, 188, 187 (list item 2). See "Not done".

## Claims common to the batch

* Files: `git diff baa15a86a --name-status` gives `A` for `Proof/Layout/MemoryIfF.lean`, `Proof/Layout/BytecodeF.lean` and `Table/LayoutP8P5h.lean`, and `M` for `README.md` (the `Proof/` bullet and the `Table/` list) and `notes/status.md`. No existing Lean file changed. No statement, spec or `Core/` file was touched.
* Ledger: rows 210 and 195 are now class A. Row 198 now reads "discharged in Lean at `memory`, `memory_if` and `bytecode`". Row 202 now reads "`concat` and `bytecode` discharge `SrcIn` in Lean".
* Forbidden tokens: a grep of the three new files for `sorry`, `admit`, `axiom `, `native_decide`, `bv_decide`, `implemented_by` and `maxHeartbeats` finds nothing outside `#print axioms`. No line is over 120 characters (Python `len`). There are no en- or em-dashes.
* Axioms: `#guard_msgs in #print axioms` pins `[propext, Classical.choice, Quot.sound]` on both `totalF`s and on all four `Table` theorems.
* Evidence. Each command was run from `formal/rv64mc` with `LEAN_SLOTS=16 LEAN_SLOT_NOSCOPE=1 LEAN_SLOT_MIN_FREE=24`:
  * `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Layout.MemoryIfF Rv64mc.Table.LayoutP8P5h` exited 0 with `Build completed successfully (5586 jobs).` This was before `68971d9cd`.
  * `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Layout.BytecodeF Rv64mc.Table.LayoutP8P5h` exited 0 with `Build completed successfully (5608 jobs).` This was before `fdbddedcc`. Neither build printed a warning from the new modules. The only warnings were the existing `Proof/Field/Reverse.lean` ones.
  * `lean-check.sh`: `MemoryIfF` took 8.8 s and peaked at 4.1 GB. `BytecodeF` took 10.8 s and peaked at 4.4 GB.

## D1. 210 `Flushes::memory_if` (`MemoryIfF`)

* **Contract.**
  * `PreF fl flag addr c vals := MemoryIfT.PreT ∧ FlushesIn m a0 fl ∧ a1.toNat = flag ∧ FormIn 0 (NEXT m) m a2 addr ∧ a3.toNat = c ∧ SliceV m a4 2 vals`.
  * `PostF fl addr vals := StateDerivedT.PostT ∧ FlushesIn m' a0 (memoryIf fl a1.toNat addr a3.toNat vals)`.
* **Model.** `memoryIf f flag address count values = counted f [constantRust gen, address] (addRust (addRust (colRust count 0) (prodRust flag count 1)) (prodRust flag count 0)) count values`. This is `layout.rs:185-188`.
  * The template computes `col(a3, 0)` at `sp + 0x18` and `prod(a1, a3, 1)` at `sp + 0x30`.
  * The first `add` puts their sum at `sp`. Its `other` is `prod`'s pointer and length, loaded from `sp + 0x38` and `sp + 0x40`.
  * Then it computes `prod(a1, a3, 0)` at `sp + 0x30`. The second `add` puts the sum of `sp` and that `prod` at `sp + 0x18`.
  * Then it computes `constant(2, 0)` at `sp + 0x30` and copies `address` to `sp + 0x48`.
  * Finally it calls `counted(self, sp + 0x30, sp + 0x18, a3, a4)` with length 2.
* **Why the ghosts `flag` and `c`.** `counted`'s contract has to be named before `rv_autoT`, and its counter `counter flag c` depends on the entry registers. This follows `MemoryF`'s ghost `c`. The post is stated at `a1.toNat` and `a3.toNat`. At the counted goal, `subst` replaces the ghosts with those registers. The executor's value is `colRust (regs .x13).toNat (0#64).toNat` and similar, which is definitionally equal to the counter.
* **Proof.** `MemoryIfT.total`'s run with these callee contracts:
  * `col` and `prod` with their `self` values: `LayoutLimbF.ColAF` and `ProdAF`, built from `colAF_of` and `prodAF_of` in the Table.
  * Both `add`s by `FormAddG.SpecG` at `lo = NEXT at entry`, named once, as in `SumArr3F`.
  * `counted` by `CountedF`, sealed as `MemoryF.KPreF` and `KPostF`.
* **Supporting lemmas.**
  * `selfV_thru`: a `self` value whose header is on the stack is kept by a call that writes neither its header nor anything below `NEXT`. It also returns the header's pointer and capacity.
  * `ex_of`: `add`'s `Extra` holds when `self` is a `SelfV` in `[lo, NEXT)` whose block ends by `lo2`, and `other` is a `FormIn [lo2, hi2)` below `NEXT` and below `self`'s header.
  * `ex1`: in the first `add`, `self` is `col`'s value kept across `prod`, and its block is in `[NEXT m, NEXT m1)` by `MemoryIfT.blk_of`. `other` is `prod`'s value in `[NEXT m1, NEXT m2)`.
  * `ex2`: in the second `add`, `self` is the first sum (`hide_iff.1 hret3_17`) kept across the second `prod`. Its block is the old `self`'s, or was allocated by the first `add`, so it is below `NEXT m3` (`MemoryIfT.add_res`). `other` is in `[NEXT m3, NEXT m4)`.
  * `kc`: the second sum, kept by `constant` and the copy, is the counter.
  * `kpre`: proves `FlushesIn`, the prefix (the `constant` and the copy of `address` via `chain`) and the values. It is modelled on `MemoryF.vals_pre`.
* **Sites** (`python3 campaign/scripts/sites2.py memoryIf`): there is one, `FlushesKeccak` 251, a class D caller that is not done. Each `Pre` conjunct is discharged there as follows:
  * `FlushesIn`: from the frame's `Flushes` value.
  * `flag` and `c`: the ghosts are the registers, so the equalities hold by `rfl`.
  * `address`: `x12 = sp + 0x448`, a frame `Form` built by `prod`. Its buffer is below `NEXT`.
  * `values`: a two-`Form` frame array of builder `Form`s.
  * The pattern-(a) apartness is all internal. Each `add`'s `other` lies above `self`'s block, and `self`'s header is on the stack.
* **Post users**: `flushes_keccak`, which is not done.

## D2. 195 `Flushes::bytecode` (`BytecodeF`)

* **Contract.**
  * `PreF fl ops := BytecodeT.PreT ∧ FlushesIn m a0 fl ∧ SliceV m (m[a3 + 8]) (m[a3 + 16]) ops`: the operands' pointer and length, every buffer below `NEXT`.
  * `PostF fl ops := BytecodeT.PostT ∧ FlushesIn m' a0 (bytecode fl 0 a1.toNat a2.toNat ops)`.
* **Why `pc = 0`.** The binary takes `(self, count, opcode, operands)` and builds `col(0, 0)`, so the compiler inlined `pc`. Every Model caller passes `pc`, which is `def pc : ℕ := 0` in each `*Col` namespace (`Model/Layout.lean:468, 485, 497, 516, 536`). `bytecode_eq` turns `bytecode fl 0 c.toNat g.toNat ops` into `counted fl [constantRust sepBytecodeRust, colRust 0 0] (colRust c.toNat 1) c.toNat (sfx g ops)` using `BitVec.ofNat_toNat`.
* **Why no ghosts.** `counted` and `spec_extend` are named inside the segments (`at68F`, `at52F`), where `regs` is fixed, so their values can mention `regs .x11` and `regs .x12` directly.
* **Why both `PostT` and `FlushesIn`.** The post keeps `BytecodeT.PostT`, which includes `PairFootT.Grows`, so that the total campaign's users still get it. `counted` is taken by `CountedF.SpecF` and `CountedFootT.SpecF` together, through `HoldsT.and_both` (`kspec`, `KPre2`, `KPost2`).
* **The two `spec_extend`s in one segment (`SEPreS`, `SEPostS`, `se_specS`).** The executor names one contract per callee. The source list is `if vecLen m (regs .x10) = 0 then f1 else f2`.
  * The first call has the vector empty, so the source is `[constant(gpow(opcode))]`.
  * The second call has the vector one long, so the source is `ops`.
  * `se_specS` is `SpecExtendFormF.SpecF` at that state-dependent ghost. The proof is one line, because `HoldsT` quantifies over the entry state.
* **Proof.** `BytecodeT`'s segments with values:
  * `ops_at`: the operands keep their `SliceV` from the entry to the state after `constant(g^opcode)`. The proof uses `CountedF.sliceV_mono` over a `SliceFT` at the entry, built as in `BytecodeT.blk`.
  * The block: `CountedF.sliceV_one` applied to `constant`'s `FormIn` of `constantRust (gpowRust (regs .x12))`.
  * `at52F`: for each call, the precondition is `BytecodeT.se_pre` (via `sePre_elim`) together with `ConcatFormF.srcEx_of`. The vector's values are `AccV`, starting from `[]` after `hdr_ok`.
  * `accV_stepT`: `ConcatFormF.accV_step` for a call whose frame starts at any stack pointer. `spec_extend` is called from `top - 160` here, and from `top - 96` in `concat`.
  * `at68F`: the counted goal is `KPre2`. `BytecodeT.cnt_pre` gives `CountedT.PreT`. `kvals` gives `FlushesIn` (kept from the entry) and `ArgsV`:
    * the prefix is `constant(4, 0)` at `top - 160` and `col(0, 0)` at `top - 136`, each kept through the later calls by `fkeep`;
    * the counter is `col(count, 1)` at `top - 112`;
    * the suffix is the vector's `AccV` kept below `NEXT` and widened to `FormIn 0 NEXT`.
  * The return: `kPost2_flushes` gives the value, and the last drop keeps it (`flushesIn_keep`).
* **Sites** (`python3 campaign/scripts/sites2.py bytecode`): `FlushesArith` 81, `FlushesDeref` 160, `FlushesJump` 137, `FlushesKeccak` 185 and `FlushesSet` 77. All are class D and not done.
  * At each site `x10` is the frame's `Flushes`, so `FlushesIn` comes from the builder's state.
  * `x13` is a `Vec<Form>` header in the frame over a fresh block of five `Form`s (for example `FlushesSetT`'s `cpb`). Those `Form`s were built by `col` and `constant`, so they are `FormIn 0 NEXT` and give the `SliceV`.
* **Post users**: those five builders.

## Not done

* **189 `flushes_set` and the other builders (191, 190, 188, 187).** Not started, for lack of time. Each one needs values through its whole `FlushesSetT`-style run:
  * `FlushesIn` of `Flushes::default()`;
  * `state_step` by `StateStepF` together with `StateStepFootT` (as with `kspec`);
  * the five operand `Form`s' values kept across each `pstep` and moved into the block by `cpb`;
  * `bytecode` by `BytecodeF`, `prod`'s value, and `memory_cols` by `MemoryColsF` (with `WordsAt` from the static array's `DataRef.InData`, and `ColsKept` in its static case);
  * a `FlushesIn` move to `sret`, whose `HeldIn`'s `BufOff` reads the copied header.
  * `FlushesBuildT.FInv` would have to carry the `FlushesIn` value.

## Where to look hardest

1. `BytecodeF.SEPreS` and `SEPostS`: the source is chosen by `vecLen` at the call. The first call's vector is empty by `hdr_ok` (`hA0.2.1`), and the second's has length `0 + 1` (`hA1.2.1`).
2. `BytecodeF.bytecode_eq` and the claim that the binary's `bytecode` is the Model's at `pc = 0`.
3. `MemoryIfF.ex2`: `self`'s block bound below `NEXT m3`, through `add_res` and `selfV_thru`'s header equalities.
4. `MemoryIfF.totalF`'s counted goal: `subst` of the ghosts, and the definitional equality of the executor's `colRust (regs .x13).toNat (0#64).toNat` (and the `prod`s) with `counter flag c`.
5. `BytecodeF.kvals`'s suffix: `AccV`'s elements kept by `kM` below `NEXT M`. Their headers lie inside the buffer, below `ptr + 24 c ≤ NEXT M`.

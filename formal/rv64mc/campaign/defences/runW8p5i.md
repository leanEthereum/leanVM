# Defence: wave 8, track P5 (layout), batch 9

Worktree `/home/devops/leanEthereum/leanVM-t4`, branch `formal/rv64mc-partial-p5i`. Base `740915983`. Head `552f10273`. Commits:

* `7052743f6` feat(formal): rv64mc flushes_set (189) returns Model.flushesSetRust, at the image
* `6291e6cf2` refactor(formal): rv64mc the flush builders' shared functional lemmas in FlushesBuildF
* `552f10273` feat(formal): rv64mc flushes_jump (191) returns Model.flushesJumpRust, at the image

Paths below are relative to `formal/rv64mc/`.

## Summary

| idx | function | proof | `Table` (in `Table/LayoutP8P5i`) | hypotheses |
| --- | --- | --- | --- | --- |
| 189 | `flushes_set` | `Proof/Layout/FlushesSetF.totalF` | `flushesSetF`, `flushesSetW` | env, clmul table, data: its two columns, `bytecode`'s bound, isize::MAX / 24, / 40 |
| 191 | `flushes_jump` | `Proof/Layout/FlushesJumpF.totalF` (second half `FlushesJumpTailF`) | `flushesJumpF`, `flushesJumpW` | env, clmul table, data: its three columns, `bytecode`'s bound, isize::MAX / 24, / 40 |

New shared modules: `Proof/Layout/FlushesInBuild` (a builder's `Flushes` value, template-free) and `Proof/Layout/FlushesBuildF` (lemmas over `flushes_set`'s 176-byte frame, which `flushes_jump`'s second half shares).

Not done: 190 `flushes_deref`, 188 `flushes_arith`, 187 `flushes_keccak` (see "Not done"); the plan for 175 `tables` is below.

## Claims common to the batch

* Files: `git diff 740915983 --name-status` gives `A` for `Proof/Layout/FlushesInBuild.lean`, `FlushesBuildF.lean`, `FlushesSetF.lean`, `FlushesJumpTailF.lean`, `FlushesJumpF.lean` and `Table/LayoutP8P5i.lean`, and `M` for `README.md` (the `Proof/` bullet, the `Table/` list) and `notes/status.md` (rows 189, 191 new; 194, 195, 196, 205 say which callers now discharge in Lean). No existing Lean file changed. No statement, spec or `Core/` file touched.
* Forbidden tokens: a grep of the six new files for `sorry`, `admit`, `axiom `, `native_decide`, `bv_decide`, `implemented_by`, `maxHeartbeats` finds nothing outside `#print axioms`. No line over 120 characters (Python `len`), no en- or em-dashes.
* Axioms: `#guard_msgs in #print axioms` pins `[propext, Classical.choice, Quot.sound]` on both `totalF`s and on the four `Table` theorems.
* Evidence, each from `formal/rv64mc` with `LEAN_SLOTS=16 LEAN_SLOT_NOSCOPE=1 LEAN_SLOT_MIN_FREE=24 LEAN_SLOT_DIR=/tmp/rv64mc-lean-slots`:
  * `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Layout.FlushesInBuild Rv64mc.Proof.Layout.FlushesBuildF Rv64mc.Proof.Layout.FlushesSetF Rv64mc.Proof.Layout.FlushesJumpTailF Rv64mc.Proof.Layout.FlushesJumpF Rv64mc.Table.LayoutP8P5i` at the head: exit 0, `Build completed successfully (5638 jobs).` The only warnings are the existing `Proof/Field/Reverse.lean` module-system notes. Each commit was preceded by the same build of its modules, exit 0 (5626, 5628, 5638 jobs).
  * `lean-check.sh` per file: `FlushesInBuild` 2.5 s, `FlushesBuildF` 3.6 s, `FlushesSetF` 14 s, `FlushesJumpTailF` 11 s, `FlushesJumpF` 15 s; peaks at most 4.9 GB.

## D1. `FlushesInBuild`: a builder's `Flushes` value

* **What.** `FlIn env N M a fl := ∃ M0, FlushesIn env M0 a fl ∧ VecT (M0, a) ∧ VecT (M0, a + 24) ∧ NEXT M0 = N ∧ M agrees with M0 below N and on a's 48 bytes`. `FlIn.of` (from `FlushesIn` and the two `VecT`s at `N = NEXT`), `FlIn.keep` (memory below `N` and the 48 bytes kept), `FlIn.get` (wherever `N ≤ NEXT`, by `StateDerivedF.flushesIn_keep`). Also `flushesIn_default` (lengths `0` hold `{}`), `flushesIn_move` (the 48 bytes copied to `d`, memory below `NEXT` kept; `BufOff` read through the copied header, `bufOff_move`), `keep_call`, `formIn_keep'`, `formIn_call`.
* **Why.** Between `state_step` and `bytecode` the builder allocates the block and stores into it (`col` into `B`, the copies `cpb`). `FlushesIn` only bounds its regions by `NEXT`, which after `alloc` covers the block; `FlIn` remembers the `NEXT` at which it held, so the block's writes (all at or above that `N`, since `FInv`'s `N ≤ B`) are outside the kept range.
* **Claims.** `FlIn.get` needs exactly `N ≤ NEXT M`; nothing else about `M0` leaks.
* **Evidence.** The module compiles with no hypothesis beyond its arguments.

## D2. 189 `flushes_set` (`FlushesSetF`)

* **Contract.** `SpecF := HoldsT … (FlushesSetT.PreT) PostF OutT AbortStop`, `PostF := PostT ∧ FlushesIn env m' (regs .x10) Model.flushesSetRust`. The precondition is the total one: the builder takes no input value.
* **Model.** `fl_eq : memoryCols (bytecode (stateStep {} 0 1) 0 6 2 ops) (prodRust 1 2 0) 5 [3, 4] = Model.flushesSetRust`, `ops = [col 2 0, col 3 0, col 4 0, constant z, constant z]`, `z = ofLimbsW (0, 0)` (rewritten to `0` by `MemoryColsF.ofLimbsW_zero`), then `rfl`. The registers at each call were read from `Gen/Tmpl/Verifier/Layout/FlushesSet.lean` (`col`: `x11` 2, 3, 4; `bytecode`: `x11 = 6`, `x12 = 2`; `prod`: 1, 2, 0; `memory_cols`: `x12 = 5`, `x14 = 2`, `x13` the static array `[3, 4]`).
* **Proof.** `FlushesSetT`'s parts (`p84F`, `p44F`, `p19F`, `totalF`) re-run with:
  * `state_step` by `StateStepF` and `StateStepFootT` together (`SSPreF`, `SSPostF`, `HoldsT.and_both`); its `FlushesIn {}` from the prologue's zeros (`ent_flushes`).
  * `FlIn` from `state_step`'s post at `N = NEXT m1`, matching `FlushesSetT.fstep`'s new `FInv` bound; kept across `alloc` (`keep_call`) and the five builders (`fl_call`: `B` at or above `N` and below `NEXT`, or a frame slot at or above `top - 120`).
  * The five operands' values from the builders' posts (`FormIn (NEXT before) (NEXT after)`), widened to `lo = NEXT at p19's entry = B + 120` (`formIn_lo`), kept across the later builders (`fv_call`), then copied into the block (`cpb_vals`: `formIn_move` with the copy's words `cpbA`..`cpbD`, `hw3`; the region `[lo, NEXT)` lies above the block's `[B + 24, B + 120)` and below the frame, so `cpb_keep` keeps it), giving `bytecode`'s `SliceV` at the header `(5, B, 5)` (`cpbH`).
  * `bytecode` by `BytecodeF` (its `PostT` gives `fstep`'s `Grows`); `prod`'s value from its post; `self` kept across `prod` (`fl_keepP`).
  * `memory_cols` by `MemoryColsF` and `MemoryColsFootT` (`MCPreF`, `MCPostF`); its `WordsAt` from `DataRef.Words` at `env.Static M`, its `ColsKept` the third disjunct (static data in `[heapEnd, nextAddr)`).
  * The return: `fin_flushes` (`flushesIn_move` through `cpo`, which keeps everything outside `sret`'s 48 bytes; `sret` is a caller's frame object, above `NEXT`).
* **New hypothesis `hck`** (`heapEnd ≤ D ∧ D + 16 ≤ nextAddr`, `D` the column array): `ColsKept` needs the array where no call writes, and `Windows.data_ok` only places data words in a window. At the image it is `by rw [hend, ← hnext]; decide` (`D = 0xa00002f0`, `nextAddr = 0xa00011f0`, `heapEnd = 0x78000000`), so the `Table` theorem keeps no new hypothesis.
* **Sites** (`python3 campaign/scripts/sites2.py flushesSet`): one, `Tables` 107, `x10 = sp + 0x118`, a frame object, 8-aligned. `PreT` is unchanged from `FlushesSetT.SpecT`, which `TablesT.p105` already discharges in Lean.
* **Post users:** `tables` (175, class D, not done): it needs `FlushesIn` of each builder's result (see the plan).

## D3. `FlushesBuildF` (refactor)

* **What.** `fl_keepP`, `fl_call`, `fv_call`, `Vals5` (generic over the five operands), `BCPreF`/`BCPostF`/`bc_specF` (generic over `fl`, `ops`), `hw3`, `cpb_vals` (generic over `fl`, the operands), `MCPreF`/`MCPostF`/`mc_specF`/`mcPostF_elim`, `mc_preF` (generic over the columns; takes `MemoryColsT.PreT` from whichever total lemma), `fin_flushes`. Moved out of `FlushesSetF` unchanged in substance; `flushes_set` re-checked after the move (`6291e6cf2`).
* **Why.** `flushes_jump`'s second half, and `flushes_arith`'s, use `flushes_set`'s frame and stores (`FlushesJumpTailT` reuses `FlushesSetT`'s lemmas the same way).

## D4. 191 `flushes_jump` (`FlushesJumpF`, `FlushesJumpTailF`)

* **Contract.** `PostF := PostT ∧ FlushesIn env m' (regs .x10) Model.flushesJumpRust`, pre `FlushesSetT.PreT`.
* **Model.** `fl_eq : tailV (stateDerived {} 0 1 npc nfp) = Model.flushesJumpRust`, `npc = prod(13, 6, 0) + prod(13, 0, 1) + col(0, 1)`, `nfp = prod(13, 7, 0) + prod(13, 1, 0) + col(1, 0)` (the template's registers; `JumpCol.b = 13`, `vPc = 6`, `vFp = 7`, `pc = 0`, `fp = 1`), `tailV` the `bytecode` (count 11, opcode 4) and the three `memory_cols` (`prod(1, k, 0)`, counts 8, 9, 10, columns `[5]`, `[6]`, `[7]`); by `rfl` after `z = 0`.
* **Second half** (`FlushesJumpTailF`): `FlushesSetF`'s `p19F`/`p44F` text at this template's labels (`p79F`, `p104F`, generic in `fl`), and `p144F`, `p158F`, `p172F` for the three `memory_cols` with one-word columns (`Col1`, `mc_preF1` over `FlushesJumpTailT.mc_pre1`), each carrying `FlushesIn` and the next product's value.
* **First half:**
  * `prod` and `col` by `ProdAF`/`ColAF` (aligned contract and `self` value); `add` by `FormAddG.SpecG` at `lo = NEXT at entry` (entry run) and `lo = NEXT at p41's entry` (`p41F`).
  * `exJ`: an `add`'s `Extra`: `self` (the first product, then the first sum) kept across the builder into `top - 48` by `MemoryIfF.selfV_thru`, its block from `lo` (`MemoryIfT.blk_of` for the product, `astep`'s `Fresh40` for the sum), `other` the builder's `Form` (`MemoryIfF.ex_of`).
  * `npc`'s value at `J1F` as `FormIn (NEXT at entry) (NEXT at J1)`; kept across `nfp`'s five calls in that fixed region (`formIn_fixed`, `fx_term`, `fx_add`). `fx_add` needs the `add`'s `self` block to start at or above `NEXT at J1`, which `astep`'s `Rf` gives (`Fresh40.mono BA2 … n2` with `lo = NEXT at J1`). `SelfV` could not be carried: its region runs up to the current `NEXT`, which `add`'s out set (`self`'s spare buffer) enters.
  * `state_derived` by `StateDerivedF` and `StateDerivedFootT` (`SDPreF`, `SDPostF`). Its `FlushesIn {}` and both `Below`s from `empty_of_finv`: `FInv` with bound `NEXT at entry` makes the footprint empty, so both capacities and lengths are `0`. `ArgsIn` at `lo = NEXT at entry`.
  * `FlIn` from `state_derived`'s post at `N = NEXT m1` (`sdstep`'s new bound), kept across `alloc`, then `p79F`.
* **Executor numbering.** With `ProdAF`/`ColAF` a builder's code equality is `hret_21` (`_19`, `_20` the `SelfV`); with `FormAddG` the add's value is `hret_17`, its code `hret_18`; the add's precondition splits into an `APre` goal (`apre`) and a `Hide` goal (`exJ`).
* **New hypotheses `hck1`..`hck3`:** as in D2, discharged at the image by `decide`.
* **Sites** (`python3 campaign/scripts/sites2.py flushesJump`): one, `Tables` 147, `x10 = sp + 0x330`; `PreT` unchanged, discharged by `TablesT.p145`.
* **Post users:** `tables`.

## Not done

* **190 `flushes_deref`.** Not started. Its frame is 480 bytes (not `flushes_set`'s), it builds its operands with `memcpy` and two sums (`SumChainF`'s `ValC` of five built forms and `SumArr3F`'s `ArrV`), then `memory` with the two sums. Every part (`FlushesDerefT`, `TailT`, `BaseT`: 1550 lines) needs re-running with values; `FlushesBuildF` does not apply (other offsets). The values through `memcpy` (its corrected contract keeps only bytes apart from its scratch) need a `FormIn`-move lemma over `memcpy`'s post.
* **188 `flushes_arith`.** Not started. 384-byte frame, its own proof style (`FlushesArithBaseT.Base`, 1740 lines), parameters `opcode` and `flag`, the multiply branch over `SumMapF` (the `TOWER_LANES` tables' `SliceV` from `DataRef.InData`), the other over two `add`s. `ops` are `flushes_set`'s, so `Vals5` and the block lemma could be re-stated for its frame.
* **187 `flushes_keccak`.** Not started (370 instructions, `layout_limb`, `memory_if`, the largest).

## Plan for 175 `tables`

* **Contract.** `PostF := TablesBaseT.PostT ∧ ∀ i < 6, TabV env m' (vecPtr m' sret) i (tablesRust[i])`, with `TabV` the `Table` record at `q + 80 i`: its `Vec<E>` holding the padding (an `EListAt`-style value: `List.replicate width 0`, the keccak table's 25 output lanes set), `FlushesIn (q + 80 i + 24) t.flushes`, and the tag. Pre unchanged (`PreT`). Check `sites2.py tables` (one site, `BuildLayout` 184).
* **Callees by functional contracts:** `flushesKeccakF` (187, not done), `flushesArithF` at `(0, false)` and `(1, true)` (188, not done), `flushesSetF` and `flushesJumpF` (this batch), `flushesDerefF` (190, not done), `from_elem` over `E` with values (row 58 is class C; a functional contract is needed), `keccak_f`'s value (row 114: `KeccakF.spec` gives the permuted state), `memcpy` (`RuntimeP8P1.builtinMemcpy`, the corrected contract).
* **Run.** `TablesT`'s parts (`Head`, `Loop`, `Rounds`, `Tail`) again:
  * each builder's result in the frame carried as `FlushesIn` across the later calls (each writes its own frame slot and fresh memory, so `flushesIn_keep` with the frame's "below `NEXT` kept"); the `Vec<E>`'s values likewise;
  * the keccak loop (25 rounds of `padding[KECCAK_OUT + lane] = E::new(output[lane])`) with an invariant on the padding list (`List.set` of the first `k` lanes), `keccakPaddingRust`'s `foldl`;
  * the final `memcpy`s of the 80-byte records into the buffer: `FlushesIn` moved by `FlushesInBuild.flushesIn_move` with the words `memcpy`'s post gives, the `Vec<E>` header likewise.
* **Order.** 187, 188, 190 first (the end theorem needs all six), then `from_elem`'s functional contract, then `tables`. `tables`' own run is about `TablesT`'s 1680 lines with values.

## Where to look hardest

1. `FlushesInBuild.FlIn` and its uses: the `N` carried from `state_step`/`state_derived` must equal `FInv`'s bound so that `fl_call`'s `N ≤ B` holds for the `col` into the block (`p19F`, `p79F`: `.inr ⟨b1, _⟩`).
2. `FlushesBuildF.cpb_vals`: the five values moved into the block, the region `[lo, NEXT)` with `B + 120 ≤ lo` (`hlo`), and the header reads at `top - 72 + 8`, `+ 16`.
3. `FlushesJumpF.fx_add`: `add`'s out set unfolded (`[s, s + 24)`, `[g, g + 24)`, `self`'s buffer from `L`), with `npc`'s region ending at `N ≤ L`.
4. `FlushesJumpF.empty_of_finv`: a nonzero capacity puts the buffer's first word in the footprint, which `FInv` with bound `NEXT at entry` makes empty.
5. The new link facts `hck` (D2, D4): `ColsKept`'s third disjunct, checked by `decide` at the image; they are not provable from `Windows` alone.
6. `fl_eq` in both files: the binary's registers against the Model's column constants (`SetCol`, `JumpCol`).

## Coordinator note (merge)

Review R1-1: the refactor commit `6291e6cf2` generalizes ten of the moved lemmas (new parameters) and adds `mcPostF_elim`; all were introduced one commit earlier, and `flushesSetF`'s statement is unchanged. R1-2, the `tables` plan also needs: `memset` (229) for the zero `output` array `keccak_f` reads (`RuntimeP8P1.memset` over `MemsetSpecO`); the `memcpy` wrapper 227, not 223; the padding lengths from `TABLE_WIDTHS` (`EnvFacts.hck`, `width_val`); the result's length 6 in `PostF`.

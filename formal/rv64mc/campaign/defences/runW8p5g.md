# Defence: wave 8, track P5 (layout), batch 7

Worktree `/home/devops/leanEthereum/leanVM-t4`, branch `formal/rv64mc-partial-p5g`. Base `77efe3ae4`. Head `aeeadc45f`. Commits:

* `202731aa4` feat(formal): rv64mc Vec<Form>::spec_extend (202) clones its source's Forms, at the image
* `289c3bd96` feat(formal): rv64mc <[&[Form]]>::concat (199) concatenates its slices, at the image
* `f633217d0` feat(formal): rv64mc Flushes::counted (198) returns Model.FlushesRust.counted, at the image
* `fa4524866` feat(formal): rv64mc Flushes::memory (197) returns Model.FlushesRust.memory, at the image
* `be303c29a` feat(formal): rv64mc Flushes::memory_cols (196) returns Model.FlushesRust.memoryCols, at the image
* `aeeadc45f` fix(formal): rv64mc memory_cols' columns may lie in the static data (ColsKept)

Paths below are relative to `formal/rv64mc/`.

## Summary

| idx | function | proof | `Table` (all in `Table/LayoutP8P5g`) | hypotheses |
| --- | --- | --- | --- | --- |
| 202 | `Vec<Form>::spec_extend` | `Proof/Layout/SpecExtendFormF.totalF` (values: `SpecExtendFormVals`) | `specExtendFormF`, `specExtendFormW` | env, data: isize::MAX / 40 |
| 199 | `<[&[Form]]>::concat` | `Proof/Layout/ConcatFormF.totalF` | `concatFormF`, `concatFormW` | env, data: isize::MAX / 24, / 40 |
| 198 | `Flushes::counted` | `Proof/Layout/CountedF.totalF` | `countedF`, `countedW` | env, clmul table, data |
| 197 | `Flushes::memory` | `Proof/Layout/MemoryF.totalF` | `memoryF`, `memoryW` | env, clmul table, data |
| 196 | `Flushes::memory_cols` | `Proof/Layout/MemoryColsF.totalF` | `memoryColsF`, `memoryColsW` | env, clmul table, data |

Not done: 210 `memory_if`, 195 `bytecode` (see "Not done"). I did 196 before 210: 196 depends only on 197, 210 is a leaf of this list, and 196 was far cheaper.

## Claims common to the batch

* Files: `git diff 77efe3ae4 --name-status` lists `A` for the six `Proof/Layout` files above and `Table/LayoutP8P5g.lean`, `M` for `README.md` (`Proof/` bullet, `Table/` list) and `notes/status.md` (rows 202, 199, 198, 197, 196). No existing Lean file changed; no statement, spec or `Core/` file touched.
* No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`, `maxHeartbeats` (grep over the seven new files: empty apart from `#print axioms`). No line over 120 characters (Python `len`), no en- or em-dashes.
* Every `Table` theorem (10) and every `totalF` (5) pins `[propext, Classical.choice, Quot.sound]` by `#guard_msgs in #print axioms`.
* Evidence (from `formal/rv64mc`, `LEAN_SLOTS=16 LEAN_SLOT_NOSCOPE=1 LEAN_SLOT_MIN_FREE=24`):
  * `campaign/scripts/lean-slot.sh --timeout 2300 lake build Rv64mc.Proof.Layout.MemoryColsF Rv64mc.Table.LayoutP8P5g` (after the last edit; `LayoutP8P5g` imports all five) -> `Build completed successfully (5564 jobs).`, exit 0; the only warnings are the pre-existing `Proof/Field/Reverse.lean` module-system notes. Each earlier commit was preceded by the same build of its modules, exit 0.
  * `lean-check.sh` per file: `SpecExtendFormVals` 2.7 s, `SpecExtendFormF` 22 s, `ConcatFormF` 8.6 s, `CountedF` 11 s, `MemoryF` 7.6 s, `MemoryColsF` 12 s; peaks at most 4.9 GB.

## D1. 202 `Vec<Form>::spec_extend` (`SpecExtendFormVals`, `SpecExtendFormF`)

* **Contract.** `SpecF env p i need := ∀ fs, HoldsT … (PreF env fs) (PostF env fs) OutT AbortStop`.
  * `PreF fs := PreT ∧ SrcEx fs` (sealed), `SrcEx fs := ∃ lo hi, SrcIn fs lo hi`, `SrcIn := fs.length = cnt ∧ ElemsAt 24 (FormIn lo hi) m a1 fs ∧ hi ≤ NEXT ∧ (hi ≤ spareLo ∨ spareHi ≤ lo)`.
  * `PostF fs := PostT ∧ ElemsAt 24 (FormIn (NEXT m) (NEXT m')) m' (ptr + 24 len) fs`.
* **Why this pre.** The clone reads every source word (headers, terms' blocks, monomials) after writes to the spare slots, the fresh blocks and the frame. `FormIn [lo, hi)` below `NEXT` keeps the buffers (the frame keeps everything below `NEXT` but `out`), the apartness from the spare slots keeps them from the slot stores; the headers' apartness was already in `PreT`. `lo`, `hi` are existential so callers name the contract with `fs` only. For `fs = []` the apartness is met by `lo = hi = 0` (used by concat).
* **Why only the new elements in the post.** The old elements keep their values by the frame (`OutT` is the header and the new slots); concat does exactly that (`accV_step`).
* **Proof.** `SpecExtendFormT`'s segments again, each with its invariant extended:
  * `OInvF` (outer head, 66): `OInv`'s conjuncts plus `DF … (NEXT M) j M`, the clones done (`DoneF fs (NEXT m) H P l j M`: element `l + i` is `FormIn [NEXT m, H)` of `fs[i]`).
  * `TInvF` (inner): `TInv` plus `TermsF f (T + 40 L) (NEXT M) T t M` (the `t` terms cloned, each `TermIn` of `f.terms[s]` with its monomial's buffer above the terms' block `[T, T + 40 L)`) and `DF … H j M`.
  * The monomial's clone is taken with `CloneUsizeF.CloneSpecF` at `f.terms[t].1.map ofNat` (`innerF`); its `Src` from `src_of` (the source term read through the kept region), its `Dst` and `ClonePostT`'s freshness give `CloneAt` (`cloneAt_of`).
  * `term_vals` (the term's seven stores: the header from the clone's slot, the coefficient from the source term's limbs), `join_vals` (the `Form`'s header: `formIn_new`), `exit_vals` (the length store) carry the values; `doneF_keep`, `termsF_keep` keep them across calls and stores.
* **Executor context.** `afterF`'s run timed out until the hypotheses the run does not need (`hA`, `hs1`, `hs2`, the continuations) were cleared; the values were sealed (`hval : True → …`) and `term_vals` applied after the run. No heartbeat option was raised.
* **Sites** (`python3 campaign/scripts/sites2.py specExtend`, the `Form` ones): concat 47, 55, 63 and bytecode 59, 67.
  * concat: discharged in Lean (`ConcatFormF.srcEx_of`): `lo = 0`, `hi = NEXT at concat's entry`; the buffer was allocated by concat, so `spareLo ≥ NEXT at entry` (`Acc`'s `c = 0 ∨ NEXT m ≤ ptr`).
  * bytecode: not discharged (195 not done). Its sources are the `vec![constant(gpow(opcode))]` it built and its `operands`; both below `NEXT` before its buffer's `alloc`, the same argument as concat's.
* **Post users**: concat (`accV_step`), bytecode (not done).

## D2. 199 `<[&[Form]]>::concat` (`ConcatFormF`)

* **Contract.** `PreF fs0 fs1 fs2 := PreT ∧ SlicesV fs0 fs1 fs2` (sealed); `SliceV m q l fs := l.toNat = fs.length ∧ ElemsAt 24 (FormIn 0 (NEXT m)) m q fs`. `PostF := PostT ∧ CoordsIn (NEXT m) (NEXT m') m' sret (fs0 ++ fs1 ++ fs2)`.
* **Why `FormIn 0 (NEXT m)`.** The weakest region the run needs: buffers below `NEXT` (kept by every frame), so below the buffer concat allocates; callers widen any `FormIn lo hi` with `hi ≤ NEXT` to it (`formIn_lo`, `formIn_mono`).
* **Why `CoordsIn` in the post.** It is `PairW.HeldIn`'s first conjunct: counted pushes the result into a `Flushes`.
* **Proof.** The vector at `sp + 8` carries `AccV M H c acc`: its `Form`s `FormIn [ptr + 24 c, NEXT)`, above its buffer. That region is what no later `spec_extend` writes (its writes are the slots inside the buffer, the header and fresh blocks), so `accV_step` keeps the old elements and takes the new ones from `SpecExtendFormF.PostF` (`formIn_lo`). At the return `coordsIn_of` (the buffer allocated since the entry, its `Form`s above it) and `coordsIn_move` to `sret` (`fin_vals`). Parts `at74F`, `at96F`, `at112F`, `finF` follow `ConcatFormT`'s, `spec_extend` sealed as `SEPreF`/`SEPostF`.
* **Sites**: counted 33 and 48 only (the other `concat`s in `sites2.py concat`'s output are other instances). Both discharged in Lean (`CountedF.pre_call1F`, `pre_call2F`).
* **Post users**: counted (`cPostF_val`, the pushed and pulled vectors).

## D3. 198 `Flushes::counted` (`CountedF`)

* **Contract.** `PreF fl pre counter suffix := PreT ∧ FlushesIn m a0 fl ∧ ArgsV pre counter suffix`, `ArgsV := SliceV m a1 2 pre ∧ FormIn 0 (NEXT m) m a2 counter ∧ SliceV m a4 a5 suffix`. `PostF := StateDerivedT.PostT ∧ FlushesIn m' a0 (counted fl pre counter a3.toNat suffix)`.
* **Model.** `counted f pre counter count suffix = pair f (pre ++ [counter] ++ suffix) (pre ++ [colRust count 0] ++ suffix)`; the template builds `col(a3, 0)` (it sets `x11 = x18`, saved from `a3`, and `x12 = 0` before calling `col`) and concatenates `[a, [form], b]` twice. `PostF`'s value is `PPostF`'s `pair fl ps qs` by unfolding.
* **Proof.** `CountedT`'s parts with `concat` sealed as `CPreF`/`CPostF` (`ConcatFormF`) and `pair` as `PPreF`/`PPostF` (`StateDerivedF.pairF_of`: `PairFormT`'s and `PairW`'s contracts). `pre_call1F`: the counter moved into the frame (`formIn_move`), the slices kept (`sliceV_mono`). `midF`: the pushed vector at `top - 192` kept through `col`, `chainB` and the second `concat` (`coordsIn_move`, `coordsIn_mono`), `col`'s `Form` at `top - 96` as the middle slice (`pre_call2F`), the pulled vector from `cPostF_val` (`coordsIn_lo`). `finF`: `pairF_vals` (`self` kept, both vectors held in `[NEXT m, NEXT)`, above `self`'s buffers by `bufOff_of_vecT`).
* **Sites** (`sites2.py counted`): memory 33 (discharged in Lean, `MemoryF.vals_pre`), memory_if 59 and bytecode 100 (not done). At both: `a` the two-`Form` array in the caller's frame, `form` the counter built just before, `b` the values; all `FormIn` below `NEXT`.
* **Post users**: memory (`kPostF_flushes`), memory_if, bytecode.

## D4. 197 `Flushes::memory` (`MemoryF`)

* **Contract.** `PreF fl addr c vals := PreT ∧ FlushesIn m a0 fl ∧ FormIn 0 (NEXT m) m a1 addr ∧ a2.toNat = c ∧ SliceV m a3 2 vals`; `PostF := StateDerivedT.PostT ∧ FlushesIn m' a0 (memory fl addr a2.toNat vals)`.
* **Why the ghost `c`.** `counted`'s contract must be named before `rv_autoT` with its counter `colRust c 1`, which depends on the entry's `a2`; a theorem-level ghost tied by `a2.toNat = c` avoids an existential ghost (and any uniqueness argument). The post states the Model at `a2.toNat`, rewritten from `c` at the end.
* **`SEP_MEM`.** `constant` is called with limbs `(2, 0)`; `gen_eq : ofLimbsW (2, 0) = gen` (`limbs_gen`).
* **Proof.** `MemoryT.total`'s run with `counted` sealed as `KPreF`/`KPostF`; `vals_pre` gives `FlushesIn` at the call and `ArgsV` (the constant at `top - 112`, `address` moved to `top - 88`, the counter `col(c, 1)` at `top - 64`, `values` kept).
* **Sites** (`sites2.py memory`): memory_cols (discharged in Lean), flushes_arith 239, flushes_deref 186, flushes_keccak 319 (class D callers; `addr`, `vals` are their frame's `Form`s built from `col`/`constant`, `FormIn` below `NEXT`; `c` their constant or register count).
* **Post users**: memory_cols, and the three `flushes_*` builders.

## D5. 196 `Flushes::memory_cols` (`MemoryColsF`)

* **Contract.** `PreF fl addr c cols := PreT ∧ FlushesIn ∧ FormIn 0 (NEXT m) m a1 addr ∧ a2.toNat = c ∧ WordsAt m a3 cols ∧ a4.toNat = cols.length ∧ ColsKept m sp a3 (8 |cols|)`; `PostF := … FlushesIn m' a0 (memoryCols fl addr a2.toNat (cols.map toNat))`.
* **`ColsKept`** (finding, `aeeadc45f`): my first version required `Owned` (below `NEXT` or at or above the stack pointer). `sites2.py memoryCols` shows every caller passing `a3 = <data>` (e.g. `FlushesArith` template step 270: `x13 = x11 + L.d_c16_493630ab.lo`), a constant array in the static data, which `Owned` excludes. `ColsKept` adds `[heapEnd, nextAddr)`, which no `Frame top F` writes (not stack, not fresh, not `NEXT`'s word); `col_word` proves the column words kept from it.
* **Why `valsM`.** `memory` must be named once before the run, but the code reaches its call on two branches (one or two columns). `valsM cols` is the Model's list itself, branch-independent; `valsM_one`, `valsM_two` evaluate it per branch (`rfl` on `cols = [a]`, `a :: b :: _`), and the post's `memoryCols … = memory … (valsM cols)` holds by unfolding (`mPostF_flushes`, `unfold valsM`).
* **Proof.** `MemoryColsT.total`'s run with `memory` sealed as `MPreF`/`MPostF`; per branch `finB_vals`/`finA_vals` (the array at `sp` holds `col(columns[0], 0)` moved from `top - 80` in `M2` and `constant(ZERO)` from `top - 208` or `col(columns[1], 0)` from `top - 80`), `mvals` (`self`, `address` kept). `constant(ZERO)`'s value: `ofLimbsW_zero`.
* **Sites** (`sites2.py memoryCols`): flushes_arith 95, 109; flushes_deref 174, 200; flushes_jump 151, 165, 179; flushes_set 91 (class D). `cols` are the static arrays' words (a caller gives `WordsAt` from the array's words in the static data, `DataRef.InData`, still to be stated there), `a4 = 2`.
* **Post users**: those builders.

## Not done

* **210 `memory_if`.** Not started (time). Plan: `MemoryIfT`'s run with `col`/`prod` as `ColAF`/`ProdAF` (`LayoutLimbF.colAF_of`, `prodAF_of`: `SelfV` posts) and both `add`s as `FormAddG.SpecG` (ghosts chosen by the state, `lo = 0`), `counted` as `CountedF` with counter `addRust (addRust (colRust c 0) (prodRust flag c 1)) (prodRust flag c 0)` and theorem-level ghosts `flag`, `c` as in D4. The obstacle is only the size: the three-call chain's `SelfV`/`OthV` (`Sep` apartness of each monomial from the accumulating `self`'s header and buffer) at `at2`, `at4`, `at6`.
* **195 `bytecode`.** Not started (time). It calls `spec_extend` directly twice (sites 59, 67) to build `[vec![constant(gpow(opcode))], operands].concat()` inline, then `counted` with that vector's buffer as `b`, then drops the vector. `SpecExtendFormF` and `CountedF` are ready; the work is `BytecodeT`'s 714 lines with the values (the vector's `AccV`-style invariant as in concat, `gpow`'s value `gpowRust`, `SEP_BYTECODE = ofLimbsW (4, 0)` via `sepBytecodeRust`).

## Where to look hardest

1. `SpecExtendFormF.SrcIn`'s apartness `hi ≤ spareLo ∨ spareHi ≤ lo` and the existential region; and `TermsF`'s region `[T + 40 L, NEXT)`: every monomial clone is allocated after the terms' block, so the term stores (inside the block) never touch earlier terms' monomials (`term_vals`'s `hkL`).
2. `ConcatFormF.AccV`'s region above the buffer: `accV_step`'s `kS` keeps every word below `NEXT` outside the new slots; old elements' blocks and monomials lie above `ptr + 24 c`.
3. `CountedF`: the col value `colRust a3.toNat 0` in `midF`'s `using` instance against the col post `colRust (R'.x11).toNat (R'.x12).toNat` (accepted by `formIn_lo hret1_16`, the registers reducing to `regs .x13` and `0`).
4. `MemoryColsF.ColsKept` and `col_word` (the static-data case), and `valsM` against `Model.FlushesRust.memoryCols`'s list.
5. `MemoryF`, `MemoryColsF`: the ghost `c` with `a2.toNat = c`; the posts are stated at `a2.toNat`.

## Coordinator note (merge)

Review R1-2: `a4` is 1 at `FlushesDeref` 174 and `FlushesJump` 151, 165, 179, and 2 elsewhere; the contract covers both. R1-1: rows 197, 199, 202 now say which callers discharge and which still owe.

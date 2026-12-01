# Defence: wave 8, track P5 (layout), batch 3

Worktree `/home/devops/leanEthereum/leanVM-t4`, branch `formal/rv64mc-partial-p5c`. Base `0b9b9f2f1`. Head `289d7c1f7`. Commits:

* `f0ba6c191` feat(formal): rv64mc Vec<usize>::clone (165) copies its words; add_scaled's search is partition_point
* `8db75ab48` feat(formal): rv64mc add_scaled's values kept, a coefficient added, a term inserted
* `c129c86cd` feat(formal): rv64mc add_scaled's functional parts: the return, the new term's stores, the move
* `01adcbfae` feat(formal): rv64mc add_scaled's functional insertion: the clone, the product, the growth
* `5c2d18290` feat(formal): rv64mc add_scaled's functional term at the index: memcmp's test, the coefficient added
* `e9b3c77f3` feat(formal): rv64mc Form::add_scaled (163) computes Model.addScaledRust, at the image
* `5a9463668` feat(formal): rv64mc <Form as Add>::add (193) computes Model.addRust, at the image
* `4e0246977` docs(formal): rv64mc add_scaled's modules' docstrings name their results
* `289d7c1f7` docs(formal): rv64mc rows 163 and 193 name what their callers owe

Paths below are relative to `formal/rv64mc/`. Call sites are numbered as `sites2.py` prints them (template instruction indices, labels not counted).

## Summary

| idx | function | proof | `Table` (all in `Table/LayoutP8P5c`) | hypotheses |
| --- | --- | --- | --- | --- |
| 165 | `Vec<usize>::clone` | `Proof/Runtime/CloneUsizeF.usize_totalF` | `cloneUsizeF`, `cloneUsizeW` | env |
| 163 | `Form::add_scaled` | `Proof/Layout/AddScaledF.totalF` (over `AddScaledSearchF`, `AddScaledVals`) | `addScaledF`, `addScaledW` | env, clmul table |
| 193 | `<Form as Add>::add` | `Proof/Layout/FormAddF.totalF` | `formAddF`, `formAddW` | env, clmul table |

Item 1 of the list is done (163, and 193 which the coordinator listed in item 1); 165 was a prerequisite (its total contract states no values). Items 2 and 3 are not done (see "Not done").

## Claims common to the batch

* Only new Lean files: `git diff 0b9b9f2f1 --name-status` lists `A` for the seven Lean files above and `M` only for `README.md` and `notes/status.md`. No existing statement, spec or proof changed.
* No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`, `maxHeartbeats` in the new files (grep: empty). No line over 120 characters (Python `len`), no en- or em-dashes.
* Every `Table` theorem (6) pins `[propext, Classical.choice, Quot.sound]` by `#guard_msgs in #print axioms`. Hypotheses: `hnext`, `hend` (env) and `FieldT.ClmulTable` (clmul table) for 163 and 193, as `FormT6a.addScaled` and `FormT6e.formAdd`.
* Evidence (after the last edit): `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Layout.AddScaledSearchF Rv64mc.Proof.Runtime.CloneUsizeF Rv64mc.Proof.Layout.AddScaledVals Rv64mc.Proof.Layout.AddScaledF Rv64mc.Proof.Layout.FormAddF Rv64mc.Table.LayoutP8P5c` -> `Build completed successfully (5280 jobs).`; no warning from these modules (only the pre-existing `Reverse.lean` note). Per file (`lean-check.sh`): `AddScaledSearchF` 5.4 s, `CloneUsizeF` 8.6 s, `AddScaledVals` 6.1 s, `AddScaledF` 20.7 s (peak 5.3 GB), `FormAddF` 6.7 s, `Table/LayoutP8P5c` 2.4 s.

## D1. 165 `Vec<usize>::clone` copies its words (`CloneUsizeF`)

* **What.** `ClonePreF ws := ClonePreT ∧ Src ws` and `ClonePostF ws := ClonePostT ∧ Dst ws`, both sealed (`@[irreducible]`, intro/elim lemmas `src_intro`, `dst_elim`). `Src`: the source holds the words `ws` (`WordsAt`), `len = |ws|`, and the source is empty or apart from the result's 24-byte slot. `Dst`: the result's buffer holds `ws` and the result's capacity word is `len`.
* **Why the apartness.** The template writes the result's header before `memcpy` reads the source (pattern (a) of P4): a source overlapping the slot would be read after its words changed.
* **Why the capacity.** `add_scaled`'s new term's `FormIn` needs `BufIn` of the monomial with its capacity, also for an empty monomial (capacity `0`, no region); `ClonePostT` leaves the capacity free.
* **Why sealed.** Unsealed, `rv_autoT` timed out at the default heartbeats (it opens `WordsAt`'s `∀`); sealed, it runs in seconds and leaves `Dst` goals: two on the empty path (`dst_nil`, from the three header stores), one infeasible (closed by `CloneT`'s macro), one after `memcpy` (`dst_copy`: `memcpy`'s bytes read back as words by `GrownWords.getMem_eq_of_getByte`, the source's words kept by `alloc` and by the header's stores).
* **Proof.** `CloneT.usize_total`'s run with `CloneT`'s closing macro copied (`clone_closeF`, the Windows hypothesis renumbered `hpre_13`), the `Dst` goals first.
* **Site** (only caller, `cg.json` and `grep "⟨Idx.Alloc.Vec.VecUsize.AsClone.Clone,"`): `add_scaled` 90 (`a0 = sp + 0x10`, `a1, a2` = `other`'s term's monomial pointer and length). `Src` is discharged in `AddScaledF.insF` (`src_intro`): the words from `other`'s `TermIn`, the length from its `VecAt`, the apartness because the monomial lies below `hi2 ≤ NEXT ≤ heapEnd < top - 128`.
* **Post user.** `insF` (`after_cm_vals` builds `CloneV` from `dst_elim`).

## D2. The search is `partition_point` (`AddScaledSearchF`)

* **What.** `searchF`: from the outer loop's head to instruction 54, with `self`'s monomials `ms` (`MonosAt`) and `other`'s current monomial `mo` (`OVals`) as `usize`s (indices `< 2^64`), `x27 = Model.partitionPointRust ms (lessP mo)`.
* **How.** `AddScaledSearchT`'s three loops with value invariants: the word comparisons keep the compared prefix equal (`AInvF`, `BInvF`); `lt_iff_at` and `lt_iff_len` show the code's word-by-word unsigned comparison is `List ℕ`'s lexicographic `<`; the binary search keeps `partitionLoop ms (lessP mo) k base = partitionLoop ms (lessP mo) |ms| 0` (`HInvF`), stepping with `loop_step` and ending with `loop_end`, `final_idx`.
* **Claim.** The compiled search is core's `binary_search_by` as `Model.partitionLoop` mirrors it: `size > 1`, probe `base + size / 2`, keep it when the probe is `Less`, `size -= size / 2`; then `base + [probe(base) is Less]` (template instructions 129 to 161, 25 to 54).

## D3. `add_scaled`'s values (`AddScaledVals`)

* **`SelfV env lo a M acc`**: `FormIn lo (NEXT M) M a ⟨acc⟩` and, per term (`Sep`), its indices `< 2^64` and its monomial's words (`len` of them, from the pointer at `T + 8`) apart from `self`'s header `[a, a + 24)` and from the terms' buffer `[P, P + 40 cap)` (or `cap = 0`).
* **Why `Sep`.** `add_scaled` writes `self`'s header and its terms' buffer (coefficient stores, `memmove`, the new term's stores) and reads the monomials later (search, `memcmp`); `FormIn` alone allows a monomial inside the buffer's spare capacity, which a store could overwrite. `Sep` is kept: a clone's buffer is fresh (above the buffer of that time); after `grow_one` the new buffer is above every monomial (`< NEXT`).
* **Transitions**: `selfV_keep` (words below `NEXT` and the header kept), `selfV_coef` (term `j`'s coefficient words set to `c + d`), `selfV_reloc` (terms' words copied to a fresh buffer: `grow_one`), `gapV_of_selfV`/`gapV_move` (the later terms one slot up: `memmove`'s bytes as words), `selfV_store` (the new term at the gap from the clone's header and the product: `List.insertIdx`). `CloneV` is the clone's representation, `cloneV_of`/`cloneV_move`.
* **Model**: `partitionPoint_map` (the search over `acc.map (·.1)` is the Model's over the terms), `addTerm_eq_set`/`addTerm_eq_insert` (the two cases of `addTermRust` at that index), `acc_succ` (one more step of the fold).
* **`memcmp`**: `cmp_iff` (in `AddScaledVals`): for monomials of equal length, the sign extension of `memcmpVal` of their bytes is `0` iff they are equal (`bytes_iff`: bytes equal iff words equal, aligned; `memcmpVal_ne`: unequal strings give a nonzero low 32 bits, since bytes differ by less than `2^32`).

## D4. 163 `Form::add_scaled` (`AddScaledF`)

* **Contract.** `PreF f os w lo lo2 hi2 := AddScaledT.PreT ∧ SelfV lo a0 m f.terms ∧ lo ≤ NEXT ∧ OthV lo2 hi2 a0 a1 m os ∧ a2 = |os| ∧ (a3, a4) = limbs w`; `PostF := AddScaledT.PostT ∧ SelfV lo a0 m' (addScaledRust f ⟨os⟩ w).terms`. `OthV`: `other`'s terms `ElemsAt 40 (TermIn lo2 hi2)` from `a1`, `hi2 ≤ NEXT`, indices `< 2^64`, the region `[lo2, hi2)` apart from `self`'s header and from `self`'s entry buffer. `Out` and `Stop` as the total contract.
* **Proof.** `AddScaledT`'s parts again (`exitF`, `storeF`, `moveF`, `insF`, `at116F`, `at108F`, `outerF`, `totalS`), each continuation with the extra values: the outer invariant `OInvF` = `OInv` with `SelfV` of `(os.take t).foldl (step w) f.terms` and `WtOk` (the weight's limbs in the slots `top - 144`, `top - 136`, which the prologue saves and `E::mul` reloads; `MemOk`'s `Slots` do not cover them). `totalF` is `totalS` (extra precondition sealed, `Hide (ExtraF …)`) by `Isa.TContract.mono`.
* **`other`'s terms** are recomputed at each part from the entry (`oth_term`, `oth_region`: `MemOk`'s frame keeps `[lo2, hi2)` and the terms' buffer, both below `NEXT` at entry and apart from `OutT`).
* **No raised heartbeats.** All parts run at the default.

### `PreF` at the call sites (`sites2.py addScaled`)

* **`add` 13**: discharged in `FormAddF.totalF` (the `Hide` goal): `SelfV` of `self` kept by the prologue (`selfV_keep`), `OthV` kept (`othV_keep`, `other`'s buffer below `NEXT` from `FormAddT.PreT`'s `BufT`), `a2 = |os|` from `FormAddF.PreF`, the weight `ONE` (`Model.limbs_one`: `(1, 0)`, set by template instructions 7 and 11).
* **`verify_bus_balance` 725 and 740** (owed by 48's proof, class C): 725: `self = sp + 0x3d0` (a frame `Form`), `other`'s terms `(*(x23 - 8), *x23)`; 740: `self = x11 + x10` (a row's form), `other = (x22, x21)`. `SelfV` of the row forms and `OthV` of the coordinates and block forms must come from the builders' (`constant`, `col`, `Form::term`) contracts: `FormIn` (`Term.Post`) plus `Sep`, which `Term`'s precondition gives (the monomial below `NEXT` before the one-term buffer is allocated); the region apartness holds when the other form's buffers lie outside `self`'s current buffer, which a heap discipline argument (each buffer one allocation) gives. These are new obligations, recorded in rows 163 and 193 of `notes/status.md`.

### `PostF` users

* `add` (193) moves the value to the result (`FormAddF`); `verify_bus_balance` (48) reads the row forms with `Form::evaluate` (146, `formEvaluateWE` needs the terms' values: `FormIn`'s `TermIn` gives them, `Sep` the index bound).

## D5. 193 `<Form as Add>::add` (`FormAddF`)

* **Contract.** `PreF f os lo lo2 hi2 := FormAddT.PreT ∧ SelfV lo a1 m f.terms ∧ lo ≤ NEXT ∧ OthV lo2 hi2 a1 a2 m os ∧ a3 = |os|`; `PostF := FormAddT.PostT ∧ SelfV lo a0 m' (addRust f ⟨os⟩).terms`.
* **Proof.** `FormAddT`'s run with `add_scaled`'s `AddScaledF.SpecF` (weight `1`) through a sealed precondition (`ASPre ∧ Hide (ExtraF …)`); `selfV_move` moves the value with the header's three words to the result's slot, which is a frame object at or above `NEXT`.
* **Sites** (`sites2.py add`): `memory_if` 28, 40; `flushes_arith` 170, 200; `flushes_jump` 29, 40, 58, 69; the four `Form::sum`s. In every one the result's slot and `self` are distinct frame slots (as `FormAddT` argues); `SelfV` of `self` and `OthV` of `other` are obligations of these callers' functional proofs (class D today), from the builders as in D4.

## Not done

* **Item 2: the `Form::sum`s 204, 207, 211, 203 and `layout_limb` 209.** Not started. Each needs its total proof (`SumArr3T` 466 lines, `SumMapT` 584, `SumFlatT` 689, `SumChainT` 618 and parts, `LayoutLimbT` 636) re-run with `SelfV` of the accumulator, `OthV` of each summand, and the `Form` builders' values. The piece they share: a `SelfV`-producing contract of `Form::term`/`col`/`prod`/`constant` (their `W` contracts give `FormIn` only; `Sep` follows from `Term.Pre`'s monomial below `NEXT` and the fresh one-term buffer, which a second contract of `Term` would state), and `OthV` of each summand with respect to the accumulator's buffer.
* **Item 3: `Flushes::state_derived` 194, `state_step` 205, `counted` 198, `memory` 197.** Not started (budget). `state_derived` is a re-run of `StateDerivedT` over `PairW.SpecF` with `constant`'s and `npc`/`nfp`'s `FormIn`; row 194's owed condition (`npc`, `nfp` allocated after `self`'s buffers) is what `PairW.HeldIn` needs.

## Where to look hardest

1. `AddScaledVals.Sep` and `OthV`: that they are what the writes need and no more, and that they hold at the call sites (D4); in particular `Sep` for `self`'s entry terms is a new obligation on every caller.
2. `AddScaledF.WtOk`: the weight's slots are not in `MemOk`; every part re-establishes them (`storeF`: the six stores are in the heap or the header; `moveF`: `memmove` keeps `[top - 144, top - 128)`).
3. `AddScaledF.insF`'s `Src` goal (D1) and the product: `E::mul`'s inputs read the weight from the slots of the memory before `clone` and `other`'s coefficient from `M`, which the executor resolves only because `insF` takes `o + 40 ≤ NEXT M` (`hoN`); without it the goal names `m1`'s words.
4. `AddScaledSearchF`'s `final_idx`: the code's `base` after the loop is `partitionLoop`'s, and the returned index adds the last probe's comparison.
5. `CloneUsizeF.Dst`'s capacity conjunct and `dst_nil`'s three header stores.

## Coordinator note (merge)

Review R1-1: `Vec<usize>::clone` (165) is also called by 202, 159 and 168, which keep `CloneT`'s contract; `CloneSpecF` is a second contract. R1-2: the ledgers now qualify `LayoutP8P5c.cloneUsizeW` and `BoolB1a3.cloneUsizeW`.

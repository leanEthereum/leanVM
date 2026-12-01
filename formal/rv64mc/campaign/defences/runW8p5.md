# Defence: wave 8, track P5 (layout leaves), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t4`, branch `formal/rv64mc-partial-p5`. Base `9b77fa97d`. Head `a6b92784f`. Commits:

* `d0ea075c5` feat(formal): `keccak_cell_lanes` (208) returns its lanes (`Proof/Layout/KeccakCellLanesW.lean`, `Table/LayoutP8P5.lean`)
* `09962d2bb` feat(formal): `jump_constraints` (148) and `Table::constraints` (145) (`Proof/Layout/JumpConstraintsW.lean`, `Proof/Layout/ConstraintsW.lean`)
* `0158979bd` feat(formal): `Form::evaluate` (146) and its `E::sum` (33) (`Proof/Field/ESumFormW.lean`, `Proof/Layout/FormEvaluateW.lean`)
* `a6b92784f` style(formal): lines within 120 columns

Paths below are relative to `formal/rv64mc/`.

## Claims common to the batch

* Only new Lean files: `git diff 9b77fa97d --name-status` lists `A` for the six Lean files and `M` only for `README.md` and `notes/status.md`. No trusted statement, existing spec or proof changed.
* No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`, `maxHeartbeats` in the six files (grep: empty). No line over 120 characters (counted in characters), no en- or em-dashes.
* Every `Table` theorem (12 in `Table/LayoutP8P5.lean`) pins `[propext, Classical.choice, Quot.sound]` by `#guard_msgs in #print axioms`. Their hypotheses are environment facts only: none (208), `hnext`, `hend`, `FieldT.ClmulTable` (148, 145), `FieldT.ClmulTable` (33, 146).
* Evidence, after the last edit, from `formal/rv64mc`: `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Layout.KeccakCellLanesW Rv64mc.Proof.Layout.JumpConstraintsW Rv64mc.Proof.Layout.ConstraintsW Rv64mc.Proof.Field.ESumFormW Rv64mc.Proof.Layout.FormEvaluateW Rv64mc.Table.LayoutP8P5` gives `Build completed successfully (5244 jobs).` The only two warnings are the pre-existing module-system notes (`Proof/Field/Reverse.lean`, `ESumBlockT.lean`).

## The one decision: `F`/`W` pairs from the total proofs' skeletons

* **What**: for each function a functional total contract (`…F` in the Table: `HoldsT` with the value in its postcondition, the total precondition plus value facts), proved by re-running the existing total proof with the values added to its invariants, and the windowed partial contract (`specW`, `HoldsW`) by `holds_abort_code` (`AbortStop`) or `holds_stop_code` with a vacuous stop (208, default stop). P0's recipe step 2, P3's pattern.
* **Why**: all five are class D (no spec). The total proofs already carry the windows, alignment and frame facts; the values cost only the invariants' extra conjuncts. The `…F` contracts are also what a caller's functional total-style proof calls (146 calls 33's, 145 calls 148's).
* **Posts at the integer or limb level the callers need** (MainSpecB risk 1): 208's at the `Option<usize>` level against `Model.keccakCellLanesRust`; 148's and 145's a `NewVecE` of limbs with bridges to `Model.jumpConstraintsRust` (`jumpLimbs_eq`) and `Model.TableRust.constraints` (`constraintsLimbs_eq`); 33's and 146's limbs, bridged to `Model.formEvaluateRust` (`sumL_eq`).

## Per function

### 208 `keccak_cell_lanes` (`KeccakCellLanesW`)

* `PreF env odd := CellPreT env ∧ regs .x11 = Spec.Layout.ofBool odd`. `PostF odd := LanesAt m' (regs .x10) odd`: for every cell `c < 13`, `OptUsizeAt` of `(keccakCellLanesRust odd c).1` at `sret + 32c` and of `.2` at `sret + 32c + 16` (tag `0`, or tag `1` and the value 8 bytes on; the value of a `None` is not stated: the code leaves a stale register there for cell 8 of the even layout). `Out` is `CellOut`, as the total contract.
* Proof: `KeccakCellLanesT`'s loop with `KInvF`: `KInv`, `a1 = ofBool !odd` (the code flips it), `RegLanes odd (12 - k) r` (the four registers the next stores write encode cell `12 - k`'s lanes) and every earlier cell written. `cells_after` (earlier cells kept by the four stores, `stores_below`; the new cell read back, `stores_read`, `cellAt_of_regs`); the three branch exits `regLanes_hi`, `regLanes_lo`, `regLanes_8` (the code's `cell < 9 && !odd` selector, `sel_eq_zero`). The prologue writes cell 0 (`cell0`) and the registers for cell 1; the infeasible prologue path is closed by evaluating its branch condition after `cases odd`.
* Sites (`python3 campaign/scripts/sites2.py keccakCellLanes`): `flushes_keccak` 189 (`a0 = sp + 0x60`, `a1 = 0`) and 194 (`a0 = sp + 0x200`, `a1 = 1`). `CellPreT` is what `flushes_keccak`'s total proof discharges today; `a1 = ofBool false` and `ofBool true` hold by `rfl`.
* Post user: `flushes_keccak` (187, class D), whose mirror `flushesKeccakRust` reads `(keccakCellLanesRust false cell)` and `(… true cell)` (`keccakCellRust`); `LanesAt` gives each read lane at the integer level.

### 148 `jump_constraints` (`JumpConstraintsW`)

* `PreF env cs := JumpConstraintsT.PreT ∧ EListAt m a1 cs ∧ a2 = cs.length ∧ env.Owned m sp a1 (16 * cs.length)`. `PostF env cs := NewVecE env m m' a0 (jumpLimbs cs)` (`jumpLimbs`: `[c13 + c5 c12, c5 (c13 + 1)]` in limbs; `jumpLimbs_eq`: it is `(jumpConstraintsRust xs).map limbs` for `cs = xs.map limbs`). `Out` and `Stop` as the total contract (`SretVecOut`, `AbortStop`).
* **Why `Owned` of the columns** (P4's pattern (a)): the columns are loaded (template steps 17 to 22) after the prologue's nine saves below `sp`; with only `EListAt` a column could sit in `[sp - 80, sp)` and be overwritten before it is read. With `Owned` (and `rv_sym.heap`), the executor reads the loads from the entry memory directly. Every load precedes the first call, so nothing must survive `alloc` or the products.
* Proof: the total proof's run; the post built by hand (`vec2_at`: the two elements at the fresh buffer, then the header; the buffer apart from `sret`, which `SretPre` puts below `NEXT` at entry or at or above `sp`; `Fresh` from `alloc`'s post and the two products' frames, `NEXT` untouched by the seven stores).
* Site (`sites2.py jumpConstraints`): only `Table::constraints` 5 (tail call, columns `(a2, a3)` of its caller moved to `(a1, a2)`), discharged in `ConstraintsW.total` from its own `PreF`.

### 145 `Table::constraints` (`ConstraintsW`)

* `PreF env cs := ConstraintsT.PreT ∧ (a1.toNat = 4 → EListAt m a2 cs ∧ a3 = cs.length ∧ env.Owned m sp a2 (16 * cs.length))`. `PostF env cs := NewVecE env m m' a0 (constraintsLimbs a1.toNat cs)`; `constraintsLimbs_eq`: `constraintsLimbs t.opcode (cs.map limbs) = (t.constraints cs).map limbs`.
* Proof: opcode 4 tail-calls `jump_constraints` through `JumpF cs` (its extra conjuncts from the conditional, its post is ours); any other opcode stores the empty vector (cap 0, pointer 8, length 0), read back.
* Site (`sites2.py constraints`): `table_sumcheck` 365: `sret = sp + 0x90` (its frame), opcode `x25` the table's, columns `(*(x8 + 0x20), *(x8 + 0x28))` the row's values. `ConstraintsT.PreT` is discharged there today (`TableSumcheckT.cspre_of`, `notes/total-status.md` line 32: the columns a row's values `VecT`). The new conjuncts: `EListAt` of the row's values is the caller's functional knowledge (what its mirror evaluates); `Owned` follows from the values `VecT`'s buffer being below `NEXT` (`BufT` gives `Live`, hence `Owned`, as `DotOwnT.owned_of_live`); the length word is the vector's length.
* Post user: `table_sumcheck` (54) passes the result to `dot` with the constraint powers (`Model.Bus` line 835: `dotRust (…) (table.constraints evaluations)`). Not stated here: the empty result's pointer `8`, which `dot`'s owned-slice precondition needs; it is `ConstraintsOwnT.PostT`'s, and a windowed caller gets it from that total contract (`HoldsT.holds_and`).

### 33 `Form::evaluate`'s `E::sum` (`ESumFormW`)

* `PreF env ts cols := SumPreT ∧ end - ptr = 40 * ts.length ∧ TermsAt env m sp ptr ts ∧ EListAt m col cols ∧ len = cols.length ∧ (cols = [] ∨ Owned m sp col (16 * cols.length))`, where `TermsAt` gives per term its monomial length, its indices as words (`WordsAt` of `ofNat`), each index `< 2 ^ 64`, its coefficient's limbs, and its monomial buffer `Owned` unless empty. `PostF`: `(a0, a1) = sumL cols ts` (`Model.eSum` of `termL`, each term's coefficient folded with `eMul` by its columns, `getD … eZero`).
* **Why `Owned` of the monomials and the column**: they are read inside the loops after `E::mul` calls; `ESumFormT.kept` keeps exactly the words below `NEXT` or at or above `sp` through `MemOk`. The total precondition had only windows (`TermsW`, `TabW`).
* **Why indices `< 2 ^ 64`**: the code checks the index word against the column's length; without the bound an index `i ≥ 2 ^ 64` whose residue is in range would read `cols[i mod 2 ^ 64]` where the Model reads `getD i 0`.
* Proof: `ESumFormT`'s `after`, `inner`, `outer`, `total` with `OInvF` (the sum of the terms before `x20` in `(x18, x8)`) and `IInvF` (also the term's product over the indices before `x24` in `(x10, x11)`). `sumL_succ`, `prod_succ` are the fold steps; `col_val` reads a column entry at the code's `c + (x << 4)`; `kept_at` an owned word through `MemOk`.
* Site: only `Form::evaluate` 146 (`cg.json`), discharged in `FormEvaluateW.total` (`termsAt_keep` across its five frame stores, lowering `top` by 48).

### 146 `Form::evaluate` (`FormEvaluateW`)

* `PreF env ts cols := FormEvaluateT.PreT ∧ a1 = ts.length ∧ TermsAt env m sp a0 ts ∧ EListAt m a2 cols ∧ a3 = cols.length ∧ (cols = [] ∨ Owned m sp a2 (16 * cols.length))`. `PostF`: `(a0, a1) = sumL cols ts`; with `ts = f.terms.map (·.1, limbs ·.2)` and `cols = xs.map limbs` this is `limbs (Model.formEvaluateRust f xs)` (`ESumFormW.sumL_eq`).
* Sites (`sites2.py evaluate`, `sites2.py form_Evaluate`): `table_sumcheck` 420 (terms `(*(x21 - 8), *x21)` a form's, column `*(x8 + 0x20)` the row's values) and `verify_bus_balance` 770 (terms `(x22, x21)` the constant form's, column from `x9 + 8` a table's padding vector). `FormEvaluateT.PreT` is discharged at both today (`TableSumcheckT.fepre_of`, `SideB11.fe_pre`). The new conjuncts: the terms' values from the form's representation (`Spec.Layout.FormIn`'s `TermIn`: `VecAt UsizesAt` of the monomial and the coefficient's `EAt`); the monomial buffers and the column are heap vectors' buffers (`BufT`, below `NEXT`), so `Owned`; the index bound from the Model's forms (layout column indices).
* Post users: 54 (`tableSumcheckRust`'s form evaluations) and 48 (the padding form's value).

## Not done (item 3)

Not attempted for time; each is a larger proof than the five above, and each needs a piece that does not exist yet:

* **186 `stacked_blocks`** (670-line total proof, 5 loops): its pushes go through `Vec<usize>::reserve` (173), whose only functional contract (`ReserveSpec`, partial, windows-free) keeps the buffer **byte-wise** (`Grown`: `getByte`), while the pushed values are words. Needed: a word-from-bytes lemma (`getMem a` from the eight `getByte`s of an aligned `a`), `HoldsT.of_holds` of `ReserveT` with `ReserveSpec` for a functional total `reserve`, and functional total contracts of `qkeccak_slot` and `is_output_lane` (class A partial contracts exist: combine with their totals the same way). Then the push loop's invariant: the vector holds `(List.range c).filter …`.
* **181 `column_kappas`** (1075-line total proof, 2 loops, calls `try_allocate_in` 37 and `reserve` 173): the same `reserve` gap, plus the `keccak_shape` value (`keccakShapeOf`) and the `TABLE_WIDTHS` table's contents (only `InData` today), and the tables' opcodes from `TabT`.
* **200 `Flushes::pair`**: its two pushes append `Form`s by `memcpy` into `Vec<Form>`s grown by `reserve`; a functional post needs the `Form` values (`FormIn`) carried through `reserve`'s byte-wise copy and `memcpy`'s (the same byte/word gap), over `PairFormT`'s `FlushesFormT` footprints.

## Where to look hardest

* `KeccakCellLanesW.PostF` states the `None` value word not at all (correct for the image: the code stores a stale `x6` there); a caller reading only tags and `Some` values loses nothing.
* `JumpConstraintsW.PreF`'s `Owned` and `ESumFormW.TermsAt`'s `Owned` and index bound: new obligations at 145's site 365 and 146's sites 420 and 770, argued above from the callers' total proofs (`BufT` of heap vectors) and the Model's forms, not yet discharged in Lean (54 and 48 are class C/D partially).
* `ConstraintsW.PostF` drops `ConstraintsOwnT`'s empty-pointer fact; `table_sumcheck`'s `dot` needs it, from the total contract.
* `FormEvaluateW` reuses `FormEvaluateT.rd`, whose `hx` asks `x + 8 ≤ top - 48 ∨ top ≤ x`; `hk` derives it from `x < NEXT` with `env.layout` (`heapEnd + 8 ≤ stackLimit`).
* The brief's "over P3's `eSumFormW`, 33, merged": no such module was on the base (`git grep -il eSumFormW` at `9b77fa97d`: only the brief), so 33's functional contract is proved here (`ESumFormW`).

## Round 2 (coordinator: merge the safety head, resolve 33 in favour of track P3, start item 3)

Head `35707b334`. New commits: `e8f44c521` (merge of `formal/rv64mc-safety` at `b27387e03`, which contains `a21fadc5d`), `3e61dea4e` (style), `35707b334` (`GrownWords`).

### 33 resolved in favour of track P3

* **What**: in the merge, `Proof/Field/ESumFormW.lean` is P3's file byte for byte (`git diff b27387e03 HEAD -- formal/rv64mc/Rv64mc/Proof/Field/ESumFormW.lean` is empty). My version of 33 (`sumL`, `TermsAt`, my `eSumFormF`/`eSumFormW` in `Table/LayoutP8P5`) is gone. Row 33 of `notes/status.md` is P3's (`Table/FieldP8P3 eSumFormW`).
* **146 re-proved over P3's contract** (`Proof/Layout/FormEvaluateW.lean`, `Table/LayoutP8P5.formEvaluateF` now takes `Table.FieldP8P3.eSumFormF env hd`). The statement changed to match P3's:
  * `PreF env ts cs := FormEvaluateT.PreT ∧ a1.toNat = ts.length ∧ ESumFormW.TermData env sp a0 ts ∧ EListAt m a2 cs ∧ a3 = ofNat cs.length ∧ env.Owned m sp a2 (16 * cs.length)`. `ts : List (List Word × Limbs)` (P3's monomials are words). The column is owned unconditionally, as P3 asks. Every monomial is owned, empty ones too (`TermData.mown`, with length 0).
  * `PostF := (a0, a1) = Model.eSum (ts.map (tval cs))`, P3's postcondition.
  * The proof is unchanged in shape: `FormEvaluateT`'s run, then P3's `SumFnT ts cs`. Its extra obligations are discharged as follows. The end word is `a0 + ofNat (40 * ts.length)`, from `end_toNat`. `TermData` at the callee's `sp = top - 48` comes from the new `termData_keep`. The column facts are closed by the executor from `Owned` under `rv_sym.heap`.
* **New module beside P3's** (`Proof/Field/ESumFormModel.lean`; P3's file is not edited):
  * `termsW f`: a form's terms as P3 takes them.
  * `eSum_tval_eq f xs (hb : ∀ t ∈ f.terms, ∀ i ∈ t.1, i < 2 ^ 64) : Model.eSum ((termsW f).map (tval (xs.map limbs))) = limbs (Model.formEvaluateRust f xs)`: the link to the Model that my `sumL_eq` gave. The index bound is needed because P3's monomials are words, read back with `toNat`.
  * `termData_keep`: `TermData` is kept across a change that keeps the words below `NEXT` or at or above `top`, and `NEXT`, for a lower `top'`.
* **146's call sites**, compared with round 1:
  * The terms now need P3's `TermData`, so empty monomials need `Owned` of their dangling pointer with length 0 too. That pointer is `8`, which is below `NEXT`.
  * The column needs `Owned` even when empty, again pointer `8`.
  * The index bound has moved from the precondition into `eSum_tval_eq`'s hypothesis.
  * Both sites (`table_sumcheck` 420, `verify_bus_balance` 770) pass heap vectors' buffers.

### README and `notes/status.md`

* **README**: kept both sides. I took the safety head's text and re-added my modules in the `Proof/` bullet (`ESumFormModel` beside P3's `ESumFormW`, the four layout `W` modules, `GrownWords`) and `LayoutP8P5` in the `Table/` list.
* **`notes/status.md`**: the only conflict was row 33, resolved to P3's row. Row 146 was rewritten for the new statement. `awk -F'|' '$2 ~ /^ [0-9]+ $/ {print $2}' notes/status.md | sort | uniq -d` prints nothing, and the same command with `wc -l` prints `230`.

### Item 3: the shared piece

* **A functional total `reserve` is not needed: it already exists.** `ReserveT.ReserveSpecT`'s postcondition is `ReservePost ∧ VecT`. `ReservePost` contains `Grown` when the buffer reallocates, and `Grown` keeps the old buffer's bytes in the new one. `Table/AllocT.reserveUsize` (and the other `reserve*`) instantiate it at the image with `env` only. So `HoldsT.of_holds` with P1's partial `ReserveSpec` would add nothing.
* **`Proof/Runtime/GrownWords.lean`** (`35707b334`):
  * `getMem_eq_of_getByte`: two aligned doublewords are equal when their eight bytes are (from `Core/ReprBytes.getByte_aligned` and `eq_of_forall_extractByte`).
  * `Grown.word`: each doubleword at offset `o` (a multiple of 8, within the old capacity) of the old buffer is the new buffer's at offset `o`. It assumes both buffers are 8-byte aligned and neither wraps.
* **Not started: 186, 181, 200.** What remains for each:
  * **186**: functional total contracts of `qkeccak_slot` and `is_output_lane`, from their class-A partial contracts and total contracts by `HoldsT.of_holds`. Then `StackedBlocksT`'s push loop with "the vector holds `(List.range c).filter …`". The elements are kept across `reserve(1)` by `Grown.word` when it grows, and by `reserve`'s frame (`GrowOut`, the header only) when it does not.
  * **181**: the same `reserve` step, plus the `TABLE_WIDTHS` contents (an `InData` fact today, without its words) and `keccakShapeOf`.
  * **200**: `Form` values carried through `memcpy` and `reserve` into the `Vec<Form>`s.

### Evidence

* Build: `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Layout.KeccakCellLanesW Rv64mc.Proof.Layout.JumpConstraintsW Rv64mc.Proof.Layout.ConstraintsW Rv64mc.Proof.Field.ESumFormModel Rv64mc.Proof.Layout.FormEvaluateW Rv64mc.Table.LayoutP8P5` gives `Build completed successfully (5346 jobs)`. Then `lake build Rv64mc.Proof.Runtime.GrownWords Rv64mc.Table.LayoutP8P5` gives `Build completed successfully (5348 jobs)`.
* Warnings: none from my modules, only the pre-existing `Reverse.lean` and `ESumBlockT.lean` notes. No line over 120 characters in the new or changed files.
* Axioms: the ten remaining `Table/LayoutP8P5` theorems are pinned. `eSumFormF`/`W` were removed from that file and live in P3's `FieldP8P3`.

### Where to look hardest (round 2)

* `ESumFormModel.eSum_tval_eq`'s index bound, which a caller has to supply from the Model's forms.
* `FormEvaluateW`'s `TermData` goal is read at the callee's register `x2`. It is reduced by `simp only [Tactic.rf, Lprog.updReg_apply, …]` to `top - 48` and to `FormEvaluateT.rd_base` for the terms' pointer.

## Round 3 (answering `review-w8p5-R1.md`)

Head `9959741c3`. New commit: `9959741c3`. Note: the header's "Head `a6b92784f`" is superseded by round 2's `35707b334` and now by `9959741c3`.

### R1-1 (important): fixed, by second contracts of 33 and 146

* **Route**: the first option the coordinator gave, second contracts. The second option, deriving the weaker contract from the existing one, is not available: a `HoldsT` with a stronger precondition does not give one with a weaker precondition unless the proof is replayed.
* **The replay is small.** In P3's proof the only use of `TermData.mown` is `outer`'s call of `inner`, in the non-empty branch, where `hl1 : 1 ≤ ts[j].1.length` is in context. The empty-monomial branch goes straight to `after` and reads no word of the monomial.
* **`Proof/Field/ESumFormWE.lean`** (new, beside P3's file; P3's file is unchanged):
  * `TermDataE`: P3's `TermData` with `mown : ts[j].1.length = 0 ∨ Owned …`.
  * `PreFE`: P3's `PreF` with `TermDataE`.
  * `SumFnTE` and `specWE`, with P3's `PostF`.
  * `outerE`: P3's `outer`, copied with `htd : TermDataE` and `(htd.mown _ hj).resolve_left (by omega)` at the call of `inner`.
  * `total`: P3's `total`, copied, over `outerE`.
  * P3's `after`, `inner`, `OInvF` and `IInvF` are reused unchanged.
  * `TermData.toE` and `preFE_of`: the first contract's precondition implies the second's.
* **`ESumFormModel.termDataE_keep`**: `termData_keep` for `TermDataE`. An empty monomial's range is empty, so `own` is vacuous for it, and `mown` stays `.inl`.
* **`Proof/Layout/FormEvaluateWE.lean`**: `PreF` is `FormEvaluateW.PreF` with `TermDataE`, and the postcondition is `FormEvaluateW.PostF`. `EvalF`, `specW` and `total` are `FormEvaluateW`'s proof over `SumFnTE` and `termDataE_keep`. `preF_of` shows the first contract's precondition implies this one's.
* **Table** (`Table/LayoutP8P5`): `eSumFormFE` (from `ESumFormWE.total` with `FieldT.eMul` and `RuntimeT.panicBoundsCheck`), `eSumFormWE`, `formEvaluateFE` (over `eSumFormFE`), `formEvaluateWE`. Hypothesis: `clmul table`. Axioms pinned.
* **Ledger and README**: row 146 now names `formEvaluateWE`/`FE`, and says why the first contract is unusable at the sites. The README names `ESumFormWE` and `FormEvaluateWE`.
* **Precondition at the sites** (`table_sumcheck` 420, `verify_bus_balance` 770). For each conjunct, the fact that discharges it:
  * `FormEvaluateT.PreT`: as today. The facts are `TableSumcheckT.fepre_of` at 420 and `SideB11.fe_pre` at 770. At 770 the terms are `block_form`'s (see R1-6).
  * `a1.toNat = ts.length`: the terms vector's `vecLen` (`FormT`'s `VecT` at the form, or `FormIn`'s `VecAt.len_eq`), with `ts` the caller's ghost list.
  * `TermDataE`, field by field, for each term `j` at `q + 40 j`:
    * `bnd`: the terms buffer's window (`FormT`'s `VecT`/`BufT`, `InWin` below `2^64`).
    * `mono`: the monomial's elements (`Spec.Layout.TermIn`'s `VecAt UsizesAt … t.1`, `elems`; `UsizesAt` is `WordsAt` of `ns.map ofNat`, so P3's words are `ns.map ofNat`).
    * `mlen`: `VecAt.len_eq` (the monomial header's `len` at offset 16).
    * `mown`:
      * if the length is `0`: the left disjunct;
      * if not: `TermsT`'s `VecT … 8` gives `BufT cap ptr 8 = cap = 0 ∨ Live …`, the first ruled out by `len ≤ cap` and `len ≠ 0`, so `Live m ptr (8 cap)` with `8 len ≤ 8 cap`, hence `Owned`. Equivalently from `TermIn`'s `BufIn lo hi q cap 8`, `Region` in the heap region `[lo, hi)` below `NEXT`.
    * `c0`, `c1`: `TermIn`'s `EAt m (a + 24)` (`Layouts.VecUsizeE.f1 = 24`).
  * `EListAt m a2 cs`: the column vector's elements (the caller's functional knowledge of the row values or the padding).
  * `a3 = ofNat cs.length`: that vector's `vecLen`.
  * `Owned m sp a2 (16 * cs.length)`: see R1-3.

### R1-2 (nit): fixed

Row 146 now says "for monomial indices below `2^64` (`eSum_tval_eq`; a form-index invariant over the Model's form builders is owed to discharge that bound)".

### R1-3 (nit): fixed in this defence and in row 146

The column's ownership is not discharged from an empty pointer. At both sites the column is non-empty: at 420 it is the row's `evaluations` (`next_scalars(table.width())`), at 770 it is `layout.tables[block.owner].padding`. Both have length `TABLE_WIDTHS[opcode]`, which is positive (`tableWidthsRust`; only `InData` at the image today, so this comes from the caller's Model knowledge). A non-empty vector's `BufT` is `Live`, hence `Owned`. Round 2's "pointer `8`" argument for an empty column, and round 1's for empty monomials, were wrong: no representation states that pointer.

### R1-4 (nit): not done (optional)

`ConstraintsW.PostF` still leaves out the empty result's pointer and `VecT`. A caller combines `ConstraintsOwnT.SpecT` with `constraintsW` (`HoldsT.holds_and`). Its precondition contains `ConstraintsT.PreT`, so both preconditions are met.

### R1-5 (nit): corrected

* `Table/LayoutP8P5` had 10 theorems at `a6b92784f` (round 1's "12" was wrong) and 8 at `35707b334` (round 2's "ten" was wrong).
* It now has 12 (`grep -c '#print axioms'` gives 12): `keccakCellLanesF`/`W`, `jumpConstraintsF`/`W`, `constraintsF`/`W`, `formEvaluateF`/`W`, `eSumFormFE`/`WE`, `formEvaluateFE`/`WE`.

### R1-6 (nit): corrected

At 770 the terms are `block_form`'s: `constant(side_beta)` (the term with the empty monomial `vec![]`), then `add_scaled` of each coordinate (`bus.rs:225-233`), not "the constant form's". The column at `x9 + 8` is `layout.tables[block.owner].padding`.

### Evidence

* Build: `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Field.ESumFormWE Rv64mc.Proof.Field.ESumFormModel Rv64mc.Proof.Layout.FormEvaluateWE Rv64mc.Table.LayoutP8P5 Rv64mc.Proof.Runtime.GrownWords` gives `Build completed successfully (5352 jobs)`.
* Warnings: none from my modules.
* Line lengths: none over 120 characters in the new or changed files, counted in characters.
* Ledger: 230 index rows, `uniq -d` empty.
* P3's file: `git diff b27387e03 HEAD -- formal/rv64mc/Rv64mc/Proof/Field/ESumFormW.lean` is empty.

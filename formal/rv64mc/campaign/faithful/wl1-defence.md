# Defence: wave L1 (track L, first wave)

- **Worktree / branch:** `leanVM-t14`, `formal/rv64mc-faithful-wl1`.
- **Base:** `aadb65608` (the waves' base); batch I's `capture.py` fix merged at `9002b940f` (`ade1f7dcf`, Python and docs only).
- **Head:** the commit that adds this file and the `status.md` rows, on top of `ddcf5a3e0`; `formal/rv64mc-faithful` merged at `3f96fe913` (T1, F1, and the `WFcommon` rules of W1, T2 and §13).
- **Brief:** wave L1 of `waves.md` 3.6: `col`, `prod`, `Form::add_scaled`, `Vec<Form>::spec_extend`, `[&[Form]]::concat`, `drop<Vec<BusBlock>>`, `drop<Layout>`; the map of `tables`; freeze `AddScaledC` at the start; follow `WFcommon.md`; fuzz first; measure the cost per allocator site above `Bytecode::new`.
- **Commits, oldest first** (first parent):
  - `bbac9f0243` feat(formal): rv64mc faithful L1 contracts and the layout representations (wave L1)
  - `0bf3c795b7` docs(formal): rv64mc faithful map of tables (wave L1)
  - `e77035ccaa` test(formal): rv64mc capture fuzz of wave L1's contracts at every call on the fixtures (wave L1)
  - `9002b940f0` Merge commit 'ade1f7dcf' into formal/rv64mc-faithful-wl1
  - `bf48c4f1ec` test(formal): rv64mc re-vet of wave L1's contracts with batch I's fixed capture.py (wave L1)
  - `a5c066a05c` Merge commit '48a135af9' into formal/rv64mc-faithful-wl1
  - `20c9bfbfcd` feat(formal): rv64mc faithful drop<Vec<BusBlock>> and drop<Layout> at the image (wave L1)
  - `f226a6f9ee` fix(formal): rv64mc faithful SpecExtendPre: the old elements' blocks in use, not owned, apart from the header (wave L1)
  - `322d0cd067` feat(formal): rv64mc faithful col and prod at the image (wave L1)
  - `83adc4b346` perf(formal): rv64mc faithful prod under 1M heartbeats per declaration (wave L1)
  - `3f96fe913e` Merge branch 'formal/rv64mc-faithful' into formal/rv64mc-faithful-wl1
  - `fe4df18e4e` refactor(formal): rv64mc faithful L1 callees as imports of T's and F's merged contracts (wave L1)
  - `301fd2c292` feat(formal): rv64mc faithful Form::add_scaled parts (wave L1, in progress)
  - `ddcf5a3e09` feat(formal): rv64mc faithful Vec<Form>::spec_extend parts (wave L1, in progress)

The lead froze every statement, wrote the capture contracts and ran the fuzz; five forks of the lead (the map, the drops, `col`/`prod`, `spec_extend`/`concat`, `add_scaled`) did the map and the proofs; none committed. Every Lean command of the wave ran through a two-slot pool nested in the host's slots (`scratchpad/run-wl1/wl1-lean.sh`), so the wave never had more than two Lean builds at once.

## 1. The freeze (`bbac9f024`)

### 1.1 Track L's representations (`Shared/Repr/Layout.lean`, waves 2.2)

- **What.** `TermAtH`, `FormAtH`, `FormsAtH`, `FormVecsAtH`, `FormSliceAtH`, `FlushesAtH`, `TableAtH`, `BusBlockAtH`, `OptPlacementAtH`, `LayoutAtH`, all over `Repr/Vec.lean`'s `VecAtH` (track T's), every offset `GenF.Layouts`', every value the Model's (`Rv64mc.Model.Layout`: the statement's `Form`, `Flushes`, `BusBlock`; `TableRust`, `LayoutRust`). A coefficient is `EAtH` of `Model.limbs c`. A slice owns no buffer, only its elements' blocks. `OptPlacementAtH` reuses the legacy, Env-free `Spec.Layout.OptPlacementAt`.
- **Why.** The block list a value owns is `VecAtH`'s (buffer, then elements'), so callers name it in live sets (`live' ~ bufs ++ live.diff own`). The alternative, the drop's own order, would force every allocating contract to list blocks in free order, which no allocator call produces.
- **Claims.** Every offset used is a `GenF.Layouts` constant; `LayoutAtH` reads `Layout`'s eleven fields at 0, 24, 48, 72, 96, 120, 144, 152, 160, 168, 176(+0, +8).

### 1.2 The contracts

| contract | module | function | shape | value | P = D |
| --- | --- | --- | --- | --- | --- |
| `AddScaledC` (frozen, shared) | `Shared/Contracts/Layout` | `Form::add_scaled` | alloc, owns `self` | `addScaledRust f g (ofLimbsW (a2, a3))` | `growsP 40 cap (len f + len g) + monoCost g` |
| `ColC` | `Layout/Defs` | `col` | alloc | `colRust a1 a2` | `alignSize 8 + alignSize 40` |
| `ProdC` | `Layout/Defs` | `prod` | alloc | `prodRust a1 a2 a3` | `alignSize 16 + alignSize 40` |
| `SpecExtendFormC` | `Layout/Defs` | `Vec<Form>::spec_extend` | alloc, owns the buffer | `fs ++ src` | `reserveP cap len k + Σ cloneCost` |
| `ConcatFormC` | `Layout/Defs` | `[&[Form]]::concat` (three slices) | alloc | `s0 ++ s1 ++ s2` | `bufCost 24 total + Σ cloneCost` |
| `DropBBSpecT` | `Drop/DropGlueVecBusBlockDefs` | `drop<Vec<BusBlock>>` | consume, `D = 0` | blocks `bbB` freed | none (no stop) |
| `DropLayoutSpecT` | `Drop/DropGlueLayoutDefs` | `drop<Layout>` | consume, `D = 0` | blocks `layoutB` freed | none (no stop) |

- **Two-sided.** None of the five Model functions fails (`colRust`, `prodRust`, `addScaledRust`, list append), and the Rust panics only through the allocator (`allocate_first_fit` failing, `grow_one`'s or `do_reserve`'s capacity overflow, `concat`'s length check): every stop is `HeapStop` (`a0 = 2 ∧ ¬ Room τ P`), no `Fail`. `concat`'s `capacity_overflow` branch is unreachable under `ConcatPre`: every slice lies in a window, so the total is below `2^32`.
- **Ownership.** `AddScaledPre` says `FormAtH m a0 f own`: `own` is exactly `self`'s blocks (a larger `own` would let the post claim frees the code never does). `SpecExtendPre` pins `own` to the buffer by memory (`oldBlocks cap ptr 24`), since `own ++ ebs` alone would not determine the split. Borrowed arguments' blocks are in use, not owned, and apart from the header the callee writes (Rust's aliasing rule, stated).
- **Peaks** charge `alignSize` per allocation and never credit a free (a freed buffer may not be reused by first fit). Growth is geometric (`growsP`: `grow_one`'s chain `max (2 c) 4`, `do_reserve`'s `max (max (2 cap) (len + k)) 4`), not a regrowth per push. `D = P` throughout: a summary bound, valid because every block new at return was allocated during the call.
- **Drops.** In `DropSpecT`'s shape (P1's, consumed as is), blocks by a function of memory in free order: `bbB = vecB 48 formsB`, `layoutB` (per table: padding, push `vvB`, pull `vvB`; the tables' buffer; push, pull, count `bbB`; placements' and heights' buffers). The bridge from `LayoutAtH`/`FormsAtH` to these lists (equal up to order, so `live.diff` agrees on a duplicate-free live set) is left to the wave that first needs it (L3's `build_layout`).
- **Stores need `DstOk` or ownership** (`WFcommon.md`'s rule from wave W1, checked after it landed, no contract changed): every region a contract's code stores through is the `HdrH`-placed header or result slot (`HdrH`'s stack case is `DstOk`'s; its heap case, a block in use, is stronger than `DstOk`'s heap range), an owned block (`self`'s buffer and monomials, `spec_extend`'s buffer, the drops' blocks, where `deallocate` writes the hole headers), or a block the call allocates. `other`, the source slices and `concat`'s slice array are only read.
- **Alignment and `OffFree`** (`WFcommon.md`'s rules from T2, checked after they landed, no contract changed): every buffer the code reads with doubleword loads is a block of a value's block list (`BufH`), and every such list is in use in `Pre` (`own` with `HeapPre`'s `own ⊆ live`, or an explicit `∈ live`), so `Canon.block` gives `8 ∣ addr` and the block is in use; every header, slot and borrowed slice the code writes or reads across its allocations is placed by `HdrH`/`SrcH`: 8-aligned, on the caller's stack or inside a block in use, which is `OffFree`.
- **Returned `Form`s are 8-aligned for B's `FormEvalPre`** (the coordinator's note from track B, no statement changed): every post names all the result's blocks (`FormAtH`/`FormsAtH`'s list: `bufs`, or `bufs ++ ebs` for `spec_extend`) and puts them in the live set of `HeapPost`'s `AllocAt` (`live' ~ bufs ++ live.diff own`; `ebs` are in use and not owned, so `PostRel` keeps them), so `Canon.block` gives `8 ∣ addr` for each. A one-line lemma turning this into B's alignment conjunct is not written (open item).
- **T2's three review rules** (checked, no contract changed). (1) `HdrH`'s stack case lies at or above `sp ≥ stackLimit`, above the allocator's static (`heap + statSize ≤ stackLimit`), and its heap case inside a block in use, so it never meets the static. (2) No L1 loop is bottom-tested on an empty input: `add_scaled` tests `other.len = 0` first (label 17), `spec_extend` tests `begin = end` before reading (label 30), a `Form` of no terms (label 57) and a monomial of length 0 (label 94) before cloning, and the binary search runs only at size 2 or more; `concat` has no loop (three fixed `spec_extend` calls), and an empty slice reaches `spec_extend` as `begin = end` with its dangling pointer never read (`SrcH`'s `n = 0` case; `FormSliceAtH` of `[]` holds at any pointer). (3) What a caller passes again is kept: the `Form`/vector written is restated at the same header by the post (`FormAtH`/`FormsAtH m' (regs .x10)`), and a borrowed argument (`other`, the source slices, `concat`'s array) lies on the caller's stack or in blocks in use the call does not own, which `HeapW`'s frame and `PostRel` keep word for word.
- **Callee hypotheses** not yet in the base: `ClmulC`, `EPowC` (track F, `formal/rv64mc-faithful-wf1` `ed4b1d0c9`), `MemmoveGH`, `MemcmpH` (track T, `formal/rv64mc-faithful-wt1` `e5e08df55`), transcribed verbatim in `Layout/Callees.lean` under `Rv64mc.ProofF.Layout.Hyp`, **flagged for reconciliation** (the lead swaps in the owners' and deletes the module). `MemcpyGH` is batch I's.
- **Evidence.** `lake build Rv64mcFaithful.ProofF.Layout.Defs Rv64mcFaithful.ProofF.Layout.Callees Rv64mcFaithful.ProofF.Drop.DropGlueLayoutDefs`: rc 0.

## 2. The fuzz (`e77035cca`, re-vetted `aa461bcbd`)

- **What.** `contract-fuzz/contracts/layout.py`: the seven contracts, `Pre` (placements, ownership, apartness, every length within its capacity), the value against Python ports of the Model (`colRust`, `prodRust`, `addScaledRust` with `partitionPointRust` over `field.e_mul`, `gpowRust` by square and multiply), the blocks returned (`bufs`), owned (`own`), the peak and drift, and the stop (`stop_exact` at the peak). `run_wl1.sh` reruns everything.
- **Evidence.** With batch I's fixed `capture.py` (stops, own frames, windows, the calling convention): `run_capture_l1_1103.log`, 72 runs (36 fixtures and one flip each): `55544 calls checked, 0 failures` (`AddScaledC` 23,384, `SpecExtendFormC` 13,536, `ColC` 9,408, `ProdC` 4,704, `ConcatFormC` 4,320, `DropBBSpecT` 144, `DropLayoutSpecT` 48). Negative controls, each caught: `l1-col-off1` (294 failures), `l1-as-weight` (148), `l1-se-drop` (282), `l1-drop-own` (8), all on `chain4-rate1-flip`; `l1-P-low` (every `P` and `D` lowered by 8) on the twelve honest fixtures, 7,328 failures.
- **Not covered.** No allocation fails on the fixtures, so no stop of these contracts is ever exercised (the hook is wired, but only the proofs check the stop). No random-state run (`fuzz.py`): none of the seven has a leaf's interface (each calls the allocator).

## 3. `SpecExtendPre` corrected (`f226a6f9e`)

- **What.** `SpecExtendPre` gains `∀ b ∈ ebs, b ∈ live ∧ b ∉ own ∧ <apart from the header>`.
- **Why.** As frozen, it never put the old elements' blocks in the live set: a vector whose elements' buffers lie in free holes met it, the clones' `allocate_first_fit` could take those holes and overwrite them, and `SpecExtendPost`'s `FormsAtH m' a0 (fs ++ src) …` would fail. Found by the `spec_extend` proof; the fuzz had not caught it because every fixture's vector is well formed. Track-internal contract, no other user (concat's calls meet it: its `ebs` are its own fresh clones).
- **Evidence.** Capture with the conjunct: `run_capture_l1_1105.log`, `72 runs, 56284 calls checked, 0 failures`. `lake build Rv64mcFaithful.ProofF.Layout.Defs …SpecExtend.{Head,Exit,Store}`: rc 0.

## 4. The proofs

### 4.1 `drop<Vec<BusBlock>>`, `drop<Layout>` (`20c9bfbfc`): closed

- **What.** The two drop templates differ only in the shift immediates of the outer stride (`waves.md` asked to check this first): `Drop/DropGlueVecVecForm/Tmpl.lean`'s `tmplG L k` (shifts `k`, `k + 1`), with `tmpl_vv : tmpl L = tmplG L 3` and `tmpl_bb : BusBlock.tmpl L = tmplG (bbLink L) 4` by `rfl`. P1's proof generalised over `k` (outer stride `os k = 3 · 2^k`): `totalG`; `total` keeps its exact statement as `totalG (k := 3)`, `total_image` unchanged; `bb_total` is `totalG (k := 4)`. `drop<Layout>`: the tables loop (padding, push, pull) and the tail (tables' buffer, three bus sides, placements, heights), the sub-drops through `DropSpecT`/`DropBBSpecT` as hypotheses in `layout_total`, plugged at the image.
- **Theorems** (namespace `Rv64mc.ProofF.Drop.VecVecForm`): `bb_total_image (env) (hae : env.alloc = AllocEnv.image) (hn : GenF.Needs.Core.Ptr.DropGlueVecBusBlock ≤ need) : DropBBSpecT env (liftProg GenF.fns) GenF.Idx.Core.Ptr.DropGlueVecBusBlock need` (need 208); `layout_total_image (env) (hae) (hn : GenF.Needs.Core.Ptr.DropGlueLayout ≤ need) : DropLayoutSpecT env (liftProg GenF.fns) GenF.Idx.Core.Ptr.DropGlueLayout need` (need 272). Open: `hae` only.
- **Evidence.** `lake build …DropGlueLayoutImage …DropGlueVecBusBlockImage …DropGlueVecVecFormImage`: rc 0; pins `[propext, Classical.choice, Quot.sound]`. Heartbeats: `totalG` 228,810 (P1's 350,000 raise unchanged), `layout_total` 84,126, the rest under the default.

### 4.2 `col`, `prod` (`322d0cd06`, `83adc4b34`): image, `EPowC` open

- **Theorems.** `Layout.Col.total_image (env) (hae) (hn : GenF.Needs.Verifier.Layout.Col ≤ need) (hP : EPowC env (liftProg GenF.fns) GenF.Idx.Verifier.Field.E.Pow GenF.Needs.Verifier.Field.E.Pow) : ColC env (liftProg GenF.fns) GenF.Idx.Verifier.Layout.Col need`; `Layout.Prod.total_image` the same for `ProdC`. Each `total` is an exact per-ghost `spec` (`∀ h live, HoldsTH … (AllocAt m h live ∧ HdrH …) PostX … StopX`) turned into the summary by `HoldsTH.of_forall`; `allocate_first_fit` and `halt` by their image theorems.
- **Heartbeats** (`#count_heartbeats`, `Elab.async false`): `Col.Tail.tail` 987,400 (raise 1.5M), `Col.spec` 489,065 (750k); `Prod.Tail.tail` 760,281 (1.15M) after packing 31 side facts as `True → …` (it was 1,238,444), `Prod.spec` 534,833 (800k) after a cut at label 29 (`Prod.mid`, 113,148).
- **Shared:** `Layout/FormLemmas.lean` (a one-term `FormAtH` from memory, fresh-block and store lemmas).

### 4.3 `Form::add_scaled`: parts, not composed

Proved part modules (`Layout/AddScaled/`, every one builds rc 0, no `sorry`, no raise): `Model` (the fold cut `pre`, `capTo`, `growsP_succ`, `cmpFrom`), `Defs`, `Cmp`, `Probe`, `Search`, `Last`, `Tail` (the equality test through `MemcmpH`), `Head` (labels 81 to 166, one term's search to INS/UPD), `Update` (the coefficient update, three `ClmulC`), `Bytes` (word reads from per-byte copies), `Clone` (the `aff` site and `memcpy`), `Grow` (three `ClmulC`, `grow_one`), `Shift` (`memmove`), `Write`, `Insert` (clone, grow, shift, write composed), `InsertForm` (`arr_insert`, `addTermRust_ins`), `Loop` (`ppIdx_map`, `addTermRust_upd`, `newCoef_limbs`, `cap_step`, `hi_step`). `FieldCopy.lean` copies F's `eMul_eq_halves`/`field_norm` (now merged in `Shared/Lemmas/FieldBlocks.lean`): **flagged**, to be replaced by the import. **Not done:** the invariant at label 81 and one iteration over `head`, `update`/`insert`; the loop by induction; prologue, epilogue, `total`, `total_image`. No counterexample to `AddScaledC` came up.

### 4.4 `spec_extend`: parts, not composed; `concat` not started

Proved (`Layout/SpecExtend/`, rc 0): `head_ok` (pc 100, a form's clone starts: the terms' buffer site, `¬ Room` stop), `store_ok` (pc 76, a clone stored), `exit_ok` (pc 254 to return, the post), and the inner step's pieces `TermStore`, `MonoClone` (the inner `aff` site and `memcpy`), `Next` (`term_next`, `mcost_succ`), `SrcTerm`; `Layout/CloneLemmas.lean` (`ArrH`, `VecAtH.arr`/`of_arr`, `formAtH_move`). The parts are stated over `SpecExtendPre'` (the corrected `SpecExtendPre` before §3), equivalent to today's `SpecExtendPre` (a bridge lemma is still to write). **Not done:** `inner_ok`'s continuations (its executor run closes all 69 side goals under 1M heartbeats; the continuations hit a kernel deep recursion matching the stored memory against `term_next`'s; work in progress kept outside the tree, `scratchpad/run-wl1/Inner.wip.lean`), the inner and outer loops, the entry with `do_reserve`, `total`, `total_image`; `concat` (its proof needs only `SpecExtendFormC` and one `aff` site).

### 4.5 The callee hypotheses that became imports (merge of `formal/rv64mc-faithful`, `3f96fe913`)

`Layout/Callees.lean` no longer copies anything: `Layout.Hyp.ClmulC`, `EPowC`, `EPowPost` are `export`s of track F's `Shared/Contracts/Field.lean`, and `Layout.Hyp.MemmoveGH`, `MemcmpH` of track T's `Shared/Contracts/Mem.lean` (`MemcpyGH` through `BytecodeNew/Cut.lean`'s export of T's). Still a copy: `Layout/AddScaled/FieldCopy.lean` (above).

## 5. The cost, per function and per allocator site

Lines of Lean (`wc -l`), allocator sites as `waves.md` 3.6 counts them; "site lines" is what the workers attributed to handling the sites (the call, its `AllocAt`/frame facts, the stop), estimated, not line-exact.

| function | instr. | sites | lines | lines / instr. | site lines (per site) | wall time |
| --- | --- | --- | --- | --- | --- | --- |
| `col` | 68 | 2 | 751 (+ 121 shared `FormLemmas`) | 11.0 | about 130 (65) | about 6.5 h (kernel deep recursion) |
| `prod` | 78 | 2 | 659 | 8.4 | about 70 (35) | about 1.5 h + 0.2 h cut |
| `drop<Vec<BusBlock>>` | 122 | 4 | 77 + 301 template + 159/85 changed in P1 | 0.6 new (3.1 with the template) | about 19 | 0.2 h |
| `drop<Layout>` | 96 | 4 (+ 5 sub-drops) | 1,334 | 13.9 | about 150 (90 counting the sub-drops) | 1.7 h |
| `add_scaled` (parts) | 325 | 2 | 3,066 so far | 11 (pure register parts), 4 (parts with calls) | `aff` 89, grow 138, at the call site only | about 8 h over five forks |
| `spec_extend` (parts) | 146 | 3 | 2,162 so far | - | `aff` about 60 to 75 each at the call site; `do_reserve` not reached | about 6 h |

**The rate the waves' re-projection needs.** At the call site, a summary-post allocator site cost 35 to 150 lines, median about 75 (col 65, prod 35, drop<Layout> 90 to 150, add_scaled 89 and 138, spec_extend 60 to 75), against the plan's 60 and P1's 150. The plan's figure holds for straight code with fixed sizes (col, prod); sites inside loops cost more, because the loop invariant must carry the live set's permutation and the running top bound (`hi_step`, `growsP_succ`, `Next.term_next`), and that composition is not yet finished in either loop function, so their per-site cost will rise. Over whole functions, the four finished ones cost 3,243 lines for 12 sites (270 a site, 8.5 a line an instruction, including everything else). Two costs dominated that the plan did not price: kernel deep recursion on long `setMem` chains (col: most of its 6.5 h; workaround: fold the memory before unifying, close `AbiRegs` per component, pack facts as `True → …`), and context exhaustion of the workers on the loop functions (add_scaled needed six successive forks).

## Not done

- `add_scaled`: the loop at label 81 and its iteration, prologue, epilogue, `total`, `total_image` (§4.3). The cut predicates at each remaining boundary are in the parts' docstrings (`Loop.lean`, `Insert.lean`).
- `spec_extend`: `inner_ok`'s continuations (obstacle: kernel deep recursion in matching memories), the loops, the entry with `do_reserve`, `total`, `total_image`; the bridge `SpecExtendPre → SpecExtendPre'`.
- `concat`: not started (its statement is fuzzed).
- `AddScaledC`'s `P_le` at the allowance (`waves.md` 6, 2 MB, `Layout/AddScaledBudget.lean`): not written.
- The bridges from `FormsAtH`/`LayoutAtH` to the drops' block functions (equal up to order), and from L's posts to B's `Form` alignment conjunct: not written.
- The map's cut predicates are not yet frozen or fuzzed with `capture.py --cut` (`WFcommon.md` §13 asks it before `tables`' parts).
- Lines over 120 characters in the unfinished parts (`AddScaled/Probe`, `Last`, `Cmp`, `Head`, `Grow`, `Shift`, `Update`; `SpecExtend/Site`, `Exit`, `Head`; `CloneLemmas`): to fix in the golf pass before their functions' commits. Long lines remain in P1's `Drop/DropGlueVecVecForm/Inner.lean`, `Mid.lean`, `State.lean` (two lengthened by the generalisation).

- Batch A0's allocator-site contracts (`hra.site`, `haff.site`, `hdea.site`, `hG.site`, `AllocNew`) landed after these proofs; none of L1's proofs uses them, so the per-site figures of §5 are without them. The remaining `add_scaled` and `spec_extend` work and `concat` should adopt them, and measure `GrowSpecT.site` on `add_scaled`'s grow.

## Where to look hardest

- `AddScaledC`'s peak `addScaledP`: `growsP` charges each regrowth along `grow_one`'s chain to `|f| + |g|` terms and one clone per term of `other`; no free is credited. The proof's `hi_step` matches it step by step, but the composition is not done.
- `SpecExtendPre`'s correction (§3), and whether any other `Pre` of the wave leaves a value's blocks out of the live set (I checked: `AddScaledPre` (`FormAtH m a0 f own`, `own ⊆ live`), `ConcatPre` (`∀ b ∈ sbs, b ∈ live`), the drops (`B ⊆ own`)).
- The generalisation of P1's drop (`Tmpl.lean` and `totalG`): the statement of `DropSpecT`, `total` and `total_image` is unchanged, but P1's internal lemmas changed signature.

# Defence: wave 8, track P5 (layout), batch 2

Worktree `/home/devops/leanEthereum/leanVM-t4`, branch `formal/rv64mc-partial-p5b`. Base `9beff5588`. Head `46a8ddbce`. Commits:

* `fa5675044` feat(formal): `qkeccak_slot` (184), `is_output_lane` (185) functional and windowed (`Table/LayoutP8P5b`)
* `051c20252` feat(formal): `stacked_blocks` (186) (`Proof/Layout/StackedBlocksBlocks.lean`, `StackedBlocksW.lean`)
* `c8f4ac87f` feat(formal): `column_kappas` (181) (`Proof/Layout/ColumnKappasVals.lean`, `ColumnKappasW.lean`)
* `e8f1ebc21` feat(formal): `Flushes::pair` (200) (`Proof/Layout/FormInKeep.lean`, `PairW.lean`)
* `46a8ddbce` feat(formal): `Form::term` (167) windowed

Paths below are relative to `formal/rv64mc/`.

## Claims common to the batch

* Only new Lean files: `git diff 9beff5588 --name-status` lists `A` for the seven Lean files and `M` only for `README.md` and `notes/status.md`. No existing statement, spec or proof changed.
* No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by` (grep of the seven files: empty). No line over 120 characters (counted in characters with Python), no en- or em-dashes.
* One raised `maxHeartbeats`: `ColumnKappasW.apathF`, `300000`, with a comment saying why (it is `ColumnKappasT.apath`'s run plus the kappas carried through the scratch's stores and `reserve`). Measurement (commit message): fails at the default 200000 with a whnf timeout, passes at 300000 (and at 800000).
* Every `Table/LayoutP8P5b` theorem (12: `qkeccakSlotF/W`, `isOutputLaneF/W`, `stackedBlocksF/W`, `columnKappasF/W`, `pairF/W`, `termF/W`) pins `[propext, Classical.choice, Quot.sound]` by `#guard_msgs in #print axioms`. Hypotheses: none (184, 185), `hnext`/`hend` (186, 200, 167), those and `TABLE_WIDTHS` as `DataRef.InData` (181, exactly as `LayoutT5a.columnKappas`; discharged at the image by `EnvFacts.hck`).
* Build, after the last edit, from `formal/rv64mc`: `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Layout.StackedBlocksBlocks Rv64mc.Proof.Layout.StackedBlocksW Rv64mc.Proof.Layout.ColumnKappasVals Rv64mc.Proof.Layout.ColumnKappasW Rv64mc.Proof.Layout.FormInKeep Rv64mc.Proof.Layout.PairW Rv64mc.Table.LayoutP8P5b` -> `Build completed successfully (5444 jobs).` The only warnings are the pre-existing `Proof/Field/Reverse.lean` module-system notes.

## Item 1: 184 `qkeccak_slot`, 185 `is_output_lane`

* **What**: `Table/LayoutP8P5b.qkeccakSlotF := LayoutLeafT.qkeccakSlot`, `qkeccakSlotW` by `holds_stop_code` (default stop, vacuous); the same for `isOutputLane`.
* **Why not `HoldsT.of_holds`**: their total contracts (`QkeccakSlotT.specT`, `IsOutputLaneT.specT`) are already `HoldsT … (fun _ _ => True) QkeccakSlot.Post` (`IsOutputLane.Post`), the class-A partial postconditions. `of_holds` with the partial contracts would only duplicate the post. The `F` theorems restate them under the batch's naming.
* Pre: `True` (and the windows in `W`). Post users: `stacked_blocks` (186), below, which uses exactly these posts through the total contracts.

## Item 2: 186 `stacked_blocks` (`StackedBlocksW`)

* **Spec**: `PreT` unchanged (`StackedBlocksT.PreT`: `sret` a caller's, in a window, aligned). `PostF env regs m r' m' := PostT ∧ vecLen m' sret = ofNat |blocksOf regs| ∧ UsizesAt m' (vecPtr m' sret) (blocksOf regs)`, `blocksOf regs := Model.stackedBlocksRust (regs .x11).toNat`. `SpecF` (`HoldsT`, `SretVecOut`, `AbortStop`), `specW` (`HoldsW`) by `holds_abort_code`.
* **Proof**: `StackedBlocksT`'s parts re-run (`exitF`, `emptyF`, `store1F`, `pushF`, `firstF`, `total`), reusing its lemmas (`hdr3`, `push_mem`, `after_resv1`, `init1`, `keep_none`, `saved_ok`, …). Invariants: first loop `FInvF` adds `stackedBlocksRust c = []`; push loop `PInvF` adds `Blocks M top (stackedBlocksRust c)` (`StackedBlocksBlocks.Blocks`: length word and element `j` at `ptr + 8j`). Column test from the callees' posts: `skip_q`/`keep_q` (`OptUsizeRet` tag 1 or not), `skip_o`/`keep_o` (`ofBool`). Steps: `blocks_frame` (calls with `out` outside the heap keep words below `NEXT`), `blocks_grown` (`reserve(1)` of the full vector, by `GrownWords.Grown.word`, which batch 1 left unused), `blocks_push`, `blocks_init`, `blocks_sret` (the result's three stores at an `Owned` slot keep the fresh buffer). Model step `stackedBlocksRust_succ`, `succ_keep`, `succ_skip`.
* **Pre at the site** (`sites2.py stackedBlocks`: `stack` 16, `a0 = sp + 0`, `a1 = x12` the kappas' length): unchanged from the total contract, already discharged in `StackT`.
* **Post user**: `stack` (182, class D): `stackRust` maps the blocks through `kappas.getD` and zips with offsets; the post gives each block column as a word `ofNat c` with `c < columns < 2^64`, and the length.
* **Patterns**: no input read after a write (only registers are inputs); no transcript.

## Item 3: 181 `column_kappas` (`ColumnKappasVals`, `ColumnKappasW`)

* **Spec**: `PreF env ops := PreT ∧ ops.length = a2 ∧ (∀ j < |ops|, (m.getMem (a1 + 80 j + 72)).toNat = ops[j]) ∧ tables apart from sret ∧ heights apart from sret`. `PostF env ops := PostT ∧ vecLen = ofNat |K| ∧ UsizesAt m' (vecPtr m' sret) K` with `K = kaps m regs ops |ops| = kapsOf lm lb ks hs ops`, `lm = a3`, `lb = a4`, `hs = wordsOf m a5 a6` (the heights at entry), `ks = (keccakShapeOf hs).logSteps + 6`. `ColumnKappasVals.columnKappasRust_eq`: `Model.columnKappasRust ts lm lb hs = kapsOf lm lb ks hs (ts.map opcode)` (slot bits 6 by `slotBits_twelve`).
* **Why the opcodes as `toNat` of the read word**: the code checks the opcode word against 6 and the heights' length; stating `toNat = ops[j]` makes `ops[j] < 2^64`, so the Model's `getD ops[j]` and the code's index agree.
* **Why sret apart from tables and heights** (P4's pattern (a)): both are read in every pass of the outer loop, after the result's stores could reach `sret` only at the end; `MemOk`'s frame keeps words below `NEXT` outside `sret`'s 24 bytes (`entry_keep`), so apartness is what makes the reads the entry's.
* **`TABLE_WIDTHS` contents**: the existing environment fact `DataRef.InData env [(d_c48_a47cc263, d_c48_a47cc263_words)]` already carries the words (not only the location); it is checked on the image by `Final/EnvFacts.hck` (`kernel_eq`). What was missing is their link to the Model: `ColumnKappasVals.width_val` (`TABLE_WIDTHS[op] = ofNat (tableWidthsRust.getD op 0)` for `op < 6`, by `rfl` on the generated words). So no new environment fact or module was needed; I did not add one. Flag if the coordinator wants a separate `EnvFacts`-style module anyway.
* **`keccak_shape`'s value**: `ks_val` (as `ks_any`, keeping `KeccakShape.Post`); its heights are read at the prologue's memory, equal to the entry's by `wordsOf_keep` and `saved_ok`'s frame.
* **`vec![0; w]`**: needs the zeroed bytes, which `TryAllocSpecT` lacks; `TryAllocZ` is `HoldsT.of_holds` of the total `TryAllocSpecT` and the partial `TryAllocSpec` (P1's `Table/AllocP8P1.tryAllocateIn`, over `MemsetSpecO`); words from bytes by `getMem_zero`. At the image: `(AllocT.tryAllocateIn).of_holds (AllocP8P1.tryAllocateIn)`; the executor discharged the duplicated `TryAllocPre` itself.
* **Proof**: `ColumnKappasT`'s parts re-run with `Res M top (kaps … j)` (the result's contents) and `Rep M Pt n v` (the scratch's words): `exitF`, `copyF` (`res_copy`: `memcpy`'s copied bytes to words by `getMem_eq_of_getByte`, earlier words by its byte frame), `resvF` (`res_frame` or `res_grown`; `rep_frame`), `fillF` (`res_store`, `rep_store`), `zpathF`, `apathF` (`res_scratch`), `table_vals` (opcode, height, width, `kapsOf_take_succ`), `outerF`, `total` (`res_init`).
* **Pre at the site** (`sites2.py columnKappas`: `build_layout` 330, `sret = sp + 0xa0`, tables `(*(sp+0x38), *(sp+0x10))`, heights from the caller's slice): `PreT` as today. `ops`: the caller's tables' opcodes (its Model knowledge of `layout.tables`); apartness: `sret` is the caller's frame (at or above the callee's `top`), tables and heights heap vectors below `NEXT` (`BufT`), so apart.
* **Post user**: `build_layout` (45) stores the kappas in the layout and passes them to `stack` (182); `columnKappasRust_eq` gives `Model.columnKappasRust`.

## Item 4: 200 `Flushes::pair` (`FormInKeep`, `PairW`), 167 `Form::term`

* **`PairW` from `PairT`'s total contract, no new run** (the pattern `PairFormT.SpecT.of_pairT` uses for footprints): `SpecF env p i need := ∀ fl ps qs, HoldsT (PreF fl ps qs) (PostF fl ps qs) OutT AbortStop`, `PreF := PairT.PreT ∧ FlushesIn m self fl ∧ HeldIn m self push ps ∧ HeldIn m self pull qs`, `PostF := PairT.PostT ∧ FlushesIn m' self (Model.FlushesRust.pair fl ps qs)`.
  * `HeldIn m a s fs`: `∃ lo hi, CoordsIn lo hi m s fs ∧ hi ≤ NEXT ∧ BufOff m a lo hi ∧ BufOff m (a+24) lo hi`: the `Vec<Form>` value with its buffers in a region of its own, apart from both of the `Flushes`' buffers.
  * **Why a region per coordinate vector, not one region for all**: the flushes' buffers grow into fresh blocks between pushes, interleaved with the forms' allocations, so one region holding all forms would contain buffers. One builder call's allocations form a region apart from every block allocated before or after it.
  * Kept by the frame (`keepsIn`: below `NEXT`, off the stack, apart from `SlotOut` by `BufOff`); moved with the header words (`PairT.PushedT`, `coordsIn_move`); `BufOff` after the call from `KeptOrFresh` (`bufOff_after`).
  * `FormInKeep`: `formIn_move`, `formIn_keep`, `coordsIn_move`, `termIn_keep` (the "`FormIn.keep`" that `Spec/Layout/Repr`'s docstring mentions but no file proved).
* **Sites** (`state_derived` 194 step 147: `push = sp+0`, `pull = sp+0x30`; `counted` 198 step 107: `sp+0`, `sp+0x18`; `self` its own `a0`): `PairT.PreT` as today. `FlushesIn` of `self`: the caller's Model `Flushes` and the facts its earlier pairs' posts give. `HeldIn` of `push`/`pull`: each built by one `vec![…]` of forms just before, so its region is that construction's `[NEXT before, NEXT after)`, apart from the flushes' buffers allocated before it. Not yet discharged in Lean (the callers are class D).
* **Post users**: `state_derived`, `counted`, and through `tables` (175) the layout's `Flushes`, mirrored by `stateDerivedRust`/`countedRust` via `FlushesRust.pair`.
* **167 `Form::term`**: its total contract `TermT.specT` already has `Term.Post` (`FormIn lo NEXT' sret ⟨[(ms, c)]⟩`); `termF := LayoutT.term`, `termW` by `holds_abort_code`. Unlike `Table/Layout.term`, it needs no `alloc`/panic partial contract, only `env`.

### The coordinator's request (shape bounds for `MainSpecB` track B1a)

* I stated no numeric `K`/`T`/`D` constants: I added no new `Form` builder spec (`Form::add`, `Form::add_scaled` are not done). What I stated is over `FormIn`/`CoordsIn`, which give the forms' Model values in memory (`VecAt.len_eq` of each terms vector and monomial). So any bound on the Model lists (`fs.length ≤ K`, `f.terms.length ≤ T`, `t.1.length ≤ D`) reaches the heap through these posts with no extra memory reasoning: `PairW.PostF` holds the pushed `Vec<Form>`s exactly (the forms are moved, not changed), and `termW` gives one term with monomial `ms` (`T = 1`, `D = |ms|`). The concrete numbers for `tables()` are Model facts I did not compute.

## Not done

* **193 `Form::add`, 163 `Form::add_scaled`**: not attempted, for budget. Both are class D and need real proofs (`add_scaled` 177 instructions: clones each monomial and scales each coefficient in a loop). `add_scaled`'s post must give `FormIn` (or `FormT`) of its result for `verify_bus_balance` 770's `Form::evaluate` call (batch 1's `FormEvaluateWE` precondition). For B1a's request, its post should carry the terms count (old terms + added) in `FormIn`.
* `ConstraintsW.PostF`'s empty-pointer fact (batch 1's R1-4): unchanged.

## Where to look hardest

* `ColumnKappasW.PreF`'s apartness of tables and heights from `sret`: argued at `build_layout` 330 from frame versus heap, not discharged in Lean.
* `PairW.HeldIn`'s per-vector region: the call sites' builders must deliver a region apart from both flushes' buffers; argued from the bump allocator, not proved (callers class D).
* `ColumnKappasW.total`'s `hr1` rewrite: the executor writes `keccak_shape`'s returned value into the register file, so the stored kappa is its expression over the prologue memory; `rw [hr1] at hMi hVi hRi` matches it before `wordsOf_keep` moves the heights to the entry memory.
* `apathF`'s `maxHeartbeats 300000` (and `hRes` hidden as `True → Res …` there).

## Coordinator note (merge)

Review R1-2: at `state_derived`, `npc` and `nfp` are moved in, not cloned, so `HeldIn` needs them allocated after `self`'s buffers; both callers meet it, and row 194 records it as owed by its future spec. R1-3: the step numbers above count template instructions, not `sites2.py`'s call steps.

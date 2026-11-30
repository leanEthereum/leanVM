# Defence: wave 8, track P5 (layout), batch 14

Worktree `/home/devops/leanEthereum/leanVM-t4`, branch `formal/rv64mc-partial-p5n`. Base `09877571b`. Head `f632a5a28`. Diff range `09877571b..f632a5a28`.

## Commits

* `48113fdd1` docs(formal): rv64mc rows 188 to 191 name their entry-NEXT and robust contracts (item 3)
* `3c9ce0e24` feat(formal): rv64mc stack_offsets (174) ... (track P6's `ebbc697a6`, cherry-picked)
* `a53c2371d` feat(formal): rv64mc Vec<Form>::clone (168) functional
* `35db47425` feat(formal): rv64mc stack (182) computes Model.stackRust, functional and windowed
* `d688e2276` feat(formal): rv64mc Vec<BusBlock>::extend_trusted (176) functional
* `f632a5a28` docs(formal): rv64mc rows and README for clone (168), extend_trusted (176), stack (182)

Rows and README entries for 168, 176 and 182 are in one docs commit, not in each function's commit. The functions were proved concurrently by two sub-agents in one worktree, and that kept them out of each other's `git add`.

## Claims common to the batch

* **Files.** Only new Lean files. `M` is limited to `README.md` and `notes/status.md`. No statement, spec, `Core/` or `Tactic/` file was touched.
* **Final build.** `timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Table.LayoutP8P5n Rv64mc.Table.LayoutP8P5nE Rv64mc.Table.MultilinearP8P6d` gives rc 0, `Build completed successfully (5560 jobs)`, and no warning from the new modules.
* **Forbidden tokens.** A grep for `sorry|admit|native_decide|bv_decide|implemented_by|^axiom` and for dashes over every new file finds nothing outside `#print axioms`. No line is over 120 columns (Python `len`).
* **One heartbeat raise.** `ExtendTrustedFTotal.totalF`, `maxHeartbeats 550000`. Its measured use is 369298 (`#count_heartbeats` in a scratch copy, recorded in `d688e2276`'s message). A comment gives the reason: the entry steps `reserve`'s call with `PreF`'s 31 conjuncts in context. `ExtendTrustedKeepT.total` has the same reason at 400000.
* **No no-abort contract**, so there is no budget to show satisfiable.

## Item 3. Rows 188 to 191 (review R1-4)

* **What.** Each row's "where" cell now ends with the entry-`NEXT` theorem `LayoutP8P5m.flushes<X>N` (`Flushes<X>Ab.totalN`), the robust one `flushes<X>R` (`FlushesRobust.SpecR` by `FlushesAbove.SpecR.of`) and its user `LayoutP8P5m.tablesF`.
* **Evidence.** `git show 48113fdd1 --stat`: `notes/status.md` only, 4 lines changed. `grep -n '^theorem' Rv64mc/Table/LayoutP8P5m.lean` lists the eight names cited.

## Cherry-pick (coordinator's instruction)

* `3c9ce0e24` is track P6's `ebbc697a6` (`stack_offsets` 174 functional, `Table/MultilinearP8P6d.stackOffsetsF`), cherry-picked so that `stack` 182 can call it. It is not yet merged. Its `README.md` hunk conflicted with batch 13's lines. I resolved it by putting P6's `Proof/` phrase and its `MultilinearP8P6d` `Table/` entry into this branch's lines. The commit's Lean files and its `status.md` row are unchanged. It dissolves when P6 merges first.

## Item 2. `build_layout` (45): plan (read-only design, nothing built)

* **Target.**
  * `BuildLayoutF.SpecF := ∀ bc rows, HoldsT … (PreT ∧ PreR bc rows) (PostT ∧ ResultLayoutAt … (Model.buildLayoutRust bc.len x12 rows)) OutT AbortStop`.
  * Its windowed form is through `holds_abort_code`. `walk`'s site (step 79) uses the windowed form: plain `specR` lacks the alignment and windows that `PreT` asks for.
* **Model names.**
  * `hs := (rows.zip tableLogFloorsRust).map (max (log2CeilRust r) f)`;
  * `bp k := busBlocksRust (tablesRust.take k) (hs.take k) (rows.take k)`;
  * `ks := columnKappasRust …`;
  * `offs := (stackRust ks).1`.
* **Join invariants.**
  * **`OIF k`** at label 212, the outer head:
    * `OIn`;
    * `HV`, the heights buffer holding `hs`;
    * `TVF`, `tables`' six tables at `MT` by `TablesCopyF.PostF`;
    * `V3F (bp k)`: each of the three vectors' length is the Model list's, and each block satisfies `BlkR`;
    * `G`, the Model's guard;
    * the bytecode and rows kept.
  * **`BlkR`**: `∃ lo hi, N ≤ lo ∧ hi ≤ NEXT ∧ CoordsIn lo hi M (ptr + 48 j) coords`, the words at `+24`, `+32` and `+40` (log rows, rows, owner), and `[lo, hi)` apart from all three `BusBlock` buffers.
  * **`S257F k`** after the push and pull extends (label 257).
  * **`MSF`** after the loop, with `bp 6 = busBlocksRust tablesRust hs rows`.
  * **`P338F`** after `keccak_shape`, `column_kappas` and `stack`: kappas `ks`, offsets `offs`, log, `5 < hs.length`.
  * **`PR n`** in the placements loop: `(ks.zipIdx.take n).mapM (placementRust offs) = some ps`.
* **Missing callee contract.** `PlacementNextF` (183, `GenericShunt::next`) with values, about 400 lines. Over `qkeccakSlotF` and `isOutputLaneF`, both A.
* **Inline parts.**
  * `log2_ceil` at labels 144 to 176 needs a Model lemma: `64 - popc (~~~smear (r - 1))` equals `log2CeilRust r`, by `Model/Extra/GrindingBits`.
  * `vec![col(local, 0)]` is covered by `ColAlT.colSpecT`.
* **Writes below `NEXT` after a value exists.**
  * Only `extend_trusted`'s stores into an older buffer's spare slots (241, 256) and the six count stores (303 to 308). Hence `BlkR`'s apartness.
  * `tables`' value needs no `FR` here. Every later heap write is into buffers allocated after `tables` returns. So `FlushesIn` at `MT`, kept below `NEXT MT`, suffices; that needs a `FlushesIn.keep` lemma.
* **Parallel cut**, after a shared prelude `BuildLayoutF/Inv.lean` (about 1000 lines: `HV`, `TVF`, `BlkR`, `V3F` and their keep and move lemmas, `OIF`, `S257F`, `MSF`, the Model fold lemmas):

  | group | parts | lines |
  | --- | --- | --- |
  | A | entry, heights, `tables`, error returns, assembly | about 2000 |
  | B1 | OuterA, OuterExt, OuterHeap, ExtKeep (`OIF k` to `S257F k`) | about 2500 |
  | B2 | OuterC, OuterW, OuterSt, OuterL, OuterE (`S257F k` to `OIF (k+1)`/`MSF`) | about 2700 |
  | C | Mid, Place, Loop*, TailErr, TailOk, plus `PlacementNextF` | about 3600 |

* **Risks.**
  * `buildLayoutRust_ok` needs `rows.length = 6`, which `walk` must supply.
  * Fewer rows abort in the binary (`keccak_shape`, `column_kappas`) while the Model returns `some`. This is harmless under `AbortStop`.
  * Plain `BuildLayout.spec` (the non-frame slot) is probably unprovable: an `Owned` `sret` may overlap the bytecode's blocks, as `BuildLayoutR`'s docstring says.
* **Feedback to item 1.** `extend_trusted`'s post must place the new blocks' regions apart from the target buffer at exit. A buffer grown inside the call is also in `[NEXT m, NEXT m')`. The post must also keep all six words of the old blocks. I sent both to the sub-agent.

## Item 1a. `stack` (182) functional (`35db47425`)

* **Files.**
  * `Proof/Layout/StackFVals.lean`: the contract, the Model fold `accOf` and its lemmas.
  * `Proof/Layout/StackF/{Loop1,Mid,Loop2}.lean` and `Proof/Layout/StackF.lean` (`total`).
  * `Table/LayoutP8P5n.lean`: `stackF` and `stackW`.
* **Contract.**
  * `OptU64At`: `none` is a tag word of 0; `some v` is a tag word of 1 followed by `v` (labels 97 and 98).
  * `PreF kappas := StackT.PreT ∧ x12 = kappas.length ∧ UsizesAt m x11 kappas ∧ ∀ k ∈ kappas, k < 2^64`.
  * `PostF := StackT.PostT ∧ (∃ q cap, VecAt (ElemsAt 16 OptU64At) m' x10 q cap (stackRust kappas).1) ∧ m'.getMem (x10 + 24) = ofNat (stackRust kappas).2`.
  * `SpecF` and `specW` as usual.
* **Callees.**
  * `stacked_blocks`, by `stackedBlocksF`.
  * `stack_offsets`, by P6's `MultilinearP8P6d.stackOffsetsF` (cherry-picked as `3c9ce0e24`). No partial-spec hypothesis remains.
  * `try_allocate_in`'s zeroed block, by its total and partial contracts (`elems_zero`).
* **Values.**
  * Loop 1 carries the sizes written so far, `WordsAt (ws.take j)`.
  * Loop 2 carries `ElemsAt 16 OptU64At M Z (accOf kappas j)`, one step at a time (`acc_succ`, `elems_set`).
  * The `zip` truncation is handled in the Model (`offs_length`, `acc_full`).
* **Decision: the bound `∀ k ∈ kappas, k < 2^64`.**
  * Memory holds each kappa modulo `2^64`. `stack_offsets`' post is over `ws.map toNat`, and this equals `blocks.map (kappas.getD · 0)` only under the bound (`ws_toNat`).
  * At `build_layout` 337 the kappas are `columnKappasRust …` after the range checks: memory and bytecode logs at most 30, heights at most 64, Keccak `logSteps + slotBits` small. Discharge is owed to the `build_layout` proof.
* **Heartbeats.** No raise. `StackT.at86`'s run with values went over the default, so it was cut again at pc 100 (`I100`, `at100F`).
* **Sites** (`sites2.py stack`).
  * The one site is `BuildLayout` 337, with `x10 = sp + 0xd8`, and `x11`, `x12` the `column_kappas` vector's pointer and length.
  * `PreT` is discharged as in `BuildLayoutT`.
  * The length and `UsizesAt` come from `columnKappasF`'s post.
  * Users of the post: `build_layout`'s placement loop reads the offsets (`placementRust`), and the log is read as `stack_log`.
* **Evidence.**
  * `timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Layout.StackFVals Rv64mc.Proof.Layout.StackF.Loop2 Rv64mc.Proof.Layout.StackF.Mid Rv64mc.Proof.Layout.StackF.Loop1 Rv64mc.Proof.Layout.StackF Rv64mc.Table.LayoutP8P5n` gives rc 0 in 39 s, peak 4.3 GB, with no warning from these modules.
  * `#guard_msgs` pins `[propext, Classical.choice, Quot.sound]` on `StackF.total`, `stackF` and `stackW`.
  * A grep for forbidden tokens and dashes finds nothing, and no line is over 120 columns (checked by the coordinator).

## Item 1b. `Vec<Form>::clone` (168) functional (`a53c2371d`)

* **Why it is here.** It was not in the brief's list. A functional `extend_trusted` needs its clone's values, and 168 was class D.
* **Contract** (`Proof/Layout/CloneFormsF.lean`).
  * `PreF fs := CloneFormsT.PreT ∧ SrcEx fs`, where `SrcEx` is sealed: `∃ lo hi`, with `x12 = fs.length`, `ElemsAt 24 (FormIn lo hi) m x11 fs` and `hi ≤ NEXT`.
  * `PostF fs := CloneFormsFreshT.PostT ∧ CoordsIn (NEXT m) (NEXT m') m' x10 fs`.
  * There is no conjunct separating the source from `sret`. Every source read precedes the return's stores to `sret`, and the source lies below `NEXT`, which the frame keeps.
* **Proof.** `CloneFormsFreshT`'s run, carrying `DoneF` and `TermsF` (`SpecExtendFormVals`). Monomials go by `CloneUsizeF`, and at the image by `LayoutP8P5c.cloneUsizeF`. The lower bound is lowered to `NEXT` at entry at the return (`formIn_lo`).
* **Image.** `LayoutP8P5nE.cloneFormsF` and `cloneFormsW`. Hypotheses: env, and the two bounds' words (`DataRef.InData`).
* **Sites.** One, `extend_trusted`'s loop. `loopF` proves `SrcEx` there from `src_vals`.
* **Evidence.** `lake build` rc 0: `CloneFormsF` 22 s, `CloneFormsFLoop` and `CloneFormsFTotal` about 9 s each. Peak 5.4 GB.

## Item 1c. `extend_trusted` (176) functional (`d688e2276`)

* **Contract** (`Proof/Layout/ExtendTrustedF.lean`).
  * `PreF fss := ExtendTrustedT.PreT ∧ ExtraF fss`, where `ExtraF` is sealed and holds:
    * `cnt = fss.length`;
    * each source `SrcV`: `∃ lo hi, CoordsIn lo hi m src_i fss[i]`, `hi ≤ NEXT m`, and apart from the buffer unless the buffer is empty;
    * `CapOk` of the three captures' targets: below `NEXT`, or at or above the callee's `sp`, and not in `OutT`.
  * `PostF := PostKT ∧ Kept6 ∧ NewV`.
    * `Kept6`: every old block's six words, at the buffer after the call, equal the entry's.
    * `NewV`: each new block `len m + i` has its coordinates `CoordsIn lo hi` with `NEXT m ≤ lo`, `hi ≤ NEXT m'`, and `[lo, hi)` apart from the buffer after the call. Its `log_rows`, `rows` and `owner` are the words read at entry at the captures' targets.
* **Proof.** `ExtendTrustedKeepT`'s run with `KW6`, which comes from `after_reserve_kw6` (`Grown`'s 48 bytes), and `DoneV`. `NewV`, `DoneV` and `ExtraF` are sealed so that the executor does not unfold them.
* **Image.** `LayoutP8P5nE.extendTrustedF` and `extendTrustedW`, over `cloneFormsF`. Hypotheses: env and clone's two bounds.
* **Sites** (`build_layout` labels 241 and 256, `x11 = sp + 0xd8`). These are argued, and owed to the `build_layout` proof:
  * `cnt`: the table's `push` and `pull` lists.
  * `SrcV`: from `HeldIn`, which `tables`' `FlushesIn` gives. The `BusBlock` buffers are empty or were allocated after `tables`, hence `hi ≤ vecPtr`.
  * `CapOk`: `sp + 0x1a0` and `sp + 0x148` are `build_layout` frame slots, at or above the callee's `sp`, and apart from the headers at `sp + 0x58` and `sp + 0x70`. The opcode word lies in `tables`' block, below `NEXT` and outside the `BusBlock` buffer.
* **Post users.** `build_layout`: `Kept6` carries the old blocks' `BusBlockAt` across later extends; `NewV` gives the new blocks' `BusBlockAt`.
* **Evidence.** `lake build` rc 0: `ExtendTrustedF` 9.8 s, `ExtendTrustedFLoop` 8.6 s, `ExtendTrustedFTotal` 15 s. Peak 4.1 GB.

## Not done

* **`build_layout` (45), item 2.** Nothing is proved; only the plan above. It is several batches of work: about 1000 lines of shared prelude, then four groups of 2000 to 3600 lines each, and a missing callee contract, `PlacementNextF` (183).
* The callee contracts it needs from this batch now exist: `stack`, `extend_trusted`, `clone` and `stack_offsets`.

## Where to look hardest

1. `extend_trusted`'s `CapOk`. It states only `¬ OutT` at the capture's own address, which is enough because the frame keeps memory per address. Check also `DoneV.keep`'s hypothesis against the clone's fresh writes and the block stores, and `exit_newv` (`NEXT m ≤ lo` from `Buf`'s `next m ≤ N1`).
2. `stack`'s bound conjunct `∀ k ∈ kappas, k < 2^64`, and that `build_layout` can discharge it.
3. `OptU64At none` states the tag word alone.
4. `clone`'s missing source/`sret` apartness: check that no source read follows the stores to `sret`.
5. The README conflict resolution in `3c9ce0e24`.

## Coordinator note (review R1)

Clean. The inline `log2_ceil` needs no new Model lemma: `StackOffsetsW/Vals.lean` proves it (`log_pos`, `log_zero`). Owed at `build_layout` 45: `extend_trusted`'s `ExtraF` at labels 241 and 256 (captures at `sp+0x1a0`, `sp+0x148`, the opcode at `x22+0x48`), and `stack`'s kappa bound from `columnKappasRust`.

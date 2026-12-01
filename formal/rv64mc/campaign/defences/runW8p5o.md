# Defence: wave 8, track P5 (layout), batch 15

Worktree `/home/devops/leanEthereum/leanVM-t4`, branch `formal/rv64mc-partial-p5o`. Base `0a06d5e53`. Head `081118426`. Diff range `0a06d5e53..081118426`.

## Commits

* `0410c9a01` feat(formal): rv64mc build_layout prelude and GenericShunt::next (183) functional
* `5d8a59e81` feat(formal): rv64mc build_layout (45) outer loop with the bus blocks' values
* `2549a8aa6` feat(formal): rv64mc build_layout (45) entry, tails and end theorem
* `36083105b` feat(formal): rv64mc build_layout (45) tail: kappas, stack and placements with values
* `a7b6e975c` feat(formal): rv64mc GenericShunt::next (183) keeps the residual where it does not err
* `081118426` feat(formal): rv64mc build_layout (45) returns Model.buildLayoutRust at the image

The proof was split into four parallel groups over a fixed prelude: A (entry, tails, end theorem), B1 (push and pull extends), B2 (count blocks and loop step), C (kappas, stack, placements). Each group's work went into its own commit once it built. `a7b6e975c` strengthens 183's post, which group C needed. It also fixes one projection in `TailLoopDefs.nxv_of` from `36083105b` that the strengthening broke.

## Claims common to the batch

* **Files.** 39 new Lean files. `M` is limited to `README.md` and `notes/status.md`, plus the files this batch itself added. No `Core/`, `Tactic/`, `Gen/`, `Spec/` or existing proof file was touched.
* **Final build.** `timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build <all 39 modules>` gives rc 0, `Build completed successfully (6272 jobs)`. The log is `runW8p5o/final.log`. It has no warning from the new modules; the only warnings are the existing module-system ones from `Reverse.lean` and `ESumBlockT.lean`.
* **Hygiene.**
  * A grep for `sorry|admit|native_decide|bv_decide|implemented_by|^axiom` and for dashes over the 39 files finds nothing outside `#print axioms`.
  * No line is over 120 characters (Python `len`).
  * Every end and `Table` theorem is pinned with `#guard_msgs` at `[propext, Classical.choice, Quot.sound]`: `placementNextF/W`, `buildLayoutF/W`, `b1_ok`, `b1_ok2`, `b2_ok`, `b2_ok2`, `outer_okF`, `c_ok`, `tail_okF`, `nextR_of`, `totalF`.
* **Two heartbeat raises.** Each has a reason comment, and each limit was set from a `#count_heartbeats` run on a scratch copy (`campaign/scripts/lean-check.sh <copy> 1800`).
  * `PlacementNextF.totalF`: 610000, measured use 404120. One executor run over every exit with the functional closers.
  * `TailPlace.sh_okF`: 620000, measured use 414988. Three exits with the values carried.
* **No no-abort contract**, so there is no budget to show satisfiable.
* **Results on every path (coordinator's completeness rule).**
  * `build_layout`'s post is `ResultLayoutAt m' sret (buildLayoutRust bc.len x12 rows)`. That is `Err` (the niche) exactly where the Model is `none`, and `Ok(l)` laid out exactly where it is `some l`, since `BuiltLayoutAt`'s first word is the tables' capacity 6, never the niche.
  * 183's post is a case split on `placementRust`'s three outcomes.
  * Neither post is one-directional.

## Item 1. The prelude

* **What.**
  * `BuildLayoutF/Model.lean`:
    * `hsOf`, `bpOf` and its fold step `bpOf_succ`, `midOf_succ` and `bpOf_full`;
    * `Guard`, `lbOf`, `ksOf`, `layOf`;
    * `buildLayoutRust_of` and `buildLayoutRust_none`;
    * `hsOf_le`, `lbOf_le`, and `ksOf_lt`, which is `stack`'s kappa bound.
  * `BuildLayoutF/Inv.lean`:
    * the contract (`PreF`, `PostF`, `SpecF`, `specW`);
    * the values after `tables` (`XF`: guard, heights and tables frozen at `MT`, `log_bytecode` at `sp + 0x20`, `V3F` of the blocks so far);
    * the joins `OIF`, `TBF`, `MSF`, `ErrSF` and `OkSF`, each the total proof's with the values added;
    * the groups' statements (`B1Stmt`, `B2Stmt`, `OuterF`, `TailF`), and `outerF_of`, `BlkR.move` and `VF.keep`.
* **Fixes the groups found in the prelude.** Each fix lives in the group's own files; `Inv.lean` is unchanged.
  * **B2: `TBF` was too weak.** The count stores read the height and rows words back from the frame (`sp + 0x1a0` and `sp + 0x148`, labels 282 and 283). B2 added `SW` and `TBF2 := TBF ∧ SW` (`OuterBV`), and B1 delivers `TBF2` (`b1_ok2`).
  * **B1: `BlkR.move` needs every word below `NEXT` kept.** That fails across `extend_trusted`, which writes spare slots of the old buffer. B1 uses its own `BlkR.keepT`.
  * **A and C: `XF`'s heights conjunct is `hl = 0 ∨ hp + 8 hl ≤ NEXT MT`.** That loses `hp` when there are no rows. It is handled by the precondition `rows ≠ []` (see item 2), from which `TailGlue.msf_x19` gives `hp ≤ NEXT`.
* **`PlacementNextF` (183).**
  * `PreF` is `PreT` and `ExtraF`. `ExtraF` holds:
    * the offsets vector `VecAt (ElemsAt 16 OptU64At)` of `offs`;
    * `it + 24 ≤ sret`, because `IterT` only gives `+ 8`, and the result's stores would otherwise hit the count;
    * the residual apart from the count and from `sret`;
    * the slice's end at most `NEXT`.
  * `PostF` is `PostT` and `FunF`:
    * at the slice's end: tag `2`, the count kept and the residual kept;
    * otherwise: the count `n + 1` and `ResF`, which is `placementRust offs (kappa, n)`. `none` gives tag 2 and `28` at the residual; `some o` gives `OptPlacementAt`. On a placement the residual is also kept.
  * The binary agrees with `placementRust` on every non-aborting path: the shift `kappa &&& 63` (`and63`), and the bounds checks abort.
* **Evidence.** The commit builds above. `#print Pre` on the specification (for item 2's finding) printed `Rv64mc.Spec.Layout.Apart (regs x10) (↑Layouts.Layout.byteSize) ...`.

## Item 2. `build_layout` (45) functional

* **End theorem.**
  * `Table/LayoutP8P5oE.buildLayoutF : BuildLayoutF.SpecFA env (liftProg fns) Idx.Verifier.Layout.BuildLayout Needs.Verifier.Layout.BuildLayout`.
  * `buildLayoutW : specWA ...` is its windowed form (`holds_abort_code`).
  * Hypotheses: exactly `LayoutT7a7.buildLayout`'s:
    * env's `hnext`, `hend`;
    * `hdata`;
    * the clmul and Keccak tables;
    * the static data words of the flushes builders, `column_kappas`, `clone` and `count_columns`;
    * `CountColumnsData`, `CountColumnsIn`.
* **Composition.**
  * `BuildLayoutF.totalF` (group A) takes as hypotheses `outer_okF` (B1 and B2) and `tail_okF` (C, via `nextR_of`).
  * The functional callees are `tablesF`, `extendTrustedF`, `cloneFormsF`, `columnKappasF`, `stackF` and `placementNextF`.
  * `col` comes from `ColAlT.colSpecT`, whose post already gives `FormIn ... (colRust l 0)`.
  * `count_columns` comes from `CountColumnsWinT`, whose post already holds the values.
* **Finding: `Spec.Layout.BuildLayout.Pre` is false as a separation, so `SpecF` (over `PreF`) is unprovable.**
  * The cause. `Pre` writes `Apart (regs .x10) Layouts.Layout.byteSize (regs .x11) Layouts.Bytecode.byteSize`. In namespace `Spec.Layout.BuildLayout` this resolves to `Spec.Layout.Apart lo hi a n` (`a + n ≤ lo ∨ hi ≤ a`), not to `Spec.Transcript.Apart`. It therefore states `x11 + 64 ≤ x10 ∨ 192 ≤ x11`, which every frame address satisfies.
  * The failing run. Take `x10 = x11` in the caller's frame with the guard passing. The stores at `sret` overwrite the bytecode's header, so `Post`'s `BytecodeAt` at `m'.getMem (sret + 144) = x11` fails in general.
  * Checked: `#print Rv64mc.Spec.Layout.BuildLayout.Pre` shows `Rv64mc.Spec.Layout.Apart`.
  * **The corrected second contract** is `SpecFA` (`BuildLayoutF/Total.lean`). Its precondition is `PreFA := PreF ∧ (x10 + 192 ≤ x11 ∨ x11 + 64 ≤ x10) ∧ rows ≠ []`. The statement files are untouched.
  * The same atom `(↑Layouts.Layout.byteSize).toNat` is why `rv_autoT`'s window closers missed goals in A's entry.
* **`rows ≠ []`.** With no rows the binary aborts at `keccak_shape` (`AbortStop`), so the post is never owed there. `OkSF` does not carry `hl = 6`, so the cheap route was this precondition. It is dischargeable at the one site, since `walk` passes `announced[1..7]`, six rows.
* **Sites** (`sites2.py build_layout`: the one site is `walk` step 79, `sret = sp + 0x2c0`).
  * `PreT` and `PreR` are as the total and the specification's `specR` already ask.
  * The new separation: `sret` lies in `walk`'s frame and the bytecode's header is `walk`'s argument, Owned by its caller. It is argued, not proved here, and is owed by `walk`'s proof.
  * `rows ≠ []` follows from the six rows.
* **Post users.** `walk` reads the layout (`BuiltLayoutAt`: bus fields, placements, `stack_log`, heights, Keccak shape). `LayoutOk` then follows by `buildLayoutRust_ok`, given `rows.length = 6`.
* **Owed preconditions from batch 14, now discharged.**
  * `extend_trusted`'s `ExtraF` at labels 241 and 256: `OuterAExt.extra_of`.
  * `stack`'s kappa bound: `ksOf_lt` in `TailMid`.
  * 183's `ExtraF` at both `next` sites: group C, `TailPlace` and `TailLoopNx`.

## Not done

* **`SpecF` over the specification's own `Pre`.** It is false; see the finding. `SpecFA` is proved instead.
* **Discharge at `walk`.** The new conjuncts of `PreFA` at `walk` step 79 are argued, not proved; they are owed by `walk`.
* **The empty-rows case.** No contract covers `rows = []` with a post. The binary aborts there, but `OkSF` does not record `hl = 6`, so `XF`'s heights conjunct was not strengthened.

## Where to look hardest

1. **`PreFA`'s separation conjunct, and the finding.** Check `Spec.Layout.Apart`'s argument order against `Spec.Transcript.Apart`, and that `SpecFA`'s conjunct is what `walk` can give.
2. **`PlacementNextF.ExtraF`'s `it + 24 ≤ sret` and `end ≤ NEXT`** at both `next` sites (`TailPlace`, `TailLoopNx`).
3. **B1's `BlkR.keepT` and `VF.tgt`**, the old blocks across a reallocating `extend_trusted`; and B2's `rs_vals` across `reserve`'s growth, using `word_of_grown`.
4. **`TailLoopEx`**: the placements carried across `do_reserve_and_handle` (`Grown`).
5. **`bytecodeAt_keep`** (`TailOkLay`), which handles bytes through `getByte_congr`.

## Coordinator note (review R1)

Clean. `SpecF` and its `specW`/`ofF` in `BuildLayoutF/Inv` state the unprovable contract and are unused; the contract is `SpecFA`. `TailPlace.sh_okF` turns off `linter.unusedSimpArgs` rather than dropping the unused arguments. What `walk` owes is in `notes/walk-obligations.md`.

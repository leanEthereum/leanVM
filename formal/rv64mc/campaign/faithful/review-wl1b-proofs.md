# Review of wave L1/L1b's proofs (one round)

- **Worktree / branch / head:** `leanVM-t14`, `formal/rv64mc-faithful-wl1b`, `4b38a68552`. Read-only; nothing edited or committed.
- **Scope:** `Layout.AddScaled.total_image` (`1213b88ae2`), `Layout.SpecExtend.total_image` (`2697dae56d`), `Layout.Concat.total_image` (`3d3808eebb`), the L1 proofs (`Col`, `Prod`, `drop<Vec<BusBlock>>`, `drop<Layout>`), and `Shared/Lemmas/Layout.lean`, `Shared/Repr/DropBlocks.lean`, `Shared/Repr/KeccakShape.lean`, `Shared/Lemmas/LayoutBuild.lean`, `Auto/SiteGrow.lean`. Statements were not re-reviewed.
- **Paths below** are relative to `formal/rv64mc/Rv64mcFaithful/ProofF/` unless they start with `campaign/`.

## Verdict

One item to fix first (or to waive explicitly): **I1**, `Col` and `Prod` still take `EPowC` although its image theorem is in the tree. Everything else is a nit. No trust, statement or soundness defect found.

## What was checked, and how

| check | result | evidence |
| --- | --- | --- |
| Frozen statements unchanged | pass | `git diff 38d1d2d2d4 HEAD` on `Shared/Contracts/Layout.lean`: only lemmas added (`growsP_zero`, `growsP_one`, `growsP_one_40`, `growsP_one_80`, `capTo_le`), no definition touched. `git diff 98fdbe2e7a HEAD -- Layout/Defs.lean`: empty. `Shared/Repr/Layout.lean`, `Shared/Repr/Vec.lean`: unchanged since `38d1d2d2d4`. The drops' block lists and `DropPost` moved verbatim to `Shared/Repr/DropBlocks.lean`, same namespace. |
| Each proof has the frozen type | pass | `total_image`'s conclusions are `AddScaledC`, `SpecExtendFormC`, `ConcatFormC`, `ColC`, `ProdC`, `DropLayoutSpecT`, `DropBBSpecT` at `liftProg GenF.fns` and the `GenF.Idx` of the function. |
| Trust | pass | No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`, `unsafe`, `partial`, `opaque`, `extern` in L's 90 modules or the Shared/Auto modules. |
| Axiom pins | pass | Every `total_image` and every contract-typed `total` (`AddScaled`, `SpecExtend`, `Concat`, `Col`, `Prod`, `layout_total`, `bb_total`) is pinned to `[propext, Classical.choice, Quot.sound]`. Pins on Shared lemmas are subsets of it. |
| Image hypotheses | pass but for I1 | `AddScaled`: `hae`, the class mask at `0xa0000348`. `SpecExtend`: `hae`. `Concat`: `hae`, `d_c8` at `0xa0000388`, with `spec_extend` closed by `SpecExtend.total_image`. Drops: `hae`. `Col`, `Prod`: `hae` and `EPowC` (I1). |
| Oleans current | pass but for N1 | `lake build --no-build` rc 0, "All targets up-to-date", for the eight image modules, `Auto.SiteGrow`, `Shared.Lemmas.{Layout,LayoutBuild,DropBridge,FormAlign}`, `Shared.Repr.{DropBlocks,KeccakShape}`, `Layout.FormEvalBridge`. So the pins above were checked by the build that wrote them. |
| Heartbeats | pass | Measured here in scratch copies (`#count_heartbeats in`, `Elab.async false`, `lake env lean` through `lean-slot.sh`, nothing written to t14): `Ends.prologue` 238,831 (raise 360,000, 1.51x), `InsCore.ins_core` 491,899 (raise 750,000, 1.52x), `Inner.inner_ok` 383,660 (raise 710,000, 1.85x: N3). Nothing measured over 1M. |
| Shared imports no track area | pass | `Shared/` and `Auto/` import only `Shared`, `Heap`, `Alloc`, `Auto`, `Rv64mc.{CoreH,Model,GenF}` and legacy `Spec`/`Proof` lemma modules; no `ProofF.Layout`, `Drop`, `Keccak` or other track module. |
| Style | nits | No en or em dash, no measurement in a comment. 45 lines over 120 characters (N6). |
| Defence drift | nits | N2, N3, N8, N9. Line counts (4,964 / 3,665 / 1,280), the `open` columns, `loopUp` over `Inv` with `iter`, and the callee discharges all match the code. |

## Important

### I1. `Col` and `Prod` keep `EPowC` open although `Field.EPow.total_image` exists

- **Where.** `Layout/ColImage.lean:26-33`, `Layout/ProdImage.lean` (same shape); `campaign/faithful/status.md` rows 104 and 105 (`image`, open `EPowC`).
- **Issue.** The review rule is that each callee is closed with its image theorem where one exists. `Field/EPow.lean:224` has `total_image (env) (hd : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data) (hd' : (0xa00003e0#64, 0xaaaaaaaaaaaaaaaa#64) ∈ env.data) {need} (hn : 288 ≤ need) : EPowC env (liftProg GenF.fns) GenF.Idx.Verifier.Field.E.Pow need`, in this branch since the F1 merge (`99bfa3e097`), and its `status.md` row is `closed`. `status.md`'s note defers this to "the lead's closure", so it is known, not hidden.
- **Fix.** In both image modules import `Rv64mcFaithful.ProofF.Field.EPow`, replace `hP` by the two `env.data` hypotheses and pass `Field.EPow.total_image env hd hd' (by decide)` (the need is `GenF.Needs.Verifier.Field.E.Pow`); set both rows to `closed`, open `env (two env.data words)`. Not built here: owed.
- **Severity.** Nothing is unsound and the ledger is accurate; this is the one checklist item not met. Fix before the merge, or waive it as the lead's closure step.

## Nits

- **N1. `Layout/AddScaledBudget.lean` has a stale olean.** `lake build --no-build Rv64mcFaithful.ProofF.Layout.AddScaledBudget` gives rc 3, "target is out-of-date": last built before `capTo` moved into `Shared/Contracts/Layout.lean`, and no module imports it. `lake env lean` on the committed file elaborates with rc 0, pins included, so only the build is owed. Fix: build it once; consider importing it from `AddScaledImage.lean` so that the image build covers it.
- **N2. Two raises have no recorded measurement.** `Layout/AddScaled/InsCore.lean:75` (750,000) and `Layout/AddScaled/Ends.lean:320` (360,000): neither `1213b88ae2`'s message nor `wl1b-defence.md` gives the measured use (WFcommon 6 and 11). Fix: add 491,899 and 238,831 to the defence's section 3.
- **N3. `inner_ok`'s raise is above 1.5x.** `Layout/SpecExtend/Inner.lean:168`: 710,000 against 383,660 measured now (`2697dae56d`'s message says 472,779). Fix: lower to about 580,000 and record the figure.
- **N4. `ins_core`'s reason is on the line above, not beside the option.** `Layout/AddScaled/InsCore.lean:74-75`. Fix: `set_option maxHeartbeats 750000 in -- the insert path's whole step, one proof over the four memories`.
- **N5. `Prod.Tail.tail`'s limit is over 1M.** `Layout/Prod/Tail.lean:185`: 1,150,000, at 1.5x of 760,281 measured (`wl1-defence.md`), so the rule (use under 1M) holds; packing a few more side facts, as R1-8 did for `Col.Tail.tail` (987,396 to 587,423), would bring the limit itself under 1M.
- **N6. Lines over 120 characters**, none a copy: `Layout/AddScaled/Probe.lean:88,101-104,113,124-127` (up to 241), `Last.lean:165,185`, `Cmp.lean:66,71,103`, `Grow.lean:7`, `Head.lean:132`, `Shift.lean:92`, `Update.lean:223`; `Layout/SpecExtend/Begin.lean:62`, `Entry.lean:225,263`, `Head.lean:194`, `NoRes.lean:89`, `Site.lean:26,94`; `Layout/Concat.lean:39`; `Layout/FormLemmas.lean:39`; `Layout/AddScaledBudget.lean:61`; `Auto/SiteGrow.lean:85` (a docstring line of 192) and `:100`; `Shared/Lemmas/Layout.lean:193,198`; `Shared/Repr/DropBlocks.lean:94`.
- **N7. Copied or duplicated helpers (consolidation candidates).**
  - `Layout/AddScaled/Bytes.lean:20` `toNat_addK` is `Rv64mc.Core.Repr.toNat_add_ofNat` (and `Core/ReprBytes.lean:28` `toNat_add_lt`), statement for statement. Use the existing one.
  - `live_disj` twice with one statement: `Layout/AddScaled/Insert.lean:59` and `Layout/SpecExtend/NoRes.lean:21`. Move one to `Shared/Lemmas/Layout.lean`.
  - `Layout/AddScaled/Bytes.lean`'s `word_of_bytes`, `word_of_bytes_nat`, `word_kept` are used by `SpecExtend/Start.lean` and `MonoClone.lean` too, and `BytecodeNew/Copy.lean:74` and `Group/GDefs.lean:245` inline the same step; the module's own docstring calls it a Shared candidate. Move to `Shared/Lemmas/`.
  - `Layout/Col/Tail.lean` and `Layout/Prod/Tail.lean` each define `PostX`, `StopX`, `mem0`, `Saved`, `memF_post`, `memS_saved`, the same but for the monomial; `Saved` is also in `SpecExtend/Defs.lean:61` and `Concat/Defs.lean:36`. Fine as twins; listed for the lead's deduplication.
  - `Layout/SpecExtend/NoRes.lean:27` `own_perm` and `Layout/SpecExtend/Basic.lean:85` `live_perm_own` say nearly the same.
- **N8. Dead code.** `Layout/SpecExtend/Defs.lean:45-55`: `SpecExtendPre'` and `SpecExtendFormC'` are used nowhere, and the docstrings ("proposed to the lead", "over the corrected precondition `SpecExtendPre'`", lines 5-6 and 23) are stale since `f226a6f9e` folded the correction into `SpecExtendPre`. `Layout/SpecExtend/Basic.lean`: `toNat_top` (57), `live_perm_own` (85), `hi_le_of_new` (106) are referenced nowhere. Delete.
- **N9. Global tactics in a track module.** `Layout/SpecExtend/Inner.lean:26` (`on_head`), `:34` (`assumption_syn`), `:161` (`rfr`) are not `local`, so every importer gets them. Make them `local`, or propose `assumption_syn` and `rfr` for `TacticH` in the defence.
- **N10. Raw `alloc_site` remains at L1's sites.** `Layout/AddScaled/Clone.lean:88,129`, `Layout/SpecExtend/Site.lean:108,128`, `Col`, `Prod`. The brief asked for A0's `.site` forms at every allocator call; the defence's section 4 lists the four converted sites and has no "Not done" section (WFcommon 11) saying these stay. Fix: one line in the defence; no code change needed.
- **N11. `GrowHdr`'s `{al : Nat}` is unused** (`Auto/SiteGrow.lean:54`), which forces `(al := al)` at `:92`. Drop the parameter.
- **N12. `status.md` at `4b38a68552`.** Row 109's commit column says "this commit" (should be `1213b88ae2`). The note after the table still says `SpecExtendFormC` has "no other user" (the defence's 1.1 corrects this: `Flushes::bytecode` calls it twice) and that `parts i/n` and `wl1-defence.md` describe what remains of `add_scaled` and `spec_extend`, both now closed.
- **N13. Namespaces in Shared.** `Shared/Lemmas/DropBridge.lean` and `FormAlign.lean` keep `Rv64mc.ProofF.Layout.DropBridge` and `Layout.FormAlign`; `Shared/Repr/DropBlocks.lean` and `KeccakShape.lean` keep their tracks' namespaces. Each module docstring says so; acceptable, for the lead to rename at merge if wanted.
- **N14. The defence's header has no head commit** (WFcommon 11).

## Not checked

- No full Lean rebuild: the up-to-date check and three scratch elaborations stand in for it. The lead's full build at the merge is still owed, as is a build of I1's fix and of `AddScaledBudget`.
- The working tree has uncommitted edits by the L agents (`Shared/Contracts/Layout.lean` among them, additive so far: 63 insertions, 2 docstring lines replaced). This review is of the committed `4b38a68552`.
- The proofs' tactic bodies were not read line by line; the kernel checks them. `fuzz_l1b.py` against the Lean `Pre` and the four statement changes were the statement reviews' subject.

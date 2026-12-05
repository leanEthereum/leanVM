# Review: wave E2, `main`'s total proof (round 1)

Scope: `git diff 70d5b01733 HEAD -- Rv64mcFaithful/ProofF/Main campaign/faithful` at `d65f571200` (39 Lean modules under `Main/`, the twins, liveness and fuzz logs), against the defence `wWE2-defence.md`, `WFcommon.md` section 3, the frozen `Main/Defs.lean`, `Main/Cut.lean` (M3L/M3S as amended in `db072a0f0b`), `Main/DecodeStmt.lean`, and `maps/main_listing.txt`. Registers: `s0 = x8`, `s1 = x9`, `s2 = x18`, `s3 = x19`, `s4 = x20`, `s5 = x21`, `s6 = x22`, `s7 = x23`, `s8 = x24`, `s9 = x25`, `s10 = x26`, `s11 = x27`.

Probe (scratch file importing `Main.TotalImage`, existing oleans, no rebuild, rc 0): `#check @total`, `#check @total_image`, `#print axioms total_image` (`propext`, `Classical.choice`, `Quot.sound`), `#print MainFits` (seven fields, no parameters), `example : MainFits := mainFits`.

## Required checks

### 1. Statement fidelity: pass

`total` concludes `MainC env p i need`; `total_image` concludes `MainC env (liftProg GenF.fns) GenF.Idx.Main need` (the probe prints both).

Hypotheses of `total`:
- `hp : p[i]? = some (tmpl L)`, `hL : L.WF p`: the template at `i`, its link. Discharged at the image by `tmpl_eq`, `wf`.
- `hA`: `ALLOCATOR` at `0xa0002008`. Discharged by `wf_d_ALLOCATOR.trans rfl`.
- `hn : GenF.Needs.Main ≤ need`. A real stack bound, kept in `total_image`.
- `hd1`, `hd2`: the two static words at the link's addresses. At the image they become `(0xa0000388, 0x0555555555555555)` and `(0xa0000330, 0x0249249249249249)` in `env.data`. I read both words out of `out/genF.elf` at those addresses: they match. So the hypotheses hold of the real image and are not vacuous. They have the same shape as `LayoutData`'s and `TableSumcheck`'s data hypotheses.
- `hC : Callees env p L need`: six frozen contracts, each at a need that fits below the frame. At the image, five are discharged (`newContract_image_le`, `AllocateFirstFit.total_image`, `Deallocate.total_image` at 80, `capacity_overflow_image`, `halt_image`). `walk` comes from the hypothesis `hW : WalkC … GenF.Needs.Verifier.Walk`, as the defence says.
- `hF : MainFits`: a closed `Prop`. It is proved (`FitsBudget.mainFits`), so it is not `False`, and `total_image` discharges it. It cannot smuggle anything in: whatever its fields say, `total_image` holds without it.

`total_image`'s remaining hypotheses are `htag0`, `htag1`, `hdata`, `hsl` (`newContract_image_le`'s, the same in `Mem.Closure` and `Hash.Closed`), `hd1`, `hd2`, `hn`, `hW`. All are justified. `env.alloc = AllocEnv.image` and the word bound are `MainC`'s own antecedents (`he`, `hlen`), not extra hypotheses.

### 2. `Fx` against `Layout.Frame.Ctx`: pass

Each `Ctx` field (`Layout/Frame/Base.lean:83`) maps to `Fx` as follows:
- `hp`: `Fx.hp`.
- `hae`: `Fx.hae`.
- `top` (`sp + fs = top` as words): derived from `r0sp` and `Ent.sp = R0 .x2 - 0x1a0`, as in `Ret.lean`'s `htop`.
- `spN`, `stk`, `al`, `win`: the fields of the same names.
- `fsn` (`0x1a0 ≤ need`): from `needLe` (`36688 ≤ need`, `Ok.frn`).
- `fs16`: a constant.
- `hheap`: rightly absent, because `main` builds its heap at `Heap::init`.
- `lohi`, `hifs`, `km`, `kr`: these are `Lay`'s keep facts. `main` instead keeps its callee-saved registers in frame slots (`Cut.Saved`, `Fr.saved`) and restores them in `ret_ok`.

`Fx` adds `static`, `pre`, `len`, `hd1`, `hd2` and `hL`. The no-code fact is derived (`WindowsH.after` on `Fr.code`). The windows and alignment are derived in `PCommon` (`Ok.win`, `Ok.sl_toNat`, `Ok.sp_al`, `Ok.align_sl`, `Ok.input`).

`fx_of_pre` takes only:
- `HoldsTH.pre`, which gives `r0sp`, `stk`, `static`, `pre`, `al` and `win`;
- `MainC`'s antecedents `he` and `hlen`;
- `total`'s own `hp`, `hL`, `hA`, `hn`, `hd1`, `hd2`.

Nothing in that list concerns the allocator.

### 3. Over-constraint at internal boundaries: pass

Every internal boundary is consumed by a head that `total` proves outright. The chain is `k577`, `k414`, `k400`, `k173`, `seg136`, `loop123`, `seg72`, `seg38`, `p1`, with `K400` built from `k414 (k577)`. None of these is a hypothesis, so every internal boundary is established by the part before it on every path the kernel checked. An over-constrained internal boundary would show up as a failed build, not as a silent gap.

Spot checks against the listing:
- **X400.reader**: `s10 = N - pos`, with no `x23` (`8c00504dda`). Every edge into 400 checks out:
  - 162: `s5 ≠ 0` fails, so `nph = 0`, and `s10 = s2 - 1` from 160.
  - 166: `a3 = 24 s5 = 0` at 146, and `s5 ≤ 0x0555…` from 140, so `s5 = 0`.
  - 399: the phase loop's exit, where `s11` is reloaded from `0x50` (stored at 172).
  - `idx`'s `x27 = nph` holds on all three edges.
- **X384**: two edges enter, 375 and 383. The empty-paths edge (182 to 376 to 383) stores capacity `0` at `0x18` and the dangling pointer `8` at `0x48`, and leaves `s11 = 0`. `X384.paths` states the capacity word `= ph.length` (`with_capacity(npa)`, filled exactly) and a `BufPre` at capacity `ph.length`, so the pointer is constrained only through `BufPre`. `bound` is the word stored at 181. `x19 = 1` comes from 171, 354 and the 376 edge (no write to `s3`).
- **X236, X354**: the registers stated match the liveness sets at 236 (`x9`, `x13`, `x19`, `x22`, `x29`, …) and 354 (`x10`, `x11`, `x29`, …).
- **X506**: `Fy` without `list`. `s1` is unset on the 448-to-506 edge (see 6).
- **X563**: `Fv` without `list`. Labels 563 to 576 read `sp + 0x58`, `s0`, `s3` and `s4`, not `s1`.

Liveness logs: `main_x72`, `main_x136`, `main_x236`, `main_x354`, `main_x384`, `main_x400` and `main_p5` all report 0 gaps. `main_p5` covers `Y427`, `Y438`, `Y448`, `X452`, `X454`, `Q467`, `X469`, `X480`, `X492`, `X506`, `B524`, `X526`, `R537`, `X539` and `X563`, so all 21 boundaries are covered.

Twins: all 21 are in `contract-fuzz/contracts/main_bounds.py`. Every `mb-*` mutation fails: field failures are nonzero, and the P5 logs end `rc=1`.

None missing.

### 4. Subperm workaround: pass

`MainPostC` is `MainPostH ∧ (a0 = 0 ↔ MainAcc)`, and `MainPostH` is `a0 = 0 ∨ a0 = 1`. `HoldsTH.post` adds `AbiRegs`, `FrameW W m0 m'`, `env.Static m'` and the code map. None of these mentions the heap's live set.

The write-set frame `FrameW (HeapW env [] [] …) m0 m` is carried in `Fr.frame` at every cut, independently of `HeapM` and of the `Subperm` forms. `k577` uses only `hS.fr`, `hS.dec` and `hS.verdict`, never `M5V.heap`.

So an empty block that still owns a buffer can stay in `live` at 577 with nothing lost. `M5V.heap` is `∃ τ, HeapPre … live [] τ m` for whatever `live` the producer chooses (`K577` quantifies over `lv`), and the `Subperm` forms supply it.

The bridges `Cut.M5R.r537`, `Cut.M5B.b524`, `Cut.M5P.x452` and `Cut.M5Q.q467` are weakenings from `Perm` to `Subperm`. Every free inside the loops gets its block's membership in `live` from the `Subperm`, through `subperm_erase` or the same pattern inlined.

### 5. Budget separation: pass

I computed `Total`'s import closure (332 modules in this package) by walking the `import` lines. It contains no `Main.Budget`, no `P*Budget`, no `FitsBudget` and no `Model/Complete`.

Its budget-sounding members are:
- `Main.Fits`: definitions only.
- `Bus.Obligations.NewLen`: a Model lemma, `newRust_len_lt`, whose header says it is neutral.
- `Walk.Obligations.Ground`: its header says it is neutral.
- `Rv64mc.Heap.Budget`: imported by the frozen `DecodeStmt` for `decodeP` and `verifyBound`. Of its theorems, only `room_le_heap` is used, and only in `DecodeStmt`. No safety part uses one, so it is neutral arithmetic.

`Rv64mc.Heap.BlockMembers` (the trace module) is also in the closure, through `Main/Model.lean`. It was already there through `BytecodeNew/Cut.lean` and `DecodeStmt`, so this is not a regression.

`mainFits` is proved only in `FitsBudget.lean`. `TotalImage` is its only importer.

`status.md` line 185 ("Wave E2") names only `MainFits`.

### 6. The x9 / no-phase finding: pass, with a label slip in the defence (finding 2)

`s1 = x9` is set at 450 (the phase path) and at 522 (the block path), and nowhere else in 400 to 576. On the 448-to-506 edge (`s5 = 0`), `s1` still holds whatever 398 loaded from `0x28`. So `X506 : Fy` (no `list`) is right. `Fz` is used only at 452 and 467, which are reached only after 450.

`Fb` at 524 and 537 is reached only after 522. On the 520-to-563 edge, labels 563 to 576 do not read `s1`, so `X563 : Fv` is right.

518 to 563 directly needs `b.blocks.length = 0`. The proof does not rely on that edge being unreachable: it handles the edge.

### 7. Hygiene

- No `sorry`, `axiom`, `native_decide`, `bv_decide` or `implemented_by` in the changed files.
- Every theorem in `P4`, `P5*`, `Ret`, `Parts`, `Total`, `TotalImage`, `FitsBudget` and `Model` is pinned. The part files pin their top `k…`/`seg…` theorems.
- One heartbeat raise: `seg286` (`P3Sibs.lean:412`, 250000). It carries a one-line justification (one symbolic run over 32 stores, no cut between them). The defence adds that the closers are already split out. Accepted.
- No line over 120 characters, counted in characters.
- No em or en dashes.
- No measurements in comments. One plan phrase (finding 4).
- Unlisted duplicates (findings 1 and 5).

## Findings

1. **minor**, `Main/Budget.lean:61`, `:68`, `:305`, `:307`, `:314`, `:319`, `:324`, `:331` against `Main/P3Defs.lean:84-98` and `Main/P1.lean:88-93`.
   - **What.** `Budget.pathsSpent_push`, `Budget.phasesSpent_snoc` and `Budget.newD_le_newP` are dead: nothing in the tree uses them. The safety side uses its own copies, `pathsSpent_push'`, `phasesSpent_snoc'` (`P3Defs`) and `newD_le_newP'` (`P1`). The other `Budget` lemmas named in the `What` line (`newD_none`, `vecBytes_zero`, `vecBytes_pos`, `phasesSpent_nil`, `pathsSpent_nil`) are also unused.
   - **What `status.md` lists.** Its E2 dedup note (line 151) lists only `newD_le_newP'` and the two `vecAtH_of_bufPre` forms. It does not list the primed spend lemmas.
   - **Failure scenario.** The dedup pass keeps both copies of the spend equalities. Or it deletes the safety-side primed copies in favour of `Budget`'s, which pulls `Main.Budget` into `Total`'s closure and breaks the separation that check 5 relies on.
   - **Fix.** Delete the unused `Budget` lemmas. The neutral equalities already live on the safety side, and the budget side can import them from `P3Defs` and `P1`, or from a small neutral module. Otherwise, add the primed pair to `status.md`'s list.
2. **minor**, `wWE2-defence.md`, E2-6 and E2-9 (drift).
   - **E2-6.** It says "448 jumps to 506 before 525 sets `x9`". `x9` is set at 522 (and 450). 525 is the block loop's exit test.
   - **E2-9.** It cites `run_fuzz_main_bounds_e2_full.log` as the full-corpus evidence. At review time (05:11 UTC) that file is untracked and has no summary line (66 lines), and the run that writes it is still going (PID 4087627, `timeout 3000`).
   - **Failure scenario.** A reader takes E2-9 as evidence of a completed full run when the committed full runs are `run_fuzz_main_bounds_full.log` (204 runs) and `run_fuzz_main_bounds_p5_full.log` (192 runs), both with 0 failures.
   - **Fix.** Correct the label. Commit the log once its run ends with a `summary:` line, or cite the two committed logs instead.
3. **nit**, `Main/P3Loop.lean:7`. "the leaf's copy at 228, which reads nothing". The copy loads a leaf word from the input at 228 on every iteration (`a1` walks the input from `s3`). What it does not do is take a decoder step or move the reader (`P3Leaf.lean:6` says this correctly: "reads nothing from the decoder").
   - **Failure scenario.** A repairer believes the 228 loop touches no input memory and drops the input window facts from `M3L`.
   - **Fix.** Say "which takes no decoder step".
4. **nit**, `Main/Parts.lean:112`. "(`WalkC`, a hypothesis until its image theorem lands)" is a plan in a docstring, against the rule of no plans or history in reference text.
   - **Fix.** "(`WalkC`, a hypothesis of `total_image`)".
5. **nit**, `Main/P5B.lean:218-219`, `:356-357` and `Main/P5S.lean:176`, `:259`, `:380` against `Main/P5P.lean:397`. `subperm_erase` exists, yet the same perm-to-subperm-to-erase step is written inline five more times. `mem_outer` (`P5P.lean:796`) and `mem_outer'` (`P5S.lean:213`) differ only in an extra list.
   - **Fix.** Use `subperm_erase` at those sites. Optionally state one `mem_outer` with the prefix list as a parameter. Or list them under `status.md`'s E2 dedup note.

No blocker or major findings. The composition is closed, apart from `WalkC` and the env data facts the defence names. Those facts hold of the real ELF. Every internal boundary is discharged by the kernel-checked chain. `Fx` covers `Ctx`. The `Subperm` workaround loses nothing that `MainPostC` or the frame needs. The safety closure imports no `BoolVerdict` module.

## Verdict

**Accept with fixes.** Findings 1 and 2 should be fixed or recorded before the merge. Findings 3 to 5 are optional.

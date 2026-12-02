# Defence: wave L1b (track L, first wave, continued)

- **Worktree / branch:** `leanVM-t14`, `formal/rv64mc-faithful-wl1b`.
- **Base:** `501ef460b` (wave L1's defence, `wl1-defence.md`).
- **Brief:** the coordinator's message for L1b: the defence's open items 1 to 4 (`add_scaled`, `spec_extend`, `concat`, the rest), A0's site contracts at every allocator call, `GrowSpecT.site`'s first measurement; budget 3 agents (2 while A0 closed out); later the L1 review's findings (rounds 1 and 2).
- **Commits, oldest first** (first parent):
  - `4d7179dfc` Merge `formal/rv64mc-faithful-a0` (A0's site contracts and loop combinators).
  - `73b5be244` Merge `da7e747354` (`formal/rv64mc-faithful`: A0's close-out with `AllocAtS.under`, `AllocNew.under`, the fuller `GrowNew`; T2). One conflict, `capture.py`'s contract imports and table: both sides kept.
  - `98fdbe2e7` fix: `SpecExtendFormC` corrected (F1, F2 below).
  - `f7923aa11` feat: `addScaledP_le`, the drop bridges, `Form` alignment for B.
  - `1dca852de` fix: `AddScaledPre` asks `own.Nodup` (R1-1); `OptPlacementAtH` over `GenF.Layouts`, bounded (R1-5).
  - `38d1d2d2d` fix: `AddScaledPost` pins the capacity to `capTo` (R2-1).
  - the commit adding this file.

The lead proved nothing itself; sub-agents got fresh briefs (`scratchpad/run-wl1b/common.md` and one brief per function), never forks. Statement changes, their fuzz and the merges were the lead's. Every Lean command ran through `lean-slot.sh` with `LEAN_SLOTS=12 LEAN_SLOT_MIN_FREE=40 LEAN_SLOT_NOSCOPE=1` and a timeout (`run-wl1b/lean.sh`).

**The wave was cut short:** at 17:00 UTC the organization's monthly spend limit (HTTP 429, resetting at 21:30 UTC) stopped the `spec_extend` and `concat` workers mid-proof; the `add_scaled` worker had handed back twice to protect its context. No function of items 1 to 3 is finished. Their work in progress is in the worktree, uncommitted (a finished function is one commit, `WFcommon` 9), each with a handoff (section 3).

## 1. Frozen statements changed

### 1.1 `SpecExtendFormC` (`Layout/Defs.lean`, `98fdbe2e7`), approved by the coordinator

- **What.** Before: `SpecExtendPost … := ∃ bufs bs', FormsAtH m' x10 (fs ++ src) bs' ∧ bs'.Perm (bufs ++ ebs) ∧ live'.Perm (bufs ++ live.diff own) ∧ ∀ b ∈ bufs, b ∉ live ∨ b ∈ own`; `SpecExtendPre`'s conjunct `x10 + 24 ≤ x11 ∨ x12 ≤ x10`. After: the post ends `∧ (∀ b ∈ bufs, …) ∧ memNat m' x10 = specExtendCap (memNat m x10) fs.length src.length`, with `def specExtendCap (cap len k : Nat) : Nat := if k ≤ cap - len then cap else max (max (2 * cap) (len + k)) 4`; the `Pre` conjunct is `src = [] ∨ x10 + 24 ≤ x11 ∨ x12 ≤ x10`.
- **Why.** Found by the first `concat` worker. F1: concat reserves `total` once and calls `spec_extend` three times on one `Vec`; without the capacity a callee meeting the post could shrink the buffer, the next call would regrow past `concatP`, and `ConcatFormC` would not follow. F2: the frozen `Pre` constrained an empty slice's dangling pointer (`WFcommon` 3); `ss = [[],[],[]]` with slice 0's pointer at concat's `sp + 16` meets `ConcatPre` but not `SpecExtendPre`. The reviewer (round 1) confirmed both and found the corrected form clean (concat's three calls compose).
- **Claims.** Weaker `Pre`, stronger post: the corrected contract implies the frozen one. Its callers: `concat`, and `Flushes::bytecode` twice (L2); the first commit message's "only caller" was wrong (review R1-11).
- **Evidence.** `lake build Rv64mcFaithful.ProofF.Layout.Defs`: rc 0. The Python `Pre` had `if n and not (…)`: it skipped exactly the conjunct that was false in Lean (wave K2's pattern); it now matches. `fuzz_l1b.py` (new, unit-constructed states, every conjunct of `SpecExtendPre`/`Post` checked): `empty` (an empty source slice whose pointer lies in the header's range) 2000 ok, `reserve` 2000 ok, `noreserve` 2000 ok, `full` 652 ok and 1348 exact stops; mutations `pre-apart` 200/200, `cap-off` 200/200 twice, `stop-loose` 129/129 stops. Capture on all fixtures: `run_capture_l1_1201.log`, 72 runs, 54804 calls, 0 failures.

### 1.2 `AddScaledPre` asks `own.Nodup` (`Shared/Contracts/Layout.lean`, `1dca852de`, review R1-1, approved)

- **What.** Before: `HdrH … x10 … ∧ FormAtH m x10 f own ∧ HdrH … x11 … ∧ ∃ gbs, …`. After: `HdrH … x10 … ∧ FormAtH m x10 f own ∧ own.Nodup ∧ HdrH … x11 … ∧ ∃ gbs, …`.
- **Why.** `FormAtH` admits two monomials sharing one buffer; `own = [q, p, p]` met `Pre`, and with `other` empty the code returns at once while the post forces `bufs = own` into a duplicate-free live set: false as frozen (the reviewer's kernel cores `formAtH_dup`, `addScaledPost_false_of_dup`). The drops' `DropPre` already has `Nodup`.
- **Evidence.** `layout.py`'s `AddScaledC.pre` checks `own` distinct. Capture: `run_capture_l1_1301.log`, 72 runs, 55544 calls, 0 failures. Round 2: resolved.

### 1.3 `OptPlacementAtH` (`Shared/Repr/Layout.lean`, `1dca852de`, review R1-5)

- **What.** Before: `OptPlacementAtH M a o := Spec.Layout.OptPlacementAt M a o` (legacy `Layouts`, `variableCount` unbounded). After: a `match` over `GenF.Layouts.OptionPlacement` (tag at `tagOffset`; `some p`: tag `Some.tag`, `p.variableCount < 2 ^ 64`, `variables` and `index` at `Some.f0 + Placement.*`), track F's `PlacementAtH` shape inline until F3 is in the base. The module imports `Rv64mc.Model.Layout` instead of the legacy `Spec.Layout.Repr`.
- **Why.** Without the bound the predicate does not determine the Model's value (`optPlacementAtH_not_inj`), so F's `PlacementAtH` cannot be derived from `LayoutAtH`; and `wl1-defence.md`'s "every offset `GenF.Layouts`'" was false for it. Round 2: fit to build on.
- **Evidence.** `lake build` of the contracts, the drops' images, `ColImage`, `ProdImage`, `DropBridge`, `FormAlign`: rc 0.

### 1.4 `AddScaledPost` pins the capacity (`Shared/Contracts/Layout.lean`, `38d1d2d2d`, review R2-1, approved)

- **What.** Before: `∃ bufs, FormAtH m' x10 (addScaledRust f g w) bufs ∧ live'.Perm (bufs ++ live.diff own) ∧ ∀ b ∈ bufs, b ∉ live ∨ b ∈ own`. After: `… ∧ (∀ b ∈ bufs, …) ∧ memNat m' x10 = capTo (memNat m x10) (addScaledRust f g w).terms.length`. `capTo` (`grow_one`'s chain, `if n ≤ c then c else capTo (max (2 c) 4) n`) moves from `Layout/AddScaled/Model.lean` to `Shared/Contracts/Layout.lean`; Model re-exports it.
- **Why.** F1's defect on `add_scaled`: without it B's budget for `verify_bus_balance`'s loop must assume a regrowth at every call.
- **Claims.** Exact for the code: it grows only on an insert into a full vector, by `grow_one`'s step; the worker's invariant already carries `capTo cap0 |pre k|` (`Inv.lean`'s `HeapK`).
- **Evidence.** `layout.py`'s post checks it; `fuzz_l1b.py` `as-grow` (self full, new monomials) 2000 ok, `as-nogrow` 2000 ok; `as-cap-off` caught 200/200 in both. Capture: `run_capture_l1_1304.log`, 72 runs, 56284 calls, 0 failures. Builds of the contract, `AddScaled.Model`, `Loop`, `AddScaledBudget`: rc 0.

### 1.5 The rules added during the wave

- `WFcommon` (K2): every Lean conjunct has a Python check, every path a state reaching it. Applied to `SpecExtendFormC` and `AddScaledC` above (the conjunct-by-conjunct `pre` in `fuzz_l1b.py`; for `AddScaledC.pre`: both `HdrH`, `FormAtH`, `Nodup`, `other`'s blocks). Not yet applied to `ColC`, `ProdC`, `ConcatFormC` and the drops beyond what L1 checked.
- `WFcommon` (B2): `KeptH` is not a window; a Rust-only panic is a `Fail` only with a Model unreachability lemma. L's contracts need no change: none uses `KeptH` (every loaded region is a block in use or placed by `HdrH`/`SrcH`: a stack bound or inside a block in use), none has a `Fail` (`concat`'s `capacity_overflow` is excluded by `Pre`'s windows). Both rules are in the `tables` brief.
- T's runtime contracts (`Shared/Contracts/Runtime.lean`, `ConcatSliceEC`, …): L1's functions call none of them, so nothing to import.

## 2. Finished: `f7923aa11` (no allocator site)

- `Layout/AddScaledBudget.lean`: `theorem addScaledP_le {f g : Form} (cap : Nat) (hF : f.terms.length ≤ 258) (hO : g.terms.length ≤ 81) (hD : ∀ t ∈ g.terms, t.1.length ≤ 2) : addScaledP f g cap ≤ asAllow` (`asAllow = 2000000`, `waves.md` 6's "2 MB each"; legacy shapes `asB 258 81 2`; any `cap`). One call's bound at these shapes is 56,992 bytes; the 2 MB is a side's allowance over all its calls, so B's sum needs `|self| ≤ 258` at each call (legacy `LayoutOkI`) and, now, R2-1's capacity (the reviewer measured the real sum at about 0.22 MB).
- `Layout/DropBridge.lean`: `formsB_perm_of (h : FormsAtH M a fs bs) : (formsB M a.toNat).Perm bs`, `bbB_perm_of`, `layoutB_perm_of (h : LayoutAtH M a l bc bs) : (layoutB M a.toNat).Perm bs`, the generic `vecB_perm`, the drops' length conjuncts (`bbOk_of`, `layoutOk_of`, …), `dropPost_perm` (any live set), `nodup_own_of_perm`. `bs.Nodup` does not follow from a representation; the caller supplies it.
- `Layout/FormAlign.lean`: `formEvalHeap (hA : AllocAt env.alloc m g live) (hb : ∀ b ∈ bs, b ∈ live) : ∀ b ∈ bs, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top ∧ b.addr % 8 = 0` (B's `FormEvalPre` block conjunct), `formEvalHeap_of_perm`, `formAtH_iff` (B's `FormAtH` is L's).
- **Evidence.** `lake build …DropBridge …FormAlign …AddScaledBudget`: rc 0, about 2 s a module, no raise; axiom pins pass (some within fewer than the three standard axioms).
- **To do (review R2):** move `FormAlign` and `DropBridge` into `Shared/` (brief written).

## 3. Not finished (work in progress in the worktree, uncommitted)

### 3.1 `add_scaled` (two workers, both handed back to protect context)

- Done: `FieldCopy.lean` deleted, `Update.lean`/`Write.lean` import `Shared/Lemmas/FieldBlocks` and `Exec` (review R1-7). `Inv.lean` (the invariant at label 81: `En`, `SavedA`, `HeapK` with the live set, provenance, `FormAtH` of `pre k`, the top bound and `capTo` capacity, `Core`, `Inv`), `Step.lean` (`upd_core : Core env E k M → … → Core env E (k + 1) M2`, the update case), `InsCore.lean` (`ins_perm`, `insMem_ne`, `CloneOut.sum`). Part hypotheses weakened (internal, no frozen statement): `head`'s `ms = [] ∨ MonosAt …` and `insert`/`ins_mid`'s `ptr < 2 ^ 64` (an empty `self`'s dangling pointer); `MidMem`'s no-grow case keeps every word outside the stack; `ShiftMem`'s keep clause without alignment. All build rc 0 (`lake build …AddScaled.InsCore`), no raise.
- Open: `ins_core` (first 100 lines in `run-wl1b/add_scaled/ins_core_wip.lean`, no obstacle found), `iter`, the loop, prologue and epilogue, `total`, `total_image`, the grow site re-proved with `GrowSpecT.site`. Plan: `run-wl1b/add_scaled/HANDOFF.md`.

### 3.2 `spec_extend` (stopped by the spend limit)

- Done (worker's handoff; builds rc 0 through `SpecExtend.Begin`): `Inner.lean` `inner_ok` closed. The kernel deep recursion was not the memory match (the memories were syntactically identical) but register goals closed by `rfl`, where the kernel unfolded `getMem` over the `setMem` chain; cure: `with_reducible exact Tactic.rf_get_xK ..`. 472,779 heartbeats (raise 710,000); its inner `aff` site still reads the raw `AffSpecT`. `Loop.lean`: `inner_loop`, `outer_loop`, `loops_ok`. `Start.lean`, `Begin.lean` (`ou_start`). The corrected contract absorbed (`OuMem`'s capacity conjunct, `exit_post` proves it).
- In progress at the stop: the entry with `do_reserve` (`NoRes.lean`, `Res.lean`, not checked to build), with `GrowSpecT.site` (`F.hres.site`): a probe run gives 11 goals in 7 s. Open: the entry, `total`, `total_image`. Plan: `run-wl1b/spec_extend/HANDOFF.md`.

### 3.3 `concat`

- The first worker found F1, F2 (section 1.1) and stopped at the contract; its probe of the entry run with `haff.site` is `run-wl1b/concat/P0.lean`. The second worker stopped at its call lemma (the spend limit); its files are `Layout/Concat/` (not checked to build). The image theorem will leave open `SpecExtendFormC` and the environment fact `(0xa0000388#64, 0x0555555555555555#64) ∈ env.data` (the `d_c8` constant; review R1-11).

### 3.4 Item 4 and the review's remaining findings

- `tables`' cut predicates: not started (brief `run-wl1b/tables-brief.md`, with the K2 and B2 rules).
- R1-6's `Shared/` lemmas (`FormAtH.keep`, `VecAtH.keep`, `FormAtH.unique`, `nodup_of_live`, `FormsAtH.slice`, the `nil` cases, `LayoutAtH` projections with K's `shapeAt`), the reviewer's `nodup_of_post`, moving `FormAlign`/`DropBridge`, R1-8 (cut `Col.Tail.tail`, 987k), R1-9 (pins on `Col.total`, `Prod.total`), R1-10 (the measurement in `totalG`'s comment): not started (brief `run-wl1b/r16-brief.md`).

## 4. Costs

| item | agent time | lines | allocator sites |
| --- | --- | --- | --- |
| `add_scaled` (two handoffs) | about 2.3 h | `Inv` 269, `Step` 214, `InsCore` 73 (plus edits to parts) | none proved this wave |
| `spec_extend` | about 3.5 h | `Inner`, `Loop`, `Start`, `Begin` (in progress) | inner `aff` with the raw contract; `do_reserve` with `GrowSpecT.site` not finished |
| `concat` (two workers) | about 1.2 h | probe only | `aff` with `haff.site`: entry run to the call, 17 goals, not closed |
| item 4 | about 0.2 h | 431 (`AddScaledBudget` 119, `DropBridge` 253, `FormAlign` 59) | none |

**Per-site cost and `GrowSpecT.site`: no measurement.** No allocator site was closed with A0's tools this wave: `GrowSpecT.site` was reached at `spec_extend`'s `do_reserve` (a run with it gives 11 goals in 7 s, cheap so far) but not closed, and `add_scaled`'s grow re-proof was the last item of its plan. The figure is still owed.

## Where to look hardest

- The four statement changes (section 1), each implying or strengthening as claimed, and `capTo`'s move (Model's lemmas now unfold the shared `def`).
- `fuzz_l1b.py`: whether its `pre` is the Lean `Pre` conjunct for conjunct (it places headers and slices on the caller's stack only; `HdrH`'s heap case is reached only by the fixtures).
- The weakened part hypotheses of `add_scaled` (3.1): internal, but `ShiftMem` and `MidMem` changed meaning.

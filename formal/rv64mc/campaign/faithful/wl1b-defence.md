# Defence: wave L1b (track L, first wave, continued)

- **Worktree / branch:** `leanVM-t14`, `formal/rv64mc-faithful-wl1b`.
- **Base:** `501ef460b` (wave L1's defence, `wl1-defence.md`).
- **Head:** the commit that last changes this file (the review fixes, after faithful `6b6670f736` is merged); the proof review (`review-wl1b-proofs.md`) read `4b38a68552`.
- **Brief:** the coordinator's message for L1b: the defence's open items 1 to 4 (`add_scaled`, `spec_extend`, `concat`, the rest), A0's site contracts at every allocator call, `GrowSpecT.site`'s first measurement; budget 3 agents (2 while A0 closed out); later the L1 review's findings (rounds 1 and 2).
- **Commits, oldest first** (first parent):
  - `4d7179dfc` Merge `formal/rv64mc-faithful-a0` (A0's site contracts and loop combinators).
  - `73b5be244` Merge `da7e747354` (`formal/rv64mc-faithful`: A0's close-out with `AllocAtS.under`, `AllocNew.under`, the fuller `GrowNew`; T2). One conflict, `capture.py`'s contract imports and table: both sides kept.
  - `98fdbe2e7` fix: `SpecExtendFormC` corrected (F1, F2 below).
  - `f7923aa11` feat: `addScaledP_le`, the drop bridges, `Form` alignment for B.
  - `1dca852de` fix: `AddScaledPre` asks `own.Nodup` (R1-1); `OptPlacementAtH` over `GenF.Layouts`, bounded (R1-5).
  - `38d1d2d2d` fix: `AddScaledPost` pins the capacity to `capTo` (R2-1).
  - `4cd32e956` docs: this defence's first version.
  - `d8db14c30f` feat: `Shared/Lemmas/Layout.lean` (R1-6), the one-step growth bounds (R3-1), `Col.Tail.tail` cut, pins (R1-8 to R1-10).
  - `0b6822b9c4` feat: `concat` at the image, `SpecExtendFormC` open. `fc2f11124a` docs: WFcommon 13's `GrowSpecT.site` notes.
  - `d1ea7ac7e7` refactor: `Shared/` imports no track module (review R2).
  - `2697dae56d` feat: `spec_extend` at the image (open `hae`). `451ef6ce87` docs: its status hash.
  - `cc0c7d2930` feat: `tables`' cut predicates through T15 (label 1292), fuzzed.
  - `5fcfe2f88f` feat: `Auto/SiteGrow.lean` (`GrowSpecT.siteH`, `siteHdr`), measured at `spec_extend`'s `do_reserve` (section 4).
  - `3d3808eebb` feat: `concat` closed at the image through `spec_extend`'s `total_image`.
  - `883b711439` feat: `buildLayoutRust_depth` (walk's K3 `depth = 12`).
  - `1213b88ae2` feat: `add_scaled` at the image.

The lead proved nothing itself; sub-agents got fresh briefs (`scratchpad/run-wl1b/common.md` and one brief per function), never forks. Statement changes, their fuzz and the merges were the lead's. Every Lean command ran through `lean-slot.sh` with `LEAN_SLOTS=12 LEAN_SLOT_MIN_FREE=40 LEAN_SLOT_NOSCOPE=1` and a timeout (`run-wl1b/lean.sh`).

**Interruptions:** the organization's spend limit (HTTP 429) stopped workers twice; each resumed from its own handoff or transcript. The first version of this defence (`4cd32e956`) was written at the first stop; sections 3 and 4 below replace its account of unfinished work.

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
- Moved to `Shared/Lemmas/` at `d8db14c30f` (review R2).

## 3. Functions at the image

| function | theorem | open | lines (modules) | raises |
| --- | --- | --- | --- | --- |
| `Form::add_scaled` | `Layout.AddScaled.total_image (env) (hae) (hd : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data) (hn : GenF.Needs…AddScaled ≤ need) : AddScaledC env (liftProg GenF.fns) GenF.Idx…AddScaled need` | `hae`, clmul's class mask in `env.data` | 4,964 | `InsCore.ins_core` 750k (use 491,899), `Ends.prologue` 360k (use 238,831) |
| `Vec<Form>::spec_extend` | `Layout.SpecExtend.total_image (env) (hae) (hn) : SpecExtendFormC env (liftProg GenF.fns) GenF.Idx…SpecExtend need` | `hae` | 3,665 | `Inner.inner_ok` about 580k (use 383,660; review N3) |
| `verifier::layout::col`, `prod` (L1) | `Layout.Col.total_image`, `Layout.Prod.total_image` | `hae`, `E::pow`'s two `env.data` words (`0xa0000348`, `0xa00003e0`), by `Field.EPow.total_image` (review I1) | | `Prod.Tail.tail` brought under 1M (review N5) |
| `[&[Form]]::concat` | `Layout.Concat.total_image (env) (hae) (hn) (hd : (0xa0000388#64, 0x0555555555555555#64) ∈ env.data) : ConcatFormC …` | `hae`, `d_c8` in `env.data` | 1,280 | none |

`add_scaled`'s `total` takes its callees' contracts (`AffSpecT`, `HaltH`, `MemcpyGH`, `ClmulC`, `GrowOneSpecT 8 40`, `MemmoveGH`, `MemcmpH`); `total_image` discharges each by its image theorem (`alloc_image_c`, `Mem.Closure`, `Field.Clmul.total_image`, `memcmp_image`, `halt_image`). Its loop is `Auto.loopUp` over `Inv` with `iter` (78k heartbeats); the prologue's `len = 0` branch skips three slots, so the epilogue takes `SavedA`, static, code, frame and `HeapK`, not `Core`. Part hypotheses weakened during the wave (internal): `head`'s `ms = [] ∨ MonosAt …`, `insert`/`ins_mid`'s `ptr < 2 ^ 64`, `MidMem`'s no-grow case, `ShiftMem`'s keep clause.

**`tables`** (item 4): cut predicates frozen and fuzzed through T15 (`cc0c7d2930`: entry, `C60`, `C152`, `C203`, `HS`, `HC`, `HD`, `CV`, `CA0`, `CC0`, `CC1`, `CM0`, `CM1`, `CM2`, `HV`, `CP`, `CX`; 36 inputs, every path reached, `reg`/`heap`/`model` mutations caught). T16 to T32 are in progress. `D` (the peak) and the callee contracts stay parameters of `Fx` until L2/L3 freeze them.

**`BuildLayoutC`**: being frozen with the post `buildLayoutRust … = some l ∧ LayoutAtH M' a l bc bs` (coordinator's decision), so walk gets K3's `depth = 12` from `LayoutAtH.keccak` and `buildLayoutRust_depth`.

## 4. Costs and allocator sites

| site | form | call-site lines | heartbeats of the containing declaration |
| --- | --- | --- | --- |
| `concat`'s `aff` | `AffSpecT.site` | 145 (`aff`) | 78,564 |
| `concat`'s call to `spec_extend` | `ContractTH.call` | 144 (`call_ok`) | 30,278 |
| `add_scaled`'s `grow_one` (`ins_mid`) | `GrowSpecT.site` | 9 (was 17), bridge 23 (was 59) | 157,761 (was 198,223) |
| `spec_extend`'s `do_reserve` | `GrowSpecT.site` | about 15, bridges about 110 | 155,583 |
| `spec_extend`'s `do_reserve` | `GrowSpecT.siteHdr` | 7, bridges 143 lines in all (was 183) | 155,808 |

`siteHdr`'s precondition keeps the call's five equations in one structure (`GrowHdr`): as five conjuncts the executor ran its side-goal closer on each and `entry_ok` took 413,307 heartbeats. Usage and figures: `a0-defence.md`, "A grow site (wave L1b)".

## Not done

- **Raw `alloc_site` at L1's sites.** `Layout/AddScaled/Clone.lean` (two calls), `Layout/SpecExtend/Site.lean` (two calls), `Col` and `Prod` still read the raw `RustAllocSpecT`/`AffSpecT` through their own `alloc_site` lemmas, proved before A0's `.site` forms existed. They are closed and cost nothing more to keep; converting them would only re-measure A0's saving (review N10).
- **Twin helpers** (review N7, kept): `Col/Tail` and `Prod/Tail`'s `PostX`, `StopX`, `mem0`, `Saved`, and the `Saved` of `SpecExtend/Defs` and `Concat/Defs`.
- **Namespaces in `Shared/`** (review N13): the moved modules keep their tracks' namespaces, as their docstrings say.

## Where to look hardest

- The four statement changes (section 1), each implying or strengthening as claimed, and `capTo`'s move.
- `fuzz_l1b.py`: whether its `pre` is the Lean `Pre` conjunct for conjunct (it places headers and slices on the caller's stack only; `HdrH`'s heap case is reached only by the fixtures).
- `add_scaled`'s weakened part hypotheses (section 3): internal, but `ShiftMem` and `MidMem` changed meaning.
- `GrowSpecT.siteHdr`: that `GrowHdrW` is `GrowW` at the caller's numbers and the stop no weaker than `GrowStop` allows.

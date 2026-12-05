# Defence: track W, wave E2 (`main`'s total proof)

- **Worktree / branch:** `leanVM-t10`, `formal/rv64mc-faithful-ww2`.
- **Base:** ww2 after the merge of we0 `4d1fd857fe` (`70d5b01733`); faithful `7aa106c844` merged at `df488ea8f8`.
- **Head:** the commit adding this file; see `git log 70d5b01733..HEAD -- Rv64mcFaithful/ProofF/Main campaign/faithful`.
- **Review:** `review-w-e2-proof-r1.md` (accept with fixes; no blocker or major; minors fixed at `2393c7ab92`).
- **Brief:** the coordinator's E2 scope: `Main/Parts.lean` with main's own `Fx`/`Ok`; parts `M1` to `M5V` over the frozen cuts; `total` and `total_image` for `MainC` with `WalkC` as a hypothesis; the budget lemmas; the check of `deallocate`'s `Pre` against M4/M5's heap.
- **Modules:** `Rv64mcFaithful/ProofF/Main/`: `Parts`, `PCommon`, `Budget`, `Model`, `P1Init`, `P1`, `P1Budget`, `P2Defs`, `P2Head`, `P2Alloc`, `P2Loop`, `P2Budget`, `P3Common`, `P3Defs`, `P3Head`, `P3Phase`, `P3End`, `P3Loop`, `P3TDefs`, `P3T236`, `P3T354`, `P3Path`, `P3Leaf`, `P3Sibs`, `P3Budget`, `P4`, `P4Budget`, `P5Free`, `P5B`, `P5P`, `P5S`, `P5V`, `Ret`, `Fits`, `FitsBudget`, `Total`, `TotalImage`.

## Decisions

### E2-1. Main's own frame layer, without `Layout.Frame.Ctx`

**What.** `Parts.lean` defines `Fx` (fields `hp`, `hL`, `hae`, `hA`, `hd1`, `hd2`, `needLe`, `r0sp`, `spN`, `stk`, `al`, `win`, `static`, `pre`, `len`), `Callees` (`new`, `aff`, `dealloc`, `walk`, `capOvf`, `halt`) and `Ok` (`fx`, `callees`, `pre`, `hstop`, `hk`), as walk's `Fx` does, rather than reusing `Layout.Frame.Ctx`.

**Why.** `MainC`'s precondition asks nothing of the allocator (`main` runs `Heap::init` itself), so `Ctx`'s heap facts do not hold at entry. Approved by the coordinator on the condition that the reviewer checks each `Ctx` fact main's parts use is restated in `Fx`.

**Claims.** Every `Ctx` fact a part uses (windows, stack bound, alignment, static data, no-code) has an `Fx` field or is derived in `PCommon` from one.

### E2-2. Budget facts as named hypotheses

**What.** The allocation-null halts (189, 219, 256 and the ones in P1, P2, P4) are `HeapStop` only under a budget Prop: `NewFits`, `StreamFits`, `PhasesFits`, `PathsFits`, `LeafFits`, `SibsFits`, `WalkFits`. Each is defined on the neutral side and proved only in a BoolVerdict module (`P1Budget`, `P2Budget`, `P3Budget`, `P4Budget`). The safety parts and `Total.total_of` take them as hypotheses; `TotalImage.fits` is the only place they are discharged.

**Why.** At a null allocation the input is either not decodable (`InputStop`) or decodable, where `galloc_none_not_room`, `HeapM`'s budget and the Fits Prop give `¬ Room bottom decodeP`. MainC's frozen stop names `HeapStop` at `decodeP`, so the budget is needed for the stop to be derived.

**Consequence for a later cut.** A later SafeVerdict-only cut must keep these budget modules, or relax `MainC`'s stop to any `HeapStop`. Recorded in `status.md`.

### E2-3. Internal part boundaries

**What.** Unfrozen boundaries between parts: `X72`, `X136`, `X384`, `X400` (P2 to P4), `R537`, `B524`, `X539`, `X526`, `X563` (P5B), `X452`, `Q467`, `X469`, `X480`, `X492`, `X454`, `X506` (P5P), `Y427`, `Y438`, `Y448` (P5S), `X236`, `X354` (P3's tails, `P3TDefs`).

**Why.** Each splits a long straight-line run where the next part reads a well-defined set of words.

**Evidence.** Each has a liveness pass (`contract-fuzz/liveness/main_x72`, `main_x136`, `main_x384`, `main_x400`, `main_x236`, `main_x354`, `main_p5`, all 0 gaps), a Python twin in `contracts/main_bounds.py`, and a must-fail mutation (`run_fuzz_main_bounds_mutation_mb-*.log`). Full runs: `run_fuzz_main_bounds_*.log`, `run_fuzz_main_bounds_p5_full.log`, and over all 21 boundaries `run_fuzz_main_bounds_e2_full.log` (192 runs, 44473 visits, every boundary reached, 0 failures).

### E2-4. The M3L/M3S amendment (frozen cut change)

**What.** `M3L.reader` gains `l ≤ words.length - pos`, `M3S.reader` gains `4 * (hs - sacc.length) ≤ words.length - pos` (`db072a0f0b`).

**Why.** The leaf-copy and sibling loops read input words with no length check inside the loop; without the bound the cut is not inductive. Approved by the coordinator; reviewed (`review-w-e2-amend-m3ls-r1.md`, verdict freeze), probe 0 tautologies in 97.

**Evidence.** Corpus fuzz 0 failures; the must-fail mutations fail; the off-by-one mutants `mc-M3L-off1` and `mc-M3S-off1` fail exactly on built inputs where the bound is tight (`run_fuzz_main_amend_mutation_*_tight.log`).

### E2-5. Subperm heaps in the free loops

**What.** The frees from 452 to 576 run on private forms (`R537`, `B524`, `X452`, `Q467`) whose live set is a `Subperm` of the frozen cut's list, bridged from the frozen `M5B`/`M5R`/`M5P`/`M5Q` by `Cut.M5R.r537`, `Cut.M5B.b524`, `Cut.M5P.x452`, `Cut.M5Q.q467`.

**Why.** `ResAt` admits an empty block (`ms = []`) owning a buffer, which `main` never frees (its capacity word is 0), so after such a block the exact `Perm` cannot be re-established. The coordinator chose to keep the workaround and not tighten `ResAt`; recorded in `status.md` as a consolidation candidate.

**Claims.** M5V and `MainC`'s post need only that the remaining live blocks are within the heap invariant, which `Subperm` gives.

### E2-6. `s1` not set on the no-phase path

**What.** `X506.fz : Fy` (Fz without `list`) and `X563.fb : Fv` (Fb without `list`).

**Why.** With no phases, 448 jumps to 506 without passing 450, the first of the two labels (450, 522) that set `x9`. The frozen cuts are unaffected: `Fz` is used only at 452/467 (reached with phases), `Fb` at 524/537 (after 522 sets `x9`; 450 sets it on the phases' path). The path 518 to 563 directly is unreachable (`valid_encoding` forces at least one block), but the proof handles that edge rather than relying on it, so `X563` drops the field. `Fz`'s doc range "452 to 562" overstates where `list` holds on the internal labels; the frozen statements are correct.

### E2-7. Deallocate's `Pre` against M4/M5

The frozen `∃ τ, HeapPre` suffices: member positions are nonempty by `Model.newRust_member_pos`, so each freed position buffer has a nonzero size.

### E2-8. The composition

**What.** `Total.total_of` builds `Ok` and chains `k577`, `k414`, `k400`, the P3 head, `seg136`, `loop123`, `seg72`, `seg38`, `p1`. `TotalImage.total_image_of` discharges `Callees` at the image (`newContract_image_le`, `AllocateFirstFit.total_image`, `Deallocate.total_image`, `WalkC` hypothesis at `Needs.Verifier.Walk`, `capacity_overflow_image`, `halt_image`) and the Fits Props by `fits`. `0x1a0 + Needs.Verifier.Walk = Needs.Main`.

**Remaining hypotheses.** `WalkC` (until E's walk image lands), and the static-data facts on `env` as in the other image theorems.

### E2-9. P3: the openings' decode loops

**What.** Four heads K173, K202, K228, K286 by strong induction on `μ = 4 * (words left) + rank` (173:0, 202:1, 228:2, 286:2): each step (`seg173`, `seg202`, `seg228`, `seg286`) proves `K*b V N` from `∀ m < N, HeadsB V m`, and `P3Heads.heads` closes them through `P3Loop.heads_of_steps`. Shared tails `seg236` (labels 236 to 285, to `X236`) and `seg354` (354 to 375, to `X354`), and the phase end `seg384` (`X384`). `seg228` carries an inner induction on the leaf copy (228 to 232), which reads no input word per iteration.

**Why.** Every cycle edge reads an input word or lowers the rank, so `μ` decreases on each back edge.

**Heartbeats.** `seg286` raises `maxHeartbeats` to 250000 (1.25x): the four loads, 32 byte stores and their window and no-code checks form one symbolic run with no cut inside; the closers and the continuations are already split out (`next286`, `fin286`, `chain286`).

**Evidence.** Builds rc=0; probe over the seven P3 files 74 ok, 0 tautologies; liveness `main_x236`, `main_x354` 0 gaps; twins `x236`, `x354` with mutations `mb-X236`, `mb-X354` rejected; `run_fuzz_main_bounds_p3t.log` 22 runs 0 failures; full corpus `run_fuzz_main_bounds_e2_full.log` (192 runs, 44473 boundary visits, every boundary reached, X236 8749 and X354 8743 visits, 0 failures, rc=0).

### E2-10. `MainFits`

**What.** `Main/Fits.lean` (neutral) bundles the seven budget facts in a structure, one field per halt (`new`, `stream`, `phases`, `paths`, `leaf`, `sibs`, `walk`); `Main/FitsBudget.lean` (BoolVerdict) proves `mainFits`; `Total.total` takes `hF : MainFits` and projects; `TotalImage.total_image` discharges it with `mainFits`.

**Deviation from the brief.** The parts themselves still take the single field they need (`NewFits`, `PathsFits`, ...), not the bundle: each part's statement depends only on what it uses, and the parts need not import `Fits` (which sits above `P3Defs`). Only `Total` takes `MainFits`.

## Not done

- `WalkC` remains a hypothesis.
- The `MainDecodeSpecT` corollary was not added (it goes through E's walk obligations).

## Where to look hardest

- The internal boundaries' over-constraint, above all `X400.reader` (fixed once, `8c00504dda`), `X384`, `X506`/`X563`.
- That the Subperm loses nothing M5V or `MainC`'s post needs.
- That `Fx` restates each `Ctx` fact used.
- That `Total`'s import closure (`Heap.Budget`, `Bus.Obligations.NewLen`, `Walk.Obligations.Ground`) contains no BoolVerdict-only module.

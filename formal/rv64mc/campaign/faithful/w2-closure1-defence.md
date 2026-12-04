# Defence: closure 1 of `verify_stacked_opening` (`evaluate_basis`), map, cuts and part goals (wave W2, track W)

Worktree `/home/devops/leanEthereum/leanVM-t10/formal/rv64mc`, branch `formal/rv64mc-faithful-ww2`, base and head `429bab13f0` (nothing committed: the brief forbids commits; every file below is new and untracked). Brief: `scratchpad/briefs/w2-callee-cuts.md` and the lead's message for closure 1. Scope: `Verifier.VerifyStackedOpening.Closure1` (template `Rv64mc/GenF/Tmpl/Verifier/VerifyStackedOpening/Closure1.lean`, 196 instructions, frame `0xc0`), against its frozen contract `Closure1C` (`Rv64mcFaithful/ProofF/Whir/Callees.lean`, unchanged). This defence covers the map, the cut predicates, the part goals, their Python twin and the evidence, for the cut review. No part is proved. Round 2 (after `campaign/faithful/review-w2-c1-r1.md`, which recommends freezing on three conditions): the lead fixed B-1 in `Parts.lean` (section B-1); this revision answers M-1 (per-site stop counts, section 5), M-2 (this file brought in line with the tree, including commit 3a64c428af), L-2 (the twin's long-`scales` check) and records the tautology probe. `Cuts.lean` and `Parts.lean` were not touched in round 2.

## 1. Where everything is

- Map: `campaign/faithful/maps/closure1.md`.
- Cuts: `Rv64mcFaithful/ProofF/Whir/Closure1/Cuts.lean` (`Ctx`, `wsOf`, `wδ`, `Fr`, `Kp`, `Sl`, `Wb`, `Hp`, `C0At`, `CLAt`, `CTAt`).
- Part goals: `Rv64mcFaithful/ProofF/Whir/Closure1/Parts.lean` (`Fx`, `AtV`, `Stops`, `Rets`, `Entry`, `Hyp`, `B1Goal`, `B2Goal`, `B3Goal`).
- Twin: `campaign/faithful/contract-fuzz/contracts/closure1_cuts.py` (the three cuts) on `contracts/whir2.py`'s existing `Closure1C` twin (unchanged); the harness `campaign/faithful/contract-fuzz/fuzz_c1.py`.
- Logs (all in `campaign/faithful/contract-fuzz/`): `run_ww2_c1_fuzz_641{1,2,3,4}.log` (with the per-site stop counts), `run_ww2_c1_fuzz_stopsites_neg.log`, `run_ww2_c1_fuzz_bound_621{1,2}.log` and `run_ww2_c1_fuzz_bound_642{1,2}.log`, `run_ww2_c1_fuzz_mut_*.log`, `run_ww2_c1_fuzz_bound_mut_c1-delta-0{,b}_r.log`, the superseded first round `run_ww2_c1_fuzz_610{1,2,3,4}.log`, `run_ww2_c1_capture_cuts.log`, `liveness_closure1.log` (options `liveness/closure1.args`, `liveness/closure1.dead`).
- Lean probes (not modules): `scratchpad/w2parts/c1/sanity.lean`, rc 0; the reviewer's `scratchpad/c1rev/vac.lean` and `scratchpad/c1rev/b2new.lean`; the tautology probe's output `scratchpad/w2parts/c1_taut.log`.

## 2. Decisions

### D1. Cut at the claims' loop head, one exit cut, three parts

**What.** Closure 1 loops over the claims (head 59, back-edge 58), so it is cut there (CL, label 59, at claim `k < n`) and where the loop and the `n = 0` path meet (CT, label 149). Three goals: B1 (0 to CL at `k = 0` or CT; the allocation and its failure), B2 (CL to CL at `k + 1` or CT; one claim's weight), B3 (CT to the return; `dot`, the free, the epilogue).

**Why.** The brief's rule for a loop over the claims. A straight-line treatment is impossible (the loop runs `n` times). An extra cut at label 89 inside the `PlacedRing` arm (after the second `RingWeight::evaluate`) was considered and not made: B2 has about 100 instructions and seven live calls, but its executor runs are per variant (`Eq` 17 instructions and one call, `Ring` 18 and one, `PlacedRing` 80 and five, each plus five instructions on the last claim), inside the 100 to 150 guidance. The map names the split point should the `PlacedRing` run prove heavy; it would add a cut without changing CL or CT.

**Claims.** Every path from the entry reaches CL, CT or a stop; every path from CL reaches CL at `k + 1`, CT or a stop; every path from CT returns or stops. Labels 187 to 193 (`slice_index_fail`, the branch target at 187, the call at 193) are unreachable from CL (PlacedFits, D5).

**Evidence.** The listing (`scratchpad/w2parts/c1.lst`), the map's section 3; the cut visits in every fuzz log (`c1-c0`, `c1-cl`, `c1-ct` all visited and held).

### D2. The heap bound is `τ + allocP (16 n)`, constant across the loop

**What.** `Hp X M bW (wδ n)` with `wδ n = allocP (16 n)` at CL and CT; the own blocks are the weights' buffer `bW` (none when `n = 0`).

**Why.** Every callee of the loop is scoped (`EqEvalC`, `DotC`, `ClmulC`: no heap; `RingEvalC`: `ScopedXTH`; `EqAboveC`: `ScopedTH`), so it returns with `live' = live` and `PostRel live [] τ_c 0 live'`. Entering each callee at `τ_c = τ + allocP (16 n)` (the cut's bound) gives the same bound back: if `τ_c ≤ top`, by `PostRel.hi_le` (`Heap/Frame.lean:154`, whose `bottom ≤ τ_c` follows from `bottom ≤ hi ≤ τ_c`); otherwise `hi' ≤ top < τ_c` by `Canon.hi_le_top` (`Heap/Bound.lean:51`). `τ_c ≤ top` is not derivable from CL's facts (`Hp` gives only `hi ≤ τ + wδ n`, and `τ` is a free ghost), so the parts case-split (section 8). `closure1P` sums every weight's peak, which over-approximates the maximum the code needs; the cut uses the tighter constant bound, and each stop site's room inequality still follows (section 4). The alternative (a cumulative `τ + allocP (16 n) + Σ_{j<k} stackWeightP`) is true but weaker for no gain.

**Claims.** At each stop site the callee's `¬ Room τ_c P_c` implies `¬ Room τ (closure1P |x| cs)`, from `allocP (16 n) + P_c ≤ closure1P |x| cs` (section 4).

**Evidence.** `fuzz_c1.py --bound` with every callee charged by its contract twin's drift (section 5; the twins' scoped drift is 0 since commit 3a64c428af), zero failures; `c1-delta-0` and `c1-delta-0b` (the bound without the buffer) refuted, the second by the bound-carrying check alone. The probe's last example proves `wδ cs.length ≤ closure1P n cs`.

### D3. The Model's state: `wsOf`, a prefix of `basisRust`'s `mapM`

**What.** `wsOf cs pt k = (cs.take k).mapM (·.1.evaluate pt)`; CL states `wsOf X.cs X.pt k = some ws` with `ws` the buffer's first `k` elements, CT the same at `k = n`.

**Why.** It is `basisRust`'s own `mapM`, so CT gives `basisRust cs scales pt = dotRust scales ws` by `List.take_length`, and a failing claim `k` gives `basisRust = none` by `mapM_append`; both are proved in the probe, with the step lemma (`wsOf (k + 1) = some (ws ++ [v])` from `wsOf k = some ws` and claim `k`'s `some v`) and CL's initial value (`wsOf cs pt 0 = some []`, by `rfl`). A total `List E` of weights with a separate "each is `some`" conjunct was rejected: two conjuncts where one suffices.

### D4. `Kp`: the inputs restated at every cut

**What.** `Kp` restates the environment's three words, the claims (`StackClaimsSliceH` at the entry's `cp`, owning the context's `cb`, with `cb` in use at the entry and in the heap), `scales`' header words and elements, and the point's elements.

**Why.** B2 passes the claims to callees after earlier callees ran; B3 reloads `[env + 16]`, then `scales`' pointer and length. Every word restated is outside the closure's write set (`Closure1Pre`'s `ReadOk`/`KeptH`), so the parts carry it through each callee's frame; restating it at the cut spares each part that argument from the entry. `cb` is a field of `Ctx` (as `gb` is for `GluedWeight::evaluate`) so that the claims' blocks are the same at every cut and each callee's `Pre` (`RingWeightOwnsH`, blocks in use) is read off `Kp` directly. The claims' membership in `X.live` is in `Kp` (not only in C0) because B2 needs it at every claim and `Entry` gives it only for an existential `cb`.

### D5. `slice_index_fail` has no contract in `Fx`

**What.** `Fx` lists the contracts of `allocate_first_fit`, `eq_eval`, `RingWeight::evaluate`, `eq_above`, `clmul`, `dot`, `deallocate` and `halt`, not `slice_index_fail`.

**Why.** The branch at label 80 (`|x| <u variables`) is decided false by `PlacedFits` (`Closure1Pre`'s last conjunct, `variables ≤ |x|`), so B2 never reaches labels 187 to 193 (the call at 193). The `PlacedRing` arm calls `eq_above` before this check (the Rust's evaluation order), so `EqAbovePre`'s `variables ≤ |x|` comes from the same fact.

### D6. What closure 1 relies on from `RingWeight::evaluate`

The other worker's draft `RingEvalC` (`Rv64mcFaithful/ProofF/Whir/RingWeight/Contract.lean`, uncommitted, imported by `Parts.lean`, not edited) is used at s2 (`Ring`, `a0 = claim + 8`, the whole point) and s4 (`PlacedRing`, `a0 = claim + 0`, `(x20, variables)`, i.e. `x.take variables`):

- **Its post** (relied on by B2's hand-over to CL at `k + 1`): `∃ v, w.evaluate x = some v ∧ r' .x10 = (Model.limbs v).1 ∧ r' .x11 = (Model.limbs v).2`, under `ScopedXTH`'s `live' = live` at drift 0. That gives claim `k`'s weight (for `PlacedRing`, the right factor of the inlined product) and `Hp` unchanged.
- **Its stop** (relied on by B2's stop discharge): `r' .x10 = 2 ∧ (¬ Room τ_c (ringEvalP w) ∨ w.evaluate x = none)`; `¬ Room` maps to the closure's by D2, and `w.evaluate x = none` makes claim `k`'s `StackWeightRust.evaluate` `none` (for `PlacedRing`, after `eqAbove` returned `some`), so `basisRust = none`.
- **Its frame**: `HeapW` with no `Out`, so the weights' buffer (in `lv`, not owned by the callee) and every slot of the closure's frame are kept.
- **Its Pre**: `RingEvalPre`'s five conjuncts, discharged as `w2-ringweight-defence.md` section 0.3 says (alignment from `cp % 8 = 0` and the offsets 8, 0; `ReadOk` of 48 bytes inside the claims' 80; `RingWeightOwnsH` from `Kp`'s `StackClaimsSliceH` and the blocks in use in `lv ⊇ X.live`; `ESliceH`, `KeptH` of `x` or its prefix from `Closure1Pre` and `PlacedFits`).

If the draft is renamed or its post changes, `Fx.hRW` and B2's discharge must follow; CL and CT do not mention `RingEvalC`.

## 3. The part goals

Each goal is VSO's and `GluedWeight::evaluate`'s continuation form (`Parts.lean`), the executor's pc twice the label: B1 at 0, CL at 118, CT at 298. `Stops` is `Closure1C`'s exact stop (`a0 = 2 ∧ (¬ Room τ (closure1P |x| cs) ∨ basisRust cs scales pt = none)`); `Rets` is its post (`HeapPost` at drift 0, `live' = X.live`, `∃ v, basisRust … = some v ∧` the limbs); `Entry` is `HoldsTH.pre` of `Closure1Pre` and `HeapPre` with own `[]`. `Fx` gives the template, the links, `env.alloc = AllocEnv.image`, `L.d_ALLOCATOR.addr = 0xa0002008`, every callee's contract at need `n`, room for `0xc0 + n` bytes of stack, `top % 16 = 0` and the windows.

### B-1. `B2Goal`'s loop shape (the review's blocker, fixed by the lead)

The first `B2Goal` quantified its CL continuation over every `k` and concluded the same statement, so `fun _ _ _ _ _ _ _ _ hCL _ => hCL` proved it (`scratchpad/c1rev/vac.lean`, rc 0 against the first version). The lead changed it to VSO's loop shape (A10): `k` and `ws` are bound outside, the CL continuation is at `k + 1` only (`∀ ws' r M, CLAt X (k + 1) wp ws' bW r M → …`), the other continuation is the CT exit (`∀ ws' r M, CTAt X wp ws' bW r M → …`), and the conclusion is from `CLAt X k wp ws bW r M`. Leaving `ws'` free loses nothing: `CLAt`'s `wsOf X.cs X.pt (k + 1) = some ws'` and `CTAt`'s `wsOf X.cs X.pt n = some ws'` pin it, and `wp`, `bW` stay fixed across the loop.

Evidence:
- `scratchpad/c1rev/vac.lean`: the one-line proof now fails with a type mismatch.
- `scratchpad/c1rev/b2new.lean` (the reviewer's composition proof, rc 0): from the amended `B2Goal` and the CT continuation, every CL state's run, by induction on `n - k`, the base case closed by `CLAt`'s `k < n`. The goals chain.
- `timeout 2200 campaign/scripts/goal-taut-probe.sh Rv64mcFaithful/ProofF/Whir/Closure1/Parts.lean` (from `formal/rv64mc`, after `lake build Rv64mcFaithful.ProofF.Whir.Closure1.Parts` rc 0, `scratchpad/w2parts/c1_build2.log`): rc 0,

  ```
  ok Rv64mc.ProofF.Whir.Closure1.B1Goal
  ok Rv64mc.ProofF.Whir.Closure1.B2Goal
  ok Rv64mc.ProofF.Whir.Closure1.B3Goal
  goals: 3, ok: 3, tautologies: 0, inconclusive: 0
  ```

  (`scratchpad/w2parts/c1_taut.log`).

### Freeze conditions

The review freezes the statements on three conditions: (1) M-1, the per-site stop counts (section 5); (2) M-2, this file in line with the tree (this revision); (3) B2's freeze carries the D6 recheck list: if the draft `RingEvalC` changes before it freezes, recheck each of the following (verbatim from the review, "Points judged, 1"); a failure on any of them reopens the cuts, not just B2:

1. **Scoped at drift 0 with `live' = live`.** D2's constant bound `τ + wδ n` needs this. A drift `D > 0` would break `Hp` at CL after a `Ring` or `PlacedRing` claim. `closure1P` would still allow a cumulative bound, but the cut would have to change. The Rust (`r.to_vec()`, freed) is scoped, so this is unlikely to move.
2. **Peak at most `ringEvalP w`,** independent of the point. `ringEvalP` is frozen in `Callees.lean:185` and used by `stackWeightP`. A larger peak makes the stop inequality at 72 and 86 underivable from `closure1P`, and that cannot be fixed without reopening `Closure1C`.
3. **`Fail` implies `w.evaluate x = none`,** applied at `x` (72) and at `x.take variables` (86). The second gives the `PlacedRing` claim's `none` through the Model's bind (`Model/Whir.lean:1499-1502`, after `eqAbove` returned `some` by `EqAbovePost`).
4. **`Out` stays `False`.** Any `Out` in the closure's frame or the weights' buffer would drop slots or `Wb` elements that CL needs.
5. **Its `Pre` stays derivable from `Kp`, `Entry` and `PlacedFits`:**
   - today: alignment from `cp % 8 = 0` and offsets 8 or 0; `ReadOk` of `RingWeight.byteSize` inside the 80-byte claim (8 + 48 ≤ 80); `RingWeightOwnsH` from `StackWeightAtH`'s `Ring.f0`/`PlacedRing.f1` arm; `ESliceH` and `KeptH` of `x` or its prefix;
   - a new conjunct (for example `KeptH` of the weight, or an `Apart`) is likely still derivable from `Closure1Pre`'s `KeptH` of the claims, but must be checked against `lv ~ bW ++ X.live`.

## 4. The sweeps

### Sweep 1: every callee-produced conjunct, traced to the callee's frozen post

| cut conjunct | produced by | post it comes from |
| --- | --- | --- |
| CL `Wb`: `BufH wp (16 n) bW` | s0 `allocate_first_fit(ALLOC + 8, 8, 16 n)` | `AffPost`'s `some` arm: the pointer `p` at `sp + 0x40`, the size `alignSize (16 n)` at `sp + 0x50`, through `alloc_site`'s `AllocAt` with the new block `⟨p, alignSize (16 n)⟩`; `BufH` needs exactly `size = alignSize (16 n)` and `0 < 16 n` (`n ≠ 0` on this path, label 20) |
| CL `Hp`: `lv ~ bW ++ X.live`, `bW ∉ X.live`, `hi ≤ τ + allocP (16 n)` | s0, then the inline `used += size` (38 to 42) | `alloc_site`: the block was free (so not in `X.live`), `hi ≤ τ + alignSize (16 n)` (`allocP (16 n) = alignSize (16 n)` for `n > 0`) |
| CL `Hp` after each claim | s1 to s7 | `EqEvalC`, `ClmulC`: `StackW` frames (no heap change); `RingEvalC`, `EqAboveC`: `live' = live`, drift 0, `PostRel.hi_le` gives `hi ≤ τ_c` |
| CL `wsOf … (k + 1) = some (ws ++ [v])`, the buffer's element `k` | the store at 53, 54 of `a0`, `a1` | `Eq`: `EqEvalPost` (`eqEvalRust point x = some v`, the limbs); `Ring`: `RingEvalC`'s post (D6); `PlacedRing`: `EqAbovePost`'s value (`pl.eqAbove x = some a`) and `RingEvalC`'s (`w.evaluate (x.take variables) = some b`), then `Clmul.Post` three times and the inline reduction give `limbs (a * b)` (the Model's `pure (above * value)`) |
| CL, CT `Wb`: earlier elements kept | the callees' frames | `HeapW`/`StackW` of every callee: the buffer is a block of `lv`, not owned by any callee |
| CL, CT `Kp` | the callees' frames | the same frames; `EqAbovePost` also restates the placement and the point |
| CL, CT `Fr`, `Sl` | the callees' frames | each callee's stack is below the closure's `sp`; no callee has an `Out` in the closure's frame but `allocate_first_fit`'s result slot `0x40` to `0x50` (`AffW`), which no cut states |
| CT `x8`, `x10`, `x18`, `x19` | the loads at 143 to 146 (or 148 for `n = 0`) | the slots `0x28`, `0x18`, `0x10`, `0x8` of `Sl`, kept through the loop's callees |
| B3's result, `Rets` | s8 `dot`, s9 `deallocate` | `DotPost` (`dotRust scales ws = some v`, the limbs), with CT's `wsOf … n = some ws` giving `basisRust = some v` (probe); `DeallocPost` (`r' .x11 = alignSize (16 n)`, the holes), then `used -= size` (167 to 171), giving `AllocAt` with `X.live` |

No conjunct states a callee-produced capacity, length or slot beyond these. The weights' buffer's capacity is the closure's own request; the free's size is the slot `0x20` (`16 n`), stated at CT.

### Sweep 2: every predicate's side conditions, satisfiable as instantiated

- `BufH wp (16 n) bW`: for `n = 0`, `bW = []` (B1's path 20 to 148 allocates nothing, `wp = 8`); for `n > 0`, one block of `alignSize (16 n)` at `wp` (sweep 1).
- `wp.toNat + 16 n < 2^64`: the block lies in the heap (`AllocAt`), below `0x78000000`; for `n = 0`, `8 < 2^64`.
- `EListAtH M wp (ws.map limbs)`: its end `wp + 16 |ws| < 2^64` from the previous with `|ws| = k ≤ n` (`mapM` keeps the length); for `ws = []`, `wp < 2^64`.
- `StackClaimsSliceH` in `Kp`: its `cp + 80 n < 2^64` and its groups are the entry's (C0's second conjunct, from `Closure1Pre`), kept.
- `EListAtH` of `scales` and of the point: their ends below `2^64` from `Closure1Pre`'s `ESliceH`.
- `k < X.cs.length` at CL: B1 enters CL only on `n ≠ 0` (label 20); B2 enters CL at `k + 1` only where `x18 - 1 = n - k - 1 ≠ 0` (label 58).
- `r .x18 = BitVec.ofNat 64 (n - k)`: `n < 2^64 / 80` from `StackClaimsSliceH`.
- `wsOf X.cs X.pt 0 = some []` at B1's hand-over: `rfl` (probe).
- `Hp`'s `∀ b ∈ own, b ∉ X.live`: the buffer is new (sweep 1).
- `Fr`'s `FrameW X.Wr X.m M`: `X.Wr` is `Closure1C`'s write set (`HeapW` with no `Out`), so the closure's own stores (its frame below the entry `sp`, the allocator's static, the buffer in the free heap at the entry) are inside it.

The twin checks each of these side conditions (section 5), not only the values.

### Every stop site

`τ_c = τ + allocP (16 n)` is the bound at which B2 enters each callee (CL's `Hp`). `S = closure1P |x| cs = allocP (16 n) + Σ_j stackWeightP |x| cs[j].1`.

| part | site (label: callee) | stop condition given | the closure's disjunct, and why |
| --- | --- | --- | --- |
| B1 | 29: `allocate_first_fit` (null, to 195 `halt`) | `firstFit` fails at `hi ≤ τ` for `alignSize (16 n)` | `¬ Room τ S`: `alignSize (16 n) = allocP (16 n) ≤ S` (`alloc_site_err`) |
| B2 | 52: `eq_eval` | `eqEvalRust point x = none` | `basisRust = none`: claim `k`'s evaluate is `none`, `wsOf k = some _` (probe) |
| B2 | 72: `RingWeight::evaluate` (`Ring`) | `¬ Room τ_c (ringEvalP w) ∨ w.evaluate x = none` | `allocP (16 n) + ringEvalP w ≤ S` (`stackWeightP |x| (.ring w) = ringEvalP w`); or `basisRust = none` |
| B2 | 78: `eq_above` | `¬ Room τ_c (eqAboveP (|x| - variables))` | `allocP (16 n) + eqAboveP (|x| - variables) ≤ S` (`stackWeightP`'s `.placedRing` term) |
| B2 | 86: `RingWeight::evaluate` (`PlacedRing`) | `¬ Room τ_c (ringEvalP w) ∨ w.evaluate (x.take variables) = none` | the same term's second summand; or `basisRust = none` (`eqAbove` was `some`, then `value ← none`) |
| B2 | 92, 98, 104: `clmul` | none | |
| B2 | 187 to 193, the call at 193: `slice_index_fail` | unreachable | `PlacedFits` (D5) |
| B3 | 155: `dot` | `dotRust scales ws = none` | `basisRust = dotRust scales ws` from CT (probe) |
| B3 | 165: `deallocate` | `l.deallocate wp (alignSize (16 n)) = none` | unreachable: the block is in use (`deallocPreC_of_allocAt`) |

## 5. Evidence

**Builds.** `campaign/scripts/lean-slot.sh --timeout 1800 lake build Rv64mcFaithful.ProofF.Whir.Closure1.Parts` (with the brief's slot environment): rc 0, both modules built, no warning from them (`scratchpad/w2parts/c1_build1.log`). No `sorry`, axiom or option raise; the modules hold only definitions.

**Lean probe.** `scratchpad/w2parts/c1/sanity.lean` (run through `scratchpad/a17/run.sh`, rc 0): `wsOf cs pt 0 = some []`; `wsOf cs pt cs.length = some ws → basisRust cs scales pt = Model.dotRust scales ws`; the step lemma; a failing claim gives `basisRust = none`; `wδ cs.length ≤ closure1P n cs`.

**What the twin checks** (`contracts/closure1_cuts.py`, each conjunct in the Lean's order, the first failure named): `Fr` (sp and the thirteen saved registers; `FrameW` and `Static` are capture's continuous frame check), `Kp` (the environment's words; the claims re-read and equal to the snapshot, owning exactly `cb`, `cp + 80 n < 2^64`, `cb` in use at the entry with its sizes and in the heap; `scales`' header words, its end below `2^64`, its elements; the point's end and elements), `Sl` (seven slots), `k < n` with `k = n - x18`, `wsOf` (the Python port `whir2.stack_weight_eval_r`, each `some`), `Wb` (`BufH`: none for `n = 0`, else a block in use of `alignSize (16 n)` at `wp`; `wp + 16 n < 2^64`; `EListAtH`'s end and elements), the registers, and `Hp` (entry blocks in use with their sizes; the blocks new since the entry exactly `bW`; `hi ≤ τ + wδ n`; `bound_cut`). C0 checks `r = regs`, the claims' blocks in use, `hi ≤ τ`, and starts the bound. `Closure1C`'s own twin (`whir2.py`, unchanged) checks `Pre`, the post (the value against `basis_r`), the frame, the scoped heap, the peak against `closure1_p` and the exact stop.

**Random-state runs** (`fuzz_c1.py`: claims of each variant with random lengths, capacities and words, empty vectors dangling; `scales`, the point and the claims' slice in a block in use, on the caller's stack or in the input; a quarter of the heaps without room; kinds `ok`, `n0`, `dotbad`, `eqbad`, `ringbad`, `placedbad`, `big`):

- `python3 -I fuzz_c1.py 5000 6411` (likewise 6412, 6413, 6414; the harness with M-1's per-site counter): each `summary: Closure1C 5000 cases, 0 failures`, rc 0; 6411's `big halt 93, big ret 631, dotbad halt 735, eqbad halt 742, n0 halt 221, n0 ret 519, ok halt 66, ok ret 576, placedbad halt 711, ringbad halt 706`. Cut visits per 5000 cases: `c1-c0` 5000, `c1-cl` about 9,300 to 9,600, `c1-ct` about 2,600, all held. (The first round's 6101 to 6104, without the counter, gave the same: 0 failures.)
- **Stops per site (M-1).** At each halt, `fuzz_c1.py` names the closure's call in flight by its label (the frame above the closure's, by its return address; 195 is the allocation's `halt`) and, at 72 and 86, the disjunct of `RingWeight::evaluate`'s stop: `model` where claim `k`'s weight (`k = n - x18` at the last `c1-cl` visit) is `none` at `x` in the Python Model, else `room`. A run over every kind fails (`FAIL stop site unreached`) unless each of `195 alloc`, `52 model`, `72 room`, `72 model`, `78 room`, `86 room`, `86 model`, `155 model` is nonzero. The heap generator already reaches every site (a quarter of the heaps leave a gap of 0 to 64 KiB above the top, which fits `alignSize (16 n)` but not always the next callee's copy), so it was not changed. The counts (`stops per site` line):

  | log | 195 alloc | 52 model | 72 room | 72 model | 78 room | 86 room | 86 model | 155 model |
  | --- | --- | --- | --- | --- | --- | --- | --- | --- |
  | 6411 | 344 | 676 | 42 | 638 | 34 | 19 | 635 | 886 |
  | 6412 | 325 | 661 | 56 | 626 | 36 | 11 | 656 | 858 |
  | 6413 | 330 | 649 | 42 | 626 | 35 | 13 | 640 | 842 |
  | 6414 | 307 | 675 | 38 | 667 | 37 | 17 | 658 | 856 |
  | bound 6421 | 350 | 657 | 59 | 650 | 33 | 14 | 643 | 851 |
  | bound 6422 | 284 | 646 | 57 | 664 | 29 | 13 | 655 | 888 |

  No other site stops (no `other`, `unknown`, `in-closure` or `outside` bucket appears). Each of these stops passed `whir2.Closure1C`'s exact-stop check. The requirement is live: `python3 -I fuzz_c1.py 20 6431` reports `stop sites never reached: 72 room, 78 room, 86 room` and `FAIL stop site unreached 3`, rc 1 (`run_ww2_c1_fuzz_stopsites_neg.log`).
- `python3 -I fuzz_c1.py 5000 6211 --bound` (and 6212; the lead's reruns after commit 3a64c428af, which gave `field_f3`'s scoped twins drift 0 and removed `fuzz_c1.py`'s `scoped0` wrapper): `summary: Closure1C 5000 cases, 0 failures` each (12,304 and 11,956 cut-to-cut segments). The same with the counter, 6421 and 6422: 0 failures, rc 0; the charges line names every callee and how it was charged: `allocate_first_fit` and `deallocate` by their stand-ins, `clmul` (`ClmulC`), `dot` (`DotC`), `eq_eval` (`EqEvalC`), `eq_above` (`EqAboveC`), `RingWeight::evaluate` (`RingEvalC`) by their contract twins (`field_f1`, `field_f3`, `ringweight`), each at drift 0 as its Lean contract is scoped.
- **Limit of the twin (L-2).** `cut_c0` reads `scales` only up to `SCALES_MAX = 4096` elements; above it, `Kp` fails with `scales too long to check` rather than passing. Neither the fuzzer (`|scales| < 10`) nor the fixtures come near it.

**Mutations** (400 cases each, `--mutate NAME`, seed 6301; every one caught, rc 1): `c1-fr-off` (Fr) 963 failures, `c1-kp-pt` (Kp, the point) 856, `c1-kp-cb` (Kp, the claims' blocks) 902, `c1-sl-16n` (Sl) 759, `c1-ws-k1` (the Model) 686, `c1-wb-size` (Wb's `BufH`) 963, `c1-x9-off` (a register) 759, `c1-x18-k` (the ghost `k`) 759, `c1-own-drop` (Hp's own blocks) 907, `c1-delta-0` (Hp's bound) 842, `c1-ct-x8` (CT) 204, `c1-c0-hi` (C0) 400. The bound-carrying mode (the lead's reruns after 3a64c428af): `c1-delta-0` with `--bound` 869 failures (`run_ww2_c1_fuzz_bound_mut_c1-delta-0_r.log`); `c1-delta-0b` (the buffer dropped from the bound-carrying check's bound only) passes without `--bound` (0 failures, `run_ww2_c1_fuzz_mut_c1-delta-0b.log`) and is refuted with it (316 failures, all from `c1-cl`'s bound check, `Hp: bound: c1-c0's stated bound plus 48 charged over 1 calls is 48 above c1-cl's stated bound`, `run_ww2_c1_fuzz_bound_mut_c1-delta-0b_r.log`).

**Capture over the fixtures.** `python3 -I fuzz_c1.py --capture --contracts closure1 --cut c1-c0 --cut c1-cl --cut c1-ct --jobs 12 <the 36 fixtures: 12 honest, flipped, truncated>`: rc 0, `summary: contracts closure1, 36 runs, 12 calls checked, 0 failures (Pre 0, other 0), 0 shadow/ABI errors, 0 cut failures, Model route 0 checked 0 failures` (`Closure1C 12 calls, Pre fails 0, other failures 0`). Closure 1 is reached on the 12 honest fixtures (once each, from `verify_stacked_opening` at `0x8000741c`); in each, `c1-c0` held 1, `c1-cl` held 137, `c1-ct` held 1. The flipped and truncated fixtures are rejected before closure 1 runs, so the capture covers only honest proofs; the random-state runs cover the stops.

**Liveness.** `liveness.py <template> --cuts Cuts.lean $(cat liveness/closure1.args) 0:C0At 59:CLAt 149:CTAt`: `gaps: 0`; label 59 live `x2 x8 x9 x18 x20 x21 x22` and the slots `0x8` to `0x38` and `0x58` to `0xb8`, label 149 live `x2 x8 x10 x18 x19` and `0x20`, `0x58` to `0xb8`, all stated; label 0 stated whole (`r = X.regs`, the `.dead` file). The `--frees deallocate` pass: no constant-size free, `free pins missing: 0` (`liveness_closure1.log`).

## 6. Findings for the lead

- **F1 (resolved by commit 3a64c428af). `field_f3.EqAboveC`'s twin charged `D = P`.** It inherited `AllocF3.D`, the peak, while the Lean `EqAboveC` is a `ScopedTH` at drift 0. Commit 3a64c428af gives `AllocF3.D = 0` for `shape == 'scoped'` (`field_f3.py`), and `fuzz_c1.py` no longer wraps the twins; the bound runs 6211, 6212, 6421 and 6422 pass with every callee charged by its own twin.
- **F2. `fuzz_ge.py --bound` keeps `cap.bound` across cases.** It is keyed by `id(frame)`, and a new case's frame can reuse a finished one's id, so a case can inherit the last cut of an earlier one. Here this produced spurious failures until `fuzz_c1.py` reset `cap.bound` per case; `fuzz_ge.py` (another worker's) has the same pattern, so its passing bound runs may compare across cases. Not edited.

## 7. Not done

- The parts (B1 to B3): not started, as the brief says (after the cuts freeze).
- No `status.md` row changed (the lead freezes).

## 8. Where to look hardest

- D2's constant bound. `PostRel.hi_le` needs `τ_c + 0 ≤ top` and `bottom ≤ τ_c`. The second follows from `bottom ≤ hi ≤ τ_c`. The first is **not** supplied: CL's `Hp` gives only `hi ≤ τ + wδ n`, `τ` is a free ghost, and no `Room` fact exists on the `Ok` path. The parts case-split instead: if `τ_c ≤ top`, `PostRel.hi_le`; otherwise `hi' ≤ top < τ_c` by `Canon.hi_le_top` (`Heap/Bound.lean:51`). B2 and B3 want this once, as the shared lemma of the review's L-1: "a scoped callee entered at `hi ≤ τ_c` returns with `hi' ≤ τ_c`", from `PostRel.hi_le` and `Canon.hi_le_top`. A part must not weaken a cut to obtain `τ + wδ n ≤ top`. Also check that every stop site's inequality in section 4 is derivable from CL's facts and `closure1P`.
- `Kp`'s claims conjunct: it restates the snapshot's claims at the entry's `cp` owning `X.cb`; check that B2 can keep it through `RingWeight::evaluate`, which allocates (the claims' blocks are in `lv` and not owned, so its `HeapW` protects them; the claims' slice itself is `KeptH` at the entry).
- B2's `PlacedRing` arm, the longest run: `eq_above` before the slice check, and the inlined product's correctness from three `Clmul.Post`s and the reduction (the same shape as VSO's inlined products).
- D6: that the draft `RingEvalC`'s post and stop are exactly what B2 needs, against `w2-ringweight-defence.md` section 0.

## Appendix: the statements, verbatim

### `Rv64mcFaithful/ProofF/Whir/Closure1/Cuts.lean`

```lean
/-
  Rv64mcFaithful.ProofF.Whir.Closure1.Cuts

  **The cut predicates of `verify_stacked_opening`'s closure 1, `evaluate_basis`** (`StackWeight::evaluate` inlined;
  the map `campaign/faithful/maps/closure1.md`, section 5), at the program counters where its parts (`Parts.lean`)
  meet: the entry C0 (label 0), the claims' loop head CL (59) at claim `k`, and the weights done CT (149). The
  executor's pc is twice the label.

  Each cut names the frame's words and the registers the next part reads (the map's section 4 lists the liveness
  pass), the inputs kept from the entry (`Kp`: the closure's environment, the claims, `scales`, the point), the
  weights' buffer (`Wb`: `16 n` bytes for `n` claims, its first `k` words the Model's weights), the ghost allocator
  with the buffer's block and the top's bound `τ + allocP (16 n)` (`Hp`, `closure1P`'s first term: every callee of the
  loop is scoped and returns at the bound it was entered at), and the Model's state: the weights of the first `k`
  claims (`wsOf`, `basisRust`'s `mapM` on a prefix).

  `fuzz_c1.py` (`contracts/closure1_cuts.py`) checks the Python twin of each at every visit.

  ## Main definitions

  * `Ctx`, `wsOf`, `wδ`, `Fr`, `Kp`, `Sl`, `Wb`, `Hp`
  * `C0At`, `CLAt`, `CTAt`
-/

import Rv64mcFaithful.ProofF.Whir.Callees

namespace Rv64mc.ProofF.Whir.Closure1

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff LeanVM.Parameters Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Whir
open Rv64mc.ProofF.Shared.Contracts (EListAtH)

/-- **One call of closure 1**: the entry's registers and memory and the contract's ghosts (the claims and their
blocks, `scales`, the point, the blocks in use, the top's bound). -/
structure Ctx where
  env : EnvH
  regs : Reg → Word
  m : MachineState
  cs : List (Model.StackWeightRust × E)
  cb : List Hole
  scales : List E
  pt : List E
  live : List Hole
  τ : Nat

namespace Ctx

variable (X : Ctx)

/-- The frame's base: the entry's `sp - 0xc0`. -/
def sp : Word := X.regs .x2 + 0xffffffffffffff40#64

/-- A frame slot. -/
def at_ (o : Nat) : Word := X.sp + BitVec.ofNat 64 o

/-- The claims' pointer, the environment's first word. -/
def cp : Word := X.m.getMem (X.regs .x10)

/-- The address of `scales`' `Vec` header, the environment's third word. -/
def sh : Word := X.m.getMem (X.regs .x10 + 16#64)

/-- What the call may write (`Closure1C`'s `HeapW`, no `Out`). -/
def Wr : Word → Prop := HeapW X.env X.live [] (fun _ _ _ => False) X.regs X.m

end Ctx

/-! ## The Model's values -/

/-- **The weights of the first `k` claims** at the point (`basisRust`'s `mapM` on a prefix): `some` exactly where
each of them evaluates. -/
def wsOf (cs : List (Model.StackWeightRust × E)) (pt : List E) (k : Nat) : Option (List E) :=
  (cs.take k).mapM fun c ↦ c.1.evaluate pt

/-- **The top's bound** inside the call for `n` claims: the weights' buffer of `n` elements (`closure1P`'s first
term, none for `n = 0`). -/
def wδ (n : Nat) : Nat := allocP (GenF.Layouts.E.byteSize * n)

/-! ## The frame -/

/-- **The frame** after the prologue: `sp`, the thirteen saved registers; the memory outside the entry's write set
kept, the static data, the code. -/
def Fr (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = X.sp ∧
    M.getMem (X.at_ 0xb8) = X.regs .x1 ∧ M.getMem (X.at_ 0xb0) = X.regs .x8 ∧
    M.getMem (X.at_ 0xa8) = X.regs .x9 ∧ M.getMem (X.at_ 0xa0) = X.regs .x18 ∧
    M.getMem (X.at_ 0x98) = X.regs .x19 ∧ M.getMem (X.at_ 0x90) = X.regs .x20 ∧
    M.getMem (X.at_ 0x88) = X.regs .x21 ∧ M.getMem (X.at_ 0x80) = X.regs .x22 ∧
    M.getMem (X.at_ 0x78) = X.regs .x23 ∧ M.getMem (X.at_ 0x70) = X.regs .x24 ∧
    M.getMem (X.at_ 0x68) = X.regs .x25 ∧ M.getMem (X.at_ 0x60) = X.regs .x26 ∧
    M.getMem (X.at_ 0x58) = X.regs .x27 ∧
    FrameW X.Wr X.m M ∧ X.env.Static M ∧ M.code = X.m.code

/-- **The inputs, kept from the entry**: the environment's three words, the claims (`StackClaimsSliceH`, owning `cb`,
its blocks in use in the heap at the entry), `scales`' header words and elements, the point's elements. -/
def Kp (X : Ctx) (M : MachineState) : Prop :=
  M.getMem (X.regs .x10) = X.cp ∧ M.getMem (X.regs .x10 + 8#64) = BitVec.ofNat 64 X.cs.length ∧
    M.getMem (X.regs .x10 + 16#64) = X.sh ∧
    (X.cs = [] ∨ (StackClaimsSliceH M X.cp X.cs X.cb ∧ ∀ b ∈ X.cb, b ∈ X.live ∧ InHeapB X.env b)) ∧
    M.getMem (X.sh + 8#64) = X.m.getMem (X.sh + 8#64) ∧ M.getMem (X.sh + 16#64) = X.m.getMem (X.sh + 16#64) ∧
    EListAtH M (X.m.getMem (X.sh + 8#64)) (X.scales.map Model.limbs) ∧
    EListAtH M (X.regs .x11) (X.pt.map Model.limbs)

/-- **The loop's slots** (labels 19 to 45): the weights' pointer `wp`, the allocator static, the environment's
address, `16 n` and `n` for `n` claims, the point's pointer, the niche's start `2^63`. -/
def Sl (X : Ctx) (wp : Word) (M : MachineState) : Prop :=
  M.getMem (X.at_ 0x8) = wp ∧ M.getMem (X.at_ 0x10) = BitVec.ofNat 64 X.env.alloc.heap ∧
    M.getMem (X.at_ 0x18) = X.regs .x10 ∧
    M.getMem (X.at_ 0x20) = BitVec.ofNat 64 (GenF.Layouts.E.byteSize * X.cs.length) ∧
    M.getMem (X.at_ 0x28) = BitVec.ofNat 64 X.cs.length ∧ M.getMem (X.at_ 0x30) = X.regs .x11 ∧
    M.getMem (X.at_ 0x38) = 0x8000000000000000#64

/-- **The weights' buffer at `wp`** owning `bW` (`16 n` bytes for `n` claims), its first `|ws|` elements `ws`. -/
def Wb (X : Ctx) (M : MachineState) (wp : Word) (ws : List E) (bW : List Hole) : Prop :=
  BufH wp (GenF.Layouts.E.byteSize * X.cs.length) bW ∧
    wp.toNat + GenF.Layouts.E.byteSize * X.cs.length < 2 ^ 64 ∧ EListAtH M wp (ws.map Model.limbs)

/-- **The ghost allocator** with the function's blocks `own` (fresh) and the caller's in use, the top at most
`τ + δ`. -/
def Hp (X : Ctx) (M : MachineState) (own : List Hole) (δ : Nat) : Prop :=
  ∃ h lv, AllocAt X.env.alloc M h lv ∧ lv.Perm (own ++ X.live) ∧ (∀ b ∈ own, b ∉ X.live) ∧
    h.list.hi ≤ X.τ + δ

/-! ## The cuts -/

/-- **C0, the entry** (label 0): the contract's `Pre`, the claims owning `cb` (their blocks in use in the heap), the
entry's registers and memory, the allocator. -/
def C0At (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  r = X.regs ∧ M = X.m ∧ Closure1Pre X.env X.cs X.scales X.pt X.live X.τ X.regs X.m ∧
    (X.cs = [] ∨ (StackClaimsSliceH X.m X.cp X.cs X.cb ∧ ∀ b ∈ X.cb, b ∈ X.live ∧ InHeapB X.env b)) ∧
    (∃ h, AllocAt X.env.alloc X.m h X.live ∧ h.list.hi ≤ X.τ)

/-- **CL, the claims' loop head** (label 59) at claim `k < n`: the first `k` weights `ws` in the buffer at `wp`, the
claim's cursor in `x22`, the store cursor `wp + 16 k + 8` in `x9`, the claims left in `x18`, the point in `x20`,
`x21`, the constant `1` in `x8`. -/
def CLAt (X : Ctx) (k : Nat) (wp : Word) (ws : List E) (bW : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Kp X M ∧ Sl X wp M ∧ k < X.cs.length ∧ wsOf X.cs X.pt k = some ws ∧ Wb X M wp ws bW ∧
    r .x8 = 1#64 ∧ r .x9 = wp + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k + 8) ∧
    r .x18 = BitVec.ofNat 64 (X.cs.length - k) ∧ r .x20 = X.regs .x11 ∧ r .x21 = X.regs .x12 ∧
    r .x22 = X.cp + BitVec.ofNat 64 (GenF.Layouts.StackClaim.byteSize * k) ∧
    Hp X M bW (wδ X.cs.length)

/-- **CT, the weights done** (label 149): every claim's weight `ws` in the buffer at `wp` (in `x19`; with no claim,
any pointer and no block), `n` in `x8`, the environment's address in `x10`, the allocator static in `x18`, `16 n` at
`0x20`. -/
def CTAt (X : Ctx) (wp : Word) (ws : List E) (bW : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Kp X M ∧ M.getMem (X.at_ 0x20) = BitVec.ofNat 64 (GenF.Layouts.E.byteSize * X.cs.length) ∧
    wsOf X.cs X.pt X.cs.length = some ws ∧ Wb X M wp ws bW ∧
    r .x8 = BitVec.ofNat 64 X.cs.length ∧ r .x10 = X.regs .x10 ∧
    r .x18 = BitVec.ofNat 64 X.env.alloc.heap ∧ r .x19 = wp ∧
    Hp X M bW (wδ X.cs.length)

end Rv64mc.ProofF.Whir.Closure1
```

### `Rv64mcFaithful/ProofF/Whir/Closure1/Parts.lean`

```lean
/-
  Rv64mcFaithful.ProofF.Whir.Closure1.Parts

  **Closure 1's parts as statements** (VSO's discipline, `StackedOpening/Parts.lean`: each part a `def …Goal : Prop`,
  proved later as a theorem of that type by its own agent). Each goal runs from one cut predicate of `Cuts.lean` to
  the next, in continuation form: from the cut's state at its pc, given a continuation from each cut it may reach,
  the run is total. The executor's pc is twice the listing's label.

  | goal | from (label) | to (labels) |
  | --- | --- | --- |
  | `B1Goal` | C0 (0) | CL at claim 0 (59), CT (149, no claim); the allocation's failure stops (`halt`, 195) |
  | `B2Goal` | CL (59) | CL at claim `k + 1`, CT (149) after the last; a callee's stop |
  | `B3Goal` | CT (149) | the return: `dot`, the buffer's free, the epilogue |

  ## Main definitions

  * `Fx`, `AtV`, `Stops`, `Rets`, `Entry`, `Hyp`, `B1Goal`, `B2Goal`, `B3Goal`
-/

import Rv64mcFaithful.ProofF.Whir.Closure1.Cuts
import Rv64mcFaithful.ProofF.Whir.RingWeight.Contract
import Rv64mcFaithful.ProofF.Shared.Contracts.Field
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitDefs
import Rv64mcFaithful.ProofF.Alloc.DeallocateDefs
import Rv64mc.GenF.Tmpl.Verifier.VerifyStackedOpening.Closure1

namespace Rv64mc.ProofF.Whir.Closure1

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.GenF.Verifier.VerifyStackedOpening.Closure1 (Link tmpl)

/-- **The program and its callees**: the function's template at `i`, its links, the image's allocator, every callee's
contract (the map's section 7) at the one need `n`, and room for the frame (`0xc0` bytes) and the deepest callee.
`slice_index_fail` (label 193) has none: `PlacedFits` decides its branch (label 80) away. -/
structure Fx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (n : Nat) (top : Word) (m : MachineState) :
    Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hae : env.alloc = AllocEnv.image
  /-- The link's `ALLOCATOR` is the image's allocator static (the inlined `used` updates load it). -/
  hDA : L.d_ALLOCATOR.addr = 0xa0002008#64
  hA : AffSpecT env p L.allocateFirstFit.idx
  hEq : EqEvalC env p L.eqEval.idx n
  hRW : RingEvalC env p L.evaluate.idx n
  hAb : EqAboveC env p L.eqAbove.idx n
  hCl : ClmulC env p L.clmul.idx n
  hDot : DotC env p L.dot.idx n
  hD : DeallocSpecTC env p L.deallocate.idx n
  hH : HaltH env p L.halt.idx
  room : env.stackLimit.toNat + 0xc0 + n ≤ top.toNat
  al : top.toNat % 16 = 0
  win : WindowsH env top m

/-- The run from the frame `⟨i, pc, ret, top⟩` is total. -/
abbrev AtV (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame)
    (pc : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, r, M⟩

/-- **The stop continuation** `Closure1C` gives, its exact stop: `a0 = 2`, without `Room` at `closure1P` or where
`basisRust` is `none`. A part discharges its disjunct at each stop site by a named lemma (a callee's stop condition to
`¬ Room` at `closure1P` or `basisRust = none`), never inside the `Ok` path. -/
def Stops (X : Ctx) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) : Prop :=
  ∀ fr st r' m', r' .x10 = 2 ∧ (¬ Room X.env.alloc X.τ (closure1P X.pt.length X.cs) ∨
      basisRust X.cs X.scales X.pt = none) →
    rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩

/-- **The return continuation** `Closure1C` gives: its post with the blocks in use the entry's, under `HeapPost` at
no drift, the frame `HeapW` with no `Out`. -/
def Rets (X : Ctx) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame) : Prop :=
  ∀ r' m', HoldsTH.post X.env
      (fun _regs _m r' m' => HeapPost X.env.alloc X.live [] X.τ 0
        (fun live' => live' = X.live ∧ ∃ v, basisRust X.cs X.scales X.pt = some v ∧
          r' .x10 = (Model.limbs v).1 ∧ r' .x11 = (Model.limbs v).2) m')
      (HeapW X.env X.live [] (fun _ _ _ => False)) ret top X.regs X.m r' m' →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩

/-- The entry's facts, as `Closure1C` gives them (`HoldsTH.pre`, own `[]`). -/
def Entry (X : Ctx) (need : Nat) (ret top : Word) : Prop :=
  HoldsTH.pre X.env need (fun regs m => (([] : List Hole) = [] ∧
    Closure1Pre X.env X.cs X.scales X.pt X.live X.τ regs m) ∧ HeapPre X.env.alloc X.live [] X.τ m) ret top X.regs X.m

variable (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (n need : Nat)

/-- What every goal assumes of the call: the context's environment, the program, the entry, the stop. -/
def Hyp (X : Ctx) (Q : State rvIsa → Prop) (ret top : Word) : Prop :=
  X.env = env ∧ Fx env p i L n top X.m ∧ Entry X need ret top ∧ Stops X p Q

/-- **B1** (labels 0 to 46, 148, 194, 195): the prologue, the weights' buffer of `16 n` bytes (`allocate_first_fit`,
`used += size`; its failure to `halt`), the loop's slots; to claim 0, or with no claim past the loop. -/
def B1Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest, Hyp env p i L n need X Q ret top →
    (∀ wp bW r M, CLAt X 0 wp [] bW r M → AtV p i Q ret top rest 118 r M) →
    (∀ wp ws bW r M, CTAt X wp ws bW r M → AtV p i Q ret top rest 298 r M) →
    ∀ r M, C0At X r M → AtV p i Q ret top rest 0 r M

/-- **B2** (labels 47 to 147): claim `k`'s weight (`Eq`: `eq_eval`; `Ring`: `RingWeight::evaluate`; `PlacedRing`:
`eq_above`, the slice's bound, `RingWeight::evaluate` on `&x[..variables]`, their product inlined) stored, the
cursors advanced; to claim `k + 1`, or after the last to CT. -/
def B2Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest wp bW k ws, Hyp env p i L n need X Q ret top →
    (∀ ws' r M, CLAt X (k + 1) wp ws' bW r M → AtV p i Q ret top rest 118 r M) →
    (∀ ws' r M, CTAt X wp ws' bW r M → AtV p i Q ret top rest 298 r M) →
    ∀ r M, CLAt X k wp ws bW r M → AtV p i Q ret top rest 118 r M

/-- **B3** (labels 149 to 186): `dot(&scales, &weights)`, the buffer's free where `n > 0` (`deallocate`,
`used -= size`), the epilogue, to the return. -/
def B3Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest, Hyp env p i L n need X Q ret top → Rets X p Q ret top rest →
    ∀ wp ws bW r M, CTAt X wp ws bW r M → AtV p i Q ret top rest 298 r M

end Rv64mc.ProofF.Whir.Closure1
```

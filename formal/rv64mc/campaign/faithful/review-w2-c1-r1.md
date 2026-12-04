# W2 closure 1 (`evaluate_basis`) cut review, round 1

Worktree `formal/rv64mc-faithful-ww2`, uncommitted files. I read:
- `Cuts.lean`, `Parts.lean`, the map, the defence;
- the frozen `Closure1C`, `Closure1Pre`, `closure1P`, `stackWeightP`, `PlacedFits`, `basisRust` (`Whir/Callees.lean` 160 to 229);
- the posts of every callee a cut or a stop relies on: `AffSpecT`/`AffPost`, `EqEvalC`/`EqEvalPost`, `EqAboveC`/`EqAbovePre`/`EqAbovePost`, `ClmulC`, `DotC` (`Shared/Contracts/Multilinear.lean`, `Field.lean`), the draft `RingEvalC`, and `StackWeightAtH` (`Shared/Repr/Multilinear.lean` 45);
- `ScopedTH`/`ScopedXTH`/`ContractXTH` (`CoreH/Contract.lean`), `HeapPre`, `HeapPost`, `PostRel.hi_le`, `Room` (`Heap/Frame.lean`);
- the listing `scratchpad/w2parts/c1.lst`;
- the twin (`closure1_cuts.py`, the current `fuzz_c1.py`, the current `field_f3.py` at 3a64c428af, `ringweight.py`);
- the logs, including the reruns 6211, 6212, `..._c1-delta-0_r`, `..._c1-delta-0b_r` that replace 6201, 6202 and the old bound mutations.

My probes are in `scratchpad/c1rev/`, run through `lean-slot.sh`:
- `vac.lean`: rc 0 against the original `Parts.lean`, with two examples: B2Goal proved by its own hypothesis (B-1), and the `Ring` stop site's inequality. Against the amended goal its first example now fails, as it should.
- `b2new.lean`: the loop's composition under the amended `B2Goal`, rc 0.

## Verdict

**Frozen for the statements (`Cuts.lean`, and `Parts.lean` as amended), with three conditions.**
- The cut predicates (`C0At`, `CLAt`, `CTAt` and their components) hold up; nothing in them blocks.
- B-1 (`B2Goal` vacuous) was found here and, independently, by GluedEval's reviewer. It is fixed in the tree to the form proposed below. I checked the amended goal (see B-1's resolution).
- Conditions:
  1. M-1, the per-site stop counts, is required of the twin. It changes no statement.
  2. M-2, the defence's drift, is required.
  3. B2's freeze carries the D6 recheck list: if the draft `RingEvalC` changes before it freezes, the five points under "Points judged, 1" must be rechecked.

## Findings

### B-1 (blocker, resolved in the tree). `B2Goal` was vacuous: its conclusion is one of its hypotheses

`Parts.lean:417-421`.

```lean
def B2Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest wp bW, Hyp env p i L n need X Q ret top →
    (∀ k ws r M, CLAt X k wp ws bW r M → AtV p i Q ret top rest 118 r M) →
    (∀ ws r M, CTAt X wp ws bW r M → AtV p i Q ret top rest 298 r M) →
    ∀ k ws r M, CLAt X k wp ws bW r M → AtV p i Q ret top rest 118 r M
```

The CL continuation is quantified over every `k`, and the conclusion is that same statement. So `fun _ _ _ _ _ _ _ _ hCL _ => hCL` proves it for any program, whatever the code does. My probe elaborates exactly this term (`vac.lean`, line 7, rc 0).

**Failure scenario.** A B2 agent closes the goal with that one-liner. Nothing about the loop body is ever proved. When B1, B2 and B3 are composed, the CL continuation that B2 assumes is the one being constructed, so the assembly is circular. Either it fails, or, if someone forces it with well-founded recursion on nothing, it proves totality of an arbitrary loop.

**Fix.** Use VSO's loop shape (A10, `StackedOpening/Parts.lean:212-217`): the continuation is at `k + 1` only, with `k` bound outside it.

```lean
def B2Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest wp bW k, Hyp env p i L n need X Q ret top →
    (∀ ws r M, CLAt X (k + 1) wp ws bW r M → AtV p i Q ret top rest 118 r M) →
    (∀ ws r M, CTAt X wp ws bW r M → AtV p i Q ret top rest 298 r M) →
    ∀ ws r M, CLAt X k wp ws bW r M → AtV p i Q ret top rest 118 r M
```

Quantifying `ws'` at `k + 1` is safe because `CLAt`'s `wsOf X.cs X.pt (k + 1) = some ws'` pins it.

The assembly then goes by downward induction on `n - k`. At `k = n - 1` the `k + 1` continuation holds vacuously, because `CLAt` requires `k < n`. The next round should:
- add to the probe a check that `fun … hCL _ => hCL` no longer elaborates against the new `B2Goal`;
- prove, in the probe, the composition lemma (B1, B2 and B3 give the run from C0), with the parts as hypotheses. That shows the goals chain.

**Resolution (checked after the fix).** `Parts.lean`'s `B2Goal` now binds `k ws` outside and takes the continuations `∀ ws' r M, CLAt X (k + 1) wp ws' bW r M → …` and `∀ ws' r M, CTAt X wp ws' bW r M → …`. That is the shape proposed above. Leaving `ws'` free loses nothing: `CLAt`'s `wsOf X.cs X.pt (k + 1) = some ws'` and `CTAt`'s `wsOf X.cs X.pt n = some ws'` each pin it uniquely, and `wp` and `bW` stay fixed across the loop as they must. Two probes confirm the fix (`scratchpad/c1rev/`, both through `lean-slot.sh`):
- `vac.lean`'s one-line proof now fails with a type mismatch.
- `b2new.lean` (rc 0) proves the loop's composition from the amended `B2Goal` and the CT continuation: every CL state's run, by induction on `n - k`, with the base case closed by `CLAt`'s `k < n`. The goals chain.

### M-1 (medium). No evidence that each stop site is reached; the defence claims it is

`w2-closure1-defence.md:130` says "every path is reached ... the allocation's and the callees' no-room stops". The logs do not show this:
- `fuzz_c1.py` buckets outcomes only by kind and by `halt`/`ret` (lines 186 to 207, the summary line).
- No log names the in-flight callee at a stop.
- The capture never stops inside closure 1 (`c1-c0` 1, `c1-cl` 137, `c1-ct` 1 per honest fixture, and no halts).

`allocate_first_fit` is the first allocation on every `n > 0` path. A random heap without room therefore tends to stop at label 29/195. The no-room stops of `eq_above` (78) and `RingWeight::evaluate` (72, 86) need a heap that fits `16 n` but not the callee's copy, and nothing shows that the generator produces one.

**Failure scenario.** Every `ok halt` and `big halt` is the allocator's. The closure-level exact-stop check (`whir2.Closure1C`) is then never run at a callee's no-room stop, and an error in D2's stop mapping at 72, 78 or 86 is invisible to the twin.

**Judgement on point 4.** Random coverage is adequate in principle: the capture cannot reach stops on honest proofs, and flipped or truncated proofs are rejected before closure 1. But it has to be shown. Add a per-site stop counter (the label of the call in flight at the halt, or 195 for the allocator) to the summary, and require nonzero counts for:
- 195 (allocation);
- 52 (`eq_eval`, Model `none`);
- 72 and 86, both with the `Room` disjunct and with the Model disjunct;
- 78 (`eq_above`, no room);
- 155 (`dot`).

If 72, 78 or 86 at no room stay at zero, add a heap-sizing kind that leaves room for `alignSize (16 n)` and less than the next callee's peak.

I checked the inequalities by hand at every site (see the sweep below) and proved the `Ring` one in Lean (`vac.lean`, second example), so this finding does not block the statements.

### M-2 (medium). Drift between the defence and the current tree

- **F1 and the bound evidence are stale.**
  - `field_f3.py:163-165` now gives `D = 0` for `shape == 'scoped'` (3a64c428af). `fuzz_c1.py` no longer has a `scoped0` wrapper.
  - Defence section 5 (line 129: 6201, 6202, "each at drift 0 ... see finding F1") and section 6 F1 still describe the workaround.
  - The bound mutation lines (line 132) cite the old logs.
  - Replace them with `run_ww2_c1_fuzz_bound_6211.log`, `6212.log` (5,000 cases each, 0 failures, every callee charged by its contract twin), `..._c1-delta-0_r.log` (869 failures) and `..._c1-delta-0b_r.log` (316 failures, all from `c1-cl`'s bound check). Mark F1 resolved.
- **The label for `slice_index_fail` is inconsistent.**
  - D1's last line (defence:22) says "Label 187 (`slice_index_fail`)".
  - The stop table (defence:114), the map (s10) and `Fx`'s doc say 193.
  - 187 is the branch target and 193 the call. Say "labels 187 to 193, the call at 193" once and use it everywhere.
- **Section 8 misattributes `PostRel.hi_le`'s side conditions.** It says `τ_c + 0 ≤ top` and `bottom ≤ τ_c` are "Room-free facts the parts must supply". `τ + wδ n ≤ top` is not derivable from CL's facts: `Hp` gives only `hi ≤ τ + wδ n`, and `τ` is a free ghost. The bound still holds through a case split:
  - if `τ_c ≤ top`, use `PostRel.hi_le`;
  - otherwise `hi' ≤ top < τ_c` by `Canon.hi_le_top` (`Heap/Bound.lean:51`). `bottom ≤ τ_c` follows from `bottom ≤ hi ≤ τ_c`.

  The defence should name this route so that B2's agent does not hunt for a `Room` fact that does not exist (L-1).

### L-1 (low). The constant bound needs the case split above at every scoped callee

`Cuts.lean:298`, `:308` (`Hp … (wδ X.cs.length)`). This is the same point as M-2's third item, recorded against the code. The statement is fine. The B2 and B3 proofs will want one shared lemma: "a scoped callee entered at `hi ≤ τ_c` returns with `hi' ≤ τ_c`", built from `PostRel.hi_le` and `Canon.hi_le_top`.

**Failure scenario.** An agent tries to obtain `τ + wδ n ≤ top` from `Room` on the `Ok` path, finds no such fact, and weakens a cut.

### L-2 (low). The twin's check of `scales` goes vacuous for long `scales`

`closure1_cuts.py`, `cut_c0`: `scales=whir2.eslice(...) if sn <= 1 << 12 else []`. With more than 4096 scales, `Kp`'s element check compares an empty read with `[]`. Neither the fuzzer (`ns < 10`) nor the fixtures reach it, but it should fail loudly rather than pass. Replace `[]` with a sentinel that makes `kp` report "scales too long to check".

## Points judged

### 1. D6: freezing CL and CT independently of the draft `RingEvalC`

**Yes, CL and CT can freeze now.** Neither `Cuts.lean` nor `CLAt`/`CTAt` mentions `RingEvalC`. `Parts.lean` names it only in `Fx.hRW`. The cut design depends on five properties of the draft. If its post changes, recheck each one; a failure on any of them reopens the cuts, not just B2:

1. **Scoped at drift 0 with `live' = live`.** D2's constant bound `τ + wδ n` needs this. A drift `D > 0` would break `Hp` at CL after a `Ring` or `PlacedRing` claim. `closure1P` would still allow a cumulative bound, but the cut would have to change. The Rust (`r.to_vec()`, freed) is scoped, so this is unlikely to move.
2. **Peak at most `ringEvalP w`,** independent of the point. `ringEvalP` is frozen in `Callees.lean:185` and used by `stackWeightP`. A larger peak makes the stop inequality at 72 and 86 underivable from `closure1P`, and that cannot be fixed without reopening `Closure1C`.
3. **`Fail` implies `w.evaluate x = none`,** applied at `x` (72) and at `x.take variables` (86). The second gives the `PlacedRing` claim's `none` through the Model's bind (`Model/Whir.lean:1499-1502`, after `eqAbove` returned `some` by `EqAbovePost`).
4. **`Out` stays `False`.** Any `Out` in the closure's frame or the weights' buffer would drop slots or `Wb` elements that CL needs.
5. **Its `Pre` stays derivable from `Kp`, `Entry` and `PlacedFits`:**
   - today: alignment from `cp % 8 = 0` and offsets 8 or 0; `ReadOk` of `RingWeight.byteSize` inside the 80-byte claim (8 + 48 ≤ 80); `RingWeightOwnsH` from `StackWeightAtH`'s `Ring.f0`/`PlacedRing.f1` arm; `ESliceH` and `KeptH` of `x` or its prefix;
   - a new conjunct (for example `KeptH` of the weight, or an `Apart`) is likely still derivable from `Closure1Pre`'s `KeptH` of the claims, but must be checked against `lv ~ bW ++ X.live`.

A rename or a change of signature changes only `Fx.hRW` and B2's discharge. Freeze CL and CT now. Freeze B2 only after `RingEvalC` is frozen, or freeze it now with an explicit recheck item tied to the five points above.

### 2. D5: `slice_index_fail` unreachable

**Verified.**
- The only entry into labels 187 to 193 is the `Lcond` at 80: `ltu x21, [x22 + 0x30]`. No other branch targets 187, and 186 is `Lret`.
- At 80:
  - `x21 = X.regs .x12` (`CLAt`, not written in 47 to 80);
  - `X.regs .x12 = |pt|` by `Closure1Pre`'s `ESliceH` of the point;
  - `[x22 + 0x30] = [cp + 80 k + 48]` is `pl.variableCount` by `StackWeightAtH`'s `placedRing` arm (`PlacementAtH` at `PlacedRing.f0 = 48`);
  - x12 is loaded at 79, after `eq_above` returns. `EqAboveC`'s frame keeps the claim, which `Kp` restates.
- `PlacedFits pt.length cs` on `cs[k] ∈ cs` gives `variables ≤ |pt|`, so the branch is not taken.
- The same fact discharges `EqAbovePre`'s last conjunct at 78.
- The niche decode also agrees with `StackWeightAtH`: a `placedRing` word 0 satisfies `word - 2^63 ≥ 2`, so the path is 60 to 61 to 62 to 67 to 74, or 60 to 64 to 67 to 74. `Eq` and `Ring` tags give 0 and 1 after the XOR, and `x8 = 1` (CLAt) separates them.

No contract is needed.

### 3. The twin's `EqAboveC` drift

**Resolved; the twin now matches the Lean contract.**
- `field_f3.AllocF3.D` returns 0 when `shape == 'scoped'` (`field_f3.py:163-165`). `EqAboveC` sets `shape = 'scoped'` (line 273).
- This matches `EqAboveC` as a `ScopedTH`, whose drift is `fun _ _ => 0` (`CoreH/Contract.lean:168-175`).
- Its `P` (`align_size(16 d)` for `d = len - variables > 0`, else 0) matches `eqAboveP (pt.length - pl.variableCount)`.
- `RingEvalC`'s twin is `shape = 'scoped'` too (`ringweight.py:44`).
- With the wrapper gone, 6211 and 6212 pass (every callee charged by its contract twin). `c1-delta-0b_r` is still caught by the bound-carrying check alone, which shows that the bound mode is live.
- Per-case reset of `cap.bound` and `ENTRY` is in place (`fuzz_c1.py:177-179`).

### 4. Coverage of the stops

See M-1. In principle random coverage is the only source, which is acceptable. The per-site attribution is missing.

## Sweeps I redid

**Every stop site.** In every case `τ_c = τ + wδ n` and `S = closure1P |x| cs`.

| site | callee and post | how it reaches `Closure1C`'s stop |
| --- | --- | --- |
| 29 → 195 | `AffPost`'s `none` arm | `galloc = none` (`alloc_site_err`) gives `¬ Room τ (alignSize (16 n))`, and `alignSize (16 n) = wδ n ≤ S` |
| 52 | `EqEvalStop` | `eqEvalRust = none` makes claim `k` `none`; with `wsOf k = some _` (probe), `basisRust = none` |
| 72 | `ContractXTH` stop | `¬ Room τ_c (ringEvalP w)` gives `τ + wδ + ringEvalP w + minSize > top`; the `.ring` term ≤ the sum gives `¬ Room τ S`. Proved in `vac.lean`. Or the Model `none` |
| 78 | `HeapStop` | `¬ Room τ_c (eqAboveP (|x| - variables))`; the `.placedRing` term's first summand, as above |
| 86 | `ContractXTH` stop | the second summand; or `w.evaluate (x.take v) = none` after `eqAbove = some` gives the claim's `none` |
| 155 | `DotStop` | `basisRust = dotRust scales ws` from CT (probe) |
| 165 | `deallocate` | unreachable: `bW = [b]` with `b ∈ lv`, `b.size = alignSize (16 n)`, `b.addr = wp` |

**Callee-produced conjuncts.** Each cut conjunct about a callee's result follows from that callee's frozen post:

| callee | post | what it gives |
| --- | --- | --- |
| `eq_eval` | `EqEvalPost` (`Multilinear.lean:106`) | the value |
| `eq_above` | `EqAbovePost` (`:188`) | the value, the placement kept |
| `RingWeight::evaluate` | the draft `RingEvalC` post | the value |
| `clmul` | `Clmul.Post` | the inlined product |
| `dot` | `DotPost` | the result |

Each frame keeps `Kp`, `Sl` and `Wb`'s earlier elements:
- the buffer is a block of `lv`, owned by no callee;
- the claims are in `X.live` or outside the free heap (`Closure1Pre`'s `KeptH`);
- the slots are above every callee's `sp`.

**Slots carried.**
- From CL to B2's exit at 143 to 146: `0x8`, `0x10`, `0x18`, `0x28` (in `Sl`).
- `0x30` for the reload at 130 (in `Sl`).
- `0x38` for the niche at 64 (in `Sl`).
- At CT: `0x20` for the free at 163 (stated). B3 also reads `x18` (157, 167), `x19`, `x8` (156, the `n = 0` test kept across `dot` as callee-saved) and `x10` (149), all stated.
- No slot that a later part reads is dropped.

**Side conditions.** These are satisfiable as instantiated:
- `BufH` for `n = 0` with `wp = 8`;
- `wsOf … 0 = some []`;
- `k < n` on both entries into CL;
- `x18 = n - k` with `80 n < 2^64`;
- `AffPre`'s `16 n + 8 ≤ 2^63`, from `80 n < 2^64`.

The twin checks `BufH`'s block and size, both `< 2^64` ends, the claims' slice end, and the blocks in use. It checks side conditions, not only values.

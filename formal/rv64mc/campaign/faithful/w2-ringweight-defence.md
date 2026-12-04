# Wave W2, track W: `RingWeight::evaluate`, contract draft and cuts (defence)

Scope: `<verifier::ring_switch::RingWeight>::evaluate` (`ring_weight` inlined; template `Rv64mc/GenF/Tmpl/Verifier/RingSwitch/RingWeight/Evaluate.lean`, 1,057 instructions, frame `0x180`). It had no frozen contract; closure 1 of `verify_stacked_opening` (`Closure1C`, `Whir/Callees.lean`) is its only caller. This defence covers the drafted contract (section 0), the map (`campaign/faithful/maps/ring_weight_evaluate.md`), the cuts and part goals, their Python twins and the evidence. The contract and the cuts are to be reviewed together.

Files (all new, uncommitted, in `formal/rv64mc`):

- `Rv64mcFaithful/ProofF/Whir/RingWeight/Contract.lean`: `RingEvalPre`, `RingEvalC`.
- `Rv64mcFaithful/ProofF/Whir/RingWeight/Cuts.lean`: `Ctx`, the Model and carry-less helpers, the cut predicates.
- `Rv64mcFaithful/ProofF/Whir/RingWeight/Parts.lean`: `Fx`, `AtV`, `Stops`, `Rets`, `Entry`, `Hyp`, eleven goals.
- `campaign/faithful/maps/ring_weight_evaluate.md`: the map.
- `campaign/faithful/contract-fuzz/contracts/ringweight.py`: the contract's twin `RingEvalC`.
- `campaign/faithful/contract-fuzz/contracts/ringweight_cuts.py`: the cuts' twins.
- `campaign/faithful/contract-fuzz/fuzz_rw.py`: the random-state driver (and `--capture`, which registers the contract and the cuts into `capture.py` without editing it).
- `campaign/faithful/contract-fuzz/ringweight_live.dead`: the liveness check's dead-on-purpose file.
- Logs: `campaign/faithful/contract-fuzz/run_rw_*.log`.

All three Lean modules build with no warning (`lake build Rv64mcFaithful.ProofF.Whir.RingWeight.Parts`, which builds the other two). No sorry, axiom, native_decide, bv_decide or implemented_by; nothing committed; no committed or frozen file edited.

## 0. The contract (draft)

### 0.1 Statement

```lean
def RingEvalPre (env : EnvH) (w : Model.RingWeightRust) (x : List E) (live : List Hole) (_τ : Nat)
    (regs : Reg → Word) (m : MachineState) : Prop :=
  (regs .x10).toNat % 8 = 0 ∧ ReadOk env (regs .x2) (regs .x10) GenF.Layouts.RingWeight.byteSize ∧
    (∃ bs, RingWeightOwnsH m (regs .x10) w bs ∧ ∀ b ∈ bs, b ∈ live ∧ InHeapB env b) ∧
    ESliceH env (regs .x2) (regs .x11) (regs .x12) x m ∧
    KeptH env live [] (regs .x2) (regs .x11) (GenF.Layouts.E.byteSize * x.length)

def RingEvalC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (w : Model.RingWeightRust) (x : List E), ScopedXTH env p i need (RingEvalPre env w x)
    (fun _ _ _ _ r' _ => ∃ v, w.evaluate x = some v ∧ r' .x10 = (Model.limbs v).1 ∧ r' .x11 = (Model.limbs v).2)
    (fun _ _ _ => False) (fun _ _ => ringEvalP w) (fun _ _ _ _ => w.evaluate x = none)
```

### 0.2 What closure 1 needs, and why each part has its shape

Closure 1 (`Closure1C`) computes `basisRust cs scales pt = do let weights ← cs.mapM (·.1.evaluate pt); dotRust scales weights`. `StackWeightRust.evaluate`'s `.ring w` arm is `w.evaluate x`; its `.placedRing pl w` arm is `eqAbove x` then `w.evaluate (x.take pl.variableCount)`. So closure 1 needs, from each call of this function, exactly: the value of `w.evaluate x'` (`x'` the whole point or its prefix) where it is `some`, and, where the function stops, that it stops only where `w.evaluate x' = none` (then `mapM` is `none`, so `basisRust` is `none`: closure 1's own `Fail`) or without room for a peak no larger than closure 1's `stackWeightP` share. Each part of `RingEvalC`:

- **Shape `ScopedXTH`**: the function allocates `r.to_vec()` (label 33) and frees it (1012) on every returning path, so it owns nothing at its return and gives back the live set it was given, at drift 0. Closure 1 is itself scoped; a scoped callee composes with no live-set bookkeeping.
- **Post**: the value's limbs in `a0`, `a1` and `w.evaluate x = some v`. Closure 1 needs nothing else of the result (the weights' buffer is closure 1's own).
- **Out `False`**: the function has no `sret` and writes no caller memory; its writes are its stack, the allocator's static and `buf`'s fresh block, all inside `HeapW` with `Out` empty.
- **Peak `ringEvalP w = allocP (16 |w.point|)`**: the only allocation is the copy of the point (`alignSize (16 n)` charged; `allocP 0 = 0`, and at `n = 0` the code allocates nothing: label 23 branches to 1018 before label 33). This is the very term `stackWeightP` already charges for a ring or placed weight (`Callees.lean`: `.ring w => ringEvalP w`, `.placedRing pl w => eqAboveP _ + ringEvalP w`), so closure 1's budget covers it with no slack needed.
- **Fail `w.evaluate x = none`**: the Model is `none` exactly when `|w.point| ≠ |x|` (the Rust's `assert_eq!(r.len(), r_prime.len())`, labels 21 and 1047 to 1054). Stating Fail as the Model's `none` rather than the length inequality keeps closure 1's discharge one rewrite (`mapM` of a `none` is `none`).
- **Pre, conjunct by conjunct**:
  - `a0` 8-aligned and `ReadOk` for 48 bytes: the header (`point` at 0, `coefficients` at 24) is read at labels 16 to 19 only, before the allocation, so it need not be kept (no `KeptH` on the header; an allocation cannot move it anyway, since it lies in a caller's claim, but the function never rereads it).
  - `RingWeightOwnsH m a0 w bs`, every block of `bs` in use and in the heap: the point's and the coefficients' buffers are read after the allocation (memcpy at 47; the coefficient loop), so they must survive it; being live blocks they lie outside the free list the allocator draws from and outside `HeapW`, so the allocation and every write miss them.
  - `ESliceH` of `x` at `(a1, a2)` and `KeptH` of its `16 |x|` bytes: `x` is read in every inner iteration, after the allocation, so it must lie outside the write set.
  - Nothing on `τ` beyond `HeapPre` (the `_τ` argument is unused, as in the sibling contracts).

### 0.3 The call-site discharge in closure 1

Closure 1 calls the function with `a0 = claim + 8` for `Ring(w)` (`StackWeight.Ring.f0`) and `a0 = claim + 0` for `PlacedRing(pl, w)` (`StackWeight.PlacedRing.f1`), and `(a1, a2)` the point's slice, `a2 = variables` for a placed weight. Each Pre conjunct follows from `Closure1Pre`:

- Alignment: claims are 8-aligned (`Closure1Pre`: the claims' pointer `% 8 = 0`, `StackClaim.byteSize = 80`, the field offsets 8 and 0).
- `ReadOk` 48: inside the claims' `ReadOk` of `80 |cs|` bytes (the weight is the first 64 bytes of a claim).
- `RingWeightOwnsH` with blocks live and in heap: `StackClaimsSliceH` gives `StackWeightAtH` of claim `k`, whose `.ring` and `.placedRing` arms are exactly `RingWeightOwnsH` at the field, owning the `k`-th group `ebs[k]` of `cb`; `∀ b ∈ cb, b ∈ live ∧ InHeapB env b` restricts to the group. The live set at the call is the closure's plus the weights' buffer (closure 1 allocated it), so membership is preserved.
- `ESliceH` and `KeptH` of `x`: for `Ring`, `Closure1Pre`'s `ESliceH`/`KeptH` of `pt` at `(a1, a2)`; for `PlacedRing`, `x = pt.take variables` with `variables ≤ |pt|` (`PlacedFits`), so the prefix's `ESliceH` holds (the same pointer, a shorter length, the same elements) and its `KeptH` follows from the whole slice's (fewer bytes). The weights' buffer allocated by closure 1 is outside both, because `KeptH` excludes the free heap at the closure's entry.

The post feeds `mapM`: a returned value is `w.evaluate x' = some v`, the `k`-th weight; a stop is either no room (closure 1's budget is at least `τ_call + ringEvalP w` by `closure1P`'s sum) or `w.evaluate x' = none`, so `cs.mapM` is `none` and `basisRust = none`, closure 1's Fail.

### 0.4 Fuzz evidence for the contract

All runs are in `campaign/faithful/contract-fuzz/`. `RingEvalC` (`contracts/ringweight.py`) checks every Pre conjunct in the Lean's order, the post's value, the exact stop `a0 = 2 ∧ (¬ Room τ P ∨ Fail)`, and through `capture.Cap` the frame (`MayWriteH`, `Out` empty), the scoped heap post and the peak (`f.peak ≤ f.tau + P`). The results below are those of round 1's reruns (new seeds, after the review's fixes; section 6).

- **Capture mode** (`run_rw_capture.log`): `fuzz_rw.py --capture --contracts ringweight --cut rw-* --flips 1 --seed 2403 --jobs 12` over the 36 fixtures (72 runs): 12 calls, all from closure 1 (`ra 80004c5c`), Pre held at all 12, 0 contract failures, 0 cut failures, 0 shadow or ABI errors. The fixtures reach the function only with `n = 15` and 64 coefficients.
- **Random-state mode** (`run_rw_2000.log`): `fuzz_rw.py 2000 21 --jobs 20` over `hint-rate4`, `chain4-rate1`, `unroll-rate4`. Each case runs the fixture to the function's first entry, forks there, perturbs the entry state (kinds `vals`, `short`, `coef`, `len`, `noroom`, `stack`, `heap`, `hole`, `frag`, one to three per case) and runs the call to its return or stop. 0 failures. Pre held in 1,696 cases: 1,267 returned (80 of them `noroom` cases at a boundary gap, `16 n` or `16 n + 16`, where the copy fits at the top), 429 stopped with `a0 = 2` (243 through the lengths' `assert_eq!`, `len`; 171 at the allocation's failure, `noroom`; 15 with both); every stop met the exact stop and every return the peak check. Pre refused 304 cases (every case with `hole`, which puts `x` where the copy lands, and a few `coef`, `frag`, `short`, `len` cases whose perturbation broke an ownership or slice conjunct); a refused case binds nothing.
- **Contract mutations** (one per conjunct class, seed 31; the per-mutation logs `run_rw_mut_<name>.log`, their summary lines in `run_rw_mutations.log`, regenerated in round 1), each caught:

| mutation | class | kinds | caught |
| --- | --- | --- | --- |
| `rw-pre-kept` (Pre drops `x`'s `KeptH`) | Pre | `hole` | 12 of 12 (the copy overwrites `x`: value differs) |
| `rw-stop-nofail` (the stop allows no Model failure) | stop | `len` | 12 of 12 (stops with room and no failure) |
| `rw-post-swap` (the post expects the limbs swapped) | post | `vals` | 12 of 12 |
| `rw-p-low` (`ringEvalP` one coordinate short, `P = 224` at `n = 15`) | peak | `noroom` | 11 of 24: at gap `16 n + 8` the run stops where `Room τ 224` holds; at gap `16 n` the copy fits at the top and the peak is 240 above `P = 224` (8 cases) |

  The first draft's `rw-pre-len` (Pre reading one coordinate more) was dropped: it strengthens Pre, so it weakens the contract, and no run can refute a weaker true contract. Its log is gone; round 1's mutation set does not include it.
- **Driver fixes found by the runs** (before round 1): (1) the first 2000-case run had 6 failures, all `hole` followed by `stack`: `hole` writes `x` over a free hole's words and `stack` then moves `x` away, so Pre held while the allocator's free list in memory no longer matched the shadow (capture's `memory holes differ from the shadow`), an artifact of the perturbation and not of the contract (that run's log was overwritten); `hole` is now applied last. (2) A `noroom` gap could be negative for a point cut to length 0; clamped at 0, and an exception in a forked child is now reported as that case's failure instead of escaping into the pool.

## 1. The map

`campaign/faithful/maps/ring_weight_evaluate.md`: arguments, the frame table, regions R0 to R9 (sum 1,057), the three loops with their invariants, the parts and cut table, allocator and call sites, proof needs, findings. The register names come from a standalone interpreter of the listing (`scratchpad/rw/interp.py`, equal to `whir2.ring_eval_r` on 200 random weights) and a naming pass; the cut twins recheck every name on the image.

## 2. Decisions

- **Eleven parts** (P0 to P7, PX, PL, PR), each at most 149 instructions and 4 calls (P0's s0, s1, s3, s4). The inner iteration is 879 straight-line instructions with no call; it is cut at six interior labels (251, 382, 498, 645, 794, 895) chosen where every live register and slot is named by a closed expression over the iteration's inputs, at the fully named label nearest each 125-instruction step.
- **Naming the inlined products by `clmulLow`'s own terms**: each interior cut names a register as a class sum before its mask (`zc`), part of one (`zq` over a list of the first operand's classes), an operand's class (`&&& classMask j`), a bit reversal, or a stage of the reversal network (`net2`, i.e. `swapBits 2` of `swapBits 4` of `bswap`). These are the terms `Model.clmulLow` and `Model.clmul` are defined by, so each part's proof is a `BitVec` rewrite to those definitions, with `reverse_net` closing the network (the last `swapBits 1` stage happens inside the next part).
- **The Model's state as `passes` and `innerAt`**: `passes k` is `(co.take k).foldl (ringWeightPass x) (0, pt)`, `innerAt k i` is `ringWeightInner (co[k]) ((passes k).2.take i) (x.take i)`; the buffer holds `frobAt k i = (innerAt k i).2 ++ (passes k).2.drop i`. The loops' inductions split `foldl` and `ringWeightInner` at `k` and `i` (`List.take_succ`).
- **`Ks` and `Bf` shared**: everything a coefficient's head establishes (the masks, the cursors' starts and ends, the total, the coefficient cursor) is stated once in `Ks`, `buf` and the heap once in `Bf`. `Cur` holds the iteration's slots from label 128.
- **Pointers from the entry**: `Ctx.cp` reads the coefficients' pointer from the entry memory's header (`X.m`), and `Ctx.xp` is the entry's `a1`; the header is not reread after label 19, so the cuts never read it from `M`.
- **C0 states `r = X.regs ∧ M = X.m`** and the contract's Pre and HeapPre (the entry allocator, top at most `τ`).
- **`ELAt` and `RAt` state the entry allocator** (no own block): on the empty-point path nothing is allocated; at R `buf` is freed. `RAt` drops the top's bound, which the post's `HeapPost` at drift 0 no longer needs (the live set is the entry's and the peak was charged at the allocation).
- **The stops** are not cuts: P0 reaches both (1054 through `assert_failed`, 1056 through `halt`), and `Stops` is the continuation, exactly `ScopedXTH`'s stop: `a0 = 2 ∧ (¬ Room τ (ringEvalP w) ∨ w.evaluate x = none)`.

## 3. Evidence

- **Lean**: `Cuts.lean` and `Parts.lean` build with no warning (`scratchpad/rw/runs/buildp2.log`, after round 1's docstring fix).
- **Tautology probe** (round 1): `campaign/scripts/goal-taut-probe.sh --selftest`: all 8 controls as expected (`run_rw_taut_selftest.log`); `campaign/scripts/goal-taut-probe.sh Rv64mcFaithful/ProofF/Whir/RingWeight/Parts.lean`: goals 11, ok 11, tautologies 0, inconclusive 0 (`run_rw_taut.log`).
- **The twins on the image**: every visit of every cut in the capture run (per call: `rw-c0`, `rw-x`, `rw-r` once, each inner cut 960 times; `run_rw_capture.log`) and in the 2000-case run (`rw-c0` 1,696, each inner cut 780,911, `rw-x` 1,136, `rw-el` 7,702, `rw-r` 1,267; 0 cut failures). `rw-el` is reached only by the random-state `short` kind (`n = 0`). The twin's `Hp` now also checks that every block in use at the entry (recorded at C0) is still in use with its size.
- **Bound mode** (`run_rw_bound.log`): `fuzz_rw.py 600 23 --jobs 12 --bound`: 600 cases, 0 failures; every bound check between consecutive cuts passed (`rw-c0>rw-i0` 297, `rw-c0>rw-x` 28, `rw-c0>rw-el` 49, `rw-el>rw-el` 2,860, each inner step 228,482, `rw-i6>rw-i0` 228,185, `rw-i6>rw-x` 297). R states no top bound (`RAt`), so the steps into R are not bound checks; the post's `HeapPost` at drift 0 needs only `AllocAt` with the entry's live set there. The run registers only `RingEvalC`; the function's callees are `allocate_first_fit`, `memcpy` and `deallocate`, so the change to `field_f3`'s scoped twins' drift (`AllocF3.D = 0`) does not bear on it.
- **Cut mutations** (one per conjunct class, seed 31, each caught; `run_rw_mut_<name>.log`, summary in `run_rw_mutations.log`): `rw-fr-save` (Fr), `rw-hp-nobuf` (Hp's own blocks), `rw-bf-size` (Bf), `rw-ks-frob`, `rw-ks-total`, `rw-ks-mask` (Ks's buffer, total, masks), `rw-cur-val` (Cur), the interior cuts' registers (`rw-i0-prod`, `rw-i1-zq`, `rw-i2-net`, `rw-i3-rev`, `rw-i4-class`, `rw-i5-hi`, `rw-i6-prod`), `rw-x-total`, `rw-r-swap`: 12 of 12 each; `rw-el-cur`: 8 of 12 (the `short` cases with `n = 0`); `rw-hp-low` (Bf's budget one coordinate short), run with `--bound`: 12 of 12 (`rw-c0`'s bound plus the allocation's charge exceeds `rw-i0`'s). Without `--bound` it is caught only where the copy lands at the top (now offered by `noroom`'s gap `16 n`); in the `vals` runs it lands in a hole below the top. The same mutations on the standalone interpreter (`scratchpad/rw/mutfast.py`) were caught at the first visit of their cut.
- **Liveness** (`run_rw_live.log`): `liveness.py Evaluate.lean --cuts Cuts.lean --dead ringweight_live.dead --exact-args --sret allocateFirstFit:24 --noret assertFailedUsizeUsize --site-args 1012:x10,x11,x12,x13 --saved 0x118:0x180` at the eleven cuts: 0 gaps. The one dead-on-purpose entry is C0's (it states `r = X.regs`, the whole register file, which the tool does not read as a mention). `--site-args` states `deallocate`'s arity, which the tool otherwise takes as `a0` to `a7`.

## 4. Sweep 1: every callee-produced conjunct traced to the callee's frozen post

The cuts state values produced by three callees; everything else is computed by the function's own straight-line code (the Model's arithmetic, inlined).

| cut conjunct | produced by | frozen post it comes from |
| --- | --- | --- |
| `Bf`: `0x8 = buf` with `BufH buf (16 n) bB`, `buf + 16 n < 2^64` | `allocate_first_fit` (s0, 33), its result slot `0x100` copied to `0x8` at 49 | `AffSpecT`'s `AffPost` (`firstFit`'s result in the result slot) lifted to the ghost allocator by `alloc_site` (`ProofF/Heap/Step.lean`): on success a fresh block of `alignSize (16 n)` bytes at `ptr`, in the heap (so below `2^64`); on failure (`0x108 = 0`) `alloc_site_err` and `galloc_none_not_room` give `¬ Room τ (allocP (16 n))`, the halt's stop |
| `Bf`'s `Hp`: `AllocAt` with `lv ~ bB ++ X.live`, `bB` fresh, `h.list.hi ≤ τ + ringEvalP w` | `allocate_first_fit`, then the inlined `used +=` (37 to 42) | `alloc_site` (over `AffSpecT`, the inlined `used +=` included): the new `AllocAt` with the block added, fresh, the top at most `τ + allocP (16 n)` |
| `Ks`: `buf` holds `frobAt k 0 = pt` at `(0, 0)` | `memcpy(buf, pt.ptr, 16 n)` (s1, 47) | `MemcpyGH`: the destination's `16 n` bytes equal the source's; the source is the point's live block, read by `RingWeightOwnsH` |
| `RAt`: `AllocAt X.env.alloc M h X.live` after the free | `deallocate(ALLOC + 8, buf, 8, 16 n)` (s2, 1012), then the inlined `used -=` | `DeallocSpecTC` from `deallocPreC_of_allocAt`, lifted by `dealloc_site` (`ProofF/Heap/Step.lean`, the inlined `used -=` included; `deallocStop_false` rules out its stop): `AllocAt` with `bB` removed, so the live set `X.live` |
| C0, I0 to I6, X, EL, R: `FrameW X.Wr X.m M` | the three calls' frames | `AffSpecT`'s and `DeallocSpecTC`'s writes lie in the allocator's static and the free heap (both in `HeapW`), `MemcpyGH`'s in `buf` (fresh, so in the free heap at entry, in `HeapW`) |

No other conjunct is produced by a callee: `assert_failed` and `halt` never return (`AbortsH`, `HaltH`).

## 5. Sweep 2: every predicate's side conditions satisfiable as instantiated

- `BufH buf (16 n) bB`: instantiated only where `0 < n` (`Ks`, `XAt` state `0 < X.n`), so the arm `0 < n ∧ bB = [b] ∧ b.addr = buf ∧ b.size = alignSize (16 n)` is the one used; `AffSpecT` gives exactly such a block.
- `EListAtH M buf (frobAt k i).map limbs`: its bound `buf + 16 |frobAt k i| < 2^64` holds because `|frobAt k i| = n` (`ringWeightInner` keeps lengths when `|x| = n`, which `Ks` states) and `Bf` states `buf + 16 n < 2^64`.
- `Hp`'s `lv.Perm (bB ++ X.live)` and `∀ b ∈ bB, b ∉ X.live`: satisfiable (freshness is `AffSpecT`'s); with `bB` a singleton.
- `h.list.hi ≤ X.τ + ringEvalP X.w`: at entry `hi ≤ τ`; one allocation of `alignSize (16 n) = ringEvalP w` (as `0 < n`); no other allocation before the free.
- `Ks`'s `k < X.nc`, `i < X.n`: instantiated at I0 `(k, i)` only from P0 (`(0, 0)`, where `0 < n` and `co ≠ []` were branched on at 23 and 52) and P7 (`(k, i + 1)` only when `i + 1 < n`; `(k + 1, 0)` only when `k + 1 < |co|`, the loop tests at 998 and 1006).
- `ELAt`'s `X.n = 0 ∧ X.x = [] ∧ k < X.nc`: reached from P0 at `k = 0` only when `n = 0` (label 23), `|x| = n` (label 21) and `co ≠ []` (1020: `x9 = 0` goes to 1030; 1021 and 1022 compute the end `co + 16 |co|`), and from PL at `k + 1 < |co|` (1029).
- `XAt`'s `0 < X.n`: X is reached from P0 only through 52 (`co = []`, after the allocation, so `n > 0`) and from P7 after the last coefficient.
- Every `idx`-derived visit in the twins (`k` from slot `0x50` or `x18`, `i` from `x11` or slot `0xa8`) was in range on every visit (the twin fails otherwise).
- The Model helpers are total (`getD` with default 0): no side condition.

## 6. Review round 1 (`review-w2-rw-r1.md`): answers

The review recommends freezing `Contract.lean`, `Cuts.lean` and `Parts.lean` on condition M-1. No statement changed in round 1; only `Fx`'s docstring did.

- **M-1 (the `rw-p-low` justification was false; the `Room` boundary was never exercised): fixed.** The review is right: the allocator takes a hole only on an exact fit or a remainder of at least 16, so at a top gap of `s + 8` (`s = 16 n`) the allocation fails while `Room τ (s - 16)` holds, and the one-coordinate mutation is refutable. My sentence blamed `Room`'s margin; the real cause was `p_noroom` never offering a gap in `[s, s + 16)`. `p_noroom` now offers, half the time, a top gap of exactly `s`, `s + 8` or `s + 16`: an exact fit at the top (the copy lands at the top, so capture's peak check binds), a remainder of 8 (the 1056 stop inside `Room`'s margin), and a split at the top. The one-coordinate `rw-p-low` is restored and caught in 11 of 24 `noroom` cases, by the stop (`Room` at `P = 224` holds) and by the peak check (peak 240 above `P = 224`, 8 cases). Section 0.4 now says this. In the 2000-case run, 80 `noroom` cases returned at a boundary gap, with the peak check passing.
- **L-1 (stale or missing logs): fixed.** The per-mutation logs and `run_rw_mutations.log` were deleted and regenerated by round 1's runs (seed 31). `rw-hp-low` is run with `--bound` (its log is `run_rw_mut_rw-hp-low.log`). The citation of `run_rw_mut_rw-pre-len.log` is removed, and section 0.4 says the dropped mutation's log no longer exists.
- **L-2 (labels and docstrings): fixed.** Section 5 now puts the `co ≠ []` branch at 1020 (1021 and 1022 compute the end). `Fx`'s docstring now says `memcpy` and `deallocate` are at need `n`, `allocate_first_fit` and `assert_failed` at need `0`. `Parts.lean` rebuilt with no warning.
- **L-3 (twin hygiene): fixed, and the optional control declined.**
  - `ringweight.py` refuses `n > 4096` under its own label, `n too large to check`. No run hit it.
  - The cut twin's `Hp` now checks that every block in use at the entry (recorded at C0) is still in use with its size. All of round 1's runs pass with it.
  - The optional second Pre control (drop "every block of `bs` in `live`") is not added. To refute it, a perturbation must put a weight buffer in the free hole the copy lands in, which overwrites that hole's free-list words. Capture's allocator-shadow check would then fail first, so a catch would not show that the conjunct is load-bearing. This is the same confound as the first driver fix in section 0.4. Section 0.2 gives the conjunct's reason: the coefficients are read after the allocation.
- **Info (peak slack at `n = 0`)**: agreed, sound slack under W1's convention; no change.
- **Rerun evidence** (round 1, new seeds), all with 0 failures:
  - random-state: `run_rw_2000.log`, seed 21;
  - bound: `run_rw_bound.log`, seed 23;
  - capture: `run_rw_capture.log`, seed 2403;
  - mutations: `run_rw_mutations.log`, seed 31, every one caught;
  - tautology probe: `run_rw_taut_selftest.log` and `run_rw_taut.log`.

## Appendix: the statements verbatim

### `Rv64mcFaithful/ProofF/Whir/RingWeight/Contract.lean`

```lean
/-
  Rv64mcFaithful.ProofF.Whir.RingWeight.Contract

  **`RingWeight::evaluate`'s contract** (`ring_weight` inlined), drafted in wave W2 for closure 1 of
  `verify_stacked_opening` (`Closure1C`, `Whir/Callees.lean`), its only caller: `StackWeight::evaluate`'s `Ring(w)`
  arm calls it on the whole point, its `PlacedRing(pl, w)` arm on `&x[..variables]`. A `ScopedXTH` (`scoped`: it
  allocates `r.to_vec()` and frees it, owns nothing, returns with the live set it was given); its value is
  `Model.RingWeightRust.evaluate`'s, its stop exactly the Model's `none` (`assert_eq!` of the lengths) or no `Room`
  for `ringEvalP` (W1's convention: the call's one allocation, `alignSize`-charged).

  ## Main definitions

  * `RingEvalPre`, `RingEvalC`
-/

import Rv64mcFaithful.ProofF.Whir.Callees

namespace Rv64mc.ProofF.Whir

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff LeanVM.Parameters Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (ESliceH)

/-- **`RingWeight::evaluate`'s arguments**: the weight `w` at `a0`, 8-aligned and readable (its header is read
before the allocation), owning blocks in use in the heap (`RingWeightOwnsH`); the opening point `x` at `(a1, a2)`,
readable and kept (it is read after the allocation). -/
def RingEvalPre (env : EnvH) (w : Model.RingWeightRust) (x : List E) (live : List Hole) (_τ : Nat)
    (regs : Reg → Word) (m : MachineState) : Prop :=
  (regs .x10).toNat % 8 = 0 ∧ ReadOk env (regs .x2) (regs .x10) GenF.Layouts.RingWeight.byteSize ∧
    (∃ bs, RingWeightOwnsH m (regs .x10) w bs ∧ ∀ b ∈ bs, b ∈ live ∧ InHeapB env b) ∧
    ESliceH env (regs .x2) (regs .x11) (regs .x12) x m ∧
    KeptH env live [] (regs .x2) (regs .x11) (GenF.Layouts.E.byteSize * x.length)

/-- **`RingWeight::evaluate(&self, r_prime) -> E`**, for every weight `w` and point `x`: where
`Model.RingWeightRust.evaluate w x` has a value, its limbs in `a0`, `a1`; it stops only without `Room` for
`ringEvalP w` or where the Model is `none` (`assert_eq!` of the lengths). It writes its stack, the allocator's static
and the heap outside the blocks in use. -/
def RingEvalC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (w : Model.RingWeightRust) (x : List E), ScopedXTH env p i need (RingEvalPre env w x)
    (fun _ _ _ _ r' _ => ∃ v, w.evaluate x = some v ∧ r' .x10 = (Model.limbs v).1 ∧ r' .x11 = (Model.limbs v).2)
    (fun _ _ _ => False) (fun _ _ => ringEvalP w) (fun _ _ _ _ => w.evaluate x = none)

end Rv64mc.ProofF.Whir
```

### `Rv64mcFaithful/ProofF/Whir/RingWeight/Cuts.lean`

```lean
/-
  Rv64mcFaithful.ProofF.Whir.RingWeight.Cuts

  **The cut predicates of `RingWeight::evaluate`** (the map `campaign/faithful/maps/ring_weight_evaluate.md`, section
  5), at the program counters where its parts (`Parts.lean`) meet: the entry C0 (label 0), the inner loop's head I0
  (120) and six interior cuts of one inner iteration I1 to I6 (251, 382, 498, 645, 794, 895), the free X (1007), the
  empty point's loop head EL (1023) and the return R (1030). The executor's pc is twice the label.

  Each cut names the frame's words and the registers the next part reads, the ghost allocator with the function's
  block (the copy `buf` of the point, fresh) and the caller's live set, the top at most `τ + ringEvalP w`, and the
  Model's state: after `k` coefficients' passes (`passes`, `Model.ringWeightPass`) and, inside coefficient `k`, after
  `i` coordinates of the inner loop (`innerAt`, `Model.ringWeightInner`). An interior cut names each live register of
  the inlined carry-less products by the product it is part of: a class sum before its mask (`zc`), part of one
  (`zq`, the products of the given classes of the first operand), an operand's class (`&&& classMask j`), a reversal
  or a stage of the reversal network (`bswap`, `swapBits`), as `Model.clmulLow` and `Model.clmul` compute them.

  `fuzz_rw.py` (`contracts/ringweight_cuts.py`) checks the Python twin of each at every visit.

  ## Main definitions

  * `Ctx`, `passes`, `innerAt`, `prodAt`, `frobAt`, `valAt`, `chAt`, `sAt`, `pm`, `zq`, `zc`, `net2`
  * `Fr`, `Hp`, `Bf`, `Ks`, `Mk`, `Cur`, `C0At`, `I0At`, `I1At` to `I6At`, `XAt`, `ELAt`, `RAt`
-/

import Rv64mcFaithful.ProofF.Whir.RingWeight.Contract
import Rv64mcFaithful.ProofF.Shared.Lemmas.FieldModel

namespace Rv64mc.ProofF.Whir.RingWeight

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff LeanVM.Parameters Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Whir
open Rv64mc.ProofF.Shared.Contracts (EListAtH)

/-- **One call of `RingWeight::evaluate`**: the entry's registers and memory and the contract's ghosts (the weight,
the point, the blocks in use, the top's bound). -/
structure Ctx where
  env : EnvH
  regs : Reg → Word
  m : MachineState
  w : Model.RingWeightRust
  x : List E
  live : List Hole
  τ : Nat

namespace Ctx

variable (X : Ctx)

/-- The frame's base: the entry's `sp - 0x180`. -/
def sp : Word := X.regs .x2 + 0xfffffffffffffe80#64

/-- A frame slot. -/
def at_ (o : Nat) : Word := X.sp + BitVec.ofNat 64 o

/-- The point's length `n`. -/
def n : Nat := X.w.point.length

/-- The coefficients' count. -/
def nc : Nat := X.w.coefficients.length

/-- The coefficients' pointer (the header's word at `coefficients + Vec.ptr`). -/
def cp : Word := X.m.getMem (X.regs .x10 + BitVec.ofNat 64 (GenF.Layouts.RingWeight.coefficients +
  GenF.Layouts.Vec.ptr))

/-- The opening point's pointer. -/
def xp : Word := X.regs .x11

/-- The contract's write set: the stack below the entry's `sp`, the allocator's static, the heap outside the blocks
in use; no `Out`. -/
def Wr : Word → Prop := HeapW X.env X.live [] (fun _ _ _ => False) X.regs X.m

/-- **After `k` coefficients' passes**: the running total and `frobenius` (`ring_weight`'s loop from
`(ZERO, r.to_vec())`). -/
def passes (k : Nat) : E × List E := (X.w.coefficients.take k).foldl (Model.ringWeightPass X.x) (0, X.w.point)

/-- **Coefficient `k`'s inner loop after `i` coordinates**: the product and the `i` values squared. -/
def innerAt (k i : Nat) : E × List E :=
  Model.ringWeightInner (X.w.coefficients.getD k 0) ((X.passes k).2.take i) (X.x.take i)

/-- The product at `(k, i)`. -/
def prodAt (k i : Nat) : E := (X.innerAt k i).1

/-- `frobenius` at `(k, i)`: the first `i` values squared once more. -/
def frobAt (k i : Nat) : List E := (X.innerAt k i).2 ++ (X.passes k).2.drop i

/-- The value `frobenius[i]` the iteration `(k, i)` reads. -/
def valAt (k i : Nat) : E := (X.passes k).2.getD i 0

/-- The challenge `r_prime[i]`. -/
def chAt (i : Nat) : E := X.x.getD i 0

/-- The iteration's factor `ONE + value + challenge`. -/
def sAt (k i : Nat) : E := 1 + X.valAt k i + X.chAt i

end Ctx

/-! ## The inlined carry-less products -/

/-- The low limb. -/
abbrev e0 (e : E) : Word := (Model.limbs e).1

/-- The high limb. -/
abbrev e1 (e : E) : Word := (Model.limbs e).2

/-- **A product of classes**: the bits of `a` in class `i` times those of `b` in class `j`, as integers
(`Model.clmulLow`'s terms). -/
def pm (a : Word) (i : Nat) (b : Word) (j : Nat) : Word := (a &&& Model.classMask i) * (b &&& Model.classMask j)

/-- **Part of class sum `k`**: the products of `a`'s classes `js` with `b`'s matching classes, `(k - j) mod 4`. -/
def zq (a b : Word) (k : Nat) (js : List Nat) : Word :=
  js.foldl (fun acc j => acc ^^^ pm a j b ((k + 4 - j) % 4)) 0

/-- **Class sum `k`** before its mask (`Model.clmulLow`'s `z_k`). -/
def zc (a b : Word) (k : Nat) : Word := zq a b k [0, 1, 2, 3]

/-- The reversal network's first two stages after the byte swap (`reverse_net`'s inner part). -/
def net2 (v : Word) : Word := swapBits 2 0x3333333333333333#64 (swapBits 4 0x0f0f0f0f0f0f0f0f#64 (bswap v))

/-! ## The frame -/

/-- **The frame** after the prologue: `sp`, the thirteen saved registers; the memory outside the entry's write set
kept, the static data, the code. -/
def Fr (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = X.sp ∧
    M.getMem (X.at_ 0x178) = X.regs .x1 ∧ M.getMem (X.at_ 0x170) = X.regs .x8 ∧
    M.getMem (X.at_ 0x168) = X.regs .x9 ∧ M.getMem (X.at_ 0x160) = X.regs .x18 ∧
    M.getMem (X.at_ 0x158) = X.regs .x19 ∧ M.getMem (X.at_ 0x150) = X.regs .x20 ∧
    M.getMem (X.at_ 0x148) = X.regs .x21 ∧ M.getMem (X.at_ 0x140) = X.regs .x22 ∧
    M.getMem (X.at_ 0x138) = X.regs .x23 ∧ M.getMem (X.at_ 0x130) = X.regs .x24 ∧
    M.getMem (X.at_ 0x128) = X.regs .x25 ∧ M.getMem (X.at_ 0x120) = X.regs .x26 ∧
    M.getMem (X.at_ 0x118) = X.regs .x27 ∧
    FrameW X.Wr X.m M ∧ X.env.Static M ∧ M.code = X.m.code

/-- **The ghost allocator** with the function's blocks `own` (fresh) and the caller's in use, the top at most
`τ + δ`. -/
def Hp (X : Ctx) (M : MachineState) (own : List Hole) (δ : Nat) : Prop :=
  ∃ h lv, AllocAt X.env.alloc M h lv ∧ lv.Perm (own ++ X.live) ∧ (∀ b ∈ own, b ∉ X.live) ∧
    h.list.hi ≤ X.τ + δ

/-- **The copy `buf`** (labels 36 to 49): its pointer in `0x8`, owning `bB`, the allocator's static and its
`HoleList` in `0x20`, `0x10`, the size `16 n` in `0x18`; the ghost allocator owning `bB`, the top at most
`τ + ringEvalP w`. -/
def Bf (X : Ctx) (M : MachineState) (bB : List Hole) : Prop :=
  BufH (M.getMem (X.at_ 0x8)) (GenF.Layouts.E.byteSize * X.n) bB ∧
    (M.getMem (X.at_ 0x8)).toNat + GenF.Layouts.E.byteSize * X.n < 2 ^ 64 ∧
    M.getMem (X.at_ 0x10) = BitVec.ofNat 64 X.env.alloc.heap + 8#64 ∧
    M.getMem (X.at_ 0x18) = BitVec.ofNat 64 (GenF.Layouts.E.byteSize * X.n) ∧
    M.getMem (X.at_ 0x20) = BitVec.ofNat 64 X.env.alloc.heap ∧ Hp X M bB (ringEvalP X.w)

/-- **What every inner cut keeps** (labels 92 to 116, the coefficient `k`'s head; section 2 of the map): the lengths
agree, `0 < n`, `k < |co|`, `i < n`; `Bf`; `buf` holding `frobAt k i`; the cursors' starts `buf + 8`, `x + 8` in
`0x28`, `0x30`, the ends `co + 16 |co|`, `x + 8 + 16 n` in `0x38`, `0x60`; the total after `k` passes in `0x48`,
`0x40`; the coefficient cursor `co + 16 k` in `0x50`; the masks of the map's section 2. -/
def Ks (X : Ctx) (k i : Nat) (M : MachineState) : Prop :=
  X.x.length = X.n ∧ 0 < X.n ∧ k < X.nc ∧ i < X.n ∧
    (∃ bB, Bf X M bB) ∧ EListAtH M (M.getMem (X.at_ 0x8)) ((X.frobAt k i).map Model.limbs) ∧
    M.getMem (X.at_ 0x28) = M.getMem (X.at_ 0x8) + 8#64 ∧ M.getMem (X.at_ 0x30) = X.xp + 8#64 ∧
    M.getMem (X.at_ 0x38) = X.cp + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * X.nc) ∧
    M.getMem (X.at_ 0x60) = X.xp + BitVec.ofNat 64 (8 + GenF.Layouts.E.byteSize * X.n) ∧
    M.getMem (X.at_ 0x48) = e0 (X.passes k).1 ∧ M.getMem (X.at_ 0x40) = e1 (X.passes k).1 ∧
    M.getMem (X.at_ 0x50) = X.cp + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k) ∧
    M.getMem (X.at_ 0x58) = 0x55555555#64 ∧ M.getMem (X.at_ 0x68) = 0xffffffff#64 ∧
    M.getMem (X.at_ 0x70) = 0x0000ffff0000ffff#64 ∧ M.getMem (X.at_ 0x78) = 0x00ff00ff00ff00ff#64 ∧
    M.getMem (X.at_ 0xc0) = 0xff000000#64 ∧ M.getMem (X.at_ 0xc8) = 0x0f0f0f0f0f0f0f0f#64 ∧
    M.getMem (X.at_ 0xd0) = 0x1111111111111111#64 ∧ M.getMem (X.at_ 0xd8) = 0x4444444444444444#64 ∧
    M.getMem (X.at_ 0xe0) = 0x8888888888888888#64 ∧ M.getMem (X.at_ 0xe8) = 0xff00#64 ∧
    M.getMem (X.at_ 0xf0) = 0x2222222222222222#64

/-- **The masks held in registers** at I0, I5 and I6: `x6 = 0x0f0f…`, `x7 = 0xff0000`, `x25 = 0x8888…`,
`x26 = 0x4444…`, `x27 = 0x1111…`, `x31 = 0x3333…`. -/
def Mk (r : Reg → Word) : Prop :=
  r .x6 = 0x0f0f0f0f0f0f0f0f#64 ∧ r .x7 = 0xff0000#64 ∧ r .x25 = 0x8888888888888888#64 ∧
    r .x26 = 0x4444444444444444#64 ∧ r .x27 = 0x1111111111111111#64 ∧ r .x31 = 0x3333333333333333#64

/-- **Iteration `(k, i)`'s slots** from label 128: the cursors `x + 8 + 16 i`, `buf + 8 + 16 i` in `0xa8`, `0xb8`, the
value's limbs in `0xa0`, `0xb0`. -/
def Cur (X : Ctx) (k i : Nat) (M : MachineState) : Prop :=
  M.getMem (X.at_ 0xa8) = X.xp + BitVec.ofNat 64 (8 + GenF.Layouts.E.byteSize * i) ∧
    M.getMem (X.at_ 0xb8) = M.getMem (X.at_ 0x8) + BitVec.ofNat 64 (8 + GenF.Layouts.E.byteSize * i) ∧
    M.getMem (X.at_ 0xa0) = e0 (X.valAt k i) ∧ M.getMem (X.at_ 0xb0) = e1 (X.valAt k i)

/-! ## The cuts -/

/-- **C0, the entry** (label 0): the contract's `Pre`, the entry's registers and memory. -/
def C0At (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  r = X.regs ∧ M = X.m ∧ RingEvalPre X.env X.w X.x X.live X.τ X.regs X.m ∧
    (∃ h, AllocAt X.env.alloc X.m h X.live ∧ h.list.hi ≤ X.τ)

/-- **I0, the inner loop's head** (label 120) at `(k, i)`: `Ks`, the product in `x8`, `x9`, the cursors
`buf + 8 + 16 i`, `x + 8 + 16 i` in `x10`, `x11`, the masks `Mk`. -/
def I0At (X : Ctx) (k i : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Ks X k i M ∧ r .x8 = e0 (X.prodAt k i) ∧ r .x9 = e1 (X.prodAt k i) ∧
    r .x10 = M.getMem (X.at_ 0x8) + BitVec.ofNat 64 (8 + GenF.Layouts.E.byteSize * i) ∧
    r .x11 = X.xp + BitVec.ofNat 64 (8 + GenF.Layouts.E.byteSize * i) ∧ Mk r

/-- **I1** (label 251): the first product `p0 * s0`'s low classes: `z0`, `z1` in `x18`, `x20`, `z2` in `0x90`, `z3`
in two parts, `x22` (classes 0 to 2 of `p0`) and `x19` (class 3); the reversed operands in `x10`, `x13`; `s0` in
`0x88`, `c1` in `0x98`. -/
def I1At (X : Ctx) (k i : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  let p := X.prodAt k i
  let s := X.sAt k i
  Fr X r M ∧ Ks X k i M ∧ Cur X k i M ∧ r .x8 = e0 p ∧ r .x9 = e1 p ∧ r .x10 = (e0 p).reverse ∧
    r .x13 = (e0 s).reverse ∧ r .x18 = zc (e0 p) (e0 s) 0 ∧ r .x20 = zc (e0 p) (e0 s) 1 ∧
    r .x22 = zq (e0 p) (e0 s) 3 [0, 1, 2] ∧ r .x19 = zq (e0 p) (e0 s) 3 [3] ∧
    r .x24 = 0x5555555555555555#64 ∧ r .x31 = 0x3333333333333333#64 ∧
    M.getMem (X.at_ 0x88) = e0 s ∧ M.getMem (X.at_ 0x90) = zc (e0 p) (e0 s) 2 ∧
    M.getMem (X.at_ 0x98) = e1 (X.chAt i)

/-- **I2** (label 382): `clmulLow p0 s0` in `0x98`, the reversed operands' low product two stages into the reversal
network in `x10`; the second product `p1 * s1`'s operands' classes (`x16`, `x17`, `x5`, `x6`; `x7`, `x28`, `x29`,
`x30`) and the four products of its `z0` (`x31`, `x18`, `x19`, `x20`); `s1` in `x21`, `s0` in `0x88`. -/
def I2At (X : Ctx) (k i : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  let p := X.prodAt k i
  let s := X.sAt k i
  Fr X r M ∧ Ks X k i M ∧ Cur X k i M ∧ r .x8 = e0 p ∧ r .x9 = e1 p ∧
    r .x10 = net2 (Model.clmulLow (e0 p).reverse (e0 s).reverse) ∧
    r .x16 = e1 p &&& Model.classMask 0 ∧ r .x17 = e1 p &&& Model.classMask 1 ∧
    r .x5 = e1 p &&& Model.classMask 2 ∧ r .x6 = e1 p &&& Model.classMask 3 ∧
    r .x7 = e1 s &&& Model.classMask 0 ∧ r .x28 = e1 s &&& Model.classMask 1 ∧
    r .x29 = e1 s &&& Model.classMask 2 ∧ r .x30 = e1 s &&& Model.classMask 3 ∧
    r .x31 = zq (e1 p) (e1 s) 0 [0] ∧ r .x18 = zq (e1 p) (e1 s) 0 [1] ∧ r .x19 = zq (e1 p) (e1 s) 0 [2] ∧
    r .x20 = zq (e1 p) (e1 s) 0 [3] ∧ r .x21 = e1 s ∧
    r .x23 = 0x3333333333333333#64 ∧ r .x24 = 0x5555555555555555#64 ∧
    M.getMem (X.at_ 0x88) = e0 s ∧ M.getMem (X.at_ 0x98) = Model.clmulLow (e0 p) (e0 s)

/-- **I3** (label 498): the first product's reversed low product reversed back in `0x90`; the second product's
classes `z0`, `z1`, `z2` in `x31`, `x18`, `x24`, its `z3` in two parts (`x29`: classes 0, 1 of `p1`; `x19`: 2, 3), its
reversed operands in `x13`, `x14`; `s1` in `x21`. -/
def I3At (X : Ctx) (k i : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  let p := X.prodAt k i
  let s := X.sAt k i
  Fr X r M ∧ Ks X k i M ∧ Cur X k i M ∧ r .x8 = e0 p ∧ r .x9 = e1 p ∧ r .x13 = (e1 p).reverse ∧
    r .x14 = (e1 s).reverse ∧ r .x31 = zc (e1 p) (e1 s) 0 ∧ r .x18 = zc (e1 p) (e1 s) 1 ∧
    r .x24 = zc (e1 p) (e1 s) 2 ∧ r .x29 = zq (e1 p) (e1 s) 3 [0, 1] ∧ r .x19 = zq (e1 p) (e1 s) 3 [2, 3] ∧
    r .x21 = e1 s ∧ r .x20 = 0x5555555555555555#64 ∧ r .x23 = 0x3333333333333333#64 ∧
    M.getMem (X.at_ 0x88) = e0 s ∧ M.getMem (X.at_ 0x90) = (Model.clmulLow (e0 p).reverse (e0 s).reverse).reverse ∧
    M.getMem (X.at_ 0x98) = Model.clmulLow (e0 p) (e0 s)

/-- **I4** (label 645): `clmulLow p1 s1` in `0x88` and its `z3`'s masked class in `0x80`, the reversed operands' low
product two stages into the network in `x18`; the third product's operands `ps = p0 ^ p1`, `ss = s0 ^ s1` (`x19`,
`x29`), classes of them (`x16`, `x22`; `x14`, `x17`), its `z0`, `z1` (`x21`, `x9`), `z2` in three parts (`x10`:
classes 0, 1 of `ps`; `x1`: 2; `x6`: 3) and `z3`'s first two products (`x27`, `x5`). -/
def I4At (X : Ctx) (k i : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  let p := X.prodAt k i
  let s := X.sAt k i
  let ps := e0 p ^^^ e1 p
  let ss := e0 s ^^^ e1 s
  Fr X r M ∧ Ks X k i M ∧ Cur X k i M ∧ r .x19 = ps ∧ r .x29 = ss ∧
    r .x16 = ps &&& Model.classMask 2 ∧ r .x22 = ps &&& Model.classMask 3 ∧
    r .x14 = ss &&& Model.classMask 0 ∧ r .x17 = ss &&& Model.classMask 1 ∧
    r .x21 = zc ps ss 0 ∧ r .x9 = zc ps ss 1 ∧ r .x10 = zq ps ss 2 [0, 1] ∧ r .x1 = zq ps ss 2 [2] ∧
    r .x6 = zq ps ss 2 [3] ∧ r .x27 = zq ps ss 3 [0] ∧ r .x5 = zq ps ss 3 [1] ∧
    r .x18 = net2 (Model.clmulLow (e1 p).reverse (e1 s).reverse) ∧
    r .x20 = 0x5555555555555555#64 ∧ r .x23 = 0x3333333333333333#64 ∧
    M.getMem (X.at_ 0x80) = zc (e1 p) (e1 s) 3 &&& Model.classMask 3 ∧
    M.getMem (X.at_ 0x88) = Model.clmulLow (e1 p) (e1 s) ∧
    M.getMem (X.at_ 0x90) = (Model.clmulLow (e0 p).reverse (e0 s).reverse).reverse ∧
    M.getMem (X.at_ 0x98) = Model.clmulLow (e0 p) (e0 s)

/-- **I5** (label 794): the third product's four class sums (`x21`, `x9`, `x8`, `x22`) and its reversed operands'
(`x15`, `x16`, `x13`, `x11`); the first product's high word in `x29`; the second's reversed low product two stages
into the network in `x18`; the masks `Mk` and `x20 = 0x5555…`, `x23 = 0xffffffff`, `x24 = 0x2222…`,
`x28 = 0x00ff…`, `x30 = 0xff000000`. -/
def I5At (X : Ctx) (k i : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  let p := X.prodAt k i
  let s := X.sAt k i
  let ps := e0 p ^^^ e1 p
  let ss := e0 s ^^^ e1 s
  Fr X r M ∧ Ks X k i M ∧ Cur X k i M ∧ r .x21 = zc ps ss 0 ∧ r .x9 = zc ps ss 1 ∧ r .x8 = zc ps ss 2 ∧
    r .x22 = zc ps ss 3 ∧ r .x15 = zc ps.reverse ss.reverse 0 ∧ r .x16 = zc ps.reverse ss.reverse 1 ∧
    r .x13 = zc ps.reverse ss.reverse 2 ∧ r .x11 = zc ps.reverse ss.reverse 3 ∧
    r .x29 = Rv64mc.Spec.Field.hi128 (Model.clmul (e0 p) (e0 s)) ∧
    r .x18 = net2 (Model.clmulLow (e1 p).reverse (e1 s).reverse) ∧
    Mk r ∧ r .x20 = 0x5555555555555555#64 ∧ r .x23 = 0xffffffff#64 ∧ r .x24 = 0x2222222222222222#64 ∧
    r .x28 = 0x00ff00ff00ff00ff#64 ∧ r .x30 = 0xff000000#64 ∧
    M.getMem (X.at_ 0x80) = zc (e1 p) (e1 s) 3 &&& Model.classMask 3 ∧
    M.getMem (X.at_ 0x88) = Model.clmulLow (e1 p) (e1 s) ∧ M.getMem (X.at_ 0x98) = Model.clmulLow (e0 p) (e0 s)

/-- **I6** (label 895): the new product `p * s` (`prodAt k (i + 1)`) in `x8`, `x9`; the value's low limb in `x13`
and its high half in `x12`; the inner loop's end `x + 8 + 16 n` in `x22`; the masks `Mk` and `x20 = 0x5555…`,
`x23 = 0xffffffff`, `x28 = 0x00ff…`, `x29 = 0x0000ffff…`. -/
def I6At (X : Ctx) (k i : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Ks X k i M ∧ Cur X k i M ∧ r .x8 = e0 (X.prodAt k (i + 1)) ∧ r .x9 = e1 (X.prodAt k (i + 1)) ∧
    r .x13 = e0 (X.valAt k i) ∧ r .x12 = e0 (X.valAt k i) >>> 32 ∧
    r .x22 = X.xp + BitVec.ofNat 64 (8 + GenF.Layouts.E.byteSize * X.n) ∧ Mk r ∧
    r .x20 = 0x5555555555555555#64 ∧ r .x23 = 0xffffffff#64 ∧ r .x28 = 0x00ff00ff00ff00ff#64 ∧
    r .x29 = 0x0000ffff0000ffff#64

/-- **X, the free** (label 1007): the lengths agree, `0 < n`; `Bf`; the total after every coefficient's pass in
`x8`, `x19`. -/
def XAt (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ X.x.length = X.n ∧ 0 < X.n ∧ (∃ bB, Bf X M bB) ∧ r .x8 = e0 (X.passes X.nc).1 ∧
    r .x19 = e1 (X.passes X.nc).1

/-- **EL, the empty point's loop head** (label 1023) after `k < |co|` coefficients: `n = |x| = 0`; the total after
`k` passes in `x8`, `x19`, the cursor `co + 16 k` in `x18`, the end `co + 16 |co|` in `x10`; the entry's allocator. -/
def ELAt (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ X.n = 0 ∧ X.x = [] ∧ k < X.nc ∧ (∃ h, AllocAt X.env.alloc M h X.live ∧ h.list.hi ≤ X.τ) ∧
    r .x8 = e0 (X.passes k).1 ∧ r .x19 = e1 (X.passes k).1 ∧
    r .x18 = X.cp + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k) ∧
    r .x10 = X.cp + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * X.nc)

/-- **R, the return's join** (label 1030): the lengths agree; the total after every pass in `x8`, `x19`; the ghost
allocator with the entry's blocks in use. -/
def RAt (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ X.x.length = X.n ∧ (∃ h, AllocAt X.env.alloc M h X.live) ∧ r .x8 = e0 (X.passes X.nc).1 ∧
    r .x19 = e1 (X.passes X.nc).1

end Rv64mc.ProofF.Whir.RingWeight
```

### `Rv64mcFaithful/ProofF/Whir/RingWeight/Parts.lean`

```lean
/-
  Rv64mcFaithful.ProofF.Whir.RingWeight.Parts

  **`RingWeight::evaluate`'s parts as statements** (VSO's discipline, `Whir/StackedOpening/Parts.lean`: each part a
  `def …Goal : Prop`, proved later as a theorem of that type). Each goal runs from one cut predicate of `Cuts.lean` to
  the next, in continuation form: from the cut's state at its pc, given a continuation from each cut it may reach, the
  run is total. The executor's pc is twice the listing's label.

  | goal | from (label) | to (labels) |
  | --- | --- | --- |
  | `P0Goal` | C0 (0) | I0 at `(0, 0)` (120), X (1007), EL at `0` (1023), R (1030); the stops at 1054, 1056 |
  | `P1Goal` | I0 (120) | I1 (251) |
  | `P2Goal` | I1 (251) | I2 (382) |
  | `P3Goal` | I2 (382) | I3 (498) |
  | `P4Goal` | I3 (498) | I4 (645) |
  | `P5Goal` | I4 (645) | I5 (794) |
  | `P6Goal` | I5 (794) | I6 (895) |
  | `P7Goal` | I6 (895) | I0 at `(k, i + 1)` or `(k + 1, 0)` (120, through 999 to 1006 and 113 to 119), X (1007) |
  | `PXGoal` | X (1007) | R (1030) |
  | `PLGoal` | EL (1023) | EL at `k + 1` (1023), R (1030) |
  | `PRGoal` | R (1030) | the return |

  ## Main definitions

  * `Fx`, `AtV`, `Stops`, `Rets`, `Entry`, `Hyp`, `P0Goal` to `P7Goal`, `PXGoal`, `PLGoal`, `PRGoal`
-/

import Rv64mcFaithful.ProofF.Whir.RingWeight.Cuts
import Rv64mcFaithful.ProofF.Shared.Contracts.Mem
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitDefs
import Rv64mcFaithful.ProofF.Alloc.DeallocateDefs
import Rv64mc.GenF.Tmpl.Verifier.RingSwitch.RingWeight.Evaluate

namespace Rv64mc.ProofF.Whir.RingWeight

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Whir
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.GenF.Verifier.RingSwitch.RingWeight.Evaluate (Link tmpl)

/-- **The program and its callees**: the function's template at `i`, its links, the image's allocator, every callee's
contract (the map's section 7): `memcpy` and `deallocate` at the one need `n`, `allocate_first_fit` and
`assert_failed` at need `0` (`AffSpecT` by its definition, `AbortsH` as the image's abort theorems give it), `halt`;
and room for the frame (`0x180` bytes) and the deepest callee. -/
structure Fx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (n : Nat) (top : Word) (m : MachineState) :
    Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hae : env.alloc = AllocEnv.image
  /-- The link's `ALLOCATOR` is the image's allocator static (the inlined allocation's and free's `used` updates). -/
  hDA : L.d_ALLOCATOR.addr = 0xa0002008#64
  hA : AffSpecT env p L.allocateFirstFit.idx
  hM : MemcpyGH env p L.memcpy.idx n
  hD : DeallocSpecTC env p L.deallocate.idx n
  hAF : AbortsH env p L.assertFailedUsizeUsize.idx 0
  hH : HaltH env p L.halt.idx
  room : env.stackLimit.toNat + 0x180 + n ≤ top.toNat
  al : top.toNat % 16 = 0
  win : WindowsH env top m

/-- The run from the frame `⟨i, pc, ret, top⟩` is total. -/
abbrev AtV (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame)
    (pc : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, r, M⟩

/-- **The stop continuation** `RingEvalC` gives, its exact stop: `a0 = 2`, without `Room` at `ringEvalP` (the
allocation's halt, 1056) or where the Model fails (the lengths' `assert_eq!`, 1054). -/
def Stops (X : Ctx) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) : Prop :=
  ∀ fr st r' m', r' .x10 = 2 ∧ (¬ Room X.env.alloc X.τ (ringEvalP X.w) ∨ X.w.evaluate X.x = none) →
    rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩

/-- **The return continuation** `RingEvalC` gives: the value's limbs in `a0`, `a1`, with the blocks in use the
entry's, under `HeapPost` at no drift, the frame `HeapW` with no `Out`. -/
def Rets (X : Ctx) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame) : Prop :=
  ∀ r' m', HoldsTH.post X.env
      (fun _ _ r' m' => HeapPost X.env.alloc X.live [] X.τ 0
        (fun live' => live' = X.live ∧
          ∃ v, X.w.evaluate X.x = some v ∧ r' .x10 = (Model.limbs v).1 ∧ r' .x11 = (Model.limbs v).2) m')
      (HeapW X.env X.live [] (fun _ _ _ => False)) ret top X.regs X.m r' m' →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩

/-- The entry's facts, as `RingEvalC` gives them (`HoldsTH.pre`, own `[]`). -/
def Entry (X : Ctx) (need : Nat) (ret top : Word) : Prop :=
  HoldsTH.pre X.env need (fun regs m => (([] : List Hole) = [] ∧
    RingEvalPre X.env X.w X.x X.live X.τ regs m) ∧ HeapPre X.env.alloc X.live [] X.τ m) ret top X.regs X.m

variable (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (n need : Nat)

/-- What every goal assumes of the call: the context's environment, the program, the entry, the stop. -/
def Hyp (X : Ctx) (Q : State rvIsa → Prop) (ret top : Word) : Prop :=
  X.env = env ∧ Fx env p i L n top X.m ∧ Entry X need ret top ∧ Stops X p Q

/-- **P0** (labels 0 to 119, 1018 to 1022, 1047 to 1056): the header's reads, the lengths' check, `buf` allocated
and the point copied, the masks, coefficient 0's head; the empty point's set-up; the stops. -/
def P0Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest, Hyp env p i L n need X Q ret top →
    (∀ r M, I0At X 0 0 r M → AtV p i Q ret top rest 240 r M) →
    (∀ r M, XAt X r M → AtV p i Q ret top rest 2014 r M) →
    (∀ r M, ELAt X 0 r M → AtV p i Q ret top rest 2046 r M) →
    (∀ r M, RAt X r M → AtV p i Q ret top rest 2060 r M) →
    ∀ r M, C0At X r M → AtV p i Q ret top rest 0 r M

/-- **P1** (120 to 250): the iteration's operands, `s = 1 + value + challenge`, the first product's low classes. -/
def P1Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest k j, Hyp env p i L n need X Q ret top →
    (∀ r M, I1At X k j r M → AtV p i Q ret top rest 502 r M) →
    ∀ r M, I0At X k j r M → AtV p i Q ret top rest 240 r M

/-- **P2** (251 to 381): the first product's low half, its reversed operands' low product, the second's `z0`. -/
def P2Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest k j, Hyp env p i L n need X Q ret top →
    (∀ r M, I2At X k j r M → AtV p i Q ret top rest 764 r M) →
    ∀ r M, I1At X k j r M → AtV p i Q ret top rest 502 r M

/-- **P3** (382 to 497): the first product's high half reversed back, the second product's classes. -/
def P3Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest k j, Hyp env p i L n need X Q ret top →
    (∀ r M, I3At X k j r M → AtV p i Q ret top rest 996 r M) →
    ∀ r M, I2At X k j r M → AtV p i Q ret top rest 764 r M

/-- **P4** (498 to 644): the second product's low half and reversed low product, the third product's classes. -/
def P4Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest k j, Hyp env p i L n need X Q ret top →
    (∀ r M, I4At X k j r M → AtV p i Q ret top rest 1290 r M) →
    ∀ r M, I3At X k j r M → AtV p i Q ret top rest 996 r M

/-- **P5** (645 to 793): the third product's class sums and its reversed operands'. -/
def P5Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest k j, Hyp env p i L n need X Q ret top →
    (∀ r M, I5At X k j r M → AtV p i Q ret top rest 1588 r M) →
    ∀ r M, I4At X k j r M → AtV p i Q ret top rest 1290 r M

/-- **P6** (794 to 894): the three products' halves combined (Karatsuba) and reduced: the new product. -/
def P6Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest k j, Hyp env p i L n need X Q ret top →
    (∀ r M, I6At X k j r M → AtV p i Q ret top rest 1790 r M) →
    ∀ r M, I5At X k j r M → AtV p i Q ret top rest 1588 r M

/-- **P7** (895 to 998, 999 to 1006, 113 to 119): the value squared and stored, to the next coordinate; after the
last, the total updated, to the next coefficient's head or, after the last, to X. -/
def P7Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest k j, Hyp env p i L n need X Q ret top →
    (∀ r M, I0At X k (j + 1) r M → AtV p i Q ret top rest 240 r M) →
    (∀ r M, I0At X (k + 1) 0 r M → AtV p i Q ret top rest 240 r M) →
    (∀ r M, XAt X r M → AtV p i Q ret top rest 2014 r M) →
    ∀ r M, I6At X k j r M → AtV p i Q ret top rest 1790 r M

/-- **PX** (1007 to 1017): `buf` freed, the allocator's `used` lowered. -/
def PXGoal : Prop :=
  ∀ (X : Ctx) Q ret top rest, Hyp env p i L n need X Q ret top →
    (∀ r M, RAt X r M → AtV p i Q ret top rest 2060 r M) →
    ∀ r M, XAt X r M → AtV p i Q ret top rest 2014 r M

/-- **PL** (1023 to 1029): the empty point's pass, each coefficient added to the total. -/
def PLGoal : Prop :=
  ∀ (X : Ctx) Q ret top rest k, Hyp env p i L n need X Q ret top →
    (∀ r M, ELAt X (k + 1) r M → AtV p i Q ret top rest 2046 r M) →
    (∀ r M, RAt X r M → AtV p i Q ret top rest 2060 r M) →
    ∀ r M, ELAt X k r M → AtV p i Q ret top rest 2046 r M

/-- **PR** (1030 to 1046): the value moved to `a0`, `a1`, the saves restored, the return. -/
def PRGoal : Prop :=
  ∀ (X : Ctx) Q ret top rest, Hyp env p i L n need X Q ret top → Rets X p Q ret top rest →
    ∀ r M, RAt X r M → AtV p i Q ret top rest 2060 r M

end Rv64mc.ProofF.Whir.RingWeight
```

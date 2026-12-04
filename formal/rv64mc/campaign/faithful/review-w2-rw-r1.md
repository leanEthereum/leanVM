# W2 RingWeight (`RingWeight::evaluate`) review, round 1: the contract draft `RingEvalC`, the cuts, the part goals

Worktree `formal/rv64mc-faithful-ww2`, uncommitted files. I read:
- `RingWeight/Contract.lean`, `Cuts.lean`, `Parts.lean`, the map, the defence;
- the Rust (`crates/verifier/src/ring_switch.rs` 56 to 81) and the Model (`Rv64mc/Model/RingSwitch.lean` 69 to 128: `ringWeightInner`, `ringWeightPass`, `ringWeightRust`, `RingWeightRust.evaluate`);
- the frozen callers' side: `ringEvalP`, `stackWeightP`, `closure1P`, `Closure1Pre`, `Closure1C`, `PlacedFits`, `StackClaimsSliceH` (`Whir/Callees.lean` 160 to 229), `Closure1/Parts.lean:47` (`Fx.hRW`), and `StackWeightAtH`, `RingWeightOwnsH`, `KeptH` (`Shared/Repr/Multilinear.lean`);
- `ScopedXTH`, `ContractXTH`, `HeapW` (`CoreH/Contract.lean`), `HeapPre`, `HeapPost`, `PostRel`, `Room`, `GhostOk`, `AllocAt` (`Heap/Frame.lean`), `Canon`, `AllocAt.perm`;
- the callees' posts: `AffPre`/`AffPost`/`AffW`/`AffSpecT`, `alloc_site`, `dealloc_site`, `deallocPreC_of_allocAt`, `MemcpyGH`, `AbortsH` (the image theorems hold at every need, `Runtime/Panics.lean`);
- `Model.clmul`, `Model.clmulLow`, `classMask`, `bswap`, `swapBits`, `reverse_net`;
- the listing `scratchpad/rw/rw.lst`;
- the twins (`ringweight.py`, `ringweight_cuts.py`, `fuzz_rw.py`, `llff.py`'s split rule, `fuzz_vso.fill_holes`, `capture.py`'s `tau` and peak check) and the logs.

My own check: a live-in pass over the listing (`scratchpad/rwlive.py`): for each straight-line part P1 to P7 and PX, PL, the registers and frame slots read before written, against what the entry cut names. Every one is named (details under "Sweeps").

## Tautology probe

```
$ timeout 2200 campaign/scripts/goal-taut-probe.sh Rv64mcFaithful/ProofF/Whir/RingWeight/Parts.lean
ok Rv64mc.ProofF.Whir.RingWeight.P0Goal
ok Rv64mc.ProofF.Whir.RingWeight.P1Goal
ok Rv64mc.ProofF.Whir.RingWeight.P2Goal
ok Rv64mc.ProofF.Whir.RingWeight.P3Goal
ok Rv64mc.ProofF.Whir.RingWeight.P4Goal
ok Rv64mc.ProofF.Whir.RingWeight.P5Goal
ok Rv64mc.ProofF.Whir.RingWeight.P6Goal
ok Rv64mc.ProofF.Whir.RingWeight.P7Goal
ok Rv64mc.ProofF.Whir.RingWeight.PXGoal
ok Rv64mc.ProofF.Whir.RingWeight.PLGoal
ok Rv64mc.ProofF.Whir.RingWeight.PRGoal
goals: 11, ok: 11, tautologies: 0, inconclusive: 0
rc=0
```

The loop goals have B-1's fixed shape: `P7Goal` takes continuations at `(k, j + 1)`, `(k + 1, 0)` and X with `k j` bound outside, `PLGoal` at `k + 1` with `k` bound outside. The assembly goes by induction on `(nc - k, n - i)` lexicographically; the continuations at `i + 1 = n` and `k + 1 = nc` hold vacuously because `Ks` states `i < n` and `k < nc`, and `ELAt` states `k < nc`.

## Verdict

**Freeze the statements: `Contract.lean` (`RingEvalPre`, `RingEvalC`), `Cuts.lean` and `Parts.lean`.** One condition is on the twin (M-1). It changes no statement. The low findings are drift and twin hygiene.

No finding blocks. I found no false or unprovable cut, no callee-produced conjunct beyond its frozen post, no unsatisfiable side condition, no dropped slot and no underivable stop inequality. `RingEvalC` keeps all five points of Closure 1's D6 recheck list (below), so Closure 1's cuts and `B2Goal` stay closed.

## The contract `RingEvalC`

**Post: exact, and two-sided with Fail.**
- On return, `∃ v, w.evaluate x = some v ∧ a0, a1 = limbs v`. The value is pinned to the Model.
- Fail is `w.evaluate x = none`. So when the Model is `some`, the only stop allowed is `¬ Room τ (ringEvalP w)`. When the Model is `none`, the post is unsatisfiable, so the run must stop.
- The Model is the Rust step by step:
  - `assert_eq!` gives `ringWeightRust`'s `if`;
  - the loop from `(ZERO, r.to_vec())` gives `foldl ringWeightPass (0, r)`;
  - the inner `zip` gives `ringWeightInner`, `product * (1 + value + challenge)` then `squareE value`;
  - `total += product`.
- Out is `False`, which is right:
  - there is no `sret`;
  - the allocator's result slot `0x100` and `assert_failed`'s arguments `0xf8`, `0x100` are in the function's own frame;
  - every other write is in the allocator's static or in `buf`, both in `HeapW`.

**Peak.** `ringEvalP w = allocP (16 |w.point|)` is exactly the term `stackWeightP` charges for `.ring w` and `.placedRing pl w` (`Callees.lean:185-193`). It is also sufficient:
- the code's one allocation is `allocate_first_fit(.., size = a2 << 4)` at 33;
- it is reached only after 21 (`point.len = a2`) and 23 (`a2 ≠ 0`), so the size is `16 |w.point|` and `alignSize` of it is `allocP` of it;
- `alloc_site` gives `hi ≤ τ + alignSize (16 n)`;
- at `n = 0` nothing is allocated and `allocP 0 = 0`.

**Fail is exactly `w.evaluate x = none`.** The Model is `none` iff `|w.point| ≠ |x|`. That is the branch at 21, since both lengths are `< 2^64` (`RingWeightOwnsH`'s `EVecAtH`, `ESliceH`). It leads to 1047 to 1054, `AbortsH`.

**Pre: satisfiable at both Closure 1 sites (defence section 0.3), conjunct by conjunct.**
- Alignment:
  - `Ring.f0 = 8` and `PlacedRing.f1 = 0` (`GenF/Layouts.lean:631-641`);
  - the claims' pointer is 8-aligned, and `StackClaim.byteSize = 80`.
- `ReadOk` 48:
  - `[claim + 8, claim + 56)` and `[claim, claim + 48)` lie inside the claims' `ReadOk` of `80 |cs|`;
  - `ReadOk`'s stack disjunct `sp ≤ a` only gets easier at the callee's lower `sp`.
- `RingWeightOwnsH` with its blocks live and in the heap:
  - `StackWeightAtH`'s `.ring` and `.placedRing` arms are literally `RingWeightOwnsH` at those offsets;
  - membership in the call's `lv ~ bW ++ X.live` follows from membership in `X.live`.
- `ESliceH` of `pt.take variables`:
  - `PlacedFits` gives `variables ≤ |pt|`, so `a2 = BitVec.ofNat (pt.take variables).length`;
  - the prefix's `EListAtH` and window follow from the whole slice's.
- `KeptH` of the prefix. `KeptH env live [] sp a n` is `∀ x ∈ [a, a + n), ¬ MayWriteH .. live [] sp ..`. It is monotone in three ways at once:
  - fewer bytes;
  - a lower `sp`, because the stack disjunct `[stackLimit, sp)` shrinks;
  - a larger `live`, because the free-heap disjunct shrinks.

  So closure 1's `KeptH env X.live [] sp_c1 xp (16 |pt|)` gives the callee's `KeptH env lv [] sp_call xp (16 |pt.take v|)` directly. The defence's argument about the weights' buffer is true but not needed.

**What the Pre buys the proof.**
- The header is read at 16 to 19, after the saves at 1 to 15. `ReadOk` puts it outside `[stackLimit, sp_entry)`, so the saves cannot clobber it.
- The point's and the coefficients' buffers are in `live` and in the heap, so they lie outside `HeapW`. They survive the allocation and the stores into `buf`.
- `x` is `KeptH`, so `buf` (free at entry) cannot overlap it. The twin's `hole` kind and `rw-pre-kept` show that this conjunct is load-bearing.
- `AffPre`'s `16 n + 8 ≤ 2^63` follows from the point's block lying in the heap (or from `x`'s window).

**Closure 1's D6 recheck list** (`review-w2-c1-r1.md`, "Points judged, 1"). All five hold:
1. Scoped at drift 0 with `live' = live`: `ScopedXTH` fixes `D = 0` and `live' = live`.
2. The peak is `ringEvalP w`, independent of the point.
3. Fail is `w.evaluate x = none`, instantiated by the caller at `x := pt` (72) and `x := pt.take variables` (86).
4. Out is `False`.
5. Pre is derivable from `Kp`, `Entry` and `PlacedFits`, as above. There is no new conjunct, in particular no `KeptH` of the header, which the function never rereads after 19.

## Findings

### M-1 (medium, twin evidence). The reason given for weakening `rw-p-low` is false, and the stop's `Room` boundary is never exercised

Defence section 0.4 (the `rw-p-low` row and the paragraph after the table); `ringweight.py:8-9`; `fuzz_rw.py:148-152`.

The defence says a peak one coordinate (16 bytes) short is "indistinguishable at the stop" because of `Room`'s `minSize` margin. It is distinguishable:
- `llff.split_hole` (`llff.py:15`) and the Lean allocator take a hole only on an exact fit or a back remainder of at least `MIN = 16`.
- With every hole filled and a top gap of `s + 8` (`s = 16 n`, `τ = hi = TOP - gap`, capture's `tau`), the allocation fails.
- The true contract's stop `¬ Room τ s` (`gap < s + 16`) holds, as it must.
- The mutated peak `s - 16` gives `Room τ (s - 16)` (`gap ≥ s`), so the mutated contract is refuted.

The mutation went uncaught only because of the generator:
- `p_noroom` clamps `gap ≤ 16 n - 16 < s`, so gaps in `[s, s + 16)` are never offered.
- No kind forces the copy to land at the top, so capture's peak check (`capture.py:796`, `f.peak > f.tau + P`) never binds either. That is also why `rw-hp-low` needs `--bound`.

**Failure scenario.** An error at the `Room` boundary goes unseen:
- a contract whose peak omits `alignSize`'s rounding;
- or a part proof that maps the 1056 stop to `¬ Room τ (16 n - 16)`.

Every `noroom` case has `gap < s`, which satisfies both. The only control on the peak catches 2 of 24 cases, at a gap tailored to it.

**Fix (twin only).** In `p_noroom` (or a new `tight` kind), offer the gaps `s`, `s + 8` and `s + 16`. They give, in turn:
- an exact fit (returns, the copy at the top, the peak check binds);
- a remainder of 8 (the 1056 stop, inside `Room`'s margin);
- a split at the top (returns, peak `= s`).

Then restore the one-coordinate `rw-p-low` and expect it caught. Correct the defence's sentence.

### L-1 (low, drift). The cited logs are stale or missing

- `run_rw_mutations.log` still has `rw-p-low rc=0 summary: 12 cases, 0 failures`, which is the one-coordinate run. The defence reports the two-coordinate run (`run_rw_mut_rw-p-low.log`: 24 cases, 2 failures).
- The same file lists `rw-hp-low ... 0 failures` without the `--bound` rerun (`run_rw_mut_rw-hp-low-bound.log`, 12 of 12).
- The defence cites `run_rw_mut_rw-pre-len.log` for the dropped mutation. The file does not exist; only the summary line remains.

Regenerate the summary from the per-mutation logs, or annotate the superseded lines.

### L-2 (low, drift). Labels and docstrings

- Defence section 5 (`ELAt`) puts the `co ≠ []` branch at 1022. The branch is 1020 (`x9 == 0 → 1030`); 1021 and 1022 compute the end `co + 16 |co|`.
- `Fx`'s docstring (`Parts.lean:42`) says "every callee's contract ... at the one need `n`". `hA` (`AffSpecT`, need 0 by its definition) and `hAF` (`AbortsH .. 0`) are not at `n`. The statement is right (the image's abort theorems hold at every need); the doc is not.

### L-3 (low, twin hygiene)

- `ringweight.py:61`: `n > 1 << 12` is refused under the label `'ESliceH'`. The Lean Pre accepts such an `n`. A refused case binds nothing, so this is a coverage cap rather than an unsoundness. Give it its own label (`'n too large to check'`) so that it cannot hide a real `ESliceH` refusal.
- `ringweight_cuts.py`, `hp`: the function's own blocks are compared with `own`, but nothing checks that the entry's blocks are all still in use at the cut. The Lean `Hp` states `lv ~ own ++ X.live`. Add the check; the twin's header claims it ("the entry's blocks in use, unchanged").
- The only Pre control is `rw-pre-kept`. A second one would show the weight-blocks conjunct is load-bearing: drop "every block of `bs` in `live`", with a kind that puts the point's buffer in the free hole the copy lands in. Then `memcpy`'s source and destination overlap and the value differs. This is optional.

### Info. Peak slack at `n = 0`

At `n = 0`, `ringEvalP w = 0`, yet `¬ Room τ 0` (`τ + 16 > top`) still allows a stop where the code never stops. This is sound slack, the same W1 convention every allocating contract uses. It is not a finding against this draft.

## The two mutation changes

- **`rw-pre-len` dropped: correct.** Making Pre read one coordinate more strengthens the Pre and so weakens the contract. A weaker true contract cannot be refuted by any run, so it is not a negative control.
- **`rw-p-low` changed to two coordinates: acceptable as a control, wrong as justified.** See M-1. The two-coordinate version is a valid control. The one-coordinate version is refutable, and should come back once the generator offers gaps in `[s, s + 16)`.

## Sweeps I redid

**Callee-produced conjuncts.** Each follows from the frozen post:

| conjunct | callee | from |
| --- | --- | --- |
| `Bf`: `0x8 = buf`, `BufH buf (16 n) [b]`, `buf + 16 n < 2^64` | `allocate_first_fit` (33), copied `0x100` → `x22` (39) → `0x8` (49) | `alloc_site`: `p = mem[0x100]`, block `⟨p, alignSize (16 n)⟩` fresh (`∉ lv`), `p + alignSize ≤ top` |
| `Hp`: `AllocAt` with `own ++ X.live`, `hi ≤ τ + ringEvalP w` | the same, with the inlined `used +=` (37 to 42) | `alloc_site`'s `AllocAt (m1.setMem a v) g' (b :: lv)` and `g'.list.hi ≤ τ + alignSize (x13)`; `x13 = 16 n` |
| `Ks`: `buf` holds `pt` at `(0, 0)` | `memcpy(buf, pt.ptr, 16 n)` (47) | `MemcpyGH`'s byte equality. The source is the point's live block. Its frame (its stack and `[buf, buf + 16 n)`) misses `0x10` and `0x20` (stored at 36 and 41, above its `sp`), the hole headers (disjoint from `buf` by `Canon.disj`) and the allocator's statics, so `Bf` and `AllocAt` survive |
| `RAt`: `AllocAt .. X.live` | `deallocate` (1012), with the inlined `used -= a1` (1013 to 1016) | `dealloc_site`: `AllocAt .. (lv.erase b)` with `r'.x11 = b.size`, so `used` is right. `lv.erase b ~ X.live` from `lv ~ [b] ++ X.live` and `b ∉ X.live`; then `AllocAt.perm` (`Canon.perm`; `used` is a sum). The arguments: `0x10 = ALLOC + 8`, `0x8 = buf = b.addr`, `0x18 = 16 n` with `alignSize (16 n) = b.size`, all in `Bf`; `deallocStop_false` |
| the stop at 1056 | `AffPost`'s `none` arm | `alloc_site_err` and `galloc_none_not_room` from `hi ≤ τ` (C0), giving `¬ Room τ (alignSize (16 n)) = ¬ Room τ (ringEvalP w)` |
| the stop at 1054 | `assert_failed` | `AbortsH` gives `a0 = 2`; the branch at 21 gives the Model `none` |

**Slots and registers carried.** A live-in pass over each part; every name is in the entry cut:

| part | live-in registers | live-in slots | named by |
| --- | --- | --- | --- |
| P1 (120 to 250) | x6, x7, x8, x10, x11, x25, x26, x27, x31 | 0x58, 0xc0, 0xe8, 0xf0 | `I0At` (x8 to x11, `Mk`), `Ks` |
| P2 (251 to 381) | x9, x10, x13, x18, x19, x20, x22, x31 | 0x90, 0x98, 0xb0, the masks | `I1At`, `Cur`, `Ks` |
| P3 (382 to 497) | x5 to x7, x9, x10, x16 to x21, x23, x24, x28 to x31 | masks | `I2At` |
| P4 (498 to 644) | x8, x9, x13, x14, x18, x19, x21, x23, x24, x29, x31 | 0x88, masks | `I3At` |
| P5 (645 to 793) | x1, x5, x6, x10, x14, x16, x17, x19, x20, x22, x23, x27, x29 | 0x68, 0x78, 0x90, masks | `I4At`, `Ks` |
| P6 (794 to 894) | x6 to x9, x11, x13, x15, x16, x18, x20 to x22, x24 to x27, x29 to x31 | 0x60, 0x70, 0x80, 0x88, 0x98, 0xa0, 0xe8 | `I5At`, `Ks`, `Cur` |
| P7 (895 to 1006, 113 to 119) | x6, x12, x13, x20, x22, x23, x28, x29, x31 | 0xa8, 0xb0, 0xb8; then 0x50, 0x48, 0x40, 0x38, 0x28, 0x30 | `I6At`, `Cur`, `Ks` |
| PX (1007 to 1017) | x2 | 0x8, 0x10, 0x18, 0x20 | `Bf` |
| PL (1023 to 1029) | x8, x10, x18, x19 | none | `ELAt` |

Two more checks on this flow:
- 895 to 1006 and 113 to 119 write none of `Mk`'s registers (x6, x7, x25, x26, x27, x31), so `I6At`'s `Mk` reaches `I0At` on both back edges.
- `x8` and `x19` reach R across `deallocate` as callee-saved registers.

**Side conditions satisfiable as instantiated.**
- `BufH` is used only under `0 < n`.
- `EListAtH`'s bound holds because `|frobAt k i| = n` and `Bf`'s `buf + 16 n < 2^64`.
- `Hp`'s permutation and freshness come from `alloc_site`.
- `Ks`'s `k < nc` and `i < n` hold at every instantiation:
  - P0 enters only at `(0, 0)`, after 23 and 52;
  - P7 enters at `(k, i + 1)` when the 998 test fails, and at `(k + 1, 0)` when the 1006 test fails.
  - Both tests compare 64-bit cursors, and the ends are below `2^64` (`x`'s `EListAtH`; the coefficients' `EVecAtH` at `X.m`, available in every goal through `Hyp`'s `Entry`). So inequality of cursors gives inequality of indices.
- `ELAt` is entered from P0 only when `n = 0`, `|x| = n` and `co ≠ []` (21, 23, 1020).
- `XAt`'s `0 < n` holds because X is entered only after the allocation.

**Stop sites.** P0 holds both, `Stops` is `ScopedXTH`'s exact stop, and both inequalities are derived above. No other part can stop: P1 to P7 and PL make no call, and PX's `deallocate` cannot stop (`deallocStop_false`).

**`RAt` without a top bound: sound.** `Rets` asks for `HeapPost .. τ 0 (live' = X.live ∧ ..)`. With `live' = X.live`, `PostRel live [] τ 0 live'` is `(∀ b ∈ live, b ∈ live') ∧ (∀ b ∈ live', b ∉ live → ..)`, which is trivial. No top fact is needed. PR does only loads, so `RAt`'s `AllocAt` at `M` is the return's. The caller recovers its own bound with `PostRel.hi_le` (Closure 1's L-1 route).

**The twin against the Lean definitions.**
- `zq`/`zc` match `clmulLow`'s `z_k` term order (`(j, (k - j) mod 4)`).
- `clmul_hi` is `Model.clmul`'s high half by definition (`(clmulLow a.reverse b.reverse).reverse >>> 1`).
- `swap_bits` is `swapBits`.
- `bswap` is a true byte swap, and the Lean `bswap` equals one by `reverse_net`.
- `Ctx.cp`'s offset `0x20` (`coefficients + Vec.ptr`) matches label 18.

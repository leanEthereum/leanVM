# Review: wb2 kids (with selcap and the skip twin)

Scope: 0b3278cfa8 (selcap, briefly), 1d0e3df8b1 (kids, the main object), and 7356e2c3a3 (the `vbb-skip` twin and the `no-blocks-*` patches, added to the scope mid-review). Diff only. I formed the view below from the code, the listing `run-wb1/map/vbb.ann` and the template before reading `wb2-defence.md`. I did not run Lean: the oleans of Cut, Pulls, Back, ScCall, Children, ErrTail and GkrLoop are all newer than their sources, so the committed tree built.

## Verdict

**Merge.** No blocking findings. The Lean amendment (`kids`) is derivable, sufficient, in its weakest form, and the only gap of its kind in the sweep. The skip twin (7356e2c3a3) is weaker than what B37 needs at 3320 (N1). It is test-only and no Lean depends on it, so it does not block, but fix it before citing it as evidence for the skip path.

## Checks

1. **Derivability per producer.** `grep -n "ErrL env"` shows five producers. Every other hit is a consumer (`hx`, `x1`..`x4`, `t0`, `e2355`, `e2603`):
   - `Vx.errp_mk` (Pulls.lean:444, label 2482): `kids` comes from `h.len` (`1 ≤ |chs| < 3`), `h.held.2.2.1` (`x18 = |chs| - 1`), `r18` and the existing `r11 : x11 = 4`, so `x18 + 1 = |chs| ≤ 2 ≤ 4`. No new premise.
   - `Vx.errl_y` (Back.lean:332, label 2461) gains `h70 : 3 ≤ M(sp+0x70)` and uses `r22 : x22 = 3`. `errl_y` is a theorem, not a cut. Its one caller, `Vx.errl_m` (Back.lean:442), passes `kf1 0x70` and `h.children.2.1`, which is `ChildrenAt`'s `3 ≤ m(sp+0x70)` in `Prods`. No frozen cut gains a premise.
   - `err_mk` (ScCall.lean:412, label 2355) and `errn_mk` (Children.lean:469, label 2603): both conjuncts hold vacuously by `decide`.
   - Code paths into 2461 are only 1797 and 1798 (after `polyEval`), and into 2482 only 922. 2460 and 2481 are gotos, so neither label is reached by fall-through.
2. **Sufficiency.** At 2482, 2483 to 2491 set `x8 = p + 8` and the end `x18 = p + 24(x18+1) + 8`, so the loop at 2492 to 2506 reads `p + 24k` and `p + 24k + 8` for `k < x18 + 1`. Since `n ≥ 1`, `kids` gives `x11 ≥ 1`, so `vBuf 24 p x11` is a live block in `layerErrRest`. `Canon.block` gives `8 ∣ p` and `p + alignSize(24·cap) ≤ top < 2^64`, so every record word lies in the block, is aligned, and the end pointer does not wrap. At 2461, both edges reach 2565 without touching `x22` or `sp+0x70`. One is `x9 ≠ 0`: free the products at 2468, then 2560 to 2564. The other is `x9 = 0`: 2510 to 2515. `p` is loaded from `sp+0x148` (2562 or 2510) before 2564 or 2513 overwrites that slot. The loop at 2573 to 2587 reads `k < x22`, and it is skipped at `x22 = 0` (2566). The free at 2588 uses `sp+0x70`, which matches `vBuf ... (M(sp+0x70))`. The children's, products' and outer blocks are pairwise disjoint live blocks, so the earlier `deallocate` calls cannot write the record words. The untracked `ErrKids.lean` in the worktree (`KL.kids : n ≤ M(sp+0x70)`) uses the field this way.
3. **Weakest form.** For `cap ≥ 1`, `alignSize(24·cap) = 24·cap`, so the bytes the loop reads fit in the outer block exactly when `n ≤ cap`. With `cap = 0`, `HeapAt` pins nothing at `p`, as the defence's dangling-pointer example says. The producers give exactly `n ≤ cap`.
4. **The sweep** (loads and stores after 2121 and in the ladders that are not `x2`-relative or relative to the allocator's static `x26`). No missing relation:
   - 2139 to 2153: inlined `next_scalar`. The cursor is checked against the stream length at 2145, and the stream buffer comes from `TranscriptAtH`. At 2178 to 2184, the duplex index is checked `< 4` at 2171.
   - 2193 to 2205, 2315 to 2317, 2351 to 2359, 2458, 2520 to 2521, 3509 to 3510: the result slot at fixed offsets.
   - 2252 to 2291: the claims pushes. The code checks `len == cap` and grows (2472, 2477). `len ≤ cap` comes from the posts of `«from»` and `GrowOne` inside the Fin-to-Cl part. These are call-site cuts, not state cuts, so no cut must state it.
   - 2415, 2447, 2742, 2782: the transcript's `checked` byte and the layout's words at fixed offsets.
   - 2494/2496 and 2575/2577 (back-edges 2506 and 2587): covered by `kids`.
   - 2540 to 2559 (`multilinear_eval`'s `Err` exits 2540 and 2551) would run the children's loop with `m(sp+0xc8)` against `m(sp+0x70)` under no `ErrL`. They are dead, proved in Vals.lean (680, 856, 1053).
   - 2803 to 2831: the side records on the stack at `sp + 0x3d0 + 80k` (`k < 3`, checked at 2796) and the layout headers they point to.
   - 2935 to 2951: `owner < |forms|` is checked at 2937 and `k < |forms[owner]|` at 2944, both under `FormsAt`. `tsel[j]` uses `j < min(|tsel|, |blocks|)` (`BInv.n`), `tsel_cap` (selcap) and `loopOwn`'s `eBuf(sp+0x178, sp+0x4f0)`.
   - 2967 to 2973: a fresh allocation.
   - 2978 to 3006 (back-edge 3006): the coordinates index runs up to `min(|sw|, len - 1)`. The `side_weights` index is checked by the countdown to 3556.
   - 3016 to 3147 (back-edge 3147): `log_rows ≤ |pt|` is checked at 3021, and the point comes from `Kept.point` (`EVecAtH`, `len ≤ cap`).
   - 3244: the table at `owner < |tables|`, checked at 3018.
   - 3287 to 3298 (back-edge 3298): `EvCall.form`'s `FormAtH`, a `VecAtH` with `len ≤ cap`.
   - 3347/3348: the tree values at `k`, with `k ≠ |tv|` checked at 3341.
   - 3350 to 3363 (back-edge 3394): the totals push, with `TotalsAt`'s `len ≤ cap` and the `GrowOne` at 3391.
   - Frees sized by a capacity word (2366, 2379, 2390, 2436, 2522, 2588, 2603 to 2656, 3299, 3365, 3375, 3436 to 3478, 3511, 3523 to 3533): each pairs a pointer slot with a capacity slot that matches the cut's block list (`layerErrRest`, `loopOwn`, `Kept`, `MemAt`, `ClaimsAt`, the slot point). No index relation is involved.
5. **No collateral change.** 1d0e3df8b1 touches only the five VerifyBusBalance files. Cut.lean changes only the `kids` field and the docstring. The proofs add only `kids` (plus `errl_y`'s `h70` and its discharge). No Shared file changed. 0b3278cfa8 adds only `fsel_cap` and `tsel_cap`.
6. **Twins.** `cut_err_l` checks `kids` last, in the structure's order (`common, res, alloc8, x14, stream, word, weights, heap, kids`). It uses Python integers for `x18 + 1`, which matches `toNat + 1`. `cut-kids` fails only `ErrL: kids`, at 2461 (`ground-small`, `small`) and at 2482 (`trunc-gkr-children-2`, `-2-l1`), rc 1. The fibonacci run has 28 patches and 0 failures, with `vbb-err-l-b 2` and `vbb-err-l-c 2`. The capture run (seed 9941) has 0 failures.

**selcap (brief).** `fsel_cap`/`tsel_cap` are the bounds `E::sum`'s `IntoIter`s at 3339 need, and they also cover the `tsel[j]` load at 2949. The twin and mutation are consistent. Nothing new.

## Findings

- **N1, non-blocking. `cut_skip` (contracts/bus_b2_cuts.py, 7356e2c3a3, label 3320, edge 2869 to 3320) states less than B37's path needs, and partly not the words the code reads.**
  - Wrong words for the selectors. On the skip edge, 3319 is not executed, so `x11` (the tsel length, loaded from `sp+0x500` at 2863) is live at 3320, and 3322 to 3327 read the stack copies `sp+0xe8`, `sp+0xf8` (fsel) and `sp+0x178` (tsel), written at 2856, 2857 and 2868. The twin checks the `Vec` headers at `sp+0x4e8`, `sp+0x4e0`, `sp+0x500` and `sp+0x4f8` instead, so a state with a wrong `x11` or a stale copy passes. The headers' `len ≤ cap` is the right `SelectorsPost` content, but the twin should also check `x11 == |tsel|`, `p(sp+0xe8) == |fsel|`, `p(sp+0xf8) == p(sp+0x4e0)` and `p(sp+0x178) == p(sp+0x4f8)`.
  - Missing fields, compared with `cut_bout` (the other edge into 3320):
    - `known` at `sp+0x108`/`0x100`, read at 3351 to 3353 as the side's total;
    - `sp+0x170 == 16k`, read at 3343;
    - the record buffer at `sp+0xd8`/`0xe0` (freed at 3375 to 3382) and the `sh` `Vec` at `sp+0xd0`/`0x508` (freed at 3365 to 3371);
    - `records_fields(k+1)`, `heap_fields(loop_own ..)` (the ownership the frees and `E::sum` need, and the budget), and `transcript`. All of these are needed again at `SInv (k+1)`.
  - Failure scenario: a skip-path proof built on these facts would lack the live blocks it frees and the transcript `SInv (k+1)` requires, and the twin would not have flagged it.
  - Suggested fix: on `n = 0`, check `cut_bout`'s fields without `part` (3313 to 3318 are skipped), with `loop_fields`' `words` and `sw_end` dropped (2870 to 2884 run only after the branch) and the tsel length taken from `x11`.
- **N2, non-blocking. The gate is sound but inflates counts.** `cut_skip` returns `None` where the Model's `n > 0`. Only BOut's fall-through reaches 3320 that way, because 2869 branches exactly on `x22 = 0` and the block loop is entered only with `x22 ≠ 0`. So `n = 0` isolates the skip edge. But those returns count as held: `vbb-skip 23` in the 31-patch run, against 6 real skip hits in the mutation run. Report gated-out hits separately.
- **N3, non-blocking. `cut-skip` mutates only `n`.** It shows the twin is reached and checked on all three `no-blocks-*` patches, but not that the selector fields can fail. Since capacity equals length on every run (selcap's N4), a `len + 1 ≤ cap` mutation on the skip twin, like `cut-selcap`, would at least show those fields are evaluated there.
- **N4, non-blocking. Evidence bookkeeping.** `run_liveness_vbb.log` is unchanged in 1d0e3df8b1 (last touched in 0b3278cfa8), although that commit's message lists it as rerun. Identical output is plausible (`# rc 0`), but it cannot be told from no rerun. The capture run never reaches 2482 (`vbb-err-l-c` appears only in its command line), so 2482's `kids` has fuzz evidence only from the two `trunc-gkr-children-2*` patches.
- **N5, non-blocking, wording. Cut.lean:927 to 929.** "the children freed no more than the children's capacity" reads as a statement about frees. The field bounds the number of child records the loops read (`x18 + 1`, `x22`) by the outer `Vec`'s capacity. Suggested: "at 2482 and 2461 the children's count (`x18 + 1`, `x22`) at most the children's capacity (`x11`, `sp + 0x70`), so the records the free loops at 2492 and 2573 read lie in the children's buffer".

## Comparison with the defence (read last)

The defence's derivation, sufficiency argument and sweep match mine, with the same two gaps (selcap, kids) and the same treatment of the code-checked indices and the dead exits 2540 and 2551. For 7356e2c3a3 the defence says the twin "checks what that path takes there". N1 shows it checks a subset, through the `Vec` headers rather than the copies the code reads at 3320.

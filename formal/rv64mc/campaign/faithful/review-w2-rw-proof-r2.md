# Review W2 RW proof r2: `RingWeight::evaluate`'s proofs and image

Scope: 0aa414aa5b (the round-1 fixes and the split of `P0Defs.s1`) and 5c6f7f2575 (`Shared.MaskAData`), against 28ef207053. Verdict: **merge**. Nothing blocking or medium, and no regression. Two low notes remain, plus items deferred to dedup pass 2.

## Frozen statements and builds

- `RingWeight/Cuts.lean`, `Parts.lean` and `Contract.lean` are unchanged: `git diff 28ef207053..5c6f7f2575` is empty for them.
- I ran `lake build` of `RingWeight.Image`, `Closure1.Image` and `Shared.Contracts.MaskData`: rc 0.
- All 18 RingWeight modules, `Closure1/Image.lean` and `MaskData.lean` compile synchronously with `-DautoImplicit=false -DrelaxedAutoImplicit=false -DElab.async=false`: rc 0, no warnings.
- I did not build VSO's image. The worktree has someone's uncommitted `read_ood` edit to `StackedOpening/Image.lean`, and the lead reports the committed version built with rc 0. The committed change to it swaps the type of `hda`, and the new type is the one `Closure1.total_image` now takes.

## 1. Heartbeats, every declaration re-measured

I inserted `#count_heartbeats in` before all 109 declarations of the 18 files, on scratch copies with the raises removed, under `Elab.async=false`. These are all the declarations over 50k:

| declaration | measure | limit | ratio |
| --- | --- | --- | --- |
| `P0Defs.s1b` | 550537 | 830000 | 1.51x |
| `P7.p7_proof` | 380706 | 570000 | 1.50x |
| `P1.p1_proof` | 235527 | 360000 | 1.53x |
| `P0.s2b` | 175167 | 265000 | 1.51x |
| `P0.s2a` | 95151 | none | 2.10x under 200k |
| `P0Defs.s1a` | 50977 | none | 3.9x under 200k |

- Every other declaration is at most 50237 (`p6_proof`).
- Every raise is about 1.5x its measure, and none exceeds 1M.
- Every declaration without a raise is at least 2.1x under the default.
- My figures match the worker's to within 0.01%.
- Each raise comment gives a reason and has no number: s1b's says "the header loads read through the register saves, each disjointness discharged by the executor", s2b's says "the run from label 52 through the masks and coefficient 0's head".

## 2. The split of `s1`

- `s1`'s statement is unchanged, hypotheses and conclusion character for character. It is now the term `s1a X Q ret top rest hH (s1b X Q ret top rest hH hx10 hxw k42)`, so whatever it states is checked by the kernel through the two halves. The split cannot weaken anything downstream.
- `s1a` runs from label 1 to pc 28 (label 14). It closes with `k28 _ ⟨rfl, rfl, rfl, rfl⟩` at `saveM X`, so the executor's memory there is `saveM X` up to defeq, and `P28`'s four registers (`x2`, `x10`, `x11`, `x12`) hold.
- `s1b` starts from an arbitrary `r` satisfying `P28` and the memory `saveM X`, and reaches `k42` with `P42` and `proM X`. That is the same continuation `s1` had.
- So the cut loses nothing that the rest of the prologue reads. Had `saveM` or `P28` dropped a needed fact, `s1b` would not close.
- `saveM`'s thirteen stores at `sp + 280` to `sp + 376` are exactly the callee-saved registers `ra` and `s0` to `s11`.
- Together the two halves measure 601514, less than the old 702189.

## 3. Round-1 findings 2 to 8

All fixed:

- 2: `zq_cons` and its extra blank line are deleted.
- 3: `slot_step` is in `Lemmas.lean`, and `slot_nstep` is gone. Its one use in `s52_mem` now uses `slot_step`.
- 4: `innerP_snoc` is in `Lemmas.lean`, and `inner_snoc` is gone. `prodAt_succ` rewrites with `innerP_snoc`.
- 5: `limbs0` is gone. Its uses take `Model.limbs_zero, Model.eZero`.
- 6: `Lemmas.lean`'s header names `at_inj`.
- 7: `P7.lean`'s header names its static word. `P0Defs.lean`'s header says "labels 0 to 21", and the new halves' docstrings give their label ranges.
- 8: every part proof, `p0_proof` to `pr_proof`, is pinned at `[propext, Classical.choice, Quot.sound]`, and the pins pass in the synchronous compiles.

The module headers' "Main results" lists follow the moves (Lemmas, Bits, Tail). I found no regression.

## 4. `MaskAData`

- Its body, `(0xa00003e0#64, 0xaaaaaaaaaaaaaaaa#64) ∈ env.data`, is character for character the `hd'` of track L. That includes `BuildLayout/Total.lean:145`, `Tables/Total.lean:130`, `FlushesArith/Total.lean:92` and the `Layout/Flushes/*Image` files. So a caller holding either form passes it to the other by `exact`.
- The word is the image's: link `d_c8_6893a08c.addr = 0xa00003e0`, template words `[0xaaaaaaaaaaaaaaaa]`, and the ELF's read-only segment (checked in round 1).
- It is legitimate as one shared statement. It is an environment fact of the same kind as `ClassMaskData`, `DivFiveData` and `TablesData`, and it imports only `CoreH.Env`.
- The three images take `hda : Shared.MaskAData env`:
  - RingWeight passes it to `p7_proof (L := …link)`, whose hypothesis is defeq through the link's `addr` and `MaskAData`'s delta.
  - Closure 1 passes it to `RingWeight.total_image`.
  - VSO passes it to `Closure1.total_image`.
  - Nothing else consumes it.

## 5. Probe and text scans

- `goal-taut-probe.sh --selftest`: all 8 controls as expected. On `RingWeight/Parts.lean`: 11 goals, 11 ok, no tautology, nothing inconclusive.
- In RingWeight's files, `Closure1/Image.lean`, `MaskData.lean` and the committed `StackedOpening/Image.lean`: no sorry, axiom, native_decide, bv_decide, implemented_by, em or en dash, and no line over 120 characters.

## Low notes, not blocking

1. **Double blank lines** at `Lemmas.lean:206-207`, `305-306` and `329-330`, and at `P0Defs.lean:57-58`. They predate round 1. **Fix:** collapse each to one.
2. **`MaskData.lean`'s docstring** lists track L's `build_layout` and its flushes among the images that "take it". They take the same proposition inline as `hd'`, not `MaskAData` by name, and nothing yet discharges `MaskAData` (no `envF` composition exists in this tree). **Fix (optional):** say they take "a hypothesis of this form", as its next sentence already implies.

## Deferred (dedup pass 2)

- The `0x8888…` word at `0xa0000348` stays inline in all three images, although `Keccak.ClassMaskData` states it. Track L's inline `hd'` could become `MaskAData`.
- The items deferred in round 1: `Bits.lean`'s bit lemmas against `FoldRow/Values.lean`, and `ofNat_ne`, `ofNat_inj` and `limbs_add`.

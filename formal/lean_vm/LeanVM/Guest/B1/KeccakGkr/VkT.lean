/-
  LeanVM.Guest.B1.KeccakGkr.VkT

  `verify_keccak`'s body as a template, section by section.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.LayerT
public import LeanVM.Guest.B1.Eq.EqTree
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.Data.Consts
import LeanVM.Guest.StmtsAppend

/-!
# `verify_keccak` as a template

The parameters are the values `0 .. 10`: the token `fs0`, the cursor, `tau_g`, `rho`, the weights
`weights`, `in_value`, `out_value`, `z_vals`, `slices`, `tabs`, `stream`. The sections, in order:

* `vkHeadT`: `pack_g` (`12`), `y_g`, the bits of `y` (pinned boolean), `step_g` (`28`) and
  `rem_g` (`42`) (`assert step_g⁸·rem_g = y_g`); the opening's rounds (`54`); `in_value` packed
  waiting, the segment squeezed (`63`, one permutation, a `0`-bit grind) and stored at
  `rho·g^τ`; the committed outputs' value read (`66`, its cells `67`, `68` left waiting);
* `vkFirstT`: the first claim's record (`claims`, `69`): `KC_KAPPA`, `KC_POINT`, the instance
  weights (`eqtreeT`, `copyWordsT`), `KC_LANES = weights`, the segment weights (`144`), the value;
* twelve steps (`stepT`): the claim's segment weights (`eqfLevel0T`), its `ι` term (`flipsT`,
  `iotaSegT`), and `keccak_layer` (`stepTailT`);
* `vkOpenT`: the `0`-bit grind and `gamma` (`636`), the batch, `keccak_plain_rounds` over the
  pack, `eq(rho, z)` on the pack's coordinates, the opening's first record and its loop
  (`verify_keccak_loop0`), `keccak_plain_rounds` over the slot;
* `slicesT`: the 64 slices, a permutation per four;
* `vkFinT`: the slot's equality weights (`eqfT`), the inputs' lane weights, the shifts of the
  slices (`foldT`), `μ(z)`, `keccak_form` (`formAll`), the byte prefixes of the slices
  (`prefixT`), the committed outputs' lanes and windows (`outLanesT`, `owinLaneT`), the input
  words' flags and windows (`flagsT`, `iwinT`), the check and the return.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## The guest's tables -/

/-- `KECCAK_OWIN_WORD`: the output window's word. -/
def owinWord : List ℕ := Data.arr_KECCAK_OWIN_WORD.map (·.1)
/-- `KECCAK_OWIN_LANE`: the lane it reads. -/
def owinLane : List ℕ := Data.arr_KECCAK_OWIN_LANE.map (·.1)
/-- `KECCAK_OWIN_FROM`: its first bit. -/
def owinFrom : List ℕ := Data.arr_KECCAK_OWIN_FROM.map (·.1)
/-- `KECCAK_OWIN_END`: its end bit. -/
def owinEnd : List ℕ := Data.arr_KECCAK_OWIN_END.map (·.1)
/-- `KECCAK_OWIN_SCALE`: its scale, a word. -/
def owinScale : List ℕ := Data.arr_KECCAK_OWIN_SCALE.map (·.1)
/-- `KECCAK_IWIN_START`: the input window groups' entries. -/
def iwinStart : List ℕ := Data.arr_KECCAK_IWIN_START.map (·.1)
/-- `KECCAK_IWIN_FROM`: a group's first bit. -/
def iwinFrom : List ℕ := Data.arr_KECCAK_IWIN_FROM.map (·.1)
/-- `KECCAK_IWIN_END`: its end bit. -/
def iwinEnd : List ℕ := Data.arr_KECCAK_IWIN_END.map (·.1)
/-- `KECCAK_IWIN_SCALE`: its scale, a word. -/
def iwinScale : List ℕ := Data.arr_KECCAK_IWIN_SCALE.map (·.1)
/-- `KECCAK_IWIN_WORD`: an entry's input word. -/
def iwinWord : List ℕ := Data.arr_KECCAK_IWIN_WORD.map (·.1)
/-- `KECCAK_IWIN_SLOT`: an entry's slot. -/
def iwinSlot : List ℕ := Data.arr_KECCAK_IWIN_SLOT.map (·.1)

/-- `KECCAK_OUT_WORDS`. -/
abbrev outWords : ℕ := Data.const_KECCAK_OUT_WORDS
/-- `KECCAK_N_FLAGS`. -/
abbrev nFlags : ℕ := Data.const_KECCAK_N_FLAGS
/-- `KECCAK_FLAG_SLOT`. -/
abbrev flagSlotG : ℕ := Data.const_KECCAK_FLAG_SLOT
/-- `KECCAK_SLOTS_USED`. -/
abbrev slotsUsed : ℕ := Data.const_KECCAK_SLOTS_USED

/-! ## Copies and dot products -/

/-- `dst[dOff + i] = src[sOff + i]` through the values `b + i`, `i < n`. -/
def copyWordsT (src dst : V) (sOff dOff b n : ℕ) : List Stmt :=
  ((List.range n).map fun i ↦ [.atom (.load (.n (b + i)) src (sOff + i)),
    .atom (.load (.n (b + i)) dst (dOff + i))]).flatten

/-- `Σ_k x_k·p[off + k]` from `b`: per `k` a load, a product, an addition after the first. -/
def dotLoadsT (xs : List ℕ) (p : V) (off b : ℕ) : List Stmt :=
  ((List.range xs.length).map fun k ↦
    if k = 0 then [.atom (.load (.n b) p off), .atom (.mul (.n (b + 1)) (.n (xs.getD 0 0)) (.n b))]
    else [.atom (.load (.n (b + 3 * k - 1)) p (off + k)),
      .atom (.mul (.n (b + 3 * k)) (.n (xs.getD k 0)) (.n (b + 3 * k - 1))),
      .atom (.add (.n (b + 3 * k + 1)) (.n (if k = 1 then b + 1 else b + 3 * k - 2))
        (.n (b + 3 * k)))]).flatten

/-- The value of `dotLoadsT` over `n ≥ 1` terms. -/
def dotLoadsV (b n : ℕ) : ℕ := if n = 1 then b + 1 else b + 3 * (n - 1) + 1

/-- A chain of additions over the values `vs` from `b` (none for one value). -/
def addChainT (vs : List ℕ) (b : ℕ) : List Stmt :=
  ((List.range (vs.length - 1)).map fun k ↦
    .atom (.add (.n (b + k)) (.n (if k = 0 then vs.getD 0 0 else b + k - 1)) (.n (vs.getD (k + 1) 0))))

/-- The value of `addChainT`. -/
def addChainV (vs : List ℕ) (b : ℕ) : ℕ := if vs.length ≤ 1 then vs.getD 0 0 else b + vs.length - 2

/-! ## A step's `ι` term -/

/-- The bits `i` whose positions `2^i - 1` of the round constant segment `m` of step `s` uses. -/
def iotaIdx (s m : ℕ) : List ℕ :=
  (List.range 7).filter fun i ↦ (keccakRC.getD (12 * (m + 1) - s - 1) 0).toNat.testBit (2 ^ i - 1)

/-- The bits either segment uses. -/
def iotaUsed (s : ℕ) : List ℕ :=
  (List.range 7).filter fun i ↦ i ∈ iotaIdx s 0 || i ∈ iotaIdx s 1

/-- The output windows of lane `0` holding bit `z` (`FROM ≤ z < END`), in the guest's order. -/
def owinsAt (z : ℕ) : List ℕ :=
  (List.range owinWord.length).filter fun k ↦
    owinLane.getD k 0 = 0 && owinFrom.getD k 0 ≤ z && z < owinEnd.getD k 0

/-- The first claim's bit weight at `z` as the guest sums it: lane `0`'s word weight plus each
window's scaled word weight. -/
def flip0W (cs : List E) (z : ℕ) : E :=
  cs.getD 0 0 + ((owinsAt z).map fun k ↦ cs.getD (owinWord.getD k 0) 0 * word (owinScale.getD k 0) 0).sum

/-- The size of flip `i`'s block: the first claim's `3 + 4·|windows|`, a later claim's `2`. -/
def flipSz (s i : ℕ) : ℕ := if s = 0 then 3 + 4 * (owinsAt (2 ^ i - 1)).length else 2

/-- The first claim's flip `i` from `b`: lane `0`'s word weight plus each window's scaled word
weight, times `x^(2^i - 1)`. -/
def flip0T (i b : ℕ) : List Stmt :=
  let ks := owinsAt (2 ^ i - 1)
  [.atom (.load (.n b) (.n 4) 0)] ⧺
  ((List.range ks.length).map fun j ↦
    let k := ks.getD j 0
    [.atom (.load (.n (b + 4 * j + 1)) (.n 4) (owinWord.getD k 0)),
      .atom (.const (.n (b + 4 * j + 2)) (word (owinScale.getD k 0) 0)),
      .atom (.mul (.n (b + 4 * j + 3)) (.n (b + 4 * j + 1)) (.n (b + 4 * j + 2))),
      .atom (.add (.n (b + 4 * j + 4)) (.n (b + 4 * j)) (.n (b + 4 * j + 3)))]).flatten ⧺
  [.atom (.const (.n (b + 4 * ks.length + 1)) (word (2 ^ (2 ^ i - 1)) 0)),
    .atom (.mul (.n (b + 4 * ks.length + 2)) (.n (b + 4 * ks.length)) (.n (b + 4 * ks.length + 1)))]

/-- Flip `i` of step `s` from `b`: the first claim's (`flip0T`), a later claim's from its record
(`KC_FLIPS`). -/
def flipT (s i b : ℕ) : List Stmt :=
  if s = 0 then flip0T i b
  else [.atom (.load (.n b) (.n 69) (22 * s + 5)), .atom (.load (.n (b + 1)) (.n b) i)]

/-- Where flip `j` (in the used order) of step `s` starts, from `b`. -/
def flipB (s b : ℕ) : ℕ → ℕ
  | 0 => b
  | j + 1 => flipB s b j + flipSz s ((iotaUsed s).getD j 0)

/-- The value of flip `j` (in the used order) from `b`. -/
def flipV (s b j : ℕ) : ℕ := flipB s b j + flipSz s ((iotaUsed s).getD j 0) - 1

/-- The flips of step `s` from `b`. -/
def flipsT (s b : ℕ) : List Stmt :=
  ((List.range (iotaUsed s).length).map fun j ↦ flipT s ((iotaUsed s).getD j 0) (flipB s b j)).flatten

/-- The value after the flips. -/
def flipsEnd (s b : ℕ) : ℕ := flipB s b (iotaUsed s).length

/-- The value of flip `i`. -/
def flipOf (s b i : ℕ) : ℕ := flipV s b ((iotaUsed s).idxOf i)

/-- The `ι` term from `c`, the segment weights `w0`, `w1`: per segment the flips summed, times
its weight, the two added. -/
def iotaSegT (s b c w0 w1 : ℕ) : List Stmt :=
  let v0 := (iotaIdx s 0).map (flipOf s b)
  let v1 := (iotaIdx s 1).map (flipOf s b)
  let c1 := c + v0.length
  addChainT v0 c ⧺
    [.atom (.mul (.n (c + v0.length - 1)) (.n w0) (.n (addChainV v0 c)))] ⧺
    addChainT v1 c1 ⧺
    [.atom (.mul (.n (c1 + v1.length - 1)) (.n w1) (.n (addChainV v1 c1))),
      .atom (.add (.n (c1 + v1.length)) (.n (c + v0.length - 1)) (.n (c1 + v1.length - 1)))]

/-- The value after `iotaSegT`; the `ι` term's is the one before. -/
def iotaSegEnd (s c : ℕ) : ℕ := c + (iotaIdx s 0).length + (iotaIdx s 1).length + 1

/-- The call of step `s` from `b`: `keccak_layer` continuing the token `tok`, the waiting cells (step
`0`: the committed outputs' value, `67`, `68`), the cursor `cur` (step `0`: the stream's `1`, past
the value), the `ι` term `io` and the window table `9`; the claim `claims·g^(22 s)` (step `0`:
`claims`; else `cb·g^22`) and the next one `pn·g^22` (step `0`: `claims·g^22`); the returned
token and cursor at `b + 6`, `b + 7` (step `0`) or `b + 8`, `b + 9`. -/
def stepTailT (s b tok cur cb pn io : ℕ) : List Stmt :=
  if s = 0 then
    [.atom (.const (.n b) (word 2 0)), .atom (.mul (.n (b + 1)) (.n 1) (.n b)),
      .atom (.const (.n (b + 2)) (word 2 0)), .atom (.mul (.n (b + 3)) (.n 12) (.n (b + 2))),
      .atom (.const (.n (b + 4)) (word 4194304 0)), .atom (.mul (.n (b + 5)) (.n 69) (.n (b + 4))),
      .call fn_idx% «keccak_layer__L1»
        [.n tok, .n 67, .n 68, .n (b + 1), .n (b + 3), .n 28, .n 42, .n 69, .n (b + 5), .n io, .n 9,
          .n 10]
        [.n (b + 6), .n (b + 7)]]
  else
    [.atom (.const (.n b) (word 0 0)), .atom (.const (.n (b + 1)) (word 0 0)),
      .atom (.const (.n (b + 2)) (word 2 0)), .atom (.mul (.n (b + 3)) (.n 12) (.n (b + 2))),
      .atom (.const (.n (b + 4)) (word 4194304 0)), .atom (.mul (.n (b + 5)) (.n cb) (.n (b + 4))),
      .atom (.const (.n (b + 6)) (word 4194304 0)), .atom (.mul (.n (b + 7)) (.n pn) (.n (b + 6))),
      .call fn_idx% «keccak_layer__L0»
        [.n tok, .n b, .n (b + 1), .n cur, .n (b + 3), .n 28, .n 42, .n (b + 5), .n (b + 7), .n io,
          .n 9, .n 10]
        [.n (b + 8), .n (b + 9)]]

/-- The size of `stepTailT`'s values. -/
def stepTailSz (s : ℕ) : ℕ := if s = 0 then 8 else 10

/-- **Step `s`** from `b`: the claim's point, its segment weights (`eqtree_frame` of
one coordinate, `1 + r` at `b + 4`, `r` at `b + 5`), the flips, the `ι` term, the call. -/
def stepT (s b tok cur cb pn : ℕ) : List Stmt :=
  let c := flipsEnd s (b + 6)
  [.atom (.load (.n b) (.n 69) (22 * s + 2)), .atom (.mul (.n (b + 1)) (.n b) (.n 12))] ⧺
  eqfLevel0T (.n (b + 1)) 0 (b + 2) ⧺ flipsT s (b + 6) ⧺ iotaSegT s (b + 6) c (b + 4) (b + 5) ⧺
  stepTailT s (iotaSegEnd s c) tok cur cb pn (iotaSegEnd s c - 1)

/-- The value after step `s`. -/
def stepEnd (s b : ℕ) : ℕ := iotaSegEnd s (flipsEnd s (b + 6)) + stepTailSz s

/-! ## The head -/

/-- `pack_g`, `y_g`, the bits of `y` (pinned boolean), `step_g = g^⌊y/8⌋`, `rem_g = g^(y % 8)`
and their check `step_g⁸·rem_g = y_g`. -/
def vkBitsT : List Stmt :=
  [.atom (.const (.n 11) (word 8070450532247928836 0)), .atom (.mul (.n 12) (.n 2) (.n 11)),
    .atom (.const (.n 13) (word 2 0)), .atom (.mul (.n 14) (.n 12) (.n 13)),
    .atom (.hint (.bitsExp (.n 14) 5 (.stack [.n 15, .n 16, .n 17, .n 18, .n 19]))),
    .atom (.mul (.n 15) (.n 15) (.n 15)), .atom (.mul (.n 16) (.n 16) (.n 16)),
    .atom (.mul (.n 17) (.n 17) (.n 17)), .atom (.mul (.n 18) (.n 18) (.n 18)),
    .atom (.mul (.n 19) (.n 19) (.n 19)),
    .atom (.const (.n 20) (word 1 0)), .atom (.const (.n 21) (word 3 0)),
    .atom (.mul (.n 22) (.n 18) (.n 21)), .atom (.add (.n 23) (.n 20) (.n 22)),
    .atom (.const (.n 24) (word 1 0)), .atom (.const (.n 25) (word 5 0)),
    .atom (.mul (.n 26) (.n 19) (.n 25)), .atom (.add (.n 27) (.n 24) (.n 26)),
    .atom (.mul (.n 28) (.n 23) (.n 27)),
    .atom (.const (.n 29) (word 1 0)), .atom (.const (.n 30) (word 3 0)),
    .atom (.mul (.n 31) (.n 15) (.n 30)), .atom (.add (.n 32) (.n 29) (.n 31)),
    .atom (.const (.n 33) (word 1 0)), .atom (.const (.n 34) (word 5 0)),
    .atom (.mul (.n 35) (.n 16) (.n 34)), .atom (.add (.n 36) (.n 33) (.n 35)),
    .atom (.mul (.n 37) (.n 32) (.n 36)),
    .atom (.const (.n 38) (word 1 0)), .atom (.const (.n 39) (word 17 0)),
    .atom (.mul (.n 40) (.n 17) (.n 39)), .atom (.add (.n 41) (.n 38) (.n 40)),
    .atom (.mul (.n 42) (.n 37) (.n 41)),
    .atom (.mul (.n 43) (.n 28) (.n 28)), .atom (.mul (.n 44) (.n 43) (.n 43)),
    .atom (.mul (.n 45) (.n 44) (.n 44)), .atom (.mul (.n 46) (.n 45) (.n 42)),
    .atom (.const (.n 47) (word 2 0)), .atom (.mul (.n 48) (.n 12) (.n 47)),
    .atom (.assertEq (.n 46) (.n 48))]

/-- The opening's rounds, `(pack_g·g)^OPEN_SLOTS` words. -/
def vkRoundsT : List Stmt :=
  [.atom (.const (.n 49) (word 2 0)), .atom (.mul (.n 50) (.n 12) (.n 49)),
    .atom (.mul (.n 51) (.n 50) (.n 50)), .atom (.mul (.n 52) (.n 51) (.n 51)),
    .atom (.mul (.n 53) (.n 52) (.n 50)), .atom (.hint (.allocDyn (.n 54) (.n 53)))]

/-- `in_value` packed (`55`, `56`), the point `rho·g^4` (`58`) and the segment `point·pack_g`
(`59`), the padding run at `60`, the permutation squeezing the segment coordinate (`63`), stored;
the committed outputs' value read (`66`, its cells `67`, `68`). -/
def vkSegT : List Stmt :=
  fsPackT (.n 5) 55 dsObserve ⧺
  [.atom (.const (.n 57) (word 16 0)), .atom (.mul (.n 58) (.n 3) (.n 57)),
    .atom (.mul (.n 59) (.n 58) (.n 12))] ⧺ padRunT 60 ⧺
  [permA (permIns 1 [.n 55, .n 56] 61) (.n 0) [.n 63, .n 64, .n 65],
    .atom (.load (.n 63) (.n 59) 0)] ⧺ fsNextT (.n 1) 0 66

/-- **The head.** -/
def vkHeadT : List Stmt := vkBitsT ⧺ vkRoundsT ⧺ vkSegT

/-- **The first claim's record**: `KC_VALUE` is `committed + segment_tree[1]·out_value`. -/
def vkFirstT : List Stmt :=
  [.atom (.hint (.alloc (.n 69) 286)), .atom (.const (.n 70) (word 1 0)),
    .atom (.load (.n 70) (.n 69) 1), .atom (.const (.n 71) (word 16 0)),
    .atom (.mul (.n 72) (.n 3) (.n 71)), .atom (.load (.n 72) (.n 69) 2),
    .atom (.hint (.alloc (.n 73) 30))] ⧺
  eqtreeT (.n 3) (.n 73) 0 74 4 ⧺ copyWordsT (.n 73) (.n 69) 14 6 128 16 ⧺
  [.atom (.load (.n 4) (.n 69) 3), .atom (.hint (.alloc (.n 144) 2))] ⧺
  eqtreeT (.n 59) (.n 144) 0 145 1 ⧺
  [.atom (.load (.n 148) (.n 144) 1), .atom (.mul (.n 149) (.n 148) (.n 6)),
    .atom (.add (.n 150) (.n 66) (.n 149)), .atom (.load (.n 150) (.n 69) 0)]

/-! ## The twelve steps -/

/-- **The twelve steps.** -/
def vkStepsT : List Stmt :=
  stepT 0 151 65 0 0 0 ⧺
  stepT 1 248 246 247 69 245 ⧺
  stepT 2 279 277 278 245 276 ⧺
  stepT 3 309 307 308 276 306 ⧺
  stepT 4 348 346 347 306 345 ⧺
  stepT 5 385 383 384 345 382 ⧺
  stepT 6 424 422 423 382 421 ⧺
  stepT 7 453 451 452 421 450 ⧺
  stepT 8 490 488 489 450 487 ⧺
  stepT 9 524 522 523 487 521 ⧺
  stepT 10 563 561 562 521 560 ⧺
  stepT 11 600 598 599 560 597

/-! ## The opening -/

/-- `eq(rho, z)` on the pack's four coordinates from `b`, a factor `1 + rho_i + z_i` each. -/
def eqLowT (b : ℕ) : List Stmt :=
  [.atom (.const (.n b) (word 1 0)), .atom (.load (.n (b + 1)) (.n 3) 0),
    .atom (.add (.n (b + 2)) (.n b) (.n (b + 1))), .atom (.load (.n (b + 3)) (.n 7) 0),
    .atom (.add (.n (b + 4)) (.n (b + 2)) (.n (b + 3)))] ⧺
  ((List.range 3).map fun j ↦
    let c := b + 5 + 6 * j
    [.atom (.const (.n c) (word 1 0)), .atom (.load (.n (c + 1)) (.n 3) (j + 1)),
      .atom (.add (.n (c + 2)) (.n c) (.n (c + 1))), .atom (.load (.n (c + 3)) (.n 7) (j + 1)),
      .atom (.add (.n (c + 4)) (.n (c + 2)) (.n (c + 3))),
      .atom (.mul (.n (c + 5)) (.n (if j = 0 then b + 4 else c - 1)) (.n (c + 4)))]).flatten

/-- **The opening up to the slices**: the `0`-bit grind's permutation (`gamma` at `636`), the
batch `last + gamma·(committed + gamma·in_value)`, `keccak_plain_rounds` over the pack (`644`),
`eq(rho, z)` (`669`), the last claim's point (`670`), the first record, the loop over the pack
coordinates (`verify_keccak_loop0`), the last record `opened` (`682`), the slot `z_vals·tau_g`
(`683`) and `keccak_plain_rounds` over it (`687`). -/
def vkOpenT : List Stmt :=
  [permA (permIns 0 [] 61) (.n 634) [.n 636, .n 637, .n 638],
    .atom (.load (.n 639) (.n 69) 264), .atom (.mul (.n 640) (.n 636) (.n 5)),
    .atom (.add (.n 641) (.n 66) (.n 640)), .atom (.mul (.n 642) (.n 636) (.n 641)),
    .atom (.add (.n 643) (.n 639) (.n 642)),
    .call fn_idx% «keccak_plain_rounds__L4» [.n 638, .n 635, .n 643, .n 7, .n 9]
      [.n 644, .n 645, .n 646]] ⧺
  eqLowT 647 ⧺
  [.atom (.load (.n 670) (.n 69) 266), .atom (.load (.n 644) (.n 54) 0),
    .atom (.load (.n 645) (.n 54) 1), .atom (.load (.n 646) (.n 54) 2),
    .atom (.const (.n 671) (word 1 0)), .atom (.load (.n 671) (.n 54) 3),
    .atom (.load (.n 669) (.n 54) 4), .atom (.const (.n 672) (word 1 0)),
    .atom (.add (.n 673) (.n 672) (.n 12)), .atom (.const (.n 674) (word 1 0)),
    .atom (.const (.n 675) (word 16 0)), .atom (.mul (.n 676) (.n 7) (.n 675)),
    .atom (.const (.n 677) (word 16 0)), .atom (.mul (.n 678) (.n 3) (.n 677)),
    .callIf (.n 673) fn_idx% «verify_keccak_loop0»
      [.n 674, .n 12, .n 54, .n 9, .n 676, .n 670, .n 678],
    .atom (.mul (.n 679) (.n 12) (.n 12)), .atom (.mul (.n 680) (.n 679) (.n 679)),
    .atom (.mul (.n 681) (.n 680) (.n 12)), .atom (.mul (.n 682) (.n 54) (.n 681)),
    .atom (.mul (.n 683) (.n 7) (.n 2)), .atom (.load (.n 684) (.n 682) 0),
    .atom (.load (.n 685) (.n 682) 1), .atom (.load (.n 686) (.n 682) 2),
    .call fn_idx% «keccak_plain_rounds__L6» [.n 684, .n 685, .n 686, .n 683, .n 9]
      [.n 687, .n 688, .n 689]]

/-- Read `z` of the slices from `b`: four reads of three values, then the permutation's three. -/
def slB (b z : ℕ) : ℕ := b + 15 * (z / 4) + 3 * (z % 4)

/-- The permutation after group `g` of four slices. -/
def slP (b g : ℕ) : ℕ := b + 15 * g + 12

/-- The token before group `g`. -/
def slTok (tok b g : ℕ) : ℕ := if g = 0 then tok else slP b (g - 1) + 2

/-- The rate cells of group `g`'s four reads. -/
def slCells (b g : ℕ) : List V :=
  ((List.range 4).map fun j ↦ [V.n (slB b (4 * g + j) + 1), .n (slB b (4 * g + j) + 2)]).flatten

/-- **The 64 slices**: read at the cursor and stored at `dst`, each group of four permuted (a full
queue) on the token before it, the padding run's zero `z` as the ninth word. -/
def slicesT (cur dst : V) (z tok b : ℕ) : List Stmt :=
  ((List.range 16).map fun g ↦
    ((List.range 4).map fun j ↦
      fsNextT cur (4 * g + j) (slB b (4 * g + j)) ⧺
        [.atom (.load (.n (slB b (4 * g + j))) dst (4 * g + j))]).flatten ++
    [permA (permIns 4 (slCells b g) z) (.n (slTok tok b g))
      [.n (slP b g), .n (slP b g + 1), .n (slP b g + 2)]]).flatten

/-! ## The shifts of the slices -/

/-- The values of level `t` (`level t j`), from the slices `src` at level `0`. -/
def foldVal (src : ℕ → ℕ) (b : ℕ) : ℕ → ℕ → ℕ
  | 0, j => src j
  | t + 1, j =>
    let n := 2 ^ (6 - t)
    b + 195 * t + 3 + 3 * (foldPos' t (j / (n / 2)) * (n / 2) + j % (n / 2)) + 2
where
  /-- A node's position in the order the guest folds them: `(p, b)` with `q = p + 2^t·b`. -/
  foldPos' (t q : ℕ) : ℕ := ((List.range (2 ^ (t + 1))).filter fun q' ↦
    t + 1 < 6 || shiftUsed.contains (q' / 2 + 2 ^ t * (q' % 2))).idxOf (q % 2 ^ t * 2 + q / 2 ^ t)

/-- **`fold_shifts`, level `t`** (`fold_node`) from `B`, the coordinate
`a_t` at `a·g^t`, `1 + a_t` at `B + 2`: each node `(1 + a_t)·x₀ + a_t·x₁`. -/
def foldLevelT (src : ℕ → ℕ) (b : ℕ) (a : V) (t : ℕ) : List Stmt :=
  let n := 2 ^ (6 - t)
  let B := b + 195 * t
  [.atom (.load (.n B) a t), .atom (.const (.n (B + 1)) (word 1 0)),
    .atom (.add (.n (B + 2)) (.n (B + 1)) (.n B))] ⧺
  ((List.range (2 ^ (t + 1))).filter (fun q' ↦
      t + 1 < 6 || shiftUsed.contains (q' / 2 + 2 ^ t * (q' % 2)))).zipIdx.flatMap fun (q', c) ↦
    let p := q' / 2
    let bb := q' % 2
    (List.range (n / 2)).flatMap fun k ↦
      let x0 := foldVal src b t (p * n + (2 * k + (n - 1) * bb) % n)
      let x1 := foldVal src b t (p * n + (2 * k + 1 + (n - 1) * bb) % n)
      let d := B + 3 + 3 * (c * (n / 2) + k)
      [.atom (.mul (.n d) (.n (B + 2)) (.n x0)), .atom (.mul (.n (d + 1)) (.n B) (.n x1)),
        .atom (.add (.n (d + 2)) (.n d) (.n (d + 1)))]

/-- **`fold_shifts`** over the six levels. -/
def foldT (src : ℕ → ℕ) (b : ℕ) (a : V) : List Stmt :=
  ((List.range 6).map (foldLevelT src b a)).flatten

/-! ## The check -/

/-- The slot's equality weight of slot `j` (`eqfT` from `930`). -/
def vkSlotW (j : ℕ) : ℕ := eqfVal 930 6 slotsUsed 5 j

/-- The inputs' lane weights from `b`, the last claim's segment weights at `w0`, `w1`: per lane
`w0·slot[l] + w1·slot[25 + l]`, copied. -/
def inLanesT (w0 w1 b : ℕ) : List Stmt :=
  ((List.range 25).map fun l ↦
    [.atom (.mul (.n (b + 4 * l)) (.n w0) (.n (vkSlotW l))),
      .atom (.mul (.n (b + 4 * l + 1)) (.n w1) (.n (vkSlotW (25 + l)))),
      .atom (.add (.n (b + 4 * l + 2)) (.n (b + 4 * l)) (.n (b + 4 * l + 1))),
      .atom (.copy (.n (b + 4 * l + 3)) (.n (b + 4 * l + 2)))]).flatten

/-- The inputs' lane weight `l`. -/
def inLaneV (l : ℕ) : ℕ := 1071 + 4 * l

/-- The shifts of the slices' values. -/
def vkSh (r : ℕ) : ℕ := foldVal (fun j ↦ 1169 + j) 1233 6 r

/-- The byte prefix `prefix[k]`, `1 ≤ k ≤ 8`, of `prefixT 2637`. -/
def prefixV (k : ℕ) : ℕ := 2666 + 32 * (k - 1)

/-- Byte `j` of the slices from `b` by Horner, its value at `b + 28`. -/
def byteT (b j : ℕ) : List Stmt :=
  .atom (.load (.n b) (.n 8) (8 * j + 7)) ::
  ((List.range 7).map fun u ↦
    let c := b + 4 * u + 1
    [.atom (.const (.n c) (word 2 0)), .atom (.mul (.n (c + 1)) (.n (c - 1)) (.n c)),
      .atom (.load (.n (c + 2)) (.n 8) (8 * j + 6 - u)),
      .atom (.add (.n (c + 3)) (.n (c + 1)) (.n (c + 2)))]).flatten

/-- **The byte prefixes** `prefix[k] = Σ_(z < 8k) x^z·s_z`, from `2637`. -/
def prefixT : List Stmt :=
  byteT 2637 0 ⧺ [.atom (.copy (.n 2666) (.n 2665))] ⧺
  ((List.range 7).map fun i ↦
    let b := 2667 + 32 * i
    byteT b (i + 1) ⧺
      [.atom (.const (.n (b + 29)) (word (2 ^ (8 * (i + 1))) 0)),
        .atom (.mul (.n (b + 30)) (.n (b + 28)) (.n (b + 29))),
        .atom (.add (.n (b + 31)) (.n (prefixV (i + 1))) (.n (b + 30)))]).flatten

/-- The committed outputs' lanes from `2895`, the segment's weight `2893`: per lane
`seg·slot[25 + l]` (copied: `outLaneV l`) and the lane words' sum `Σ_l lane·weights[l]`. -/
def outLanesT : List Stmt :=
  [.atom (.mul (.n 2895) (.n 2893) (.n (vkSlotW 25))), .atom (.copy (.n 2896) (.n 2895)),
    .atom (.load (.n 2897) (.n 4) 0), .atom (.mul (.n 2898) (.n 2895) (.n 2897))] ⧺
  ((List.range 24).map fun i ↦
    let b := 2899 + 5 * i
    [.atom (.mul (.n b) (.n 2893) (.n (vkSlotW (26 + i)))), .atom (.copy (.n (b + 1)) (.n b)),
      .atom (.load (.n (b + 2)) (.n 4) (i + 1)), .atom (.mul (.n (b + 3)) (.n b) (.n (b + 2))),
      .atom (.add (.n (b + 4)) (.n (if i = 0 then 2898 else b - 1)) (.n (b + 3)))]).flatten

/-- The committed outputs' lane `l` weight. -/
def outLaneV (l : ℕ) : ℕ := if l = 0 then 2896 else 2900 + 5 * (l - 1)

/-- The run `prefix[END] + prefix[FROM]` of bits `[FROM, END)` (`prefix[END]` from `0`). -/
def runT (fr en b : ℕ) : List Stmt × ℕ × ℕ :=
  if fr = 0 then ([], b, prefixV (en / 8))
  else ([.atom (.add (.n b) (.n (prefixV (en / 8))) (.n (prefixV (fr / 8))))], b + 1, b)

/-- A scaled weight `w·scale` (`w` alone at scale `1`). -/
def scaleT (w sc b : ℕ) : List Stmt × ℕ × ℕ :=
  if sc = 1 then ([], b, w)
  else ([.atom (.const (.n b) (word sc 0)), .atom (.mul (.n (b + 1)) (.n w) (.n b))], b + 2, b + 1)

/-- The output windows `ks` of a lane from `b`, the running sum at `acc`: per window its run,
its word weight loaded, scaled, times the run, added. Returns the statements, the next value and
the sum. -/
def vkOwinT : List ℕ → ℕ → Option ℕ → List Stmt × ℕ × ℕ
  | [], b, acc => ([], b, acc.getD 0)
  | k :: ks, b, acc =>
    let r := runT (owinFrom.getD k 0) (owinEnd.getD k 0) b
    let w := r.2.1
    let s := scaleT w (owinScale.getD k 0) (w + 1)
    let m := s.2.1
    let a := addOpt acc m (m + 1)
    let rest := vkOwinT ks a.2.1 (some a.2.2)
    (r.1 ++ [.atom (.load (.n w) (.n 4) (owinWord.getD k 0))] ++ s.1 ++
      [.atom (.mul (.n m) (.n s.2.2) (.n r.2.2))] ++ a.1 ++ rest.1, rest.2.1, rest.2.2)

/-- The windows of lane `l`. -/
def owinsOf (l : ℕ) : List ℕ := (List.range owinWord.length).filter fun k ↦ owinLane.getD k 0 = l

/-- The lanes with windows from `b`, the total at `tot`: per lane its windows' sum, times the
lane's weight, onto the total. -/
def owinLanesT : List ℕ → ℕ → ℕ → List Stmt × ℕ × ℕ
  | [], b, tot => ([], b, tot)
  | l :: ls, b, tot =>
    let w := vkOwinT (owinsOf l) b none
    let rest := owinLanesT ls (w.2.1 + 2) (w.2.1 + 1)
    (w.1 ++ [.atom (.mul (.n w.2.1) (.n (outLaneV l)) (.n w.2.2)),
      .atom (.add (.n (w.2.1 + 1)) (.n tot) (.n w.2.1))] ++ rest.1, rest.2.1, rest.2.2)

/-- The lanes with windows. -/
def owinLanes : List ℕ := (List.range 25).filter fun l ↦ owinsOf l ≠ []

/-- **The committed outputs' total** from `3019`: the lane words times `prefix[8]`, then the
windows. -/
def totalT : List Stmt × ℕ × ℕ :=
  let w := owinLanesT owinLanes 3020 3019
  (.atom (.mul (.n 3019) (.n 3018) (.n (prefixV 8))) :: w.1, w.2.1, w.2.2)

/-- **The flags** from `b`: `Σ_(v < N_FLAGS) weights[OUT + v]·slices[v]`. -/
def flagsT (b : ℕ) : List Stmt :=
  [.atom (.load (.n b) (.n 4) outWords), .atom (.load (.n (b + 1)) (.n 8) 0),
    .atom (.mul (.n (b + 2)) (.n b) (.n (b + 1)))] ⧺
  ((List.range (nFlags - 1)).map fun i ↦
    let c := b + 3 + 4 * i
    [.atom (.load (.n c) (.n 4) (outWords + i + 1)), .atom (.load (.n (c + 1)) (.n 8) (i + 1)),
      .atom (.mul (.n (c + 2)) (.n c) (.n (c + 1))),
      .atom (.add (.n (c + 3)) (.n (if i = 0 then b + 2 else c - 1)) (.n (c + 2)))]).flatten

/-- The flags' value. -/
def flagsV (b : ℕ) : ℕ := b + 2 + 4 * (nFlags - 1)

/-- An input window group's coefficient from `b`: `Σ_e weights[OUT + WORD_e]·slot[SLOT_e]`. -/
def coefT : List ℕ → ℕ → Option ℕ → List Stmt × ℕ × ℕ
  | [], b, acc => ([], b, acc.getD 0)
  | e :: es, b, acc =>
    let a := addOpt acc (b + 1) (b + 2)
    let rest := coefT es a.2.1 (some a.2.2)
    ([.atom (.load (.n b) (.n 4) (outWords + iwinWord.getD e 0)),
      .atom (.mul (.n (b + 1)) (.n b) (.n (vkSlotW (iwinSlot.getD e 0))))] ++ a.1 ++ rest.1,
      rest.2.1, rest.2.2)

/-- The input window groups `gs` from `b`, the running sum at `acc`. -/
def iwinT : List ℕ → ℕ → ℕ → List Stmt × ℕ × ℕ
  | [], b, acc => ([], b, acc)
  | g :: gs, b, acc =>
    let c := coefT (List.range' (iwinStart.getD g 0) (iwinStart.getD (g + 1) 0 - iwinStart.getD g 0))
      b none
    let r := runT (iwinFrom.getD g 0) (iwinEnd.getD g 0) c.2.1
    let s := scaleT c.2.2 (iwinScale.getD g 0) r.2.1
    let m := s.2.1
    let rest := iwinT gs (m + 2) (m + 1)
    (c.1 ++ r.1 ++ s.1 ++ [.atom (.mul (.n m) (.n s.2.2) (.n r.2.2)),
      .atom (.add (.n (m + 1)) (.n acc) (.n m))] ++ rest.1, rest.2.1, rest.2.2)

/-- **The input words' sum** from `3107`: the flags times the flag slot's weight, then the
window groups. -/
def inputsT : List Stmt × ℕ × ℕ :=
  let w := iwinT (List.range iwinFrom.length) 3227 3226
  (flagsT 3107 ++ .atom (.mul (.n 3226) (.n (vkSlotW flagSlotG)) (.n (flagsV 3107))) :: w.1,
    w.2.1, w.2.2)

/-- **The final check** from `930`: the slot's weights, the inputs' lanes, the shifts, `μ(z)`,
`keccak_form`, the prefixes, the committed outputs, the input words, the check, the return. -/
def vkFinT : List Stmt :=
  eqfT (.n 683) 0 6 slotsUsed 930 ⧺
  [.atom (.mul (.n 1063) (.n 670) (.n 12))] ⧺ eqfLevel0T (.n 1063) 0 1064 ⧺ inLanesT 1066 1067 1068 ⧺
  [.atom (.load (.n 1168) (.n 69) 268)] ⧺
  (List.range 64).map (fun z ↦ .atom (.load (.n (1169 + z)) (.n 8) z)) ⧺
  foldT (fun j ↦ 1169 + j) 1233 (.n 1168) ⧺
  eqfT (.n 7) 0 4 16 2331 ⧺
  dotLoadsT ((List.range 16).map (eqfVal 2331 4 16 3)) (.n 69) 270 2372 ⧺
  [.atom (.load (.n 2419) (.n 682) 3), .atom (.mul (.n 2420) (.n 2418) (.n 2419)),
    .atom (.load (.n 2421) (.n 69) 267)] ⧺
  (formAll (.n 2421) vkSh inLaneV 2422).1 ⧺
  [.atom (.mul (.n 2636) (.n 2420) (.n (formAll (.n 2421) vkSh inLaneV 2422).2.2))] ⧺
  prefixT ⧺ eqfLevel0T (.n 59) 0 2891 ⧺ outLanesT ⧺ totalT.1 ⧺ inputsT.1 ⧺
  [.atom (.load (.n 3332) (.n 682) 4), .atom (.mul (.n 3333) (.n 3332) (.n 636)),
    .atom (.mul (.n 3334) (.n 636) (.n inputsT.2.2)),
    .atom (.add (.n 3335) (.n totalT.2.2) (.n 3334)), .atom (.mul (.n 3336) (.n 3333) (.n 3335)),
    .atom (.add (.n 3337) (.n 2636) (.n 3336)), .atom (.assertEq (.n 3337) (.n 689)),
    .atom (.copy (.n 3338) (.n 929)), .atom (.const (.n 3339) (word 27 0)),
    .atom (.mul (.n 3340) (.n 688) (.n 3339)), .atom (.copy (.n 3341) (.n 3340)),
    .ret [.n 3338, .n 3341]]

/-! ## The template -/

/-- **`verify_keccak`'s body.** -/
def vkT : List Stmt :=
  vkHeadT ⧺ vkFirstT ⧺ vkStepsT ⧺ vkOpenT ⧺ slicesT (.n 688) (.n 8) 61 687 690 ⧺ vkFinT

end
end LeanVM.Guest.B1.VerifySub

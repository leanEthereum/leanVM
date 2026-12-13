/-
  Guest.Functions.KeccakGkr.VkT

  `verify_keccak`'s body as a template, section by section.
-/

module

public import Guest.Functions.KeccakGkr.LayerT
public import Guest.Functions.Eq.EqTree
public import Guest.Data.NameStrings
public import Guest.Data.Consts
import Guest.StmtsAppend

/-!
# `verify_keccak` as a template

The parameters are the values `0 .. 10`: the pointer `fs0`, the cursor, `tau_g`, `rho`, the weights
`weights`, `in_value`, `out_value`, `z_vals`, `slices`, `tabs`, `stream`. The sections, in order:

* `vkHeadT`: `pack_g` (`12`), `y_g`, the bits of `y` (pinned boolean), `step_g` (`28`) and
  `rem_g` (`42`) (`assert step_g⁸·rem_g = y_g`); the opening's rounds (`54`); the segment
  squeezed (`68`, one permutation from the five words loaded through `fs0`, a `0`-bit grind) and
  stored at `rho·g^τ`; the committed outputs' value read (`81`, its cells `82`, `83` left
  waiting);
* `vkFirstT`: the first claim's record (`claims`, `84`): `KC_KAPPA`, `KC_POINT`, the instance
  weights (`eqtreeT`, `copyWordsT`), `KC_LANES = weights`, the segment weights (`161`, `162`), the
  value;
* twelve steps: the claim's segment weights (`eqfLevel0T`, the first claim's from `vkFirstT`), its
  `ι` term (`flipsT`, `iotaSegT`), and `keccak_layer` (`stepTailT`), the first on the address of
  the segment's run (`stepT0`, `stepT`);
* `vkOpenT`: the `0`-bit grind and `gamma` (`650`, from the five words loaded through the last
  layer's pointer), the batch, `keccak_plain_rounds` over the pack, `eq(rho, z)` on the pack's
  coordinates, the opening's first record and its loop (`verify_keccak_loop0`),
  `keccak_plain_rounds` over the slot;
* `slicesT`: the 64 slices, a permutation per four, the first from the five words loaded through
  the slot rounds' pointer;
* `vkFinT`: the slot's equality weights (`eqfT`), the inputs' lane weights, the shifts of the
  slices (`foldT`), `μ(z)`, `keccak_form` (`formAll`), the byte prefixes of the slices
  (`prefixT`), the committed outputs' lanes and windows (`outLanesT`, `owinLanesT`), the input
  words' flags and windows (`flagsT`, `iwinT`), the check and the return.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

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
  else [.atom (.load (.n b) (.n 84) (22 * s + 5)), .atom (.load (.n (b + 1)) (.n b) i)]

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

/-- The call of step `s` from `b`: `keccak_layer` on the pointer `tok`, the waiting cells (step
`0`: the committed outputs' value, `82`, `83`), the cursor `cur` (step `0`: the stream's `1`, past
the value), the `ι` term `io` and the window table `9`; the claim `claims·g^(22 s)` (step `0`:
`claims`; else `cb·g^22`) and the next one `pn·g^22` (step `0`: `claims·g^22`); the returned
pointer and cursor at `b + 6`, `b + 7` (step `0`) or `b + 8`, `b + 9`. -/
def stepTailT (s b tok cur cb pn io : ℕ) : List Stmt :=
  if s = 0 then
    [.atom (.const (.n b) (word 2 0)), .atom (.mul (.n (b + 1)) (.n 1) (.n b)),
      .atom (.const (.n (b + 2)) (word 2 0)), .atom (.mul (.n (b + 3)) (.n 12) (.n (b + 2))),
      .atom (.const (.n (b + 4)) (word 4194304 0)), .atom (.mul (.n (b + 5)) (.n 84) (.n (b + 4))),
      .call fn_idx% «keccak_layer__L1»
        [.n tok, .n 82, .n 83, .n (b + 1), .n (b + 3), .n 28, .n 42, .n 84, .n (b + 5), .n io, .n 9,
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

/-- **Step `s ≥ 1`** from `b`: the claim's point, its segment weights (`eqtree_frame` of one
coordinate, `1 + r` at `b + 4`, `r` at `b + 5`), the flips, the `ι` term, the call. -/
def stepT (s b tok cur cb pn : ℕ) : List Stmt :=
  let c := flipsEnd s (b + 6)
  [.atom (.load (.n b) (.n 84) (22 * s + 2)), .atom (.mul (.n (b + 1)) (.n b) (.n 12))] ⧺
  eqfLevel0T (.n (b + 1)) 0 (b + 2) ⧺ flipsT s (b + 6) ⧺ iotaSegT s (b + 6) c (b + 4) (b + 5) ⧺
  stepTailT s (iotaSegEnd s c) tok cur cb pn (iotaSegEnd s c - 1)

/-- The value after step `s ≥ 1`. -/
def stepEnd (s b : ℕ) : ℕ := iotaSegEnd s (flipsEnd s (b + 6)) + stepTailSz s

/-- The value after the first step's `ι` term. -/
def step0I : ℕ := iotaSegEnd 0 (flipsEnd 0 165)

/-- **Step `0`** from `165`: the flips, the `ι` term on the first claim's segment weights (`161`,
`162`), the address of the segment's run (`step0I`) and the call. -/
def stepT0 : List Stmt :=
  flipsT 0 165 ⧺ iotaSegT 0 165 (flipsEnd 0 165) 161 162 ⧺ [addrT step0I (vRun 68 13)] ⧺
  stepTailT 0 (step0I + 1) step0I 0 0 0 (step0I - 1)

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

/-- The point `rho·g^4` (`56`) and the segment `point·pack_g` (`57`), the five loads through
`fs0` (`58`), the padding run at `63`, the permutation squeezing the segment coordinate (its run
from `68`), stored; the committed outputs' value read (`81`, its cells `82`, `83`). -/
def vkSegT : List Stmt :=
  [.atom (.const (.n 55) (word 16 0)), .atom (.mul (.n 56) (.n 3) (.n 55)),
    .atom (.mul (.n 57) (.n 56) (.n 12))] ⧺ stLoadT (.n 0) 58 ⧺ padRunT 63 ⧺
  [permA (rateIns 0 [] 64 ++ vRun 58 5) (vRun 68 13) 64,
    .atom (.load (.n 68) (.n 57) 0)] ⧺ fsNextT (.n 1) 0 81

/-- **The head.** -/
def vkHeadT : List Stmt := vkBitsT ⧺ vkRoundsT ⧺ vkSegT

/-- **The first claim's record**: `KC_VALUE` is `committed + segment_tree[1]·out_value`, the
segment's weights `1 + r`, `r` at `161`, `162` (`eqtree_frame` of one coordinate). -/
def vkFirstT : List Stmt :=
  [.atom (.hint (.alloc (.n 84) 286)), .atom (.const (.n 85) (word 1 0)),
    .atom (.load (.n 85) (.n 84) 1), .atom (.const (.n 86) (word 16 0)),
    .atom (.mul (.n 87) (.n 3) (.n 86)), .atom (.load (.n 87) (.n 84) 2),
    .atom (.hint (.alloc (.n 88) 30))] ⧺
  eqtreeT (.n 3) (.n 88) 0 89 4 ⧺ copyWordsT (.n 88) (.n 84) 14 6 143 16 ⧺
  [.atom (.load (.n 4) (.n 84) 3)] ⧺ eqfLevel0T (.n 57) 0 159 ⧺
  [.atom (.mul (.n 163) (.n 162) (.n 6)), .atom (.add (.n 164) (.n 81) (.n 163)),
    .atom (.load (.n 164) (.n 84) 0)]

/-! ## The twelve steps -/

/-- **The twelve steps.** -/
def vkStepsT : List Stmt :=
  stepT0 ⧺
  stepT 1 257 255 256 84 254 ⧺
  stepT 2 288 286 287 254 285 ⧺
  stepT 3 318 316 317 285 315 ⧺
  stepT 4 357 355 356 315 354 ⧺
  stepT 5 394 392 393 354 391 ⧺
  stepT 6 433 431 432 391 430 ⧺
  stepT 7 462 460 461 430 459 ⧺
  stepT 8 499 497 498 459 496 ⧺
  stepT 9 533 531 532 496 530 ⧺
  stepT 10 572 570 571 530 569 ⧺
  stepT 11 609 607 608 569 606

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

/-- **The opening up to the slices**: the five loads through the last layer's pointer (`643`), the
`0`-bit grind's permutation (`gamma` at `650`), the batch `last + gamma·(committed + gamma·in_value)`,
the address of `gamma`'s run (`668`), `keccak_plain_rounds` over the pack (`669`), `eq(rho, z)`
(`694`), the last claim's point (`695`), the first record, the loop over the pack coordinates
(`verify_keccak_loop0`), the last record `opened` (`707`), the slot `z_vals·tau_g` (`708`) and
`keccak_plain_rounds` over it (`712`). -/
def vkOpenT : List Stmt :=
  stLoadT (.n 643) 645 ⧺
  [permA (rateIns 0 [] 64 ++ vRun 645 5) (vRun 650 13) 64,
    .atom (.load (.n 663) (.n 84) 264), .atom (.mul (.n 664) (.n 650) (.n 5)),
    .atom (.add (.n 665) (.n 81) (.n 664)), .atom (.mul (.n 666) (.n 650) (.n 665)),
    .atom (.add (.n 667) (.n 663) (.n 666)), addrT 668 (vRun 650 13),
    .call fn_idx% «keccak_plain_rounds__L4» [.n 668, .n 644, .n 667, .n 7, .n 9]
      [.n 669, .n 670, .n 671]] ⧺
  eqLowT 672 ⧺
  [.atom (.load (.n 695) (.n 84) 266), .atom (.load (.n 669) (.n 54) 0),
    .atom (.load (.n 670) (.n 54) 1), .atom (.load (.n 671) (.n 54) 2),
    .atom (.const (.n 696) (word 1 0)), .atom (.load (.n 696) (.n 54) 3),
    .atom (.load (.n 694) (.n 54) 4), .atom (.const (.n 697) (word 1 0)),
    .atom (.add (.n 698) (.n 697) (.n 12)), .atom (.const (.n 699) (word 1 0)),
    .atom (.const (.n 700) (word 16 0)), .atom (.mul (.n 701) (.n 7) (.n 700)),
    .atom (.const (.n 702) (word 16 0)), .atom (.mul (.n 703) (.n 3) (.n 702)),
    .callIf (.n 698) fn_idx% «verify_keccak_loop0»
      [.n 699, .n 12, .n 54, .n 9, .n 701, .n 695, .n 703],
    .atom (.mul (.n 704) (.n 12) (.n 12)), .atom (.mul (.n 705) (.n 704) (.n 704)),
    .atom (.mul (.n 706) (.n 705) (.n 12)), .atom (.mul (.n 707) (.n 54) (.n 706)),
    .atom (.mul (.n 708) (.n 7) (.n 2)), .atom (.load (.n 709) (.n 707) 0),
    .atom (.load (.n 710) (.n 707) 1), .atom (.load (.n 711) (.n 707) 2),
    .call fn_idx% «keccak_plain_rounds__L6» [.n 709, .n 710, .n 711, .n 708, .n 9]
      [.n 712, .n 713, .n 714]]

/-- Group `g` of four slices' first value from `b`: group `0` holds the five loads through the
pointer too. -/
def slG (b g : ℕ) : ℕ := if g = 0 then b else b + 30 + 25 * (g - 1)

/-- Read `z` of the slices from `b`: three values each. -/
def slB (b z : ℕ) : ℕ := slG b (z / 4) + 3 * (z % 4)

/-- The run of the permutation after group `g` of four slices. -/
def slP (b g : ℕ) : ℕ := if g = 0 then b + 17 else slG b g + 12

/-- The capacity group `g`'s permutation reads: the five loaded words, then the run before's cells
`8..12`. -/
def slCap (b g : ℕ) : List V := if g = 0 then vRun (b + 12) 5 else vRun (slP b (g - 1) + 8) 5

/-- The rate cells of group `g`'s four reads. -/
def slCells (b g : ℕ) : List V :=
  ((List.range 4).map fun j ↦ [V.n (slB b (4 * g + j) + 1), .n (slB b (4 * g + j) + 2)]).flatten

/-- **The 64 slices**: read at the cursor and stored at `dst`, each group of four permuted (a full
queue) on the capacity before it, the first group's from the five words loaded through `ptr`. -/
def slicesT (cur dst ptr : V) (b : ℕ) : List Stmt :=
  ((List.range 16).map fun g ↦
    ((List.range 4).map fun j ↦
      fsNextT cur (4 * g + j) (slB b (4 * g + j)) ⧺
        [.atom (.load (.n (slB b (4 * g + j))) dst (4 * g + j))]).flatten ++
    (if g = 0 then stLoadT ptr (b + 12) else []) ++
    [permA (slCells b g ++ slCap b g) (vRun (slP b g) 13) 64]).flatten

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

/-- The slot's equality weight of slot `j` (`eqfT` from `1120`). -/
def vkSlotW (j : ℕ) : ℕ := eqfVal 1120 6 slotsUsed 5 j

/-- The inputs' lane weights from `b`, the last claim's segment weights at `w0`, `w1`: per lane
`w0·slot[l] + w1·slot[25 + l]`, copied. -/
def inLanesT (w0 w1 b : ℕ) : List Stmt :=
  ((List.range 25).map fun l ↦
    [.atom (.mul (.n (b + 4 * l)) (.n w0) (.n (vkSlotW l))),
      .atom (.mul (.n (b + 4 * l + 1)) (.n w1) (.n (vkSlotW (25 + l)))),
      .atom (.add (.n (b + 4 * l + 2)) (.n (b + 4 * l)) (.n (b + 4 * l + 1))),
      .atom (.copy (.n (b + 4 * l + 3)) (.n (b + 4 * l + 2)))]).flatten

/-- The inputs' lane weight `l`. -/
def inLaneV (l : ℕ) : ℕ := 1261 + 4 * l

/-- The shifts of the slices' values. -/
def vkSh (r : ℕ) : ℕ := foldVal (fun j ↦ 1359 + j) 1423 6 r

/-- The byte prefix `prefix[k]`, `k ≤ 8`, of `prefixT`: `prefix[0] = 0` at `2827`. -/
def prefixV (k : ℕ) : ℕ := if k = 0 then 2827 else 2857 + 32 * (k - 1)

/-- Byte `j` of the slices from `b` by Horner, its value at `b + 28`. -/
def byteT (b j : ℕ) : List Stmt :=
  .atom (.load (.n b) (.n 8) (8 * j + 7)) ::
  ((List.range 7).map fun u ↦
    let c := b + 4 * u + 1
    [.atom (.const (.n c) (word 2 0)), .atom (.mul (.n (c + 1)) (.n (c - 1)) (.n c)),
      .atom (.load (.n (c + 2)) (.n 8) (8 * j + 6 - u)),
      .atom (.add (.n (c + 3)) (.n (c + 1)) (.n (c + 2)))]).flatten

/-- **The byte prefixes** `prefix[k] = Σ_(z < 8k) x^z·s_z`, from `2827`. -/
def prefixT : List Stmt :=
  [.atom (.const (.n 2827) 0)] ⧺ byteT 2828 0 ⧺ [.atom (.copy (.n 2857) (.n 2856))] ⧺
  ((List.range 7).map fun i ↦
    let b := 2858 + 32 * i
    byteT b (i + 1) ⧺
      [.atom (.const (.n (b + 29)) (word (2 ^ (8 * (i + 1))) 0)),
        .atom (.mul (.n (b + 30)) (.n (b + 28)) (.n (b + 29))),
        .atom (.add (.n (b + 31)) (.n (prefixV (i + 1))) (.n (b + 30)))]).flatten

/-- The committed outputs' lanes from `3082`, the segment's weight `161`: per lane
`seg·slot[25 + l]` (copied: `outLaneV l`) and the lane words' sum `Σ_l lane·weights[l]`. -/
def outLanesT : List Stmt :=
  [.atom (.mul (.n 3082) (.n 161) (.n (vkSlotW 25))), .atom (.copy (.n 3083) (.n 3082)),
    .atom (.load (.n 3084) (.n 4) 0), .atom (.mul (.n 3085) (.n 3082) (.n 3084))] ⧺
  ((List.range 24).map fun i ↦
    let b := 3086 + 5 * i
    [.atom (.mul (.n b) (.n 161) (.n (vkSlotW (26 + i)))), .atom (.copy (.n (b + 1)) (.n b)),
      .atom (.load (.n (b + 2)) (.n 4) (i + 1)), .atom (.mul (.n (b + 3)) (.n b) (.n (b + 2))),
      .atom (.add (.n (b + 4)) (.n (if i = 0 then 3085 else b - 1)) (.n (b + 3)))]).flatten

/-- The committed outputs' lane `l` weight. -/
def outLaneV (l : ℕ) : ℕ := if l = 0 then 3083 else 3087 + 5 * (l - 1)

/-- The run `prefix[END] + prefix[FROM]` of bits `[FROM, END)` into `b`. -/
def runT (fr en b : ℕ) : Stmt := .atom (.add (.n b) (.n (prefixV (en / 8))) (.n (prefixV (fr / 8))))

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
    let s := scaleT b (owinScale.getD k 0) (b + 1)
    let r := s.2.1
    let m := r + 1
    let a := addOpt acc m (m + 1)
    let rest := vkOwinT ks a.2.1 (some a.2.2)
    (.atom (.load (.n b) (.n 4) (owinWord.getD k 0)) :: s.1 ++
      [runT (owinFrom.getD k 0) (owinEnd.getD k 0) r, .atom (.mul (.n m) (.n s.2.2) (.n r))] ++ a.1 ++
      rest.1, rest.2.1, rest.2.2)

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

/-- **The committed outputs' total** from `3216`: the lane words times `prefix[8]`, then the
windows. -/
def totalT : List Stmt × ℕ × ℕ :=
  let w := owinLanesT owinLanes 3207 3206
  (.atom (.mul (.n 3206) (.n 3205) (.n (prefixV 8))) :: w.1, w.2.1, w.2.2)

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
    let s := scaleT c.2.2 (iwinScale.getD g 0) c.2.1
    let r := s.2.1
    let m := r + 1
    let rest := iwinT gs (m + 2) (m + 1)
    (c.1 ++ s.1 ++ [runT (iwinFrom.getD g 0) (iwinEnd.getD g 0) r,
      .atom (.mul (.n m) (.n s.2.2) (.n r)), .atom (.add (.n (m + 1)) (.n acc) (.n m))] ++ rest.1,
      rest.2.1, rest.2.2)

/-- **The input words' sum** from `3304`: the flags times the flag slot's weight, then the
window groups. -/
def inputsT : List Stmt × ℕ × ℕ :=
  let w := iwinT (List.range iwinFrom.length) (flagsV 3304 + 2) (flagsV 3304 + 1)
  (flagsT 3304 ++
      .atom (.mul (.n (flagsV 3304 + 1)) (.n (vkSlotW flagSlotG)) (.n (flagsV 3304))) :: w.1,
    w.2.1, w.2.2)

/-- The first value after the input words' sum. -/
def vkE : ℕ := inputsT.2.1

/-- **The final check** from `1120`: the slot's weights, the inputs' lanes, the shifts, `μ(z)`,
`keccak_form`, the prefixes, the committed outputs, the input words, the check, the return. -/
def vkFinT : List Stmt :=
  eqfT (.n 708) 0 6 slotsUsed 1120 ⧺
  [.atom (.mul (.n 1253) (.n 695) (.n 12))] ⧺ eqfLevel0T (.n 1253) 0 1254 ⧺ inLanesT 1256 1257 1258 ⧺
  [.atom (.load (.n 1358) (.n 84) 268)] ⧺
  (List.range 64).map (fun z ↦ .atom (.load (.n (1359 + z)) (.n 8) z)) ⧺
  foldT (fun j ↦ 1359 + j) 1423 (.n 1358) ⧺
  eqfT (.n 7) 0 4 16 2521 ⧺
  dotLoadsT ((List.range 16).map (eqfVal 2521 4 16 3)) (.n 84) 270 2562 ⧺
  [.atom (.load (.n 2609) (.n 707) 3), .atom (.mul (.n 2610) (.n 2608) (.n 2609)),
    .atom (.load (.n 2611) (.n 84) 267)] ⧺
  (formAll (.n 2611) vkSh inLaneV 2612).1 ⧺
  [.atom (.mul (.n 2826) (.n 2610) (.n (formAll (.n 2611) vkSh inLaneV 2612).2.2))] ⧺
  prefixT ⧺ outLanesT ⧺ totalT.1 ⧺ inputsT.1 ⧺
  [.atom (.load (.n vkE) (.n 707) 4), .atom (.mul (.n (vkE + 1)) (.n vkE) (.n 650)),
    .atom (.mul (.n (vkE + 2)) (.n 650) (.n inputsT.2.2)),
    .atom (.add (.n (vkE + 3)) (.n totalT.2.2) (.n (vkE + 2))),
    .atom (.mul (.n (vkE + 4)) (.n (vkE + 1)) (.n (vkE + 3))),
    .atom (.add (.n (vkE + 5)) (.n 2826) (.n (vkE + 4))), .atom (.assertEq (.n (vkE + 5)) (.n 714)),
    addrT (vkE + 6) (vRun (slP 715 15) 13), .atom (.copy (.n (vkE + 7)) (.n (vkE + 6))),
    .atom (.const (.n (vkE + 8)) (word 27 0)),
    .atom (.mul (.n (vkE + 9)) (.n 713) (.n (vkE + 8))), .atom (.copy (.n (vkE + 10)) (.n (vkE + 9))),
    .ret [.n (vkE + 7), .n (vkE + 10)]]

/-! ## The template -/

/-- **`verify_keccak`'s body.** -/
def vkT : List Stmt :=
  vkHeadT ⧺ vkFirstT ⧺ vkStepsT ⧺ vkOpenT ⧺ slicesT (.n 713) (.n 8) (.n 712) 715 ⧺ vkFinT

end
end LeanVM.Guest.Functions.VerifySub

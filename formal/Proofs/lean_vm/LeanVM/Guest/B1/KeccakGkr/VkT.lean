/-
  LeanVM.Guest.B1.KeccakGkr.VkT

  `verify_keccak`'s body as a template, section by section.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.LayerT
public import LeanVM.Guest.B1.Eq.EqTree
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.Data.Consts
import LeanVM.Core.StmtsAppend
import LeanVM.Guest.KernelLit
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_keccak»

/-!
# `verify_keccak` as a template

The parameters are the values `0 .. 10`: the pointer `fs0`, the cursor, `tau_g`, `rho`, the weights
`weights`, `in_value`, `out_value`, `z_vals`, `slices`, `tabs`, `stream`. The sections, in order:

* `vkHeadT`: `pack_g`, `y_g`, the bits of `y` (pinned boolean), `step_g` (`step_g@2`) and
  `rem_g` (`rem_g@3`) (`assert step_g⁸·rem_g = y_g`); the opening's `rounds`; the segment
  squeezed (its run from `seg_run`, one permutation from the five words loaded through `fs0`, a `0`-bit grind) and
  stored at `rho·g^τ`; the committed outputs' value read (`committed`, its two cells left waiting);
* `vkFirstT`: the first claim's record (`claims`): `KC_KAPPA`, `KC_POINT`, the instance
  weights (`eqtreeT`, `copyWordsT`), `KC_LANES = weights`, the segment weights (`seg_w[0]`, `seg_w[1]`), the
  value;
* twelve steps: the claim's segment weights (`eqfLevel0T`, the first claim's from `vkFirstT`), its
  `ι` term (`flipsT`, `iotaSegT`), and `keccak_layer` (`stepTailT`), the first on the address of
  the segment's run (`stepT0`, `stepT`);
* `vkOpenT`: the `0`-bit grind and `gamma` (from the five words loaded through the last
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

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "verify_keccak"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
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

/-- A scaled weight `w·scale` (`w` alone at scale `1`). -/
def scaleT (w sc b : ℕ) : List Stmt × ℕ × ℕ :=
  if sc = 1 then ([], b, w)
  else ([.atom (.const (.n b) (word sc 0)), .atom (.mul (.n (b + 1)) (.n w) (.n b))], b + 2, b + 1)

/-- The windows `ks` of a first claim's flip from `b`, onto the value `acc`: per window its word weight loaded and
scaled, added. Returns the statements, the next value and the sum's. -/
def flip0Sum : List ℕ → ℕ → ℕ → List Stmt × ℕ × ℕ
  | [], b, acc => ([], b, acc)
  | k :: ks, b, acc =>
    let s := scaleT b (owinScale.getD k 0) (b + 1)
    let rest := flip0Sum ks (s.2.1 + 1) s.2.1
    (.atom (.load (.n b) (.n v% "weights") (owinWord.getD k 0)) :: s.1 ++
      .atom (.add (.n s.2.1) (.n acc) (.n s.2.2)) :: rest.1, rest.2.1, rest.2.2)

/-- The first claim's flip `i` from `b`: lane `0`'s word weight plus each window's scaled word
weight, times `x^(2^i - 1)`. -/
def flip0T (i b : ℕ) : List Stmt :=
  let r := flip0Sum (owinsAt (2 ^ i - 1)) (b + 1) b
  [.atom (.load (.n b) (.n v% "weights") 0)] ⧺ r.1 ⧺
  [.atom (.const (.n r.2.1) (word (2 ^ (2 ^ i - 1)) 0)),
    .atom (.mul (.n (r.2.1 + 1)) (.n r.2.2) (.n r.2.1))]

/-- The size of flip `i`'s block: the first claim's `flip0T`'s, a later claim's `2`. -/
def flipSz (s i : ℕ) : ℕ := if s = 0 then (flip0Sum (owinsAt (2 ^ i - 1)) 1 0).2.1 + 2 else 2

/-- Flip `i` of step `s` from `b`: the first claim's (`flip0T`), a later claim's from its record
(`KC_FLIPS`). -/
def flipT (s i b : ℕ) : List Stmt :=
  if s = 0 then flip0T i b
  else [.atom (.load (.n b) (.n v% "claims") (22 * s + 5)), .atom (.load (.n (b + 1)) (.n b) i)]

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
`0`: the committed outputs' value, `committed_cell[0]`, `committed_cell[1]`), the cursor `cur` (step `0`: the stream's
`1`, past the value), the `ι` term `io` and the window table `9`; the claim `claims·g^(22 s)` (step `0`: `claims`; else
`cb·g^22`) and the next one `pn·g^22` (step `0`: `claims·g^22`); the returned pointer and cursor at `b + 6`, `b + 7`
(step `0`) or `b + 8`, `b + 9`. -/
def stepTailT (s b tok cur cb pn io : ℕ) : List Stmt :=
  if s = 0 then
    [.atom (.const (.n b) (word 2 0)), .atom (.mul (.n (b + 1)) (.n v% "cursor@1") (.n b)),
      .atom (.const (.n (b + 2)) (word 2 0)), .atom (.mul (.n (b + 3)) (.n v% "pack_g") (.n (b + 2))),
      .atom (.const (.n (b + 4)) (word 4194304 0)), .atom (.mul (.n (b + 5)) (.n v% "claims") (.n (b + 4))),
      .call fn_idx% «keccak_layer__L1»
        [.n tok, .n v% "committed_cell[0]", .n v% "committed_cell[1]", .n (b + 1), .n (b + 3), .n v% "step_g@2",
          .n v% "rem_g@3", .n v% "claims", .n (b + 5), .n io, .n v% "stream"]
        [.n (b + 6), .n (b + 7)]]
  else
    [.atom (.const (.n b) (word 0 0)), .atom (.const (.n (b + 1)) (word 0 0)),
      .atom (.const (.n (b + 2)) (word 2 0)), .atom (.mul (.n (b + 3)) (.n v% "pack_g") (.n (b + 2))),
      .atom (.const (.n (b + 4)) (word 4194304 0)), .atom (.mul (.n (b + 5)) (.n cb) (.n (b + 4))),
      .atom (.const (.n (b + 6)) (word 4194304 0)), .atom (.mul (.n (b + 7)) (.n pn) (.n (b + 6))),
      .call fn_idx% «keccak_layer__L0»
        [.n tok, .n b, .n (b + 1), .n cur, .n (b + 3), .n v% "step_g@2", .n v% "rem_g@3", .n (b + 5), .n (b + 7), .n io,
          .n v% "stream"]
        [.n (b + 8), .n (b + 9)]]

/-- **Step `s ≥ 1`** from `b`: the claim's point, its segment weights (`eqtree_frame` of one
coordinate, `1 + r` at `b + 4`, `r` at `b + 5`), the flips, the `ι` term, the call. -/
def stepT (s b tok cur cb pn : ℕ) : List Stmt :=
  let c := flipsEnd s (b + 6)
  [.atom (.load (.n b) (.n v% "claims") (22 * s + 2)), .atom (.mul (.n (b + 1)) (.n b) (.n v% "pack_g"))] ⧺
  eqfLevel0T (.n (b + 1)) 0 (b + 2) ⧺ flipsT s (b + 6) ⧺ iotaSegT s (b + 6) c (b + 4) (b + 5) ⧺
  stepTailT s (iotaSegEnd s c) tok cur cb pn (iotaSegEnd s c - 1)

/-- The value after step `s ≥ 1`. -/
def stepEnd (s b : ℕ) : ℕ := iotaSegEnd s (flipsEnd s (b + 6)) + 10

/-- The value after the first step's `ι` term. -/
def step0I : ℕ := iotaSegEnd 0 (flipsEnd 0 v% "flips")

/-- **Step `0`** from `flips`: the flips, the `ι` term on the first claim's segment weights (`seg_w[0]`,
`seg_w[1]`), the address of the segment's run (`step0I`) and the call. -/
def stepT0 : List Stmt :=
  flipsT 0 v% "flips" ⧺ iotaSegT 0 v% "flips" (flipsEnd 0 v% "flips") v% "seg_w[0]" v% "seg_w[1]" ⧺
      [addrT step0I (vRun v% "seg_run" 12)] ⧺
  stepTailT 0 (step0I + 1) step0I 0 0 0 (step0I - 1)

/-! ## The head -/

/-- `pack_g`, `y_g`, the bits of `y` (pinned boolean), `step_g = g^⌊y/8⌋`, `rem_g = g^(y % 8)`
and their check `step_g⁸·rem_g = y_g`. -/
def vkBitsT : List Stmt :=
  [.atom (.const (.n v% "pack_g~0") (word 8070450532247928836 0)),
    .atom (.mul (.n v% "pack_g") (.n v% "tau_g") (.n v% "pack_g~0")),
    .atom (.const (.n v% "s4#0") (word 2 0)), .atom (.mul (.n v% "s4#1") (.n v% "pack_g") (.n v% "s4#0")),
    .atom (.hint (.bitsExp (.n v% "s4#1") 5 (.stack [.n v% "y_bits[0]", .n v% "y_bits[1]", .n v% "y_bits[2]",
        .n v% "y_bits[3]", .n v% "y_bits[4]"]))),
    .atom (.mul (.n v% "y_bits[0]") (.n v% "y_bits[0]") (.n v% "y_bits[0]")),
    .atom (.mul (.n v% "y_bits[1]") (.n v% "y_bits[1]") (.n v% "y_bits[1]")),
    .atom (.mul (.n v% "y_bits[2]") (.n v% "y_bits[2]") (.n v% "y_bits[2]")),
    .atom (.mul (.n v% "y_bits[3]") (.n v% "y_bits[3]") (.n v% "y_bits[3]")),
    .atom (.mul (.n v% "y_bits[4]") (.n v% "y_bits[4]") (.n v% "y_bits[4]")),
    .atom (.const (.n v% "step_g@1~0") (word 1 0)), .atom (.const (.n v% "step_g@1~1") (word 3 0)),
    .atom (.mul (.n v% "step_g@1~2") (.n v% "y_bits[3]") (.n v% "step_g@1~1")),
    .atom (.add (.n v% "step_g@1") (.n v% "step_g@1~0") (.n v% "step_g@1~2")),
    .atom (.const (.n v% "step_g@2~0") (word 1 0)), .atom (.const (.n v% "step_g@2~1") (word 5 0)),
    .atom (.mul (.n v% "step_g@2~2") (.n v% "y_bits[4]") (.n v% "step_g@2~1")),
    .atom (.add (.n v% "step_g@2~3") (.n v% "step_g@2~0") (.n v% "step_g@2~2")),
    .atom (.mul (.n v% "step_g@2") (.n v% "step_g@1") (.n v% "step_g@2~3")),
    .atom (.const (.n v% "rem_g@1~0") (word 1 0)), .atom (.const (.n v% "rem_g@1~1") (word 3 0)),
    .atom (.mul (.n v% "rem_g@1~2") (.n v% "y_bits[0]") (.n v% "rem_g@1~1")),
    .atom (.add (.n v% "rem_g@1") (.n v% "rem_g@1~0") (.n v% "rem_g@1~2")),
    .atom (.const (.n v% "rem_g@2~0") (word 1 0)), .atom (.const (.n v% "rem_g@2~1") (word 5 0)),
    .atom (.mul (.n v% "rem_g@2~2") (.n v% "y_bits[1]") (.n v% "rem_g@2~1")),
    .atom (.add (.n v% "rem_g@2~3") (.n v% "rem_g@2~0") (.n v% "rem_g@2~2")),
    .atom (.mul (.n v% "rem_g@2") (.n v% "rem_g@1") (.n v% "rem_g@2~3")),
    .atom (.const (.n v% "rem_g@3~0") (word 1 0)), .atom (.const (.n v% "rem_g@3~1") (word 17 0)),
    .atom (.mul (.n v% "rem_g@3~2") (.n v% "y_bits[2]") (.n v% "rem_g@3~1")),
    .atom (.add (.n v% "rem_g@3~3") (.n v% "rem_g@3~0") (.n v% "rem_g@3~2")),
    .atom (.mul (.n v% "rem_g@3") (.n v% "rem_g@2") (.n v% "rem_g@3~3")),
    .atom (.mul (.n v% "s10#0") (.n v% "step_g@2") (.n v% "step_g@2")),
    .atom (.mul (.n v% "s10#1") (.n v% "s10#0") (.n v% "s10#0")),
    .atom (.mul (.n v% "s10#2") (.n v% "s10#1") (.n v% "s10#1")),
    .atom (.mul (.n v% "s10#3") (.n v% "s10#2") (.n v% "rem_g@3")),
    .atom (.const (.n v% "s10#4") (word 2 0)), .atom (.mul (.n v% "s10#5") (.n v% "pack_g") (.n v% "s10#4")),
    .atom (.assertEq (.n v% "s10#3") (.n v% "s10#5"))]

/-- The opening's rounds, `(pack_g·g)^OPEN_SLOTS` words. -/
def vkRoundsT : List Stmt :=
  [.atom (.const (.n v% "rounds~0") (word 2 0)), .atom (.mul (.n v% "rounds~1") (.n v% "pack_g") (.n v% "rounds~0")),
    .atom (.mul (.n v% "rounds~2") (.n v% "rounds~1") (.n v% "rounds~1")),
    .atom (.mul (.n v% "rounds~3") (.n v% "rounds~2") (.n v% "rounds~2")),
    .atom (.mul (.n v% "rounds~4") (.n v% "rounds~3") (.n v% "rounds~1")),
    .atom (.hint (.allocDyn (.n v% "rounds") (.n v% "rounds~4")))]

/-- The point `rho·g^4` (`point`) and the segment `point·pack_g` (`segment`), the five loads through
`fs0` (from `seg_cap`), the padding run at `pad[0]`, the permutation squeezing the segment coordinate (its run
from `seg_run`), stored; the committed outputs' value read (`committed`, its two cells `committed_cell`). -/
def vkSegT : List Stmt :=
  [.atom (.const (.n v% "point~0") (word 16 0)), .atom (.mul (.n v% "point") (.n v% "rho") (.n v% "point~0")),
    .atom (.mul (.n v% "segment") (.n v% "point") (.n v% "pack_g"))] ⧺ stLoadT (.n v% "fs0") v% "seg_cap" ⧺
        padRunT v% "pad[0]" ⧺
  [permA (rateIns 0 [] v% "pad[1]" ++ vRun v% "seg_cap" 4) (vRun v% "seg_run" 12)] ⧺
      challengeT (.n v% "seg_run") (.n v% "seg_run[1]") v% "seg_r~0" ⧺
  [.atom (.load (.n v% "seg_r") (.n v% "segment") 0)] ⧺ fsNextT (.n v% "cursor@1") 0 v% "committed"

/-- **The head.** -/
def vkHeadT : List Stmt := vkBitsT ⧺ vkRoundsT ⧺ vkSegT

/-- **The first claim's record**: `KC_VALUE` is `committed + segment_tree[1]·out_value`, the
segment's weights `1 + r`, `r` at `seg_w[0]`, `seg_w[1]` (`eqtree_frame` of one coordinate). -/
def vkFirstT : List Stmt :=
  [.atom (.hint (.alloc (.n v% "claims") 286)), .atom (.const (.n v% "kappa") (word 1 0)),
    .atom (.load (.n v% "kappa") (.n v% "claims") 1), .atom (.const (.n v% "kc_point~0") (word 16 0)),
    .atom (.mul (.n v% "kc_point") (.n v% "rho") (.n v% "kc_point~0")),
    .atom (.load (.n v% "kc_point") (.n v% "claims") 2),
    .atom (.hint (.alloc (.n v% "inst_tree") 30))] ⧺
  eqtreeT (.n v% "rho") (.n v% "inst_tree") 0 v% "inst_tree~0" 4 ⧺
      copyWordsT (.n v% "inst_tree") (.n v% "claims") 14 6 v% "inst_w" 16 ⧺
  [.atom (.load (.n v% "weights") (.n v% "claims") 3)] ⧺ eqfLevel0T (.n v% "segment") 0 v% "seg_w[0]~0" ⧺
  [.atom (.mul (.n v% "first_value~0") (.n v% "seg_w[1]") (.n v% "out_value")),
    .atom (.add (.n v% "first_value") (.n v% "committed") (.n v% "first_value~0")),
    .atom (.load (.n v% "first_value") (.n v% "claims") 0)]

/-! ## The twelve steps -/

/-- Where step `s ≥ 1` starts: past step `s - 1`. -/
def stepB : ℕ → ℕ
  | 0 => 0
  | 1 => step0I + 9
  | s + 2 => stepEnd (s + 1) (stepB (s + 1))

theorem stepB_succ : ∀ {s : ℕ}, 1 ≤ s → stepB (s + 1) = stepEnd s (stepB s)
  | _ + 1, _ => rfl

/-- The value a step's claim pointer is computed from: `claims` for step `0`, for step `s ≥ 1` the next claim's
pointer in step `s - 1`, `claims·g^(22 s)`. -/
def claimV (s : ℕ) : ℕ := if s = 0 then v% "claims" else stepB s - 3

/-- Step `s ≥ 1` on what step `s - 1` returns, the pointer and the cursor its last two values. -/
def stepS (s : ℕ) : List Stmt :=
  stepT s (stepB s) (stepB s - 2) (stepB s - 1) (claimV (s - 1)) (claimV s)

/-- **The twelve steps.** -/
def vkStepsT : List Stmt := stepT0 ⧺ ((List.range' 1 11).map stepS).flatten

theorem mem_stepT0 {st : Stmt} (h : st ∈ stepT0) : st ∈ vkStepsT := List.mem_append_left _ h

theorem mem_stepS {s : ℕ} (h1 : 1 ≤ s) (hs : s < 12) {st : Stmt} (h : st ∈ stepS s) : st ∈ vkStepsT :=
  List.mem_append_right _ (List.mem_flatten.2
    ⟨_, List.mem_map.2 ⟨s, List.mem_range'_1.2 (by omega), rfl⟩, h⟩)

/-! ## The opening -/

/-- `eq(rho, z)` on the pack's four coordinates from `b`, a factor `1 + rho_i + z_i` each. -/
def eqLowT (b : ℕ) : List Stmt :=
  [.atom (.const (.n b) (word 1 0)), .atom (.load (.n (b + 1)) (.n v% "rho") 0),
    .atom (.add (.n (b + 2)) (.n b) (.n (b + 1))), .atom (.load (.n (b + 3)) (.n v% "z_vals") 0),
    .atom (.add (.n (b + 4)) (.n (b + 2)) (.n (b + 3)))] ⧺
  ((List.range 3).map fun j ↦
    let c := b + 5 + 6 * j
    [.atom (.const (.n c) (word 1 0)), .atom (.load (.n (c + 1)) (.n v% "rho") (j + 1)),
      .atom (.add (.n (c + 2)) (.n c) (.n (c + 1))), .atom (.load (.n (c + 3)) (.n v% "z_vals") (j + 1)),
      .atom (.add (.n (c + 4)) (.n (c + 2)) (.n (c + 3))),
      .atom (.mul (.n (c + 5)) (.n (if j = 0 then b + 4 else c - 1)) (.n (c + 4)))]).flatten

/-- **The opening up to the slices**: the five loads through the last layer's pointer (`layers_fs`), the
`0`-bit grind's permutation and `gamma`, the batch `last + gamma·(committed + gamma·in_value)`,
the address of `gamma`'s run (`fs0@13~4`), `keccak_plain_rounds` over the pack (from `fs0@13`), `eq(rho, z)`
(`pack_eq`), the last claim's point (`last_point`), the first record, the loop over the pack coordinates
(`verify_keccak_loop0`), the last record `opened`, the slot `z_vals·tau_g` (`slot_z`) and
`keccak_plain_rounds` over it (from `slot_fs`). -/
def vkOpenT : List Stmt :=
  stLoadT (.n v% "layers_fs") v% "gamma_cap" ⧺
  [permA (rateIns 0 [] v% "pad[1]" ++ vRun v% "gamma_cap" 4) (vRun v% "gamma_run" 12)] ⧺
      challengeT (.n v% "gamma_run") (.n v% "gamma_run[1]") v% "gamma~0" ⧺
  [.atom (.load (.n v% "last_value") (.n v% "claims") 264), .atom (.mul (.n v% "value@1~0") (.n v% "gamma")
      (.n v% "in_value")),
    .atom (.add (.n v% "value@1~1") (.n v% "committed") (.n v% "value@1~0")),
    .atom (.mul (.n v% "value@1~2") (.n v% "gamma") (.n v% "value@1~1")),
    .atom (.add (.n v% "value@1") (.n v% "last_value") (.n v% "value@1~2")),
    addrT v% "fs0@13~4" (vRun v% "gamma_run" 12),
    .call fn_idx% «keccak_plain_rounds__L4» [.n v% "fs0@13~4", .n v% "cursor@13", .n v% "value@1", .n v% "z_vals"]
      [.n v% "fs0@13", .n v% "cursor@14", .n v% "value@2"]] ⧺
  eqLowT v% "pack_eq~0" ⧺
  [.atom (.load (.n v% "last_point") (.n v% "claims") 266), .atom (.load (.n v% "fs0@13") (.n v% "rounds") 0),
    .atom (.load (.n v% "cursor@14") (.n v% "rounds") 1), .atom (.load (.n v% "value@2") (.n v% "rounds") 2),
    .atom (.const (.n v% "rec_one") (word 1 0)), .atom (.load (.n v% "rec_one") (.n v% "rounds") 3),
    .atom (.load (.n v% "pack_eq") (.n v% "rounds") 4), .atom (.const (.n v% "s45#0") (word 1 0)),
    .atom (.add (.n v% "s45#1") (.n v% "s45#0") (.n v% "pack_g")), .atom (.const (.n v% "s45#2") (word 1 0)),
    .atom (.const (.n v% "s45#3") (word 16 0)), .atom (.mul (.n v% "s45#4") (.n v% "z_vals") (.n v% "s45#3")),
    .atom (.const (.n v% "s45#5") (word 16 0)), .atom (.mul (.n v% "s45#6") (.n v% "rho") (.n v% "s45#5")),
    .callIf (.n v% "s45#1") fn_idx% «verify_keccak_loop0»
      [.n v% "s45#2", .n v% "pack_g", .n v% "rounds", .n v% "s45#4", .n v% "last_point", .n v% "s45#6"],
    .atom (.mul (.n v% "opened~0") (.n v% "pack_g") (.n v% "pack_g")),
    .atom (.mul (.n v% "opened~1") (.n v% "opened~0") (.n v% "opened~0")),
    .atom (.mul (.n v% "opened~2") (.n v% "opened~1") (.n v% "pack_g")),
    .atom (.mul (.n v% "opened") (.n v% "rounds") (.n v% "opened~2")),
    .atom (.mul (.n v% "slot_z") (.n v% "z_vals") (.n v% "tau_g")),
    .atom (.load (.n v% "opened_fs") (.n v% "opened") 0),
    .atom (.load (.n v% "sp@2~4") (.n v% "opened") 1), .atom (.load (.n v% "opened_value") (.n v% "opened") 2),
    .call fn_idx% «keccak_plain_rounds__L6» [.n v% "opened_fs", .n v% "sp@2~4", .n v% "opened_value", .n v% "slot_z"]
      [.n v% "slot_fs", .n v% "slot_cursor", .n v% "final_claim"]]

/-- Group `g` of four slices' first value from `b`: group `0` holds the five loads through the
pointer too. -/
def slG (b g : ℕ) : ℕ := if g = 0 then b else b + 54 + 49 * (g - 1)

/-- Read `z` of the slices from `b`: nine values each (`fsNextT`). -/
def slB (b z : ℕ) : ℕ := slG b (z / 4) + 9 * (z % 4)

/-- The run of the permutation after group `g` of four slices. -/
def slP (b g : ℕ) : ℕ := if g = 0 then b + 41 else slG b g + 36

/-- The capacity group `g`'s permutation reads: the five loaded words, then the run before's cells
`8..12`. -/
def slCap (b g : ℕ) : List V := if g = 0 then vRun (b + 36) 4 else vRun (slP b (g - 1) + 8) 4

/-- The rate cells of group `g`'s four reads. -/
def slCells (b g : ℕ) : List V :=
  ((List.range 4).map fun j ↦ [V.n (slB b (4 * g + j) + 6), .n (slB b (4 * g + j) + 8)]).flatten

/-- **The 64 slices**: read at the cursor and stored at `dst`, each group of four permuted (a full
queue) on the capacity before it, the first group's from the five words loaded through `ptr`. -/
def slicesT (cur dst ptr : V) (b : ℕ) : List Stmt :=
  ((List.range 16).map fun g ↦
    ((List.range 4).map fun j ↦
      fsNextT cur (4 * g + j) (slB b (4 * g + j)) ⧺
        [.atom (.load (.n (slB b (4 * g + j))) dst (4 * g + j))]).flatten ++
    (if g = 0 then stLoadT ptr (b + 36) else []) ++
    [permA (slCells b g ++ slCap b g) (vRun (slP b g) 12)]).flatten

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

/-- The slot's equality weight of slot `j` (`eqfT` from `slot_w`). -/
def vkSlotW (j : ℕ) : ℕ := eqfVal v% "slot_w" 6 slotsUsed 5 j

/-- The inputs' lane weights from `b`, the last claim's segment weights at `w0`, `w1`: per lane
`w0·slot[l] + w1·slot[25 + l]`, copied. -/
def inLanesT (w0 w1 b : ℕ) : List Stmt :=
  ((List.range 25).map fun l ↦
    [.atom (.mul (.n (b + 4 * l)) (.n w0) (.n (vkSlotW l))),
      .atom (.mul (.n (b + 4 * l + 1)) (.n w1) (.n (vkSlotW (25 + l)))),
      .atom (.add (.n (b + 4 * l + 2)) (.n (b + 4 * l)) (.n (b + 4 * l + 1))),
      .atom (.copy (.n (b + 4 * l + 3)) (.n (b + 4 * l + 2)))]).flatten

/-- The inputs' lane weight `l`. -/
def inLaneV (l : ℕ) : ℕ := v% "in_lane" + 4 * l

/-- The shifts of the slices' values. -/
def vkSh (r : ℕ) : ℕ := foldVal (fun j ↦ v% "slice_val" + j) v% "shifts" 6 r

/-- The byte prefix `prefix[k]`, `k ≤ 8`, of `prefixT`: `prefix[0] = 0` at `prefix[0]`. -/
def prefixV (k : ℕ) : ℕ := if k = 0 then v% "prefix[0]" else v% "prefix[1]" + 32 * (k - 1)

/-- Byte `j` of the slices from `b` by Horner, its value at `b + 28`. -/
def byteT (b j : ℕ) : List Stmt :=
  .atom (.load (.n b) (.n v% "slices") (8 * j + 7)) ::
  ((List.range 7).map fun u ↦
    let c := b + 4 * u + 1
    [.atom (.const (.n c) (word 2 0)), .atom (.mul (.n (c + 1)) (.n (c - 1)) (.n c)),
      .atom (.load (.n (c + 2)) (.n v% "slices") (8 * j + 6 - u)),
      .atom (.add (.n (c + 3)) (.n (c + 1)) (.n (c + 2)))]).flatten

/-- **The byte prefixes** `prefix[k] = Σ_(z < 8k) x^z·s_z`, from `prefix[0]`. -/
def prefixT : List Stmt :=
  [.atom (.const (.n v% "prefix[0]") 0)] ⧺ byteT v% "byte[0]" 0 ⧺
      [.atom (.copy (.n v% "prefix[1]") (.n v% "byte[0]~end"))] ⧺
  ((List.range 7).map fun i ↦
    let b := v% "byte[1]" + 32 * i
    byteT b (i + 1) ⧺
      [.atom (.const (.n (b + 29)) (word (2 ^ (8 * (i + 1))) 0)),
        .atom (.mul (.n (b + 30)) (.n (b + 28)) (.n (b + 29))),
        .atom (.add (.n (b + 31)) (.n (prefixV (i + 1))) (.n (b + 30)))]).flatten

/-- The committed outputs' lanes from `out_lane[0]~0`, the segment's weight `seg_w[0]`: per lane
`seg·slot[25 + l]` (copied: `outLaneV l`) and the lane words' sum `Σ_l lane·weights[l]`. -/
def outLanesT : List Stmt :=
  [.atom (.mul (.n v% "out_lane[0]~0") (.n v% "seg_w[0]") (.n (vkSlotW 25))),
    .atom (.copy (.n v% "out_lane[0]") (.n v% "out_lane[0]~0")),
    .atom (.load (.n v% "out_word[0]") (.n v% "weights") 0), .atom (.mul (.n v% "out_sum[0]") (.n v% "out_lane[0]~0")
        (.n v% "out_word[0]"))] ⧺
  ((List.range 24).map fun i ↦
    let b := v% "out_lane[1]~0" + 5 * i
    [.atom (.mul (.n b) (.n v% "seg_w[0]") (.n (vkSlotW (26 + i)))), .atom (.copy (.n (b + 1)) (.n b)),
      .atom (.load (.n (b + 2)) (.n v% "weights") (i + 1)), .atom (.mul (.n (b + 3)) (.n b) (.n (b + 2))),
      .atom (.add (.n (b + 4)) (.n (if i = 0 then v% "out_sum[0]" else b - 1)) (.n (b + 3)))]).flatten

/-- The committed outputs' lane `l` weight. -/
def outLaneV (l : ℕ) : ℕ := if l = 0 then v% "out_lane[0]" else v% "out_lane[1]" + 5 * (l - 1)

/-- The run `prefix[END] + prefix[FROM]` of bits `[FROM, END)` into `b`. -/
def runT (fr en b : ℕ) : Stmt := .atom (.add (.n b) (.n (prefixV (en / 8))) (.n (prefixV (fr / 8))))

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
    (.atom (.load (.n b) (.n v% "weights") (owinWord.getD k 0)) :: s.1 ++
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

/-- **The committed outputs' total** from `out_total`: the lane words times `prefix[8]`, then the
windows. -/
def totalT : List Stmt × ℕ × ℕ :=
  let w := owinLanesT owinLanes v% "out_win" v% "out_total"
  (.atom (.mul (.n v% "out_total") (.n v% "out_sum") (.n (prefixV 8))) :: w.1, w.2.1, w.2.2)

/-- **The flags** from `b`: `Σ_(v < N_FLAGS) weights[OUT + v]·slices[v]`. -/
def flagsT (b : ℕ) : List Stmt :=
  [.atom (.load (.n b) (.n v% "weights") outWords), .atom (.load (.n (b + 1)) (.n v% "slices") 0),
    .atom (.mul (.n (b + 2)) (.n b) (.n (b + 1)))] ⧺
  ((List.range (nFlags - 1)).map fun i ↦
    let c := b + 3 + 4 * i
    [.atom (.load (.n c) (.n v% "weights") (outWords + i + 1)), .atom (.load (.n (c + 1)) (.n v% "slices") (i + 1)),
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
    ([.atom (.load (.n b) (.n v% "weights") (outWords + iwinWord.getD e 0)),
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

/-- The first value after `totalT`. -/
kernel_lit compiled vkTotalEnd : ℕ := totalT.2.1

/-- **The input words' sum**, from `vkTotalEnd`: the flags times the flag slot's weight, then the
window groups. -/
def inputsT : List Stmt × ℕ × ℕ :=
  let w := iwinT (List.range iwinFrom.length) (flagsV vkTotalEnd + 2) (flagsV vkTotalEnd + 1)
  (flagsT vkTotalEnd ++
      .atom (.mul (.n (flagsV vkTotalEnd + 1)) (.n (vkSlotW flagSlotG)) (.n (flagsV vkTotalEnd))) :: w.1,
    w.2.1, w.2.2)

/-- The first value after the input words' sum. -/
def vkE : ℕ := inputsT.2.1

/-- **The final check** up to the checked value `vkE + 5`: the slot's weights, the inputs' lanes, the shifts, `μ(z)`,
`keccak_form`, the prefixes, the committed outputs, the input words. -/
def vkFinA : List Stmt :=
  eqfT (.n v% "slot_z") 0 6 slotsUsed v% "slot_w" ⧺
  [.atom (.mul (.n v% "last_seg") (.n v% "last_point") (.n v% "pack_g"))] ⧺
      eqfLevel0T (.n v% "last_seg") 0 v% "last_seg_w[0]~0" ⧺ inLanesT v% "last_seg_w[0]" v% "last_seg_w[1]"
      v% "in_lane~0" ⧺
  [.atom (.load (.n v% "slice_point") (.n v% "claims") 268)] ⧺
  (List.range 64).map (fun z ↦ .atom (.load (.n (v% "slice_val" + z)) (.n v% "slices") z)) ⧺
  foldT (fun j ↦ v% "slice_val" + j) v% "shifts" (.n v% "slice_point") ⧺
  eqfT (.n v% "z_vals") 0 4 16 v% "pack_w" ⧺
  dotLoadsT ((List.range 16).map (eqfVal v% "pack_w" 4 16 3)) (.n v% "claims") 270 v% "pack_value~0" ⧺
  [.atom (.load (.n v% "opened_eq") (.n v% "opened") 3), .atom (.mul (.n v% "mu_z") (.n v% "pack_value")
      (.n v% "opened_eq")),
    .atom (.load (.n v% "kc_lanes") (.n v% "claims") 267)] ⧺
  (formAll (.n v% "kc_lanes") vkSh inLaneV v% "form").1 ⧺
  [.atom (.mul (.n v% "form_value") (.n v% "mu_z") (.n (formAll (.n v% "kc_lanes") vkSh inLaneV v% "form").2.2))] ⧺
  prefixT ⧺ outLanesT ⧺ totalT.1 ⧺ inputsT.1 ⧺
  [.atom (.load (.n vkE) (.n v% "opened") 4), .atom (.mul (.n (vkE + 1)) (.n vkE) (.n v% "gamma")),
    .atom (.mul (.n (vkE + 2)) (.n v% "gamma") (.n inputsT.2.2)),
    .atom (.add (.n (vkE + 3)) (.n totalT.2.2) (.n (vkE + 2))),
    .atom (.mul (.n (vkE + 4)) (.n (vkE + 1)) (.n (vkE + 3))),
    .atom (.add (.n (vkE + 5)) (.n v% "form_value") (.n (vkE + 4)))]

/-- The check and the return. -/
def vkFinTail : List Stmt :=
  [.atom (.assertEq (.n (vkE + 5)) (.n v% "final_claim")), addrT (vkE + 6) (vRun (slP v% "slice" 15) 12),
    .atom (.copy (.n (vkE + 7)) (.n (vkE + 6))), .atom (.const (.n (vkE + 8)) (word 27 0)),
    .atom (.mul (.n (vkE + 9)) (.n v% "slot_cursor") (.n (vkE + 8))), .atom (.copy (.n (vkE + 10)) (.n (vkE + 9))),
    .atom (.copy (.n (vkE + 11)) (.n (slP v% "slice" 15 + 15))),
    .ret [.n (vkE + 7), .n (vkE + 10), .n (vkE + 11)]]

/-- **The final check.** -/
def vkFinT : List Stmt := vkFinA ⧺ vkFinTail

/-! ## The template -/

/-- **`verify_keccak`'s body.** -/
def vkT : List Stmt :=
  vkHeadT ⧺ vkFirstT ⧺ vkStepsT ⧺ vkOpenT ⧺ slicesT (.n v% "slot_cursor") (.n v% "slices") (.n v% "slot_fs")
      v% "slice" ⧺
    challengeT (.n (slP v% "slice" 15)) (.n (slP v% "slice" 15 + 1)) (slP v% "slice" 15 + 12) ⧺ vkFinT

/-- A statement of the head is a statement of the template. -/
theorem mem_vkT_head {s : Stmt} (hs : s ∈ vkHeadT) : s ∈ vkT := by
  unfold vkT
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ hs)))))

end
end LeanVM.Guest.B1.VerifySub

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

/-!
# `verify_keccak` as a template

The parameters are the values `0 .. 10`: the pointer `fs0`, the cursor, `tau_g`, `rho`, the weights
`weights`, `in_value`, `out_value`, `z_vals`, `slices`, `tabs`, `stream`. The sections, in order:

* `vkHeadT`: `pack_g` (`11`), `y_g`, the bits of `y` (pinned boolean), `step_g` (`27`) and
  `rem_g` (`41`) (`assert step_g⁸·rem_g = y_g`); the opening's rounds (`53`); the segment
  squeezed (its run from `67`, one permutation from the five words loaded through `fs0`, a `0`-bit grind) and
  stored at `rho·g^τ`; the committed outputs' value read (`83`, its cells `89`, `91` left
  waiting);
* `vkFirstT`: the first claim's record (`claims`, `92`): `KC_KAPPA`, `KC_POINT`, the instance
  weights (`eqtreeT`, `copyWordsT`), `KC_LANES = weights`, the segment weights (`169`, `170`), the
  value;
* twelve steps: the claim's segment weights (`eqfLevel0T`, the first claim's from `vkFirstT`), its
  `ι` term (`flipsT`, `iotaSegT`), and `keccak_layer` (`stepTailT`), the first on the address of
  the segment's run (`stepT0`, `stepT`);
* `vkOpenT`: the `0`-bit grind and `gamma` (`627`, from the five words loaded through the last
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
    (.atom (.load (.n b) (.n 4) (owinWord.getD k 0)) :: s.1 ++
      .atom (.add (.n s.2.1) (.n acc) (.n s.2.2)) :: rest.1, rest.2.1, rest.2.2)

/-- The first claim's flip `i` from `b`: lane `0`'s word weight plus each window's scaled word
weight, times `x^(2^i - 1)`. -/
def flip0T (i b : ℕ) : List Stmt :=
  let r := flip0Sum (owinsAt (2 ^ i - 1)) (b + 1) b
  [.atom (.load (.n b) (.n 4) 0)] ⧺ r.1 ⧺
  [.atom (.const (.n r.2.1) (word (2 ^ (2 ^ i - 1)) 0)),
    .atom (.mul (.n (r.2.1 + 1)) (.n r.2.2) (.n r.2.1))]

/-- The size of flip `i`'s block: the first claim's `flip0T`'s, a later claim's `2`. -/
def flipSz (s i : ℕ) : ℕ := if s = 0 then (flip0Sum (owinsAt (2 ^ i - 1)) 1 0).2.1 + 2 else 2

/-- Flip `i` of step `s` from `b`: the first claim's (`flip0T`), a later claim's from its record
(`KC_FLIPS`). -/
def flipT (s i b : ℕ) : List Stmt :=
  if s = 0 then flip0T i b
  else [.atom (.load (.n b) (.n 92) (22 * s + 5)), .atom (.load (.n (b + 1)) (.n b) i)]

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
`0`: the committed outputs' value, `89`, `91`), the cursor `cur` (step `0`: the stream's `1`, past
the value), the `ι` term `io` and the window table `9`; the claim `claims·g^(22 s)` (step `0`:
`claims`; else `cb·g^22`) and the next one `pn·g^22` (step `0`: `claims·g^22`); the returned
pointer and cursor at `b + 6`, `b + 7` (step `0`) or `b + 8`, `b + 9`. -/
def stepTailT (s b tok cur cb pn io : ℕ) : List Stmt :=
  if s = 0 then
    [.atom (.const (.n b) (word 2 0)), .atom (.mul (.n (b + 1)) (.n 1) (.n b)),
      .atom (.const (.n (b + 2)) (word 2 0)), .atom (.mul (.n (b + 3)) (.n 11) (.n (b + 2))),
      .atom (.const (.n (b + 4)) (word 4194304 0)), .atom (.mul (.n (b + 5)) (.n 92) (.n (b + 4))),
      .call fn_idx% «keccak_layer__L1»
        [.n tok, .n 89, .n 91, .n (b + 1), .n (b + 3), .n 27, .n 41, .n 92, .n (b + 5), .n io, .n 9]
        [.n (b + 6), .n (b + 7)]]
  else
    [.atom (.const (.n b) (word 0 0)), .atom (.const (.n (b + 1)) (word 0 0)),
      .atom (.const (.n (b + 2)) (word 2 0)), .atom (.mul (.n (b + 3)) (.n 11) (.n (b + 2))),
      .atom (.const (.n (b + 4)) (word 4194304 0)), .atom (.mul (.n (b + 5)) (.n cb) (.n (b + 4))),
      .atom (.const (.n (b + 6)) (word 4194304 0)), .atom (.mul (.n (b + 7)) (.n pn) (.n (b + 6))),
      .call fn_idx% «keccak_layer__L0»
        [.n tok, .n b, .n (b + 1), .n cur, .n (b + 3), .n 27, .n 41, .n (b + 5), .n (b + 7), .n io,
          .n 9]
        [.n (b + 8), .n (b + 9)]]

/-- **Step `s ≥ 1`** from `b`: the claim's point, its segment weights (`eqtree_frame` of one
coordinate, `1 + r` at `b + 4`, `r` at `b + 5`), the flips, the `ι` term, the call. -/
def stepT (s b tok cur cb pn : ℕ) : List Stmt :=
  let c := flipsEnd s (b + 6)
  [.atom (.load (.n b) (.n 92) (22 * s + 2)), .atom (.mul (.n (b + 1)) (.n b) (.n 11))] ⧺
  eqfLevel0T (.n (b + 1)) 0 (b + 2) ⧺ flipsT s (b + 6) ⧺ iotaSegT s (b + 6) c (b + 4) (b + 5) ⧺
  stepTailT s (iotaSegEnd s c) tok cur cb pn (iotaSegEnd s c - 1)

/-- The value after step `s ≥ 1`. -/
def stepEnd (s b : ℕ) : ℕ := iotaSegEnd s (flipsEnd s (b + 6)) + 10

/-- The value after the first step's `ι` term. -/
def step0I : ℕ := iotaSegEnd 0 (flipsEnd 0 173)

/-- **Step `0`** from `173`: the flips, the `ι` term on the first claim's segment weights (`169`,
`170`), the address of the segment's run (`step0I`) and the call. -/
def stepT0 : List Stmt :=
  flipsT 0 173 ⧺ iotaSegT 0 173 (flipsEnd 0 173) 169 170 ⧺ [addrT step0I (vRun 67 13)] ⧺
  stepTailT 0 (step0I + 1) step0I 0 0 0 (step0I - 1)

/-! ## The head -/

/-- `pack_g`, `y_g`, the bits of `y` (pinned boolean), `step_g = g^⌊y/8⌋`, `rem_g = g^(y % 8)`
and their check `step_g⁸·rem_g = y_g`. -/
def vkBitsT : List Stmt :=
  [.atom (.const (.n 10) (word 8070450532247928836 0)), .atom (.mul (.n 11) (.n 2) (.n 10)),
    .atom (.const (.n 12) (word 2 0)), .atom (.mul (.n 13) (.n 11) (.n 12)),
    .atom (.hint (.bitsExp (.n 13) 5 (.stack [.n 14, .n 15, .n 16, .n 17, .n 18]))),
    .atom (.mul (.n 14) (.n 14) (.n 14)), .atom (.mul (.n 15) (.n 15) (.n 15)),
    .atom (.mul (.n 16) (.n 16) (.n 16)), .atom (.mul (.n 17) (.n 17) (.n 17)),
    .atom (.mul (.n 18) (.n 18) (.n 18)),
    .atom (.const (.n 19) (word 1 0)), .atom (.const (.n 20) (word 3 0)),
    .atom (.mul (.n 21) (.n 17) (.n 20)), .atom (.add (.n 22) (.n 19) (.n 21)),
    .atom (.const (.n 23) (word 1 0)), .atom (.const (.n 24) (word 5 0)),
    .atom (.mul (.n 25) (.n 18) (.n 24)), .atom (.add (.n 26) (.n 23) (.n 25)),
    .atom (.mul (.n 27) (.n 22) (.n 26)),
    .atom (.const (.n 28) (word 1 0)), .atom (.const (.n 29) (word 3 0)),
    .atom (.mul (.n 30) (.n 14) (.n 29)), .atom (.add (.n 31) (.n 28) (.n 30)),
    .atom (.const (.n 32) (word 1 0)), .atom (.const (.n 33) (word 5 0)),
    .atom (.mul (.n 34) (.n 15) (.n 33)), .atom (.add (.n 35) (.n 32) (.n 34)),
    .atom (.mul (.n 36) (.n 31) (.n 35)),
    .atom (.const (.n 37) (word 1 0)), .atom (.const (.n 38) (word 17 0)),
    .atom (.mul (.n 39) (.n 16) (.n 38)), .atom (.add (.n 40) (.n 37) (.n 39)),
    .atom (.mul (.n 41) (.n 36) (.n 40)),
    .atom (.mul (.n 42) (.n 27) (.n 27)), .atom (.mul (.n 43) (.n 42) (.n 42)),
    .atom (.mul (.n 44) (.n 43) (.n 43)), .atom (.mul (.n 45) (.n 44) (.n 41)),
    .atom (.const (.n 46) (word 2 0)), .atom (.mul (.n 47) (.n 11) (.n 46)),
    .atom (.assertEq (.n 45) (.n 47))]

/-- The opening's rounds, `(pack_g·g)^OPEN_SLOTS` words. -/
def vkRoundsT : List Stmt :=
  [.atom (.const (.n 48) (word 2 0)), .atom (.mul (.n 49) (.n 11) (.n 48)),
    .atom (.mul (.n 50) (.n 49) (.n 49)), .atom (.mul (.n 51) (.n 50) (.n 50)),
    .atom (.mul (.n 52) (.n 51) (.n 49)), .atom (.hint (.allocDyn (.n 53) (.n 52)))]

/-- The point `rho·g^4` (`55`) and the segment `point·pack_g` (`56`), the five loads through
`fs0` (from `57`), the padding run at `62`, the permutation squeezing the segment coordinate (its run
from `67`), stored; the committed outputs' value read (`83`, its cells `89`, `91`). -/
def vkSegT : List Stmt :=
  [.atom (.const (.n 54) (word 16 0)), .atom (.mul (.n 55) (.n 3) (.n 54)),
    .atom (.mul (.n 56) (.n 55) (.n 11))] ⧺ stLoadT (.n 0) 57 ⧺ padRunT 62 ⧺
  [permA (rateIns 0 [] 63 ++ vRun 57 5) (vRun 67 13)] ⧺ challengeT (.n 67) (.n 68) 80 ⧺
  [.atom (.load (.n 82) (.n 56) 0)] ⧺ fsNextT (.n 1) 0 83

/-- **The head.** -/
def vkHeadT : List Stmt := vkBitsT ⧺ vkRoundsT ⧺ vkSegT

/-- **The first claim's record**: `KC_VALUE` is `committed + segment_tree[1]·out_value`, the
segment's weights `1 + r`, `r` at `169`, `170` (`eqtree_frame` of one coordinate). -/
def vkFirstT : List Stmt :=
  [.atom (.hint (.alloc (.n 92) 286)), .atom (.const (.n 93) (word 1 0)),
    .atom (.load (.n 93) (.n 92) 1), .atom (.const (.n 94) (word 16 0)),
    .atom (.mul (.n 95) (.n 3) (.n 94)), .atom (.load (.n 95) (.n 92) 2),
    .atom (.hint (.alloc (.n 96) 30))] ⧺
  eqtreeT (.n 3) (.n 96) 0 97 4 ⧺ copyWordsT (.n 96) (.n 92) 14 6 151 16 ⧺
  [.atom (.load (.n 4) (.n 92) 3)] ⧺ eqfLevel0T (.n 56) 0 167 ⧺
  [.atom (.mul (.n 171) (.n 170) (.n 6)), .atom (.add (.n 172) (.n 83) (.n 171)),
    .atom (.load (.n 172) (.n 92) 0)]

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
def claimV (s : ℕ) : ℕ := if s = 0 then 92 else stepB s - 3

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
  [.atom (.const (.n b) (word 1 0)), .atom (.load (.n (b + 1)) (.n 3) 0),
    .atom (.add (.n (b + 2)) (.n b) (.n (b + 1))), .atom (.load (.n (b + 3)) (.n 7) 0),
    .atom (.add (.n (b + 4)) (.n (b + 2)) (.n (b + 3)))] ⧺
  ((List.range 3).map fun j ↦
    let c := b + 5 + 6 * j
    [.atom (.const (.n c) (word 1 0)), .atom (.load (.n (c + 1)) (.n 3) (j + 1)),
      .atom (.add (.n (c + 2)) (.n c) (.n (c + 1))), .atom (.load (.n (c + 3)) (.n 7) (j + 1)),
      .atom (.add (.n (c + 4)) (.n (c + 2)) (.n (c + 3))),
      .atom (.mul (.n (c + 5)) (.n (if j = 0 then b + 4 else c - 1)) (.n (c + 4)))]).flatten

/-- **The opening up to the slices**: the five loads through the last layer's pointer (`605`), the
`0`-bit grind's permutation (`gamma` at `627`), the batch `last + gamma·(committed + gamma·in_value)`,
the address of `gamma`'s run (`633`), `keccak_plain_rounds` over the pack (from `634`), `eq(rho, z)`
(`659`), the last claim's point (`660`), the first record, the loop over the pack coordinates
(`verify_keccak_loop0`), the last record `opened` (`672`), the slot `z_vals·tau_g` (`673`) and
`keccak_plain_rounds` over it (from `677`). -/
def vkOpenT : List Stmt :=
  stLoadT (.n 605) 607 ⧺
  [permA (rateIns 0 [] 63 ++ vRun 607 5) (vRun 612 13)] ⧺ challengeT (.n 612) (.n 613) 625 ⧺
  [.atom (.load (.n 628) (.n 92) 264), .atom (.mul (.n 629) (.n 627) (.n 5)),
    .atom (.add (.n 630) (.n 83) (.n 629)), .atom (.mul (.n 631) (.n 627) (.n 630)),
    .atom (.add (.n 632) (.n 628) (.n 631)), addrT 633 (vRun 612 13),
    .call fn_idx% «keccak_plain_rounds__L4» [.n 633, .n 606, .n 632, .n 7]
      [.n 634, .n 635, .n 636]] ⧺
  eqLowT 637 ⧺
  [.atom (.load (.n 660) (.n 92) 266), .atom (.load (.n 634) (.n 53) 0),
    .atom (.load (.n 635) (.n 53) 1), .atom (.load (.n 636) (.n 53) 2),
    .atom (.const (.n 661) (word 1 0)), .atom (.load (.n 661) (.n 53) 3),
    .atom (.load (.n 659) (.n 53) 4), .atom (.const (.n 662) (word 1 0)),
    .atom (.add (.n 663) (.n 662) (.n 11)), .atom (.const (.n 664) (word 1 0)),
    .atom (.const (.n 665) (word 16 0)), .atom (.mul (.n 666) (.n 7) (.n 665)),
    .atom (.const (.n 667) (word 16 0)), .atom (.mul (.n 668) (.n 3) (.n 667)),
    .callIf (.n 663) fn_idx% «verify_keccak_loop0»
      [.n 664, .n 11, .n 53, .n 666, .n 660, .n 668],
    .atom (.mul (.n 669) (.n 11) (.n 11)), .atom (.mul (.n 670) (.n 669) (.n 669)),
    .atom (.mul (.n 671) (.n 670) (.n 11)), .atom (.mul (.n 672) (.n 53) (.n 671)),
    .atom (.mul (.n 673) (.n 7) (.n 2)), .atom (.load (.n 674) (.n 672) 0),
    .atom (.load (.n 675) (.n 672) 1), .atom (.load (.n 676) (.n 672) 2),
    .call fn_idx% «keccak_plain_rounds__L6» [.n 674, .n 675, .n 676, .n 673]
      [.n 677, .n 678, .n 679]]

/-- Group `g` of four slices' first value from `b`: group `0` holds the five loads through the
pointer too. -/
def slG (b g : ℕ) : ℕ := if g = 0 then b else b + 54 + 49 * (g - 1)

/-- Read `z` of the slices from `b`: nine values each (`fsNextT`). -/
def slB (b z : ℕ) : ℕ := slG b (z / 4) + 9 * (z % 4)

/-- The run of the permutation after group `g` of four slices. -/
def slP (b g : ℕ) : ℕ := if g = 0 then b + 41 else slG b g + 36

/-- The capacity group `g`'s permutation reads: the five loaded words, then the run before's cells
`8..12`. -/
def slCap (b g : ℕ) : List V := if g = 0 then vRun (b + 36) 5 else vRun (slP b (g - 1) + 8) 5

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
    [permA (slCells b g ++ slCap b g) (vRun (slP b g) 13)]).flatten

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

/-- The slot's equality weight of slot `j` (`eqfT` from `1472`). -/
def vkSlotW (j : ℕ) : ℕ := eqfVal 1472 6 slotsUsed 5 j

/-- The inputs' lane weights from `b`, the last claim's segment weights at `w0`, `w1`: per lane
`w0·slot[l] + w1·slot[25 + l]`, copied. -/
def inLanesT (w0 w1 b : ℕ) : List Stmt :=
  ((List.range 25).map fun l ↦
    [.atom (.mul (.n (b + 4 * l)) (.n w0) (.n (vkSlotW l))),
      .atom (.mul (.n (b + 4 * l + 1)) (.n w1) (.n (vkSlotW (25 + l)))),
      .atom (.add (.n (b + 4 * l + 2)) (.n (b + 4 * l)) (.n (b + 4 * l + 1))),
      .atom (.copy (.n (b + 4 * l + 3)) (.n (b + 4 * l + 2)))]).flatten

/-- The inputs' lane weight `l`. -/
def inLaneV (l : ℕ) : ℕ := 1623 + 4 * l

/-- The shifts of the slices' values. -/
def vkSh (r : ℕ) : ℕ := foldVal (fun j ↦ 1721 + j) 1785 6 r

/-- The byte prefix `prefix[k]`, `k ≤ 8`, of `prefixT`: `prefix[0] = 0` at `3189`. -/
def prefixV (k : ℕ) : ℕ := if k = 0 then 3189 else 3219 + 32 * (k - 1)

/-- Byte `j` of the slices from `b` by Horner, its value at `b + 28`. -/
def byteT (b j : ℕ) : List Stmt :=
  .atom (.load (.n b) (.n 8) (8 * j + 7)) ::
  ((List.range 7).map fun u ↦
    let c := b + 4 * u + 1
    [.atom (.const (.n c) (word 2 0)), .atom (.mul (.n (c + 1)) (.n (c - 1)) (.n c)),
      .atom (.load (.n (c + 2)) (.n 8) (8 * j + 6 - u)),
      .atom (.add (.n (c + 3)) (.n (c + 1)) (.n (c + 2)))]).flatten

/-- **The byte prefixes** `prefix[k] = Σ_(z < 8k) x^z·s_z`, from `3189`. -/
def prefixT : List Stmt :=
  [.atom (.const (.n 3189) 0)] ⧺ byteT 3190 0 ⧺ [.atom (.copy (.n 3219) (.n 3218))] ⧺
  ((List.range 7).map fun i ↦
    let b := 3220 + 32 * i
    byteT b (i + 1) ⧺
      [.atom (.const (.n (b + 29)) (word (2 ^ (8 * (i + 1))) 0)),
        .atom (.mul (.n (b + 30)) (.n (b + 28)) (.n (b + 29))),
        .atom (.add (.n (b + 31)) (.n (prefixV (i + 1))) (.n (b + 30)))]).flatten

/-- The committed outputs' lanes from `3444`, the segment's weight `169`: per lane
`seg·slot[25 + l]` (copied: `outLaneV l`) and the lane words' sum `Σ_l lane·weights[l]`. -/
def outLanesT : List Stmt :=
  [.atom (.mul (.n 3444) (.n 169) (.n (vkSlotW 25))), .atom (.copy (.n 3445) (.n 3444)),
    .atom (.load (.n 3446) (.n 4) 0), .atom (.mul (.n 3447) (.n 3444) (.n 3446))] ⧺
  ((List.range 24).map fun i ↦
    let b := 3448 + 5 * i
    [.atom (.mul (.n b) (.n 169) (.n (vkSlotW (26 + i)))), .atom (.copy (.n (b + 1)) (.n b)),
      .atom (.load (.n (b + 2)) (.n 4) (i + 1)), .atom (.mul (.n (b + 3)) (.n b) (.n (b + 2))),
      .atom (.add (.n (b + 4)) (.n (if i = 0 then 3447 else b - 1)) (.n (b + 3)))]).flatten

/-- The committed outputs' lane `l` weight. -/
def outLaneV (l : ℕ) : ℕ := if l = 0 then 3445 else 3449 + 5 * (l - 1)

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

/-- **The committed outputs' total** from `3568`: the lane words times `prefix[8]`, then the
windows. -/
def totalT : List Stmt × ℕ × ℕ :=
  let w := owinLanesT owinLanes 3569 3568
  (.atom (.mul (.n 3568) (.n 3567) (.n (prefixV 8))) :: w.1, w.2.1, w.2.2)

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

/-- **The final check** from `1472`: the slot's weights, the inputs' lanes, the shifts, `μ(z)`,
`keccak_form`, the prefixes, the committed outputs, the input words, the check, the return. -/
def vkFinT : List Stmt :=
  eqfT (.n 673) 0 6 slotsUsed 1472 ⧺
  [.atom (.mul (.n 1615) (.n 660) (.n 11))] ⧺ eqfLevel0T (.n 1615) 0 1616 ⧺ inLanesT 1618 1619 1620 ⧺
  [.atom (.load (.n 1720) (.n 92) 268)] ⧺
  (List.range 64).map (fun z ↦ .atom (.load (.n (1721 + z)) (.n 8) z)) ⧺
  foldT (fun j ↦ 1721 + j) 1785 (.n 1720) ⧺
  eqfT (.n 7) 0 4 16 2883 ⧺
  dotLoadsT ((List.range 16).map (eqfVal 2883 4 16 3)) (.n 92) 270 2924 ⧺
  [.atom (.load (.n 2971) (.n 672) 3), .atom (.mul (.n 2972) (.n 2970) (.n 2971)),
    .atom (.load (.n 2973) (.n 92) 267)] ⧺
  (formAll (.n 2973) vkSh inLaneV 2974).1 ⧺
  [.atom (.mul (.n 3188) (.n 2972) (.n (formAll (.n 2973) vkSh inLaneV 2974).2.2))] ⧺
  prefixT ⧺ outLanesT ⧺ totalT.1 ⧺ inputsT.1 ⧺
  [.atom (.load (.n vkE) (.n 672) 4), .atom (.mul (.n (vkE + 1)) (.n vkE) (.n 627)),
    .atom (.mul (.n (vkE + 2)) (.n 627) (.n inputsT.2.2)),
    .atom (.add (.n (vkE + 3)) (.n totalT.2.2) (.n (vkE + 2))),
    .atom (.mul (.n (vkE + 4)) (.n (vkE + 1)) (.n (vkE + 3))),
    .atom (.add (.n (vkE + 5)) (.n 3188) (.n (vkE + 4))), .atom (.assertEq (.n (vkE + 5)) (.n 679)),
    addrT (vkE + 6) (vRun (slP 680 15) 13), .atom (.copy (.n (vkE + 7)) (.n (vkE + 6))),
    .atom (.const (.n (vkE + 8)) (word 27 0)),
    .atom (.mul (.n (vkE + 9)) (.n 678) (.n (vkE + 8))), .atom (.copy (.n (vkE + 10)) (.n (vkE + 9))),
    .atom (.copy (.n (vkE + 11)) (.n (slP 680 15 + 15))),
    .ret [.n (vkE + 7), .n (vkE + 10), .n (vkE + 11)]]

/-! ## The template -/

/-- **`verify_keccak`'s body.** -/
def vkT : List Stmt :=
  vkHeadT ⧺ vkFirstT ⧺ vkStepsT ⧺ vkOpenT ⧺ slicesT (.n 678) (.n 8) (.n 677) 680 ⧺
    challengeT (.n (slP 680 15)) (.n (slP 680 15 + 1)) (slP 680 15 + 13) ⧺ vkFinT

/-- A statement of the head is a statement of the template. -/
theorem mem_vkT_head {s : Stmt} (hs : s ∈ vkHeadT) : s ∈ vkT := by
  unfold vkT
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ hs)))))

end
end LeanVM.Guest.B1.VerifySub

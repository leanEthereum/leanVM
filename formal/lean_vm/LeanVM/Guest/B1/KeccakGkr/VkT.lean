/-
  LeanVM.Guest.B1.KeccakGkr.VkT

  `verify_keccak`'s body as a template, section by section.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.LayerT
public import LeanVM.Guest.B1.Eq.EqTree
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_keccak»
import LeanVM.Guest.StmtsAppend

/-!
# `verify_keccak` as a template

The sections, in order:

* `vkHeadT`: the capacity copied, `pack_g`, the bits of `y` (pinned boolean), `step_g` and `rem_g`
  (`assert step_g⁸·rem_g = y_g`, `y_g = pack_g`);
* `vkWordT`: the output word's six coordinates squeezed (`sqZeroT`), stored at `r_word`;
* `vkFirstT`: the first claim's record: `KC_KAPPA`, `KC_POINT`, the instance weights (`eqtreeT`,
  `copyWordsT`), the word table (`eqtreeT`), the value (`pairsDotT`);
* `vkStepsT`: twenty-four steps, each its `ι` term (`iota0T` from the word table for the first,
  `iotaLT` from the claim's flips for the others) and `keccak_layer` (`step0T`, `stepsLT`);
* `vkInT`: the inputs: `keccak_plain_rounds` over the pack, `μ(low)`, over the slot, the 64 slices
  (`slicesT`, the full queue permuted);
* `vkFinT`: the slot's lane weights (`eqfT`), the shifts of the slices (`foldT`), `keccak_form`
  (`formAll`), the check; the claim's point copied (`verify_keccak_loop0`); the return.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Squeezes with nothing waiting -/

/-- A squeeze with nothing waiting, on the capacity from `capb`, the zero cells from `z` (`z` five
times, then `z + 1 .. z + 3`), outputs from `o`, the challenge `o` (`challenge_from_state`). -/
def sqZeroT (z capb o : ℕ) : List Stmt :=
  [keccakA ([.n z, .n z, .n z, .n z, .n z, .n (z + 1), .n (z + 2), .n (z + 3)] ++ cap5 capb)
    ((List.range 13).map fun k ↦ .n (o + k))]

/-! ## Copies and dot products -/

/-- `dst[dOff + i] = src[sOff + i]` through the values `b + i`, `i < n`. -/
def copyWordsT (src dst : V) (sOff dOff b n : ℕ) : List Stmt :=
  ((List.range n).map fun i ↦ [.atom (.load (.n (b + i)) src (sOff + i)),
    .atom (.load (.n (b + i)) dst (dOff + i))]).flatten

/-- `Σ_k p[o_k.1]·q[o_k.2]`, both loaded, from `b`. -/
def pairsDotT (p q : V) (offs : List (ℕ × ℕ)) (b : ℕ) : List Stmt :=
  ((List.range offs.length).map fun k ↦
    if k = 0 then [.atom (.load (.n b) p (offs.getD 0 (0, 0)).1),
      .atom (.load (.n (b + 1)) q (offs.getD 0 (0, 0)).2),
      .atom (.mul (.n (b + 2)) (.n b) (.n (b + 1)))]
    else [.atom (.load (.n (b + 4 * k - 1)) p (offs.getD k (0, 0)).1),
      .atom (.load (.n (b + 4 * k)) q (offs.getD k (0, 0)).2),
      .atom (.mul (.n (b + 4 * k + 1)) (.n (b + 4 * k - 1)) (.n (b + 4 * k))),
      .atom (.add (.n (b + 4 * k + 2)) (.n (if k = 1 then b + 2 else b + 4 * k - 2))
        (.n (b + 4 * k + 1)))]).flatten

/-- The value of `pairsDotT` over `n ≥ 2` terms. -/
def pairsDotV (b n : ℕ) : ℕ := b + 4 * (n - 1) + 2

/-- Consecutive offsets. -/
def consecOffs (pOff qOff n : ℕ) : List (ℕ × ℕ) := (List.range n).map fun k ↦ (pOff + k, qOff + k)

/-- `Σ_k p[o_k.1]·c_k`, each `c_k` a constant word, from `b`. -/
def constDotT (p : V) (terms : List (ℕ × ℕ)) (b : ℕ) : List Stmt :=
  ((List.range terms.length).map fun k ↦
    if k = 0 then [.atom (.load (.n b) p (terms.getD 0 (0, 0)).1),
      .atom (.const (.n (b + 1)) (word (terms.getD 0 (0, 0)).2 0)),
      .atom (.mul (.n (b + 2)) (.n b) (.n (b + 1)))]
    else [.atom (.load (.n (b + 4 * k - 1)) p (terms.getD k (0, 0)).1),
      .atom (.const (.n (b + 4 * k)) (word (terms.getD k (0, 0)).2 0)),
      .atom (.mul (.n (b + 4 * k + 1)) (.n (b + 4 * k - 1)) (.n (b + 4 * k))),
      .atom (.add (.n (b + 4 * k + 2)) (.n (if k = 1 then b + 2 else b + 4 * k - 2))
        (.n (b + 4 * k + 1)))]).flatten

/-! ## The steps -/

/-- The bits `i < 7` whose position `2^i - 1` of lane `0` the round constant of layer `s` (round
`23 - s`) sets (`KECCAK_IOTA_IDX`). -/
def vkIotaIdx (s : ℕ) : List ℕ :=
  (List.range 7).filter fun i ↦ (keccakRC.getD (24 - s - 1) 0).toNat.testBit (2 ^ i - 1)

/-- The first step's `ι` terms: per bit `i`, the word table's lane `0` at `x^(2^i - 1)` and its
piece's at `x^((2^i - 1) % 16)`, as offsets in the word tree (the table from `62`) and constants. -/
def iota0Terms : List (ℕ × ℕ) :=
  (vkIotaIdx 0).flatMap fun i ↦
    [(62, 2 ^ (2 ^ i - 1)), (62 + (25 + (2 ^ i - 1) / 16), 2 ^ ((2 ^ i - 1) % 16))]

/-- A later step's `ι` term from `b`: per bit `i` the claim's flips loaded (`KC_FLIPS`), its entry
`i`, summed. -/
def iotaLT (s b : ℕ) : List Stmt :=
  ((List.range (vkIotaIdx s).length).map fun j ↦
    if j = 0 then [.atom (.load (.n b) (.n (val% «verify_keccak» "claims")) (22 * s + 5)),
      .atom (.load (.n (b + 1)) (.n b) ((vkIotaIdx s).getD 0 0))]
    else [.atom (.load (.n (b + 3 * j - 1)) (.n (val% «verify_keccak» "claims")) (22 * s + 5)),
      .atom (.load (.n (b + 3 * j)) (.n (b + 3 * j - 1)) ((vkIotaIdx s).getD j 0)),
      .atom (.add (.n (b + 3 * j + 1)) (.n (if j = 1 then b + 1 else b + 3 * j - 2))
        (.n (b + 3 * j)))]).flatten

/-- The value of a later step's `ι` term. -/
def iotaLV (s b : ℕ) : ℕ := b + 3 * (vkIotaIdx s).length - 2

/-- The value of the first step's `ι` term. -/
def iota0V (b : ℕ) : ℕ := b + 4 * (iota0Terms.length - 1) + 2

/-- The arguments of a layer after the capacity: the cursor `cur`, `pack_g`, `step_g`, `rem_g`,
the claim `c`, the next one `o`, the `ι` term `io`, `tabs`, `stream`. -/
def layerArgs (cur c o io : ℕ) : List V :=
  [.n cur, .n (val% «verify_keccak» "pack_g"), .n (val% «verify_keccak» "step_g@2"),
    .n (val% «verify_keccak» "rem_g@3"), .n c, .n o, .n io, .n (val% «verify_keccak» "tabs"),
    .n (val% «verify_keccak» "stream")]

/-- **The first step** from `b`: its `ι` term, the next claim `claims·g^22`, `keccak_layer__L1`
on the squeezes' capacity. -/
def step0T (b : ℕ) : List Stmt :=
  let B := iota0V b + 1
  constDotT (.n (val% «verify_keccak» "word_tree")) iota0Terms b ⧺
  [.atom (.const (.n B) (word 4194304 0)),
    .atom (.mul (.n (B + 1)) (.n (val% «verify_keccak» "claims")) (.n B)),
    .call fn_idx% «keccak_layer__L1»
      (cap5 (val% «verify_keccak» "nxt[8]@6") ++
        layerArgs (val% «verify_keccak» "cursor@1") (val% «verify_keccak» "claims") (B + 1) (iota0V b))
      ((List.range 6).map fun j ↦ .n (B + 2 + j))]

/-- **A later step `s`** from `b`, the capacity and cursor the six values before `b`: its `ι`
term, the claim `cv·g^22`, the next one `ov·g^22`, `keccak_layer__L0`. -/
def stepLT (s b cv ov : ℕ) : List Stmt :=
  let B := iotaLV s b + 1
  iotaLT s b ⧺
  [.atom (.const (.n B) (word 4194304 0)), .atom (.mul (.n (B + 1)) (.n cv) (.n B)),
    .atom (.const (.n (B + 2)) (word 4194304 0)), .atom (.mul (.n (B + 3)) (.n ov) (.n (B + 2))),
    .call fn_idx% «keccak_layer__L0» (cap5 (b - 6) ++ layerArgs (b - 1) (B + 1) (B + 3) (iotaLV s b))
      ((List.range 6).map fun j ↦ .n (B + 4 + j))]

/-- The value after a later step. -/
def stepLEnd (s b : ℕ) : ℕ := iotaLV s b + 11

/-- The steps `s .. s + k - 1` from `b`, the claim `cv·g^22`, the next one `ov·g^22`. -/
def stepsLT : ℕ → ℕ → ℕ → ℕ → ℕ → List Stmt
  | 0, _, _, _, _ => []
  | k + 1, s, b, cv, ov => stepLT s b cv ov ++ stepsLT k (s + 1) (stepLEnd s b) ov (iotaLV s b + 4)

/-! ## The head -/

/-- `pack_g`, the bits of `y` (pinned boolean), `step_g = g^⌊y/8⌋`, `rem_g = g^(y % 8)` and their
check `step_g⁸·rem_g = y_g`, `y_g = pack_g`. -/
def vkBitsT : List Stmt :=
  [.atom (.const (.n (val% «verify_keccak» "pack_g~0")) (word 8070450532247928836 0)),
    .atom (.mul (.n (val% «verify_keccak» "pack_g")) (.n (val% «verify_keccak» "tau_g")) (.n (val% «verify_keccak» "pack_g~0"))),
    .atom (.hint (.bitsExp (.n (val% «verify_keccak» "pack_g")) 5 (.stack [.n (val% «verify_keccak» "y_bits[0]"), .n (val% «verify_keccak» "y_bits[1]"), .n (val% «verify_keccak» "y_bits[2]"), .n (val% «verify_keccak» "y_bits[3]"), .n (val% «verify_keccak» "y_bits[4]")]))),
    .atom (.mul (.n (val% «verify_keccak» "y_bits[0]")) (.n (val% «verify_keccak» "y_bits[0]")) (.n (val% «verify_keccak» "y_bits[0]"))),
    .atom (.mul (.n (val% «verify_keccak» "y_bits[1]")) (.n (val% «verify_keccak» "y_bits[1]")) (.n (val% «verify_keccak» "y_bits[1]"))),
    .atom (.mul (.n (val% «verify_keccak» "y_bits[2]")) (.n (val% «verify_keccak» "y_bits[2]")) (.n (val% «verify_keccak» "y_bits[2]"))),
    .atom (.mul (.n (val% «verify_keccak» "y_bits[3]")) (.n (val% «verify_keccak» "y_bits[3]")) (.n (val% «verify_keccak» "y_bits[3]"))),
    .atom (.mul (.n (val% «verify_keccak» "y_bits[4]")) (.n (val% «verify_keccak» "y_bits[4]")) (.n (val% «verify_keccak» "y_bits[4]"))),
    .atom (.const (.n (val% «verify_keccak» "step_g@1~0")) (word 1 0)),
    .atom (.const (.n (val% «verify_keccak» "step_g@1~1")) (word 3 0)),
    .atom (.mul (.n (val% «verify_keccak» "step_g@1~2")) (.n (val% «verify_keccak» "y_bits[3]")) (.n (val% «verify_keccak» "step_g@1~1"))),
    .atom (.add (.n (val% «verify_keccak» "step_g@1")) (.n (val% «verify_keccak» "step_g@1~0")) (.n (val% «verify_keccak» "step_g@1~2"))),
    .atom (.const (.n (val% «verify_keccak» "step_g@2~0")) (word 1 0)),
    .atom (.const (.n (val% «verify_keccak» "step_g@2~1")) (word 5 0)),
    .atom (.mul (.n (val% «verify_keccak» "step_g@2~2")) (.n (val% «verify_keccak» "y_bits[4]")) (.n (val% «verify_keccak» "step_g@2~1"))),
    .atom (.add (.n (val% «verify_keccak» "step_g@2~3")) (.n (val% «verify_keccak» "step_g@2~0")) (.n (val% «verify_keccak» "step_g@2~2"))),
    .atom (.mul (.n (val% «verify_keccak» "step_g@2")) (.n (val% «verify_keccak» "step_g@1")) (.n (val% «verify_keccak» "step_g@2~3"))),
    .atom (.const (.n (val% «verify_keccak» "rem_g@1~0")) (word 1 0)),
    .atom (.const (.n (val% «verify_keccak» "rem_g@1~1")) (word 3 0)),
    .atom (.mul (.n (val% «verify_keccak» "rem_g@1~2")) (.n (val% «verify_keccak» "y_bits[0]")) (.n (val% «verify_keccak» "rem_g@1~1"))),
    .atom (.add (.n (val% «verify_keccak» "rem_g@1")) (.n (val% «verify_keccak» "rem_g@1~0")) (.n (val% «verify_keccak» "rem_g@1~2"))),
    .atom (.const (.n (val% «verify_keccak» "rem_g@2~0")) (word 1 0)),
    .atom (.const (.n (val% «verify_keccak» "rem_g@2~1")) (word 5 0)),
    .atom (.mul (.n (val% «verify_keccak» "rem_g@2~2")) (.n (val% «verify_keccak» "y_bits[1]")) (.n (val% «verify_keccak» "rem_g@2~1"))),
    .atom (.add (.n (val% «verify_keccak» "rem_g@2~3")) (.n (val% «verify_keccak» "rem_g@2~0")) (.n (val% «verify_keccak» "rem_g@2~2"))),
    .atom (.mul (.n (val% «verify_keccak» "rem_g@2")) (.n (val% «verify_keccak» "rem_g@1")) (.n (val% «verify_keccak» "rem_g@2~3"))),
    .atom (.const (.n (val% «verify_keccak» "rem_g@3~0")) (word 1 0)),
    .atom (.const (.n (val% «verify_keccak» "rem_g@3~1")) (word 17 0)),
    .atom (.mul (.n (val% «verify_keccak» "rem_g@3~2")) (.n (val% «verify_keccak» "y_bits[2]")) (.n (val% «verify_keccak» "rem_g@3~1"))),
    .atom (.add (.n (val% «verify_keccak» "rem_g@3~3")) (.n (val% «verify_keccak» "rem_g@3~0")) (.n (val% «verify_keccak» "rem_g@3~2"))),
    .atom (.mul (.n (val% «verify_keccak» "rem_g@3")) (.n (val% «verify_keccak» "rem_g@2")) (.n (val% «verify_keccak» "rem_g@3~3"))),
    .atom (.mul (.n (val% «verify_keccak» "s11#0")) (.n (val% «verify_keccak» "step_g@2")) (.n (val% «verify_keccak» "step_g@2"))),
    .atom (.mul (.n (val% «verify_keccak» "s11#1")) (.n (val% «verify_keccak» "s11#0")) (.n (val% «verify_keccak» "s11#0"))),
    .atom (.mul (.n (val% «verify_keccak» "s11#2")) (.n (val% «verify_keccak» "s11#1")) (.n (val% «verify_keccak» "s11#1"))),
    .atom (.mul (.n (val% «verify_keccak» "s11#3")) (.n (val% «verify_keccak» "s11#2")) (.n (val% «verify_keccak» "rem_g@3"))),
    .atom (.assertEq (.n (val% «verify_keccak» "s11#3")) (.n (val% «verify_keccak» "pack_g")))]

/-- **The head.** -/
def vkHeadT : List Stmt :=
  (List.range 5).map (fun i ↦ .atom (.copy (.n ((val% «verify_keccak» "sp[0]@1") + i)) (.n i))) ⧺ vkBitsT

/-- The capacity before squeeze `i` of the output word. -/
def wordCap (i : ℕ) : ℕ :=
  if i = 0 then val% «verify_keccak» "sp[0]@1" else val% «verify_keccak» "nxt[0]@1" + 13 * (i - 1) + 8

/-- **The output word's coordinates**: six squeezes with nothing waiting, stored at `r_word`. -/
def vkWordT : List Stmt :=
  [.atom (.hint (.alloc (.n (val% «verify_keccak» "r_word")) 6)),
    .atom (.const (.n (val% «verify_keccak» "s13.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s1.t.s0#0")) (word 1 0))] ⧺
  (List.range 4).map (fun k ↦ .atom (.const (.n (val% «verify_keccak» "s13.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s1.t.s0#0" + 1 + k)) (word 0 0))) ⧺
  ((List.range 6).map fun i ↦
    sqZeroT (val% «verify_keccak» "s13.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s1.t.s0#0" + 1) (wordCap i)
        (val% «verify_keccak» "nxt[0]@1" + 13 * i) ⧺
      [.atom (.load (.n (val% «verify_keccak» "nxt[0]@1" + 13 * i)) (.n (val% «verify_keccak» "r_word")) i)]).flatten

/-- **The first claim's record.** -/
def vkFirstT : List Stmt :=
  [.atom (.hint (.alloc (.n (val% «verify_keccak» "claims")) 550)), .atom (.const (.n (val% «verify_keccak» "s22#0")) (word 1 0)),
    .atom (.load (.n (val% «verify_keccak» "s22#0")) (.n (val% «verify_keccak» "claims")) 1),
    .atom (.const (.n (val% «verify_keccak» "s22#0" + 1)) (word 16 0)),
    .atom (.mul (.n (val% «verify_keccak» "s22#0" + 2)) (.n (val% «verify_keccak» "chi")) (.n (val% «verify_keccak» "s22#0" + 1))),
    .atom (.load (.n (val% «verify_keccak» "s22#0" + 2)) (.n (val% «verify_keccak» "claims")) 2),
    .atom (.hint (.alloc (.n (val% «verify_keccak» "mu_tree")) 30))] ⧺
  eqtreeT (.n (val% «verify_keccak» "chi")) (.n (val% «verify_keccak» "mu_tree")) 0 (val% «verify_keccak» "mu_tree" + 1) 4 ⧺
  copyWordsT (.n (val% «verify_keccak» "mu_tree")) (.n (val% «verify_keccak» "claims")) 14 6 (eqtreeS (val% «verify_keccak» "mu_tree" + 1) 4) 16 ⧺
  [.atom (.hint (.alloc (.n (val% «verify_keccak» "word_tree")) 126))] ⧺
  eqtreeT (.n (val% «verify_keccak» "r_word")) (.n (val% «verify_keccak» "word_tree")) 0 (val% «verify_keccak» "word_tree" + 1) 6 ⧺
  [.atom (.const (.n (eqtreeS (val% «verify_keccak» "word_tree" + 1) 6)) (word 4611686018427387904 0)),
    .atom (.mul (.n (eqtreeS (val% «verify_keccak» "word_tree" + 1) 6 + 1)) (.n (val% «verify_keccak» "word_tree"))
      (.n (eqtreeS (val% «verify_keccak» "word_tree" + 1) 6))),
    .atom (.load (.n (eqtreeS (val% «verify_keccak» "word_tree" + 1) 6 + 1)) (.n (val% «verify_keccak» "claims")) 3)] ⧺
  pairsDotT (.n (val% «verify_keccak» "word_tree")) (.n (val% «verify_keccak» "output_words")) (consecOffs 62 0 34)
    (val% «verify_keccak» "output@1~0") ⧺
  [.atom (.load (.n (pairsDotV (val% «verify_keccak» "output@1~0") 34)) (.n (val% «verify_keccak» "claims")) 0)]

/-- **The twenty-four steps.** -/
def vkStepsT : List Stmt :=
  step0T (val% «verify_keccak» "iota@1~0") ++
    stepsLT 23 1 (val% «verify_keccak» "claim_flips@1") (val% «verify_keccak» "claims")
      (iota0V (val% «verify_keccak» "iota@1~0") + 2)

/-! ## The inputs -/

/-- Read `z` of the slices from `b`. -/
def slB (b z : ℕ) : ℕ := b + 3 * z + 13 * (z / 4)

/-- The permutation before group `g` of four slices. -/
def slP (b g : ℕ) : ℕ := b + 12 * g + 13 * (g - 1)

/-- The capacity before group `g`. -/
def slCap (capb b g : ℕ) : ℕ := if g = 0 then capb else slP b g + 8

/-- The cells of group `g`'s four reads. -/
def slCells (b g : ℕ) : List V :=
  ((List.range 4).map fun j ↦ [V.n (slB b (4 * g + j) + 1), .n (slB b (4 * g + j) + 2)]).flatten

/-- **The 64 slices**: read at the cursor and stored, four to a permutation, the
last four's permutation (the full queue) at `slP b 16`. -/
def slicesT (cur : V) (capb b : ℕ) : List Stmt :=
  ((List.range 16).map fun g ↦
    (if g = 0 then [] else
      [keccakA (slCells b (g - 1) ++ cap5 (slCap capb b (g - 1)))
        ((List.range 13).map fun k ↦ .n (slP b g + k))]) ++
    ((List.range 4).map fun j ↦
      fsNextT cur (4 * g + j) (slB b (4 * g + j)) ⧺
        [.atom (.load (.n (slB b (4 * g + j))) (.n (val% «verify_keccak» "slices")) (4 * g + j))]).flatten).flatten ⧺
  [keccakA (slCells b 15 ++ cap5 (slCap capb b 15)) ((List.range 13).map fun k ↦ .n (slP b 16 + k))]

/-- **The inputs**: the pack's plain rounds on the last claim's value (`claims·g^528`), `μ(low)`,
the slot's plain rounds at `in_point·g^τ`, the capacity copied, the slices. -/
def vkInT : List Stmt :=
  [.atom (.load (.n (val% «verify_keccak» "s36#7")) (.n (val% «verify_keccak» "claims")) 528),
    .call fn_idx% «keccak_plain_rounds__L4»
      (cap5 (val% «verify_keccak» "fs0@25") ++ [.n (val% «verify_keccak» "cursor@25"), .n (val% «verify_keccak» "s36#7"),
        .n (val% «verify_keccak» "in_point"), .n (val% «verify_keccak» "tabs")])
      ((List.range 7).map fun j ↦ .n (val% «verify_keccak» "fs0@26" + j)),
    .atom (.hint (.alloc (.n (val% «verify_keccak» "low_tree")) 30))] ⧺
  eqtreeT (.n (val% «verify_keccak» "in_point")) (.n (val% «verify_keccak» "low_tree")) 0 (val% «verify_keccak» "low_tree" + 1) 4 ⧺
  pairsDotT (.n (val% «verify_keccak» "low_tree")) (.n (val% «verify_keccak» "claims")) (consecOffs 14 534 16)
    (eqtreeS (val% «verify_keccak» "low_tree" + 1) 4) ⧺
  [.atom (.mul (.n (val% «verify_keccak» "in_slot")) (.n (val% «verify_keccak» "in_point")) (.n (val% «verify_keccak» "tau_g"))),
    .call fn_idx% «keccak_plain_rounds__L5»
      (cap5 (val% «verify_keccak» "fs0@26") ++ [.n (val% «verify_keccak» "cursor@26"), .n (val% «verify_keccak» "low_value"),
        .n (val% «verify_keccak» "in_slot"), .n (val% «verify_keccak» "tabs")])
      ((List.range 7).map fun j ↦ .n (val% «verify_keccak» "fs0@27" + j))] ⧺
  (List.range 5).map (fun j ↦ .atom (.copy (.n ((val% «verify_keccak» "s43.i0:fs_cap.s0#0") + j)) (.n ((val% «verify_keccak» "fs0@27") + j)))) ⧺
  slicesT (.n (val% «verify_keccak» "cursor@27")) (val% «verify_keccak» "s43.i0:fs_cap.s0#0") (val% «verify_keccak» "s43.i0:fs_cap.s0#0" + 5)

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

/-! ## The check and the return -/

/-- The slices' value numbers at level `0` of the fold. -/
def vkLevel (j : ℕ) : ℕ := val% «verify_keccak» "level[0]" + j

/-- The fold's first value. -/
def vkFoldB : ℕ := val% «verify_keccak» "level[0]" + 64

/-- The shifts of the slices' values. -/
def vkSh (r : ℕ) : ℕ := foldVal vkLevel vkFoldB 6 r

/-- The slot point's weight on lane `l` (`eqtree_frame`'s last level). -/
def vkLaneW (l : ℕ) : ℕ := eqfVal (val% «verify_keccak» "eqtree_frame.r0") 5 25 4 l

/-- `keccak_form`'s statements, next value and total. -/
def vkForm : List Stmt × ℕ × ℕ :=
  formAll (.n (val% «verify_keccak» "last_lanes")) vkSh vkLaneW (val% «verify_keccak» "last_lanes" + 1)

/-- **The check, the copy of the claim's point, the return.** -/
def vkFinT : List Stmt :=
  eqfT (.n (val% «verify_keccak» "in_slot")) 0 5 25 (val% «verify_keccak» "eqtree_frame.r0") ⧺
  [.atom (.load (.n (val% «verify_keccak» "last_local")) (.n (val% «verify_keccak» "claims")) 532)] ⧺
  (List.range 64).map (fun z ↦ .atom (.load (.n (vkLevel z)) (.n (val% «verify_keccak» "slices")) z)) ⧺
  foldT vkLevel vkFoldB (.n (val% «verify_keccak» "last_local")) ⧺
  [.atom (.load (.n (val% «verify_keccak» "last_lanes")) (.n (val% «verify_keccak» "claims")) 531)] ⧺
  vkForm.1 ⧺
  [.atom (.mul (.n (val% «verify_keccak» "s55#1")) (.n (val% «verify_keccak» "mu_at_low@16")) (.n vkForm.2.2)),
    .atom (.assertEq (.n (val% «verify_keccak» "s55#1")) (.n (val% «verify_keccak» "in_value"))),
    .atom (.load (.n (val% «verify_keccak» "last_point")) (.n (val% «verify_keccak» "claims")) 530),
    .atom (.const (.n (val% «verify_keccak» "s58#0")) (word 1 0)),
    .atom (.add (.n (val% «verify_keccak» "s58#1")) (.n (val% «verify_keccak» "s58#0")) (.n (val% «verify_keccak» "pack_g"))),
    .atom (.const (.n (val% «verify_keccak» "s58#2")) (word 1 0)), .atom (.const (.n (val% «verify_keccak» "s58#3")) (word 16 0)),
    .atom (.mul (.n (val% «verify_keccak» "s58#4")) (.n (val% «verify_keccak» "in_point")) (.n (val% «verify_keccak» "s58#3"))),
    .callIf (.n (val% «verify_keccak» "s58#1")) fn_idx% «verify_keccak_loop0» [.n (val% «verify_keccak» "s58#2"), .n (val% «verify_keccak» "pack_g"),
      .n (val% «verify_keccak» "s58#4"), .n (val% «verify_keccak» "last_point")]] ⧺
  (List.range 5).map (fun j ↦ .atom (.copy (.n ((val% «verify_keccak» "s59#0") + j)) (.n ((val% «verify_keccak» "nxt[8]@22") + j)))) ⧺
  [.atom (.const (.n (val% «verify_keccak» "s59#0" + 5)) (word 27 0)),
    .atom (.mul (.n (val% «verify_keccak» "s59#0" + 6)) (.n (val% «verify_keccak» "cursor@27")) (.n (val% «verify_keccak» "s59#0" + 5))),
    .atom (.copy (.n (val% «verify_keccak» "s59#0[5]")) (.n (val% «verify_keccak» "s59#0" + 6))),
    .ret [.n (val% «verify_keccak» "s59#0"), .n (val% «verify_keccak» "s59#0" + 1), .n (val% «verify_keccak» "s59#0" + 2),
      .n (val% «verify_keccak» "s59#0" + 3), .n (val% «verify_keccak» "s59#0" + 4), .n (val% «verify_keccak» "s59#0[5]")]]

/-- **`verify_keccak`'s body.** -/
def vkT : List Stmt := vkHeadT ⧺ vkWordT ⧺ vkFirstT ⧺ vkStepsT ⧺ vkInT ⧺ vkFinT

end
end LeanVM.Guest.B1.VerifySub

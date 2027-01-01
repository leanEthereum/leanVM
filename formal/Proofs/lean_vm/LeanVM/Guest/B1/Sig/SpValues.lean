/-
  LeanVM.Guest.B1.Sig.SpValues

  The words of leanSPHINCS's addresses: the numbers a hash's words hold, as `XOR`s of the guest's
  constants and hinted words.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsRef
public import LeanVM.Guest.B1.Sig.Addr
import LeanVM.Core.Value.Tower
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The address words

Word `1` of a hash of `verify_lean_sphincs` sums the claim's hint, constants and the hinted pieces of the
index. When the pieces are an index's (`IdxHx`: its two lower leaves and the parts of its top leaf), it is
the number `addrWord1` of the layer, the tree and the key pair (`tc0_eval`, `tk0_eval` and the like), so that words
`0` and `1` are a layer's at its position in the index (`layer_key_words`, `layer_tree_words`). Word `2` of a node is its arm's constant plus the hinted words of the windows
above: `forsLow_a` for a FORS tree, `topA` for the top layer's path. A digest cell's
accumulator is the sum of the steps' constants (`spAccTerm_eval`). Both directions read these: a verifying run's
pieces are an index's (`sp_hx_idx`), and so are an honest prover's (`shHx_idx`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref LeanVM.Core.Value
  LeanVM.Core.Value.Keccak

@[expose] public section

/-! ## Words as numbers -/

/-- **`y` times a `K` word** shifts its number by `64` bits. -/
theorem y_mul_eOfNat192 {N : ℕ} (h : N < 2 ^ 64) : y * eOfNat192 N = eOfNat192 (2 ^ 64 * N) := by
  rw [eOfNat192_two_pow_64_mul h, eOfNat192_of_lt h, eOfNat]
  have := ofK_add_y_mul_ofK 0 (K.ofBits N)
  rwa [ofK_zero, zero_add] at this

/-! ## The index's pieces -/

/-- Top window `w`'s bits of the top leaf, at their place in it (`spTopBits`). -/
def topPart (top w : ℕ) : ℕ := top / 2 ^ (7 * w) % 2 ^ (7 - w / 2) * 2 ^ (7 * w)

/-- The top leaf's three windows' bits, disjoint, make it. -/
theorem top_xor {top : ℕ} (h : top < 2 ^ 20) :
    topPart top 0 ^^^ topPart top 1 ^^^ topPart top 2 = top := by
  have e0 : topPart top 0 < 2 ^ 7 := by unfold topPart; omega
  have e1 : topPart top 1 = 2 ^ 7 * (top / 2 ^ 7 % 2 ^ 7) := by unfold topPart; omega
  have e2 : topPart top 2 = 2 ^ 14 * (top / 2 ^ 14 % 2 ^ 6) := by unfold topPart; omega
  rw [e1, xor_lt_mul e0, e2, xor_lt_mul (by unfold topPart at *; omega)]
  unfold topPart
  omega

theorem spBeTree_eq (v : ℕ) : spBeTree v = 2 ^ 8 * be4 v := by unfold spBeTree be4; ring

/-- **What the hinted index pieces hold** (`sp_index`): the leaves, and per top window its parts of
the bottom tree's and the middle tree's bytes and of the top key pair's. -/
structure IdxHx (ρ : SphName → E) (l0 l1 top : ℕ) : Prop where
  h0 : ρ (.hx 0) = eOfNat192 l0
  h1 : ρ (.hx 1) = eOfNat192 l1
  tree : ∀ w < 3, ρ (.hx (2 + 4 * w)) = eOfNat192 (2 ^ 8 * be4 (32 * topPart top w))
  mid : ∀ w < 3, ρ (.hx (3 + 4 * w)) = eOfNat192 (2 ^ 8 * be4 (topPart top w))
  hi : ∀ w < 3, ρ (.hx (4 + 4 * w)) = eOfNat192 (topPart top w / 2 ^ 16 % 256 * 2 ^ 56)
  lo : ∀ w < 3, ρ (.hx (5 + 4 * w)) = eOfNat192 (topPart top w / 2 ^ 8 % 256 + topPart top w % 256 * 2 ^ 8)

variable {ρ : SphName → E}

/-- **The bottom tree's number**: the windows' parts and the middle leaf make `32 top + l1`. -/
theorem tree_xor {top l1 : ℕ} (ht : top < 2 ^ 20) (hl : l1 < 32) :
    2 ^ 8 * be4 (32 * topPart top 0) ^^^ 2 ^ 8 * be4 (32 * topPart top 1) ^^^ 2 ^ 8 * be4 (32 * topPart top 2) ^^^
      2 ^ 32 * l1 = 2 ^ 8 * be4 (32 * top + l1) := by
  have e : 2 ^ 32 * l1 = 2 ^ 8 * be4 l1 := by
    rw [be4_small (by omega)]; ring
  rw [e, ← mul_two_pow_xor, ← mul_two_pow_xor, ← mul_two_pow_xor, ← be4_xor, ← be4_xor, ← be4_xor,
    show 32 * topPart top 0 ^^^ 32 * topPart top 1 ^^^ 32 * topPart top 2 ^^^ l1 = 32 * top + l1 by
      rw [show (32 : ℕ) = 2 ^ 5 from rfl, ← mul_two_pow_xor, ← mul_two_pow_xor, top_xor ht, Nat.xor_comm,
        xor_lt_mul hl, Nat.add_comm]]

/-- **The middle tree's number**: the windows' parts make `top`. -/
theorem mid_xor {top : ℕ} (ht : top < 2 ^ 20) :
    2 ^ 8 * be4 (topPart top 0) ^^^ 2 ^ 8 * be4 (topPart top 1) ^^^ 2 ^ 8 * be4 (topPart top 2) =
      2 ^ 8 * be4 top := by
  rw [← mul_two_pow_xor, ← mul_two_pow_xor, ← be4_xor, ← be4_xor, top_xor ht]

/-- A byte of the top leaf's windows' parts. -/
theorem byte_parts {top : ℕ} (ht : top < 2 ^ 20) (j : ℕ) :
    topPart top 0 / 2 ^ j % 256 ^^^ topPart top 1 / 2 ^ j % 256 ^^^ topPart top 2 / 2 ^ j % 256 =
      top / 2 ^ j % 256 := by
  rw [← byte_xor, ← byte_xor, top_xor ht]

theorem eOfNat192_xor3 (a b c : ℕ) :
    eOfNat192 a + eOfNat192 b + eOfNat192 c = eOfNat192 (a ^^^ b ^^^ c) := by
  rw [eOfNat192_xor, eOfNat192_xor]

theorem word_mul_eOfNat192 {s v : ℕ} (h : 2 ^ s * v < 2 ^ 64) :
    word (2 ^ s) 0 * eOfNat192 v = eOfNat192 (2 ^ s * v) := by
  have hv : v < 2 ^ 64 := lt_of_le_of_lt (Nat.le_mul_of_pos_left v (Nat.two_pow_pos s)) h
  rw [eOfNat192_of_lt hv, eOfNat192_of_lt h]
  exact eOfNat_two_pow_mul h

/-- A constant `2^s` of any limb times a `K` word. -/
theorem wordN_mul_eOfNat192 {s v : ℕ} (hs : s < 192) (h : 2 ^ (s % 64) * v < 2 ^ 64) :
    wordN (2 ^ s) * eOfNat192 v = eOfNat192 (2 ^ s * v) := by
  have hv : v < 2 ^ 64 := lt_of_le_of_lt (Nat.le_mul_of_pos_left v (Nat.two_pow_pos _)) h
  rw [wordN_eq, eOfNat192_of_lt hv]
  exact coordBasis_mul_eOfNat hs h

theorem hi_xor {top : ℕ} (ht : top < 2 ^ 20) :
    topPart top 0 / 2 ^ 16 % 256 * 2 ^ 56 ^^^ topPart top 1 / 2 ^ 16 % 256 * 2 ^ 56 ^^^
      topPart top 2 / 2 ^ 16 % 256 * 2 ^ 56 = top / 2 ^ 16 % 256 * 2 ^ 56 := by
  rw [Nat.mul_comm _ (2 ^ 56), Nat.mul_comm _ (2 ^ 56), Nat.mul_comm _ (2 ^ 56), Nat.mul_comm _ (2 ^ 56),
    ← mul_two_pow_xor, ← mul_two_pow_xor, byte_parts ht]

theorem lo_xor {top : ℕ} (ht : top < 2 ^ 20) :
    (topPart top 0 / 2 ^ 8 % 256 + topPart top 0 % 256 * 2 ^ 8) ^^^
      (topPart top 1 / 2 ^ 8 % 256 + topPart top 1 % 256 * 2 ^ 8) ^^^
      (topPart top 2 / 2 ^ 8 % 256 + topPart top 2 % 256 * 2 ^ 8) =
    top / 2 ^ 8 % 256 + top % 256 * 2 ^ 8 := by
  have b8 := byte_parts ht 8
  have b0 := byte_parts ht 0
  simp only [pow_zero, Nat.div_one] at b0
  have h0 : ∀ w, topPart top w / 2 ^ 8 % 256 < 2 ^ 8 := fun w => by omega
  rw [Nat.mul_comm _ (2 ^ 8), Nat.mul_comm _ (2 ^ 8), Nat.mul_comm _ (2 ^ 8), xor_nested (h0 0) (h0 1),
    xor_nested (Nat.xor_lt_two_pow (h0 0) (h0 1)) (h0 2), b8, b0, Nat.mul_comm (2 ^ 8)]

/-! ## Word `1` -/

/-- **The bottom layer's word `1`** at key pair zero, `h[4] + y (hx[2] + hx[6] + hx[10] + x^32 hx[1])`:
the tree `32 top + l1`. -/
theorem tc0_eval {p4 l0 l1 top : ℕ} (hp4 : ρ (.h 4) = eOfNat192 p4) (hp : p4 < 2 ^ 32)
    (hx : IdxHx ρ l0 l1 top) (ht : top < 2 ^ 20) (hl : l1 < 32) :
    (spTc 0 : Tm SphName).eval ρ = eOfNat192 (addrWord1 p4 0 (32 * top + l1) 0 0) := by
  have e : (spTc 0 : Tm SphName).eval ρ = ρ (.h 4) + y * (ρ (.hx 2) + ρ (.hx 6) + ρ (.hx 10) +
      word (2 ^ 32) 0 * ρ (.hx 1)) := rfl
  rw [e, hp4, hx.h1, (hx.tree 0 (by norm_num) : ρ (.hx 2) = _), (hx.tree 1 (by norm_num) : ρ (.hx 6) = _),
    (hx.tree 2 (by norm_num) : ρ (.hx 10) = _), word_mul_eOfNat192 (by omega), eOfNat192_xor3,
    ← eOfNat192_xor, tree_xor ht hl, y_mul_eOfNat192 (by have := be4_lt (32 * top + l1); omega),
    ← eOfNat192_xor, xor_lt_mul (by omega : p4 < 2 ^ 64), addrWord1, be4_zero]
  congr 1
  ring

/-- **The middle layer's word `1`** at key pair zero, `h[4] + 2^32 + y (hx[3] + hx[7] + hx[11])`: the
tree `top`. -/
theorem tc1_eval {p4 l0 l1 top : ℕ} (hp4 : ρ (.h 4) = eOfNat192 p4) (hp : p4 < 2 ^ 32)
    (hx : IdxHx ρ l0 l1 top) (ht : top < 2 ^ 20) :
    (spTc 1 : Tm SphName).eval ρ = eOfNat192 (addrWord1 p4 1 top 0 0) := by
  have e : (spTc 1 : Tm SphName).eval ρ = ρ (.h 4) + word (2 ^ 32) 0 +
      y * (ρ (.hx 3) + ρ (.hx 7) + ρ (.hx 11)) := rfl
  rw [e, hp4, word_eq0 (by norm_num), (hx.mid 0 (by norm_num) : ρ (.hx 3) = _),
    (hx.mid 1 (by norm_num) : ρ (.hx 7) = _), (hx.mid 2 (by norm_num) : ρ (.hx 11) = _),
    eOfNat192_xor3, mid_xor ht, y_mul_eOfNat192 (by have := be4_lt top; omega),
    eOfNat192_xor3, xor_pow (by omega), xor_lt_mul (by omega : p4 + 2 ^ 32 < 2 ^ 64), addrWord1, be4_zero]
  congr 1
  ring

/-- A lower layer's key pair's word `1`: its leaf's byte in the top limb. -/
theorem tk_low {p4 l tree leaf : ℕ} (hp : p4 < 2 ^ 32) (hl : l < 256) (hleaf : leaf < 256) :
    eOfNat192 (addrWord1 p4 l tree 0 0) + wordN (2 ^ 136) * eOfNat192 leaf =
      eOfNat192 (addrWord1 p4 l tree 0 leaf) := by
  have ht := be4_lt tree
  rw [wordN_mul_eOfNat192 (by norm_num) (by norm_num; omega), ← eOfNat192_xor]
  unfold addrWord1
  rw [be4_zero, be4_small hleaf, xor_lt_mul (by omega)]
  congr 1
  ring

/-- **The bottom layer's key pair's word `1`** (`tk0`). -/
theorem tk0_eval {p4 l0 l1 top : ℕ} (hp4 : ρ (.h 4) = eOfNat192 p4) (hp : p4 < 2 ^ 32)
    (hx : IdxHx ρ l0 l1 top) (ht : top < 2 ^ 20) (hl0 : l0 < 32) (hl : l1 < 32) :
    (spTk 0 : Tm SphName).eval ρ = eOfNat192 (addrWord1 p4 0 (32 * top + l1) 0 l0) := by
  have e : (spTk 0 : Tm SphName).eval ρ = (spTc 0 : Tm SphName).eval ρ + wordN (2 ^ 136) * ρ (.hx 0) := rfl
  rw [e, tc0_eval hp4 hp hx ht hl, hx.h0, tk_low hp (by norm_num) (by omega)]

/-- **The middle layer's key pair's word `1`** (`tk1`). -/
theorem tk1_eval {p4 l0 l1 top : ℕ} (hp4 : ρ (.h 4) = eOfNat192 p4) (hp : p4 < 2 ^ 32)
    (hx : IdxHx ρ l0 l1 top) (ht : top < 2 ^ 20) (hl : l1 < 32) :
    (spTk 1 : Tm SphName).eval ρ = eOfNat192 (addrWord1 p4 1 top 0 l1) := by
  have e : (spTk 1 : Tm SphName).eval ρ = (spTc 1 : Tm SphName).eval ρ + wordN (2 ^ 136) * ρ (.hx 1) := rfl
  rw [e, tc1_eval hp4 hp hx ht, hx.h1, tk_low hp (by norm_num) (by omega)]

/-- **The top layer's key pair's word `1`** (`tk2`), `h[4] + 2^33 + y (hx[4] + hx[8] + hx[12]) +
y^2 (hx[5] + hx[9] + hx[13])`: the tree `0` and the key pair `top`. -/
theorem tk2_eval {p4 l0 l1 top : ℕ} (hp4 : ρ (.h 4) = eOfNat192 p4) (hp : p4 < 2 ^ 32)
    (hx : IdxHx ρ l0 l1 top) (ht : top < 2 ^ 20) :
    (spTk 2 : Tm SphName).eval ρ = eOfNat192 (addrWord1 p4 2 0 0 top) := by
  have e : (spTk 2 : Tm SphName).eval ρ = ρ (.h 4) + word (2 ^ 33) 0 +
      y * (ρ (.hx 4) + ρ (.hx 8) + ρ (.hx 12)) + wordN (2 ^ 128) * (ρ (.hx 5) + ρ (.hx 9) + ρ (.hx 13)) := rfl
  have hb : be4 top = 2 ^ 8 * (top / 2 ^ 16 % 256) + 2 ^ 16 * (top / 2 ^ 8 % 256 + top % 256 * 2 ^ 8) := by
    unfold be4; omega
  rw [e, hp4, word_eq0 (by norm_num), (hx.hi 0 (by norm_num) : ρ (.hx 4) = _),
    (hx.hi 1 (by norm_num) : ρ (.hx 8) = _), (hx.hi 2 (by norm_num) : ρ (.hx 12) = _),
    (hx.lo 0 (by norm_num) : ρ (.hx 5) = _), (hx.lo 1 (by norm_num) : ρ (.hx 9) = _),
    (hx.lo 2 (by norm_num) : ρ (.hx 13) = _), eOfNat192_xor3, eOfNat192_xor3, hi_xor ht, lo_xor ht,
    y_mul_eOfNat192 (by omega), wordN_mul_eOfNat192 (by norm_num) (by norm_num; omega), eOfNat192_xor3,
    show (2 : ℕ) ^ 33 = 2 ^ 32 * 2 from rfl, xor_lt_mul (by omega : p4 < 2 ^ 32), xor_lt_mul (by omega),
    ← eOfNat192_xor, xor_lt_mul (by omega), addrWord1, be4_zero, hb]
  congr 1
  ring

/-- **The top layer's word `1`** at type and key pair zero, `h[4] + 2^33`: the tree `0`. -/
theorem tb2_eval {p4 : ℕ} (hp4 : ρ (.h 4) = eOfNat192 p4) (hp : p4 < 2 ^ 32) :
    ρ (.h 4) + word (2 ^ 33) 0 = eOfNat192 (addrWord1 p4 2 0 0 0) := by
  rw [hp4, word_eq0 (by norm_num), ← eOfNat192_xor, xor_pow (by omega), addrWord1, be4_zero,
    show p4 + 2 ^ 33 = p4 + 2 ^ 32 * 2 + 2 ^ 72 * 0 + 2 ^ 104 * 0 + 2 ^ 112 * 0 by ring]

/-! ## A layer's words, at its position in the index -/

theorem sp_position0 (I : ℕ) : Sphincs.position I 0 = (I / 2 ^ 5, I % 2 ^ 5) := by
  simp [Sphincs.position, Sphincs.layerHeights]

theorem sp_position1 (I : ℕ) : Sphincs.position I 1 = (I / 2 ^ 10, I / 2 ^ 5 % 2 ^ 5) := by
  simp [Sphincs.position, Sphincs.layerHeights, Nat.div_div_eq_div_mul]

theorem sp_position2 {I : ℕ} (h : I < 2 ^ 30) : Sphincs.position I 2 = (0, I / 2 ^ 10) := by
  simp [Sphincs.position, Sphincs.layerHeights, Nat.div_div_eq_div_mul]
  constructor <;> omega

/-- A path's hashes' word `1` without its type, `spTl l = spTb l + SP_TREE_TYPE`: the layer's at key pair
`0`, the top tree `0`. -/
def spTb (l : ℕ) : Tm SphName := if l = 2 then .add (spH 4) (kn (2 ^ 33)) else spTc l

theorem spTreeType_eq : spTreeType = Sphincs.OverPermutation.AddressType.tree * 2 ^ 104 := by
  simp only [spTreeType, Sphincs.OverPermutation.AddressType.tree]
  decide +kernel

theorem spTl_eval (l : ℕ) :
    (spTl l).eval ρ = (spTb l).eval ρ + wordN (Sphincs.OverPermutation.AddressType.tree * 2 ^ 104) := by
  rw [← spTreeType_eq]
  unfold spTl spTb
  split <;> rfl

section Layer

variable {h : Hint} {rn I l : ℕ} (hw : h.Words (fun k => ρ (.h k)) (ρ (.rnd 1)) rn) (ho : h.Ok) (hI : I < 2 ^ 30)
  (hx : IdxHx ρ (I % 2 ^ 5) (I / 2 ^ 5 % 2 ^ 5) (I / 2 ^ 10)) (hl : l < 3)

include hw ho hI hx hl

/-- **A layer's key's words** `0` and `1`, at the layer's position in the index `I`. -/
theorem layer_key_words : HashWords (spC0.eval ρ) ((spTk l).eval ρ) h.pBytes l (Sphincs.position I l).1
    (Sphincs.position I l).2 := by
  have hp := ho.p 4 (by decide)
  have h4 : ρ (.h 4) = eOfNat192 (h.p 4) := (hw.p 4 (by decide)).trans (word_eq0 (by omega))
  refine hw.hashWords ho (by omega) ?_ ?_ <;> interval_cases l
  · rw [sp_position0]; show I / 2 ^ 5 < _; omega
  · rw [sp_position1]; show I / 2 ^ 10 < _; omega
  · rw [sp_position2 hI]; norm_num
  · rw [sp_position0, tk0_eval h4 hp hx (by omega) (by omega) (by omega),
      show 32 * (I / 2 ^ 10) + I / 2 ^ 5 % 2 ^ 5 = I / 2 ^ 5 by omega]
  · rw [sp_position1]; exact tk1_eval h4 hp hx (by omega) (by omega)
  · rw [sp_position2 hI]; exact tk2_eval h4 hp hx (by omega)

/-- **A layer's path's words** `0` and `1`, its key pair zero. -/
theorem layer_tree_words : HashWords (spC0.eval ρ) ((spTb l).eval ρ) h.pBytes l (Sphincs.position I l).1 0 := by
  have hp := ho.p 4 (by decide)
  have h4 : ρ (.h 4) = eOfNat192 (h.p 4) := (hw.p 4 (by decide)).trans (word_eq0 (by omega))
  refine hw.hashWords ho (by omega) ?_ ?_ <;> interval_cases l
  · rw [sp_position0]; show I / 2 ^ 5 < _; omega
  · rw [sp_position1]; show I / 2 ^ 10 < _; omega
  · rw [sp_position2 hI]; norm_num
  · rw [sp_position0]
    refine (tc0_eval h4 hp hx (by omega) (by omega)).trans ?_
    rw [show 32 * (I / 2 ^ 10) + I / 2 ^ 5 % 2 ^ 5 = I / 2 ^ 5 by omega]
  · rw [sp_position1]; exact tc1_eval h4 hp hx (by omega)
  · rw [sp_position2 hI]; exact tb2_eval h4 hp

end Layer

/-! ## The accumulators -/

/-- `spAccLast q s` is the last step before `s` that writes cell `q`. -/
def spLastOk (q s : ℕ) : Bool :=
  match spAccLast q s with
  | none => (List.range s).all fun j => !spWrites q j
  | some s' => decide (s' < s) && spWrites q s' && (List.range' (s' + 1) (s - s' - 1)).all fun j => !spWrites q j

theorem spLastOk_all : ∀ q < 2, ∀ s < 39, spWrites q s = true → spLastOk q s = true := by decide +kernel

/-- **An accumulator's term is its constants' sum** up to its step, when the accumulators before it are theirs and the
steps that do not write the cell have the constant zero. -/
theorem spAccTerm_eval {q s : ℕ} (hq : q < 2) (hs : s < 39) (hw : spWrites q s = true) {c : ℕ → ℕ}
    (hz : ∀ j < 39, spWrites q j = false → c j = 0)
    (hA : ∀ j < s, spWrites q j = true → ρ (.acc q j) = wordN (xorL ((List.range (j + 1)).map c))) :
    (spAccTerm q s (c s)).eval ρ = wordN (xorL ((List.range (s + 1)).map c)) := by
  have hok := spLastOk_all q hq s hs hw
  rw [xorL_range_succ]
  cases hl : spAccLast q s with
  | none =>
    simp only [spLastOk, hl, List.all_eq_true, List.mem_range, Bool.not_eq_eq_eq_not, Bool.not_true] at hok
    have h0 := xorL_range_skip c 0 s fun j _ hj => hz j (by omega) (hok j (by omega))
    simp only [Nat.zero_add, List.range_zero, List.map_nil] at h0
    rw [h0]
    simp only [spAccTerm, hl, Tm.eval, xorL, List.foldr_nil, Nat.zero_xor]
  | some s' =>
    simp only [spLastOk, hl, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
      Bool.not_eq_eq_eq_not, Bool.not_true] at hok
    obtain ⟨⟨hlt, hw'⟩, hmid⟩ := hok
    have hskip := xorL_range_skip c (s' + 1) (s - s' - 1) fun j h1 h2 => hz j (by omega) (hmid j ⟨h1, h2⟩)
    rw [show s' + 1 + (s - s' - 1) = s by omega] at hskip
    rw [hskip]
    simp only [spAccTerm, hl]
    split
    · rename_i h0
      rw [h0, Nat.xor_zero]
      exact hA s' hlt hw'
    · simp only [Tm.eval]
      rw [hA s' hlt hw', wordN_add]

/-! ## A node's address words -/

/-- Three pieces: a multiple of `2^s`, a value below it, and the tree's high part. -/
theorem xor_pieces {s t h ch y : ℕ} (hy : y < 2 ^ s) (hh : h < 2 ^ (t - s)) (hst : s ≤ t) :
    2 ^ s * h ^^^ (2 ^ t * ch + y) = 2 ^ t * ch + 2 ^ s * h + y := by
  have hyt : y < 2 ^ t := lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) hst)
  have h2 : 2 ^ s * (h + 1) ≤ 2 ^ t := by
    rw [show t = s + (t - s) by omega, pow_add]; exact Nat.mul_le_mul_left _ hh
  rw [Nat.mul_succ] at h2
  have e1 : 2 ^ t * ch + y = 2 ^ t * ch ^^^ y := (two_pow_mul_xor hyt).symm
  have e2 : 2 ^ s * h ^^^ y = 2 ^ s * h + y := two_pow_mul_xor hy
  rw [e1, show 2 ^ s * h ^^^ (2 ^ t * ch ^^^ y) = 2 ^ t * ch ^^^ (2 ^ s * h ^^^ y) by ac_rfl, e2,
    two_pow_mul_xor (by omega)]
  ring

theorem spHeight_eq : spHeight = 10 := rfl

theorem spHalf_eq : spHalf = 5 := rfl

/-- **A FORS tree's low half and the high half's part**: node `z`'s index is the pieces' `XOR`. -/
theorem fors_xor {ch z b h : ℕ} (hz : z ≤ 5) (hb : b < 32) (hh : h < 32) :
    32 * h / 2 ^ z ^^^ (ch * 2 ^ (10 - z) + b / 2 ^ z) = ch * 2 ^ (10 - z) + (32 * h + b) / 2 ^ z := by
  have hpos : 0 < 2 ^ z := Nat.two_pow_pos z
  have e32 : 32 * h = 2 ^ z * (2 ^ (5 - z) * h) := by
    rw [← Nat.mul_assoc, ← pow_add, show z + (5 - z) = 5 by omega]
    norm_num
  have hbz : b / 2 ^ z < 2 ^ (5 - z) := by
    rw [Nat.div_lt_iff_lt_mul hpos, ← pow_add, show 5 - z + z = 5 by omega]
    omega
  have hhz : h < 2 ^ (10 - z - (5 - z)) := by
    rw [show 10 - z - (5 - z) = 5 by omega]; omega
  rw [e32, Nat.mul_div_cancel_left _ hpos, Nat.mul_add_div hpos, Nat.mul_comm ch,
    xor_pieces hbz hhz (by omega)]
  ring

/-- A high-half node's index, from the high half alone. -/
theorem fors_high_div {z b h : ℕ} (hz : 5 ≤ z) (hb : b < 32) :
    (32 * h + b) / 2 ^ z = h / 2 ^ (z - 5) := by
  rw [show z = 5 + (z - 5) by omega, pow_add, Nat.add_sub_cancel_left, ← Nat.div_div_eq_div_mul]
  congr 1
  omega

/-- **A FORS low node's address words**: the high half's part and the arm's constant. -/
theorem forsLow_a {ch z b h : ℕ} (hz : z ≤ 5) (hb : b < 32) (hh : h < 32)
    (hfq : ρ (.fq ch z) = Prover.indexWord (32 * h / 2 ^ z)) :
    (Tm.add (sv (.fq ch z)) (cn (adrsW z (ch * 2 ^ (spHeight - z) + b / 2 ^ z))) : Tm SphName).eval ρ =
      wordN (adrsW z (ch * 2 ^ (10 - z) + (32 * h + b) / 2 ^ z)) := by
  rw [spHeight_eq]
  show ρ (.fq ch z) + wordN _ = _
  rw [hfq, indexWord_eq, add_comm, wordN_adrsW_add (by omega), Nat.xor_comm, fors_xor hz hb hh]

/-- The hinted `Q` cells of the top windows (`sp_top_q`): cell `k` is window `1`'s part of the
nodes' indices `1` to `7`, then window `2`'s `1` to `14`. -/
def qH (top k : ℕ) : E :=
  Prover.indexWord (if k < 7 then topPart top 1 / 2 ^ (k + 1) else topPart top 2 / 2 ^ (k - 6))

/-- The top leaf's windows, shifted, `XOR` to the top leaf shifted. -/
theorem top_div {top : ℕ} (ht : top < 2 ^ 20) (z : ℕ) :
    topPart top 0 / 2 ^ z ^^^ topPart top 1 / 2 ^ z ^^^ topPart top 2 / 2 ^ z = top / 2 ^ z := by
  rw [← Nat.xor_div_two_pow, ← Nat.xor_div_two_pow, top_xor ht]

/-- A bit of the low `n` bits. -/
theorem top_bit {X : ℕ} {n r : ℕ} (hn : n ≤ 7) (hr : r < n) : X % 2 ^ n / 2 ^ r % 2 = X / 2 ^ r % 2 := by
  interval_cases n <;> interval_cases r <;> omega

/-- A top window's node's bit is the top leaf's. -/
theorem topPart_bit {top w r : ℕ} (hr : r < 7 - w / 2) :
    top / 2 ^ (7 * w) % 2 ^ (7 - w / 2) / 2 ^ r % 2 = top / 2 ^ (7 * w + r) % 2 := by
  rw [top_bit (by omega) hr, Nat.div_div_eq_div_mul, ← pow_add]

/-- The `Q` cell of window `u` for node `z`: the address word of its part of the node's index. -/
theorem qH_eq {top u z : ℕ} (h1 : 1 ≤ u) (h3 : u < 3) (hz1 : 1 ≤ z) (hz : z ≤ 7 * u) :
    qH top ((u - 1) * 7 + z - 1) = wordN (adrsW 0 (topPart top u / 2 ^ z)) := by
  rw [← indexWord_eq, qH]
  obtain rfl | rfl : u = 1 ∨ u = 2 := by omega
  · rw [ite_eq_left (by omega), show (1 - 1) * 7 + z - 1 + 1 = z by omega]
  · rw [ite_eq_right (by omega), show (2 - 1) * 7 + z - 1 - 6 = z by omega]

/-- **A top window's node's address words**: `adrs_words(z, b >> (r + 1))` plus the `Q` cells of the
windows above. -/
theorem topA {top w r b z : ℕ} (hw : w < 3) (hr : r < 7 - w / 2) (ht : top < 2 ^ 20)
    (hb : b = top / 2 ^ (7 * w) % 2 ^ (7 - w / 2)) (hz : z = spTopLo w + r + 1)
    (hq : ∀ u, w < u → u < 3 → ρ (.q ((u - 1) * 7 + z - 1)) = wordN (adrsW 0 (topPart top u / 2 ^ z))) :
    ((List.range' (w + 1) (2 - w)).foldl
      (fun acc u => Tm.add acc (sv (.q ((u - 1) * 7 + z - 1)))) (cn (adrsW z (b / 2 ^ (r + 1)))) :
        Tm SphName).eval ρ = wordN (adrsW z (top / 2 ^ z)) := by
  have hz' : z = 7 * w + (r + 1) := hz
  have hz20 : z < 256 := by omega
  have hY : b / 2 ^ (r + 1) = topPart top w / 2 ^ z := by rw [topPart, ← hb, hz', mul_two_pow_div_add]
  -- the parts of the windows below are shifted out
  have hlow : ∀ u < w, topPart top u / 2 ^ z = 0 := fun u hu => by
    have h : topPart top u < 2 ^ (7 * w) := by unfold topPart; interval_cases w <;> interval_cases u <;> omega
    exact Nat.div_eq_of_lt (h.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
  rw [hY, ← top_div ht z]
  interval_cases w
  · show wordN _ + ρ (.q ((1 - 1) * 7 + z - 1)) + ρ (.q ((2 - 1) * 7 + z - 1)) = _
    rw [hq 1 (by omega) (by omega), hq 2 (by omega) (by omega), wordN_adrsW_add hz20, wordN_adrsW_add hz20]
  · show wordN _ + ρ (.q ((2 - 1) * 7 + z - 1)) = _
    rw [hq 2 (by omega) (by omega), wordN_adrsW_add hz20, hlow 0 (by omega), Nat.zero_xor]
  · show wordN _ = _
    rw [hlow 0 (by omega), hlow 1 (by omega), Nat.zero_xor, Nat.zero_xor]

end
end LeanVM.Guest.B1.Sig

/-
  LeanVM.Guest.B1.Sig.SpPaths

  The hypertree's paths in `verify_lean_sphincs`: a lower layer's one window, the top layer's three.
-/

module

public import LeanVM.Guest.B1.Sig.SpTop
import LeanVM.Core.Value.Tower
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The hypertree's paths

A layer's path climbs from its call's leaf (`leaf l`) over the hinted siblings (`sib l`), node `z` the
word `cur l z`, the top node written elsewhere. Each node row is the tree node over the node below and
the sibling in the order of the leaf's bit (`spPath_step`), its address words the number
`adrsW z (leaf >> z)`: the arm's constant (a lower layer), or the arm's constant plus the `q` cells the
windows above pin (the top layer).

* A lower layer `l` (`sp_low_arm`, arm `b`, `spLowPath l b`): five nodes at the leaf `b`, the root the
  word the next layer signs.
* The top layer (`sp_top_path`, arms `b0`, `b1`, `b2` of the windows `spTopArm 0 b0`, ...): the
  windows climb `7`, `7` and `6` levels, the leaf `spTopLeaf b0 b1 b2`, and the root is the key's
  word (`spRoot`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Core.Value.Keccak

@[expose] public section

variable {rd : Reader} {ρ : SphName → E}

/-! ## A path's values -/

/-- Layer `l`'s sibling `z`. -/
def spSibVal (ρ : SphName → E) (l z : ℕ) : List UInt8 := wordValue (ρ (.sib l z))

/-- Layer `l`'s node `z` on its path of height `n`: its word below the top, `top` at `n`. -/
def spPathVal (ρ : SphName → E) (l n : ℕ) (top : E) (z : ℕ) : List UInt8 :=
  wordValue (if z = n then top else (spCur l z).eval ρ)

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

/-- **A node row of a path**: node `z + 1` is the step over the prefix of its node and the two values,
the path's node `z` and the sibling `z`, in the order of the index's bit `z`, its address words the
node's. -/
theorem spPath_step {l n z idx tree bit : ℕ} {top : E} {P : List UInt8} {a o : Tm SphName} (hzn : z < n)
    (hc : SpCells (spC0.eval ρ) ((spTb l).eval ρ) P l tree 0) (hz : z + 1 < 256)
    (ha : a.eval ρ = wordN (adrsW (z + 1) (idx / 2 ^ (z + 1)))) (hbit : bit = idx / 2 ^ z % 2)
    (ho : o.eval ρ = if z + 1 = n then top else (spCur l (z + 1)).eval ρ)
    (hn : (spNode (spTl l) a bit (spCur l z) (sv (.sib l z)) [o] 0).Sat rd ρ) :
    spPathVal ρ l n top (z + 1) =
      kstep (P ++ HashSig.address l tree Sphincs.OverPermutation.AddressType.tree 0 (z + 1) (idx / 2 ^ (z + 1)))
        (nodeOrder (idx / 2 ^ z % 2) (spPathVal ρ l n top z) (spSibVal ρ l z)) := by
  have h := (spNode_one_iff.mp hn).2.2
  rw [spPathVal, ← ho, h, wordValue_valueWord (length_kstep _ _), ha, spTl_eval, hc.pre (by decide) hz, hbit,
    spPathVal, ite_eq_right (by omega)]
  rfl

/-- A path from its call's leaf to its top climbs, when its nodes step. -/
theorem spPath_climb {l n idx tree : ℕ} {top : E} {P : List UInt8} (hP : P.length = 20) (hn : 0 < n)
    (h : ∀ z < n, spPathVal ρ l n top (z + 1) =
      kstep (P ++ HashSig.address l tree Sphincs.OverPermutation.AddressType.tree 0 (z + 1) (idx / 2 ^ (z + 1)))
        (nodeOrder (idx / 2 ^ z % 2) (spPathVal ρ l n top z) (spSibVal ρ l z))) :
    Id.run (Sphincs.OverPermutation.climb (Sphincs.OverPermutation.treeNode (m := Id) keccakF1600 P l tree)
      (wordValue (ρ (.leaf l))) idx ((List.range n).map (spSibVal ρ l))) = wordValue top := by
  have e := climb_kstep (sib := spSibVal ρ l) (cur := spPathVal ρ l n top) (index := idx) hP n
    (fun _ _ => length_wordValue _) (fun _ _ => length_wordValue _) h
  have h0 : spPathVal ρ l n top 0 = wordValue (ρ (.leaf l)) := by
    rw [spPathVal, ite_eq_right (by omega)]
    rfl
  rw [h0] at e
  rw [e, spPathVal, ite_eq_left rfl]

/-! ## A lower layer's path -/

/-- **A lower layer's arm**: its path climbs from its call's leaf, at the leaf `b`, to the value the
next layer signs. -/
theorem sp_low_arm {l b tree : ℕ} {P : List UInt8}
    (hc : SpCells (spC0.eval ρ) ((spTb l).eval ρ) P l tree 0) (hs : Cmd.SatList rd ρ (spLowArm l b)) :
    Id.run (Sphincs.OverPermutation.climb (Sphincs.OverPermutation.treeNode (m := Id) keccakF1600 P l tree)
        (wordValue (ρ (.leaf l))) b ((List.range 5).map (spSibVal ρ l))) =
      wordValue (ρ (.signed (l + 1))) := by
  have hs := ((Cmd.satList_append _ _).mp hs).1
  simp only [spLowPath, Cmd.satList_unroll] at hs
  refine spPath_climb hc.len (by norm_num) fun z hz => ?_
  refine spPath_step hz hc (by omega) (a := cn (adrsW (z + 1) (b / 2 ^ (z + 1)))) rfl rfl ?_
    (hs (z + 1) (by omega) (by omega)).1
  split <;> rfl

/-! ## The top layer's windows -/

/-- **The top leaf** the windows' arms spell: `b0` (`7` bits), `b1` (`7`), `b2` (`6`). -/
def spTopLeaf (b0 b1 b2 : ℕ) : ℕ := b0 + 2 ^ 7 * b1 + 2 ^ 14 * b2

/-- The top window `w`'s address words at node `z`, its arm `b`'s row `r`: the arm's constant plus the
`q` cells of the windows above (`spTopWindow`). -/
def spTopA (w b z r : ℕ) : Tm SphName :=
  (List.range' (w + 1) (2 - w)).foldl (fun acc u => .add acc (sv (.q ((u - 1) * 7 + z - 1))))
    (cn (adrsW z (b / 2 ^ (r + 1))))

theorem two_pow_mul_div_le {c k z : ℕ} (h : z ≤ k) : 2 ^ k * c / 2 ^ z = c * 2 ^ (k - z) := by
  rw [show 2 ^ k * c = 2 ^ z * (c * 2 ^ (k - z)) by
    rw [mul_comm c, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' h]]
  exact Nat.mul_div_cancel_left _ (by positivity)

theorem two_pow_mul_div_ge {c k z : ℕ} (h : k ≤ z) : 2 ^ k * c / 2 ^ z = c / 2 ^ (z - k) := by
  rw [show 2 ^ z = 2 ^ k * 2 ^ (z - k) by rw [← pow_add, Nat.add_sub_cancel' h]]
  exact Nat.mul_div_mul_left _ _ (by positivity)

/-- **The top leaf's bits** above `z` are the `XOR` of the windows'. -/
theorem spTopLeaf_div {b0 b1 b2 : ℕ} (hb0 : b0 < 2 ^ 7) (hb1 : b1 < 2 ^ 7) (z : ℕ) :
    spTopLeaf b0 b1 b2 / 2 ^ z = b0 / 2 ^ z ^^^ 2 ^ 7 * b1 / 2 ^ z ^^^ 2 ^ 14 * b2 / 2 ^ z := by
  have h1 : 2 ^ 7 * b1 ^^^ b0 = 2 ^ 7 * b1 + b0 := Value.two_pow_mul_xor hb0
  have h2 : 2 ^ 14 * b2 ^^^ (2 ^ 7 * b1 + b0) = 2 ^ 14 * b2 + (2 ^ 7 * b1 + b0) :=
    Value.two_pow_mul_xor (by omega)
  have e : spTopLeaf b0 b1 b2 = 2 ^ 14 * b2 ^^^ (2 ^ 7 * b1 ^^^ b0) := by
    rw [h1, h2, spTopLeaf]
    omega
  simp only [e, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib]
  ac_rfl

/-- **The `q` cells a window above pins**: window `w ≥ 1`'s arm `b` sets `q[(w - 1) 7 + z - 1]`
to `adrs_words(0, b 2^(7 w - z))` for the nodes `z` up to its low level. -/
theorem spTopArm_q {w b : ℕ} (hw : w ≠ 0) (h : Cmd.SatList rd ρ (spTopArm w b)) {z : ℕ} (hz1 : 1 ≤ z)
    (hz : z ≤ spTopLo w) : ρ (.q ((w - 1) * 7 + z - 1)) = wordN (adrsW 0 (b * 2 ^ (spTopLo w - z))) := by
  simp only [spTopArm, spTopWindow, Cmd.satList_append, Cmd.satList_unroll, hw, ↓reduceIte] at h
  exact (h.1.2 z hz1 (by omega)).1

/-- **A top window's node row**, row `r` of window `w`'s arm. -/
theorem spTopArm_node {w b r : ℕ} (hr : r < spTopN w) (hs : Cmd.SatList rd ρ (spTopArm w b)) :
    (spNode (spTl 2) (spTopA w b (spTopLo w + r + 1) r) (b / 2 ^ r % 2) (spCur 2 (spTopLo w + r))
      (sv (.sib 2 (spTopLo w + r))) [if spTopLo w + r + 1 = 20 then spRoot else spCur 2 (spTopLo w + r + 1)]
      0).Sat rd ρ := by
  simp only [spTopArm, spTopWindow, Cmd.satList_append, Cmd.satList_unroll] at hs
  exact (hs.1.1.1 r (Nat.zero_le _) hr).1

/-- **The key's root holds twenty bytes**: the top node writes it. -/
theorem spRoot_holds {b : ℕ} (hs : Cmd.SatList rd ρ (spTopArm 2 b)) : WordHolds 20 (spRoot.eval ρ) := by
  have h := (spNode_one_iff.mp (spTopArm_node (r := 5) (by decide) hs)).2.2
  rw [show (if spTopLo 2 + 5 + 1 = 20 then spRoot else spCur 2 (spTopLo 2 + 5 + 1)) = spRoot from rfl] at h
  rw [h]
  exact wordHolds_valueWord (length_kstep _ _)

/-- **A top window's node** `z + 1`, `z = 7 w + r`, is the step over the prefix of the node and the two
values, when the arm's address words are the node's. -/
theorem spTop_node {w b r z idx tree : ℕ} {P : List UInt8} (hr : r < spTopN w) (hzz : z = spTopLo w + r)
    (hs : Cmd.SatList rd ρ (spTopArm w b)) (hc : SpCells (spC0.eval ρ) ((spTb 2).eval ρ) P 2 tree 0)
    (hz : z < 20) (ha : (spTopA w b (z + 1) r).eval ρ = wordN (adrsW (z + 1) (idx / 2 ^ (z + 1))))
    (hbit : b / 2 ^ r % 2 = idx / 2 ^ z % 2) :
    spPathVal ρ 2 20 (spRoot.eval ρ) (z + 1) =
      kstep (P ++ HashSig.address 2 tree Sphincs.OverPermutation.AddressType.tree 0 (z + 1) (idx / 2 ^ (z + 1)))
        (nodeOrder (idx / 2 ^ z % 2) (spPathVal ρ 2 20 (spRoot.eval ρ) z) (spSibVal ρ 2 z)) := by
  subst hzz
  refine spPath_step hz hc (by omega) ha hbit ?_ (spTopArm_node hr hs)
  split <;> rfl

/-! ## The top windows' address words -/

/-- **Window `0`'s node `z + 1`'s address words** are the arm's constant plus the two `q` cells the
windows above pin: node `(z + 1, leaf / 2^(z + 1))`'s. -/
theorem spTop_addr0 {b0 b1 b2 z : ℕ} (hb0 : b0 < 2 ^ 7) (hb1 : b1 < 2 ^ 7) (hz : z + 1 ≤ 7)
    (h1 : ρ (.q ((1 - 1) * 7 + (z + 1) - 1)) = wordN (adrsW 0 (b1 * 2 ^ (7 - (z + 1)))))
    (h2 : ρ (.q ((2 - 1) * 7 + (z + 1) - 1)) = wordN (adrsW 0 (b2 * 2 ^ (14 - (z + 1))))) :
    (spTopA 0 b0 (z + 1) z).eval ρ = wordN (adrsW (z + 1) (spTopLeaf b0 b1 b2 / 2 ^ (z + 1))) := by
  show wordN (adrsW (z + 1) (b0 / 2 ^ (z + 1))) + ρ (.q ((1 - 1) * 7 + (z + 1) - 1)) +
    ρ (.q ((2 - 1) * 7 + (z + 1) - 1)) = _
  rw [h1, h2, wordN_adrsW_add (by omega), wordN_adrsW_add (by omega), spTopLeaf_div hb0 hb1,
    two_pow_mul_div_le (by omega : z + 1 ≤ 7), two_pow_mul_div_le (by omega : z + 1 ≤ 14)]

/-- **Window `1`'s node `z + 1`'s address words**: the arm's constant plus the one `q` cell the top
window pins. -/
theorem spTop_addr1 {b0 b1 b2 z : ℕ} (hb0 : b0 < 2 ^ 7) (hb1 : b1 < 2 ^ 7) (hz : 7 ≤ z) (hz' : z + 1 ≤ 14)
    (h2 : ρ (.q ((2 - 1) * 7 + (z + 1) - 1)) = wordN (adrsW 0 (b2 * 2 ^ (14 - (z + 1))))) :
    (spTopA 1 b1 (z + 1) (z - 7)).eval ρ = wordN (adrsW (z + 1) (spTopLeaf b0 b1 b2 / 2 ^ (z + 1))) := by
  show wordN (adrsW (z + 1) (b1 / 2 ^ (z - 7 + 1))) + ρ (.q ((2 - 1) * 7 + (z + 1) - 1)) = _
  rw [h2, wordN_adrsW_add (by omega), spTopLeaf_div hb0 hb1, two_pow_mul_div_ge (by omega : 7 ≤ z + 1),
    two_pow_mul_div_le (by omega : z + 1 ≤ 14),
    Nat.div_eq_of_lt (lt_of_lt_of_le hb0 (Nat.pow_le_pow_right (by norm_num) (by omega))),
    show z + 1 - 7 = z - 7 + 1 by omega, Nat.zero_xor]

/-- **Window `2`'s node `z + 1`'s address words** are the arm's constant. -/
theorem spTop_addr2 {b0 b1 b2 z : ℕ} (hb0 : b0 < 2 ^ 7) (hb1 : b1 < 2 ^ 7) (hz : 14 ≤ z) :
    (spTopA 2 b2 (z + 1) (z - 14)).eval ρ = wordN (adrsW (z + 1) (spTopLeaf b0 b1 b2 / 2 ^ (z + 1))) := by
  show wordN (adrsW (z + 1) (b2 / 2 ^ (z - 14 + 1))) = _
  rw [spTopLeaf_div hb0 hb1, two_pow_mul_div_ge (by omega : 14 ≤ z + 1),
    Nat.div_eq_of_lt (lt_of_lt_of_le hb0 (Nat.pow_le_pow_right (by norm_num) (by omega))),
    Nat.div_eq_of_lt (lt_of_lt_of_le (show 2 ^ 7 * b1 < 2 ^ 14 by omega)
      (Nat.pow_le_pow_right (by norm_num) (by omega))),
    show z + 1 - 14 = z - 14 + 1 by omega, Nat.zero_xor, Nat.zero_xor]

/-! ## The top leaf's bits -/

theorem spTopLeaf_bit0 {b0 b1 b2 : ℕ} {zz : ℕ} (hz : zz < 7) :
    b0 / 2 ^ zz % 2 = spTopLeaf b0 b1 b2 / 2 ^ zz % 2 := by
  unfold spTopLeaf
  interval_cases zz <;> norm_num <;> omega

theorem spTopLeaf_bit1 {b0 b1 b2 : ℕ} (hb0 : b0 < 2 ^ 7) {zz : ℕ} (hz : 7 ≤ zz) (hz' : zz < 14) :
    b1 / 2 ^ (zz - 7) % 2 = spTopLeaf b0 b1 b2 / 2 ^ zz % 2 := by
  unfold spTopLeaf
  interval_cases zz <;> norm_num <;> omega

theorem spTopLeaf_bit2 {b0 b1 b2 : ℕ} (hb0 : b0 < 2 ^ 7) (hb1 : b1 < 2 ^ 7) {zz : ℕ} (hz : 14 ≤ zz)
    (hz' : zz < 20) : b2 / 2 ^ (zz - 14) % 2 = spTopLeaf b0 b1 b2 / 2 ^ zz % 2 := by
  unfold spTopLeaf
  interval_cases zz <;> norm_num <;> omega

/-! ## The top layer's path -/

/-- **The top layer's path climbs** from its call's leaf, at the leaf the three windows' arms spell, to
the key's root. -/
theorem sp_top_path {P : List UInt8} {b0 b1 b2 : ℕ} (hb0 : b0 < 2 ^ 7) (hb1 : b1 < 2 ^ 7)
    (hc : SpCells (spC0.eval ρ) ((spTb 2).eval ρ) P 2 0 0)
    (h0 : Cmd.SatList rd ρ (spTopArm 0 b0)) (h1 : Cmd.SatList rd ρ (spTopArm 1 b1))
    (h2 : Cmd.SatList rd ρ (spTopArm 2 b2)) :
    Id.run (Sphincs.OverPermutation.climb (Sphincs.OverPermutation.treeNode (m := Id) keccakF1600 P 2 0)
        (wordValue (ρ (.leaf 2))) (spTopLeaf b0 b1 b2) ((List.range 20).map (spSibVal ρ 2))) =
      wordValue (spRoot.eval ρ) := by
  have q1 : ∀ z, z + 1 ≤ 7 → ρ (.q ((1 - 1) * 7 + (z + 1) - 1)) = wordN (adrsW 0 (b1 * 2 ^ (7 - (z + 1)))) :=
    fun z hz => spTopArm_q (w := 1) (by norm_num) h1 (by omega) hz
  have q2 : ∀ z, z + 1 ≤ 14 → ρ (.q ((2 - 1) * 7 + (z + 1) - 1)) = wordN (adrsW 0 (b2 * 2 ^ (14 - (z + 1)))) :=
    fun z hz => spTopArm_q (w := 2) (by norm_num) h2 (by omega) hz
  refine spPath_climb hc.len (by norm_num) fun z hz => ?_
  by_cases a0 : z < 7
  · exact spTop_node (w := 0) (r := z) a0 (by simp [spTopLo]) h0 hc hz
      (spTop_addr0 hb0 hb1 (by omega) (q1 z (by omega)) (q2 z (by omega))) (spTopLeaf_bit0 a0)
  by_cases a1 : z < 14
  · exact spTop_node (w := 1) (r := z - 7) (by unfold spTopN; omega) (by unfold spTopLo; omega) h1 hc hz
      (spTop_addr1 hb0 hb1 (by omega) (by omega) (q2 z (by omega))) (spTopLeaf_bit1 hb0 (by omega) a1)
  · exact spTop_node (w := 2) (r := z - 14) (by unfold spTopN; omega) (by unfold spTopLo; omega) h2 hc hz
      (spTop_addr2 hb0 hb1 (by omega)) (spTopLeaf_bit2 hb0 hb1 (by omega) hz)

end
end LeanVM.Guest.B1.Sig

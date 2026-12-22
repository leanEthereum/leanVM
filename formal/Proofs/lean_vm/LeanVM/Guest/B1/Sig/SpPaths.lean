/-
  LeanVM.Guest.B1.Sig.SpPaths

  The hypertree's paths in `verify_lean_sphincs`: a lower layer's one window, the top layer's three.
-/

module

public import LeanVM.Guest.B1.Sig.SpTop
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The hypertree's paths

A layer's path climbs from its call's leaf slot (`leaf l`) over the hinted siblings (`sib l`), node
`z` the slot `cur[2 z..2 z + 2]`, the top node written elsewhere. Each node row is the tree node
over the node below and the sibling in the order of the leaf's bit (`spPath_step`), its address
word `z x^40 + BE32(leaf >> z) x^48` the arm's constant (a lower layer) or the arm's constant plus
the `q` cells the windows above pin (the top layer).

* A lower layer `l` (`sp_low_path`, arm `b`, `spLowPath l b`): five nodes at the leaf `b`, the root
  the next layer's signed slot.
* The top layer (`sp_top_path`, arms `b0`, `b1`, `b2` of the windows `spTopArm 0 b0`, ...): the
  windows climb `7`, `7` and `6` levels, the leaf `spTopLeaf b0 b1 b2`, and the root is written at
  byte `8` of the digest input's cells `2` and `3` (`spDg2`, `spDg3`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

@[expose] public section

variable {rd : Reader} {ρ : SphName → E}

/-! ## A path's values -/

/-- Layer `l`'s sibling `z`. -/
def spSibVal (ρ : SphName → E) (l z : ℕ) : List UInt8 :=
  slotValue (ρ (.sib l (2 * z))) (ρ (.sib l (2 * z + 1)))

/-- Layer `l`'s node `z` on its path of height `n`: its slot below the top, `top` at `n`. -/
def spPathVal (ρ : SphName → E) (l n : ℕ) (top : List UInt8) (z : ℕ) : List UInt8 :=
  if z = n then top else slotValue ((spCur l (2 * z)).eval ρ) ((spCur l (2 * z + 1)).eval ρ)

theorem length_spPathVal {l n : ℕ} {top : List UInt8} (ht : top.length = 20) (z : ℕ) :
    (spPathVal ρ l n top z).length = 20 := by
  unfold spPathVal
  split
  · exact ht
  · exact length_slotValue _ _

/-- **A node row of a path**: node `zz + 1` is the step over the prefix of its node and the two
values, the path's node `zz` and the sibling `zz`, in the order of the index's bit `zz`, its address
word the node's. -/
theorem spPath_step {l n zz idx tree bit p : ℕ} {top P : List UInt8} {A x0 x1 s0 s1 : Tm SphName}
    {outs : List (Tm SphName)} (hzn : zz < n)
    (hc : SpTCell (spC0.eval ρ) ((spTl l).eval ρ) P l tree) (hz : zz + 1 < 256)
    (ha : A.eval ρ = wordN (spNodeAddr (zz + 1) (idx / 2 ^ (zz + 1))))
    (hx0 : x0 = spCur l (2 * zz)) (hx1 : x1 = spCur l (2 * zz + 1)) (hs0 : s0 = sv (.sib l (2 * zz)))
    (hs1 : s1 = sv (.sib l (2 * zz + 1))) (hbit : bit = idx / 2 ^ zz % 2)
    (hout : placedBytes (placeAt p) (outs.map (Tm.eval ρ)) = spPathVal ρ l n top (zz + 1))
    (hn : (if bit = 0 then thNode spC0 (spTl l) A [x0, x1] [s0, s1] outs p
      else thNode spC0 (spTl l) A [s0, s1] [x0, x1] outs p).Sat rd ρ) :
    spPathVal ρ l n top (zz + 1) =
      kstep (P ++ HashSig.address l tree Sphincs.OverPermutation.AddressType.tree 0 (zz + 1) (idx / 2 ^ (zz + 1)))
        (nodeOrder (idx / 2 ^ zz % 2) (spPathVal ρ l n top zz) (spSibVal ρ l zz)) := by
  subst hx0 hx1 hs0 hs1 hbit
  rw [← hout, spNode_step hc hz ha hn]
  have : zz ≠ n := by omega
  simp only [spPathVal, spSibVal, this, ↓reduceIte, Tm.eval]

/-- A path from its call's leaf slot to its top climbs, when its nodes step. -/
theorem spPath_climb {l n idx tree : ℕ} {top P : List UInt8} (hP : P.length = 20) (ht : top.length = 20)
    (h : ∀ zz < n, spPathVal ρ l n top (zz + 1) =
      kstep (P ++ HashSig.address l tree Sphincs.OverPermutation.AddressType.tree 0 (zz + 1) (idx / 2 ^ (zz + 1)))
        (nodeOrder (idx / 2 ^ zz % 2) (spPathVal ρ l n top zz) (spSibVal ρ l zz))) (hn : 0 < n) :
    Id.run (Sphincs.OverPermutation.climb (Sphincs.OverPermutation.treeNode (m := Id) keccakF1600 P l tree)
      (slotValue (ρ (.leaf l 0)) (ρ (.leaf l 1))) idx ((List.range n).map (spSibVal ρ l))) = top := by
  have e := climb_kstep (sib := spSibVal ρ l) (cur := spPathVal ρ l n top) (index := idx) hP n
    (fun z _ => length_spPathVal ht z) (fun z _ => length_slotValue _ _) h
  have h0 : spPathVal ρ l n top 0 = slotValue (ρ (.leaf l 0)) (ρ (.leaf l 1)) := by
    simp only [spPathVal, show (0 : ℕ) ≠ n by omega, ↓reduceIte, spCur]
    rfl
  rw [h0] at e
  rw [e]
  simp [spPathVal]

/-! ## An arm's address word -/

/-- **A node's constant** `spInner z v` is the word of `z x^40 ^^^ BE32(v)`, for `z < 256`. -/
theorem eval_spInner (ρ : SphName → E) {z : ℕ} (hz : z < 256) (v : ℕ) :
    (spInner z v : Tm SphName).eval ρ = wordN (z * 2 ^ 40 ^^^ spBeWord v) := by
  rw [← spNodeAddr_eq_xor hz]
  rfl

/-- A node's constant is its address word when `z < 256`. -/
theorem eval_spInner_addr (ρ : SphName → E) {z : ℕ} (hz : z < 256) (v : ℕ) :
    (spInner z v : Tm SphName).eval ρ = wordN (spNodeAddr z v) := by
  rw [eval_spInner ρ hz, spNodeAddr_eq_xor hz]

/-! ## A lower layer's path -/

/-- **A lower layer's path climbs** from its call's leaf slot, at the leaf `b`, to the next layer's
signed slot. -/
theorem sp_low_path {l b tree : ℕ} {P : List UInt8} (hP : P.length = 20)
    (hc : SpTCell (spC0.eval ρ) ((spTl l).eval ρ) P l tree)
    (hs : Cmd.SatList rd ρ (spLowPath l b)) :
    Id.run (Sphincs.OverPermutation.climb (Sphincs.OverPermutation.treeNode (m := Id) keccakF1600 P l tree)
        (slotValue (ρ (.leaf l 0)) (ρ (.leaf l 1))) b ((List.range 5).map (spSibVal ρ l))) =
      slotValue (ρ (.signed (l + 1) 0)) (ρ (.signed (l + 1) 1)) := by
  simp only [spLowPath, Cmd.satList_unroll] at hs
  refine spPath_climb hP (length_slotValue _ _) (fun zz hzz => ?_) (by norm_num)
  have hn := hs (zz + 1) (by omega) (by omega)
  simp only [Cmd.satList_cons, Cmd.satList_nil, and_true] at hn
  refine spPath_step hzz hc (by omega) (eval_spInner_addr ρ (by omega) _) (x0 := spCur l (2 * (zz + 1) - 2))
    (x1 := spCur l (2 * (zz + 1) - 1)) (s0 := sv (.sib l (2 * (zz + 1) - 2)))
    (s1 := sv (.sib l (2 * (zz + 1) - 1))) (bit := b / 2 ^ (zz + 1 - 1) % 2) rfl
    rfl rfl rfl rfl ?_ hn
  by_cases h5 : zz + 1 = 5
  · rw [ite_eq_left h5]
    simp only [spPathVal, h5, ↓reduceIte, List.map, Tm.eval]
    rfl
  · rw [ite_eq_right h5]
    simp only [spPathVal, h5, ↓reduceIte, List.map]
    rfl

/-! ## The top layer's windows -/

/-- **The top leaf** the windows' arms spell: `b0` (`7` bits), `b1` (`7`), `b2` (`6`). -/
def spTopLeaf (b0 b1 b2 : ℕ) : ℕ := b0 + 2 ^ 7 * b1 + 2 ^ 14 * b2

/-- The top window `w`'s address word at node `z`, its arm `b`'s row `r`: the arm's constant plus
the `q` cells of the windows above (`spTopWindow`). -/
def spTopA (w b z r : ℕ) : Tm SphName :=
  (List.range' (w + 1) (2 - w)).foldl (fun acc u => .add acc (sv (.q ((u - 1) * 7 + z - 1))))
    (spInner z (b / 2 ^ (r + 1)))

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
to `BE32(b 2^(7 w - z))` for the nodes `z` up to its low level. -/
theorem spTopArm_q {w b : ℕ} (hw : w ≠ 0) (h : Cmd.SatList rd ρ (spTopArm w b)) {z : ℕ} (hz1 : 1 ≤ z)
    (hz : z ≤ spTopLo w) : ρ (.q ((w - 1) * 7 + z - 1)) = wordN (spBeWord (b * 2 ^ (spTopLo w - z))) := by
  simp only [spTopArm, spTopWindow, Cmd.satList_append, Cmd.satList_unroll, hw, ↓reduceIte] at h
  have := h.1.2 z hz1 (by omega)
  have h1 : ρ (.q ((w - 1) * 7 + z - 1)) = wordN (adrsW 0 (b * 2 ^ (spTopLo w - z))) := this.1
  rw [h1, show adrsW 0 (b * 2 ^ (spTopLo w - z)) = spBeWord (b * 2 ^ (spTopLo w - z)) from
    by simp only [adrsW, spBeWord, Nat.zero_mul, Nat.zero_add]]

/-- **A top window's pins on the index's words**: its arm `b` sets `hx[2 + 4 w..6 + 4 w]`. -/
theorem spTopArm_hx {w b : ℕ} (h : Cmd.SatList rd ρ (spTopArm w b)) :
    ρ (.hx (2 + 4 * w)) = word (spBeTree (b * 2 ^ (spTopLo w + 5))) 0 ∧
    ρ (.hx (3 + 4 * w)) = word (spBeTree (b * 2 ^ spTopLo w)) 0 ∧
    ρ (.hx (4 + 4 * w)) = word (b * 2 ^ spTopLo w / 2 ^ 16 % 256 * 2 ^ 56) 0 ∧
    ρ (.hx (5 + 4 * w)) = word (b * 2 ^ spTopLo w / 2 ^ 8 % 256 + b * 2 ^ spTopLo w % 256 * 2 ^ 8) 0 := by
  simp only [spTopArm, spTopWindow, Cmd.satList_append, Cmd.satList_unroll] at h
  have := h.1.1.2
  simpa [Cmd.satList_cons, Cmd.satList_nil, Cmd.Sat, Tm.eval] using this

/-- **A top window's node row**: node `zz + 1`, `zz = 7 w + r`, is the step over the prefix of the
node and the two values, the path's node `zz` and the sibling `zz`, in the order of the index's bit
`zz`, when the arm's address word is the node's; the top node's output is `top`. -/
theorem spTop_node {w b r zz idx tree : ℕ} {top P : List UInt8} (hr : r < spTopN w)
    (hzz : zz = spTopLo w + r) (hs : Cmd.SatList rd ρ (spTopArm w b))
    (hc : SpTCell (spC0.eval ρ) ((spTl 2).eval ρ) P 2 tree) (hz : zz + 1 ≤ 20)
    (ha : (spTopA w b (zz + 1) r).eval ρ = wordN (spNodeAddr (zz + 1) (idx / 2 ^ (zz + 1))))
    (hbit : b / 2 ^ r % 2 = idx / 2 ^ zz % 2)
    (htop : placedBytes (placeAt 8) [spDg2.eval ρ, spDg3.eval ρ] = top) :
    spPathVal ρ 2 20 top (zz + 1) =
      kstep (P ++ HashSig.address 2 tree Sphincs.OverPermutation.AddressType.tree 0 (zz + 1) (idx / 2 ^ (zz + 1)))
        (nodeOrder (idx / 2 ^ zz % 2) (spPathVal ρ 2 20 top zz) (spSibVal ρ 2 zz)) := by
  simp only [spTopArm, spTopWindow, Cmd.satList_append, Cmd.satList_unroll] at hs
  have hn := hs.1.1.1 r (Nat.zero_le _) hr
  simp only [Cmd.satList_cons, Cmd.satList_nil, and_true] at hn
  subst hzz
  refine spPath_step (n := 20) (A := spTopA w b (spTopLo w + r + 1) r) (by omega) hc (by omega) ha
    (x0 := spCur 2 (2 * (spTopLo w + r + 1) - 2)) (x1 := spCur 2 (2 * (spTopLo w + r + 1) - 1))
    (s0 := sv (.sib 2 (2 * (spTopLo w + r + 1) - 2))) (s1 := sv (.sib 2 (2 * (spTopLo w + r + 1) - 1)))
    (by rw [show 2 * (spTopLo w + r + 1) - 2 = 2 * (spTopLo w + r) by omega])
    (by rw [show 2 * (spTopLo w + r + 1) - 1 = 2 * (spTopLo w + r) + 1 by omega])
    (by rw [show 2 * (spTopLo w + r + 1) - 2 = 2 * (spTopLo w + r) by omega])
    (by rw [show 2 * (spTopLo w + r + 1) - 1 = 2 * (spTopLo w + r) + 1 by omega]) hbit ?_ hn
  by_cases h20 : spTopLo w + r + 1 = 20
  · simp only [h20, ↓reduceIte, spPathVal, List.map]
    exact htop
  · simp only [h20, ↓reduceIte, spPathVal, List.map]
    rfl

/-! ## The top windows' address words -/

/-- The word of three parts: `XOR`. -/
theorem wordN_add3 (a b c : ℕ) : wordN a + wordN b + wordN c = wordN (a ^^^ b ^^^ c) := by
  rw [wordN_add_wordN, wordN_add_wordN]

/-- **Window `0`'s node `z`'s address word** is the arm's constant plus the two `q` cells the
windows above pin: node `(z, leaf / 2^z)`'s. -/
theorem spTop_addr0 {b0 b1 b2 zz : ℕ} (hb0 : b0 < 2 ^ 7) (hb1 : b1 < 2 ^ 7) (hz : zz + 1 ≤ 7)
    (h1 : ρ (.q ((1 - 1) * 7 + (zz + 1) - 1)) = wordN (spBeWord (b1 * 2 ^ (7 - (zz + 1)))))
    (h2 : ρ (.q ((2 - 1) * 7 + (zz + 1) - 1)) = wordN (spBeWord (b2 * 2 ^ (14 - (zz + 1))))) :
    (spTopA 0 b0 (zz + 1) zz).eval ρ = wordN (spNodeAddr (zz + 1) (spTopLeaf b0 b1 b2 / 2 ^ (zz + 1))) := by
  show (spInner (zz + 1) (b0 / 2 ^ (zz + 1))).eval ρ + ρ (.q ((1 - 1) * 7 + (zz + 1) - 1)) +
    ρ (.q ((2 - 1) * 7 + (zz + 1) - 1)) = _
  rw [eval_spInner _ (by omega), h1, h2, wordN_add3, spNodeAddr_eq_xor (by omega), spTopLeaf_div hb0 hb1,
    two_pow_mul_div_le (by omega : zz + 1 ≤ 7), two_pow_mul_div_le (by omega : zz + 1 ≤ 14),
    spBeWord_xor, spBeWord_xor]
  ac_rfl

/-- **Window `1`'s node `z`'s address word**: the arm's constant plus the one `q` cell the top
window pins. -/
theorem spTop_addr1 {b0 b1 b2 zz : ℕ} (hb0 : b0 < 2 ^ 7) (hb1 : b1 < 2 ^ 7) (hz : 7 ≤ zz)
    (hz' : zz + 1 ≤ 14)
    (h2 : ρ (.q ((2 - 1) * 7 + (zz + 1) - 1)) = wordN (spBeWord (b2 * 2 ^ (14 - (zz + 1))))) :
    (spTopA 1 b1 (zz + 1) (zz - 7)).eval ρ = wordN (spNodeAddr (zz + 1) (spTopLeaf b0 b1 b2 / 2 ^ (zz + 1))) := by
  show (spInner (zz + 1) (b1 / 2 ^ (zz - 7 + 1))).eval ρ + ρ (.q ((2 - 1) * 7 + (zz + 1) - 1)) = _
  rw [eval_spInner _ (by omega), h2, wordN_add_wordN, spNodeAddr_eq_xor (by omega), spTopLeaf_div hb0 hb1,
    two_pow_mul_div_ge (by omega : 7 ≤ zz + 1), two_pow_mul_div_le (by omega : zz + 1 ≤ 14),
    Nat.div_eq_of_lt (lt_of_lt_of_le hb0 (Nat.pow_le_pow_right (by norm_num) (by omega))),
    show zz + 1 - 7 = zz - 7 + 1 by omega, Nat.zero_xor, spBeWord_xor]
  ac_rfl

/-- **Window `2`'s node `z`'s address word** is the arm's constant. -/
theorem spTop_addr2 {b0 b1 b2 zz : ℕ} (hb0 : b0 < 2 ^ 7) (hb1 : b1 < 2 ^ 7) (hz : 14 ≤ zz)
    (hz' : zz + 1 ≤ 20) :
    (spTopA 2 b2 (zz + 1) (zz - 14)).eval ρ = wordN (spNodeAddr (zz + 1) (spTopLeaf b0 b1 b2 / 2 ^ (zz + 1))) := by
  show (spInner (zz + 1) (b2 / 2 ^ (zz - 14 + 1))).eval ρ = _
  rw [eval_spInner _ (by omega), spNodeAddr_eq_xor (by omega), spTopLeaf_div hb0 hb1,
    two_pow_mul_div_ge (by omega : 14 ≤ zz + 1),
    Nat.div_eq_of_lt (lt_of_lt_of_le hb0 (Nat.pow_le_pow_right (by norm_num) (by omega))),
    Nat.div_eq_of_lt (lt_of_lt_of_le (show 2 ^ 7 * b1 < 2 ^ 14 by omega)
      (Nat.pow_le_pow_right (by norm_num) (by omega))),
    show zz + 1 - 14 = zz - 14 + 1 by omega]
  simp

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

/-- **The top layer's path climbs** from its call's leaf slot, at the leaf the three windows' arms
spell, to the root: the value written at byte `8` of the digest input's cells `2` and `3`. -/
theorem sp_top_path {P : List UInt8} (hP : P.length = 20) {b0 b1 b2 : ℕ} (hb0 : b0 < 2 ^ 7)
    (hb1 : b1 < 2 ^ 7) (hc : SpTCell (spC0.eval ρ) ((spTl 2).eval ρ) P 2 0)
    (h0 : Cmd.SatList rd ρ (spTopArm 0 b0)) (h1 : Cmd.SatList rd ρ (spTopArm 1 b1))
    (h2 : Cmd.SatList rd ρ (spTopArm 2 b2)) :
    Id.run (Sphincs.OverPermutation.climb (Sphincs.OverPermutation.treeNode (m := Id) keccakF1600 P 2 0)
        (slotValue (ρ (.leaf 2 0)) (ρ (.leaf 2 1))) (spTopLeaf b0 b1 b2)
        ((List.range 20).map (spSibVal ρ 2))) =
      placedBytes (placeAt 8) [spDg2.eval ρ, spDg3.eval ρ] := by
  refine spPath_climb hP (length_placedBytes _ _ (show placedCells (placeAt 8) ≤ 2 by native_decide)) (fun zz hzz => ?_) (by norm_num)
  by_cases a0 : zz < 7
  · have e1 : ρ (.q ((1 - 1) * 7 + (zz + 1) - 1)) = wordN (spBeWord (b1 * 2 ^ (7 - (zz + 1)))) :=
      spTopArm_q (w := 1) (by norm_num) h1 (by omega) (by unfold spTopLo; omega)
    have e2 : ρ (.q ((2 - 1) * 7 + (zz + 1) - 1)) = wordN (spBeWord (b2 * 2 ^ (14 - (zz + 1)))) :=
      spTopArm_q (w := 2) (by norm_num) h2 (by omega) (by unfold spTopLo; omega)
    exact spTop_node (w := 0) (r := zz) (by unfold spTopN; omega) (by simp [spTopLo]) h0 hc (by omega)
      (spTop_addr0 hb0 hb1 (by omega) e1 e2) (spTopLeaf_bit0 a0) rfl
  · by_cases a1 : zz < 14
    · have e2 : ρ (.q ((2 - 1) * 7 + (zz + 1) - 1)) = wordN (spBeWord (b2 * 2 ^ (14 - (zz + 1)))) :=
        spTopArm_q (w := 2) (by norm_num) h2 (by omega) (by unfold spTopLo; omega)
      exact spTop_node (w := 1) (r := zz - 7) (by unfold spTopN; omega) (by unfold spTopLo; omega) h1 hc
        (by omega) (spTop_addr1 hb0 hb1 (by omega) (by omega) e2) (spTopLeaf_bit1 hb0 (by omega) a1) rfl
    · exact spTop_node (w := 2) (r := zz - 14) (by unfold spTopN; omega) (by unfold spTopLo; omega) h2 hc
        (by omega) (spTop_addr2 hb0 hb1 (by omega) (by omega)) (spTopLeaf_bit2 hb0 hb1 (by omega) hzz) rfl

/-- **The top layer's root** at the digest input's cells, as the claim holds it: the climb reaches
`root` when the cells `2` and `3` hold it at byte `8`. -/
theorem sp_top_path_root {P root : List UInt8} (hP : P.length = 20) {b0 b1 b2 : ℕ} (hb0 : b0 < 2 ^ 7)
    (hb1 : b1 < 2 ^ 7) (hc : SpTCell (spC0.eval ρ) ((spTl 2).eval ρ) P 2 0)
    (h0 : Cmd.SatList rd ρ (spTopArm 0 b0)) (h1 : Cmd.SatList rd ρ (spTopArm 1 b1))
    (h2 : Cmd.SatList rd ρ (spTopArm 2 b2))
    (hroot : placedBytes (placeAt 8) [spDg2.eval ρ, spDg3.eval ρ] = root) :
    Id.run (Sphincs.OverPermutation.climb (Sphincs.OverPermutation.treeNode (m := Id) keccakF1600 P 2 0)
        (slotValue (ρ (.leaf 2 0)) (ρ (.leaf 2 1))) (spTopLeaf b0 b1 b2)
        ((List.range 20).map (spSibVal ρ 2))) = root :=
  hroot ▸ sp_top_path hP hb0 hb1 hc h0 h1 h2

/-- **A lower layer's arm**: its path climbs. -/
theorem sp_low_arm {l b tree : ℕ} {P : List UInt8} (hP : P.length = 20)
    (hc : SpTCell (spC0.eval ρ) ((spTl l).eval ρ) P l tree)
    (hs : Cmd.SatList rd ρ (spLowArm l b)) :
    Id.run (Sphincs.OverPermutation.climb (Sphincs.OverPermutation.treeNode (m := Id) keccakF1600 P l tree)
        (slotValue (ρ (.leaf l 0)) (ρ (.leaf l 1))) b ((List.range 5).map (spSibVal ρ l))) =
      slotValue (ρ (.signed (l + 1) 0)) (ρ (.signed (l + 1) 1)) :=
  sp_low_path hP hc ((Cmd.satList_append _ _).mp hs).1

end
end LeanVM.Guest.B1.Sig

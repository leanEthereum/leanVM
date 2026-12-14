/-
  LeanVM.Guest.B1.Sig.SpPaths

  The hypertree's paths in `verify_lean_sphincs`: a lower layer's one window, the top layer's three.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsFors
import Mathlib.Tactic.IntervalCases

/-!
# The hypertree's paths

A layer's path climbs from its call's leaf slot over the hinted siblings (`lSib`), node `z` the
slot `cur[2 z..2 z + 2]` (`pCur`), the top node written elsewhere. Each node row is the tree node
over the node below and the sibling in the order of the leaf's bit (`path_node_step`), its address
word `z x^24 + BE32(leaf >> z) x^32` the arm's constant (a lower layer, `lowPath_addr`) or the arm's
constant plus the parts the windows above pin (the top layer, `topW0_addr`, `topW1_addr`,
`topW2_addr`).

* A lower layer `l` (`sp_low_path`): one window at the arm `b`, the leaf `b mod 32`, its root the
  next layer's signed slot.
* The top layer (`sp_top_path`): three windows at the arms `b0`, `b1`, `b2`, the leaf
  `topLeaf b0 b1 (b2 mod 128)`, its root at byte `4` of the claim's cells `3`, `4`.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

@[expose] public section

variable {rd : Reader} {ρ : SphName → E}

/-- Layer `l`'s sibling `z`. -/
noncomputable def lSib (ρ : SphName → E) (l z : ℕ) : List UInt8 :=
  slotValue (ρ (.sib l (2 * z))) (ρ (.sib l (2 * z + 1)))

/-- Layer `l`'s node `z` on its path of height `n`: its slot below the top, `top` at `n`. -/
noncomputable def pCur (ρ : SphName → E) (l n : ℕ) (top : List UInt8) (z : ℕ) : List UInt8 :=
  if z = n then top else slotValue ((spCur l (2 * z)).eval ρ) ((spCur l (2 * z + 1)).eval ρ)

theorem length_pCur {l n : ℕ} {top : List UInt8} (ht : top.length = 18) (z : ℕ) : (pCur ρ l n top z).length = 18 := by
  unfold pCur
  split
  · exact ht
  · exact length_slotValue _ _

/-- **A node row of a path**: node `z + 1` is the tree node over node `z` and the sibling in the order
of the leaf `idx`'s bit `z`, its address word the node's. -/
theorem path_node_step {t : E} {P : List UInt8} {l tree n : ℕ} {top : List UInt8}
    (hc : SpTCell (ρ (.c 0)) t P l tree Sphincs.OverPermutation.AddressType.tree 0) {z z' bit idx : ℕ} (hz : z < n)
    (hn256 : n < 256) (hidx : idx / 2 ^ (z + 1) < 2 ^ 32) {T A : Tm SphName}
    {out : Option (List (Tm SphName) × Fin 8)} {o0 o1 : Tm SphName} {c : Fin 8}
    (hz' : z' = z + 1) (hT : T.eval ρ = t)
    (hA : A.eval ρ = word ((z + 1) * 2 ^ 24 + beWordN (idx / 2 ^ (z + 1)) 0 0) 0)
    (hbit : bit = idx / 2 ^ z % 2)
    (hout : nodeOut (spCur l) z' out =
      if z + 1 = n then ([o0, o1], c) else ([spCur l (2 * (z + 1)), spCur l (2 * (z + 1) + 1)], 0))
    (htop : placedBytes c (o0.eval ρ) (o1.eval ρ) = top)
    (hn : (spThNode T A (spCur l) (fun k => sv (.sib l k)) z' bit out).Sat rd ρ) :
    pCur ρ l n top (z + 1) = kstep (P ++ HashSig.address l tree Sphincs.OverPermutation.AddressType.tree 0 (z + 1) (idx / 2 ^ (z + 1)))
      (if idx / 2 ^ z % 2 = 0 then pCur ρ l n top z ++ lSib ρ l z else lSib ρ l z ++ pCur ρ l n top z) := by
  subst hz'
  have e2 : 2 * (z + 1) - 2 = 2 * z := by omega
  have e1 : 2 * (z + 1) - 1 = 2 * z + 1 := by omega
  have hpre := hc.node (z := z + 1) (j := idx / 2 ^ (z + 1)) (by omega) hidx
  unfold pCur
  rw [ite_eq_right (show z ≠ n by omega)]
  by_cases ht : z + 1 = n
  · rw [ite_eq_left ht] at hout ⊢
    have e := spThNode_sat hout hn
    rw [hA, hT, hpre, e2, e1, hbit, htop] at e
    exact e
  · rw [ite_eq_right ht] at hout ⊢
    have e := spThNode_sat hout hn
    rw [hA, hT, hpre, e2, e1, hbit] at e
    exact e

/-- A tree node over two values, as `climb_of_nodes` reads it. -/
theorem treeNode_step {P : List UInt8} (hP : P.length = 18) (l tree z idx : ℕ) {u v : List UInt8}
    (hu : u.length = 18) (hv : v.length = 18) :
    Id.run (Sphincs.OverPermutation.treeNode (m := Id) keccakF1600 P l tree (z + 1) (idx / 2 ^ (z + 1))
        (if idx / 2 ^ z % 2 = 0 then u ++ v else v ++ u)) =
      kstep (P ++ HashSig.address l tree Sphincs.OverPermutation.AddressType.tree 0 (z + 1) (idx / 2 ^ (z + 1)))
        (if idx / 2 ^ z % 2 = 0 then u ++ v else v ++ u) :=
  sp_treeNode_kstep hP l tree (z + 1) _ (by split <;> simp [hu, hv])

/-! ## A lower layer's path -/

/-- **A lower layer's path climbs** from its call's leaf slot, at the leaf `b mod 32`, to the next
layer's signed slot. -/
theorem sp_low_path {l : ℕ} {P : List UInt8} (hP : P.length = 18) {tree b : ℕ}
    (hc : SpTCell (ρ (.c 0)) ((spTl l).eval ρ) P l tree Sphincs.OverPermutation.AddressType.tree 0)
    (hs : Cmd.SatList rd ρ (spLowPath l b)) :
    Id.run (Sphincs.OverPermutation.climb (Sphincs.OverPermutation.treeNode (m := Id) keccakF1600 P l tree) (slotValue (ρ (.leaf l 0)) (ρ (.leaf l 1)))
        (b % 32) ((List.range 5).map (lSib ρ l))) =
      slotValue (ρ (.signed (l + 1) 0)) (ρ (.signed (l + 1) 1)) := by
  simp only [spLowPath, Cmd.satList_unroll] at hs
  have hS := length_slotValue (ρ (.signed (l + 1) 0)) (ρ (.signed (l + 1) 1))
  have h0 : pCur ρ l 5 (slotValue (ρ (.signed (l + 1) 0)) (ρ (.signed (l + 1) 1))) 0 =
      slotValue (ρ (.leaf l 0)) (ρ (.leaf l 1)) := rfl
  have e := climb_of_nodes (node := Sphincs.OverPermutation.treeNode (m := Id) keccakF1600 P l tree) (index := b % 32)
    (sib := lSib ρ l) (cur := pCur ρ l 5 (slotValue (ρ (.signed (l + 1) 0)) (ρ (.signed (l + 1) 1)))) 5
    fun z hz => by
      rw [treeNode_step hP l tree z _ (v := lSib ρ l z) (length_pCur hS z) (length_slotValue _ _)]
      have hn := hs (z + 1) (by omega) (by omega)
      simp only [Cmd.satList_cons, Cmd.satList_nil, and_true] at hn
      refine path_node_step (o0 := sv (.signed (l + 1) 0)) (o1 := sv (.signed (l + 1) 1)) (c := 0) hc hz
        (by norm_num) (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)) rfl rfl ?_ ?_ ?_ rfl hn
      · exact lowPath_addr b (z + 1)
      · rw [Nat.add_sub_cancel]
        interval_cases z <;> omega
      · by_cases ht : z + 1 = 5
        · rw [ite_eq_left ht, ite_eq_left ht]
          rfl
        · rw [ite_eq_right ht, ite_eq_right ht]
          rfl
  rw [h0] at e
  rw [e]
  unfold pCur
  rw [ite_eq_left rfl]

/-! ## The top layer's path -/

/-- **The top layer's path climbs** from its call's leaf slot, at the leaf the three windows' arms
spell, to the root at byte `4` of the claim's cells `3`, `4`. -/
theorem sp_top_path {P : List UInt8} (hP : P.length = 18)
    (hc : SpTCell (ρ (.c 0)) ((spTl 2).eval ρ) P 2 0 Sphincs.OverPermutation.AddressType.tree 0)
    (hs : Cmd.SatList rd ρ spLayers) :
    Id.run (Sphincs.OverPermutation.climb (Sphincs.OverPermutation.treeNode (m := Id) keccakF1600 P 2 0) (slotValue (ρ (.leaf 2 0)) (ρ (.leaf 2 1)))
        (topLeaf (spWinArm ρ 2) (spWinArm ρ 3) (spWinArm ρ 4 % 128)) ((List.range 18).map (lSib ρ 2))) =
      placedBytes 2 (ρ (.c 3)) (ρ (.c 4)) := by
  obtain ⟨-, ht⟩ := sp_layers_arms hs
  obtain ⟨a0, h0⟩ := ht 0 (by omega)
  obtain ⟨a1, h1⟩ := ht 1 (by omega)
  obtain ⟨-, h2⟩ := ht 2 (by omega)
  replace a0 : spWinArm ρ 2 < 8 := a0
  replace a1 : spWinArm ρ 3 < 256 := a1
  have w0 := (spTopArm_eqs h0).1
  have w1 := (spTopArm_eqs h1).1
  have w2 := (spTopArm_eqs h2).1
  generalize spWinArm ρ 2 = b0 at a0 w0 ⊢
  generalize spWinArm ρ 3 = b1 at a1 w1 ⊢
  generalize spWinArm ρ 4 = b2 at w2 ⊢
  simp only [spTopWindow, Cmd.satList_append, Cmd.satList_unroll, Cmd.satList_cons, Cmd.satList_nil,
    and_true] at w0 w1 w2
  -- the pins of `qt`
  have q1 : ∀ z, 1 ≤ z → z < 4 → ρ (.qt (z - 1)) = word (beWordN b1 3 z) 0 := fun z hz1 hz4 => by
    have h := w1.2
    rw [ite_eq_left trivial, Cmd.satList_unroll] at h
    have := h z hz1 hz4
    simp only [Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat] at this
    exact this
  have q2 : ∀ z, 1 ≤ z → z < 12 → ρ (.qt (z + 2)) = word (beWordN (b2 % 128) 11 z) 0 := fun z hz1 hz12 => by
    have h := w2.2
    rw [ite_eq_right (by decide), ite_eq_left trivial, Cmd.satList_unroll] at h
    have := h z hz1 hz12
    simp only [Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat] at this
    exact this
  have hS := length_placedBytes 2 (ρ (.c 3)) (ρ (.c 4))
  have h0' : pCur ρ 2 18 (placedBytes 2 (ρ (.c 3)) (ρ (.c 4))) 0 = slotValue (ρ (.leaf 2 0)) (ρ (.leaf 2 1)) := rfl
  set L := topLeaf b0 b1 (b2 % 128) with hL
  have hL0 : L < 2 ^ 18 := by rw [hL, topLeaf]; omega
  have e := climb_of_nodes (node := Sphincs.OverPermutation.treeNode (m := Id) keccakF1600 P 2 0) (index := L)
    (sib := lSib ρ 2) (cur := pCur ρ 2 18 (placedBytes 2 (ρ (.c 3)) (ρ (.c 4)))) 18 fun z hz => by
      rw [treeNode_step hP 2 0 z _ (v := lSib ρ 2 z) (length_pCur hS z) (length_slotValue _ _)]
      have hidx : L / 2 ^ (z + 1) < 2 ^ 32 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
      by_cases hz3 : z < 3
      · have hn := w0.1.1 z (Nat.zero_le _) (by show z < 3; exact hz3)
        refine path_node_step (o0 := sv (.c 3)) (o1 := sv (.c 4)) (c := 2) hc hz (by norm_num) hidx
          (by show 0 + z + 1 = z + 1; omega) rfl ?_ ?_ ?_ rfl hn
        · show word ((0 + z + 1) * 2 ^ 24 + beWordN (b0 % 2 ^ 3) 0 (0 + z + 1)) 0 +
            (ρ (.qt (0 + z + 1 - 1)) + ρ (.qt (0 + z + 1 - 1 + 3))) = _
          rw [Nat.zero_add, Nat.add_sub_cancel,
            show ρ (.qt z) = word (beWordN b1 3 (z + 1)) 0 from q1 (z + 1) (by omega) (by omega),
            show ρ (.qt (z + 3)) = word (beWordN (b2 % 128) 11 (z + 1)) 0 from q2 (z + 1) (by omega) (by omega),
            Nat.mod_eq_of_lt (show b0 < 2 ^ 3 by omega)]
          exact topW0_addr (by omega) (by omega) (by omega)
        · rw [hL, topLeaf]
          interval_cases z <;> omega
        · show nodeOut (spCur 2) (0 + z + 1)
            (if (0 : ℕ) = 2 ∧ z + 1 = 3 then some ([sv (.c 3), sv (.c 4)], 2) else none) = _
          rw [ite_eq_right (show ¬ ((0 : ℕ) = 2 ∧ z + 1 = 3) by omega), ite_eq_right (show ¬ z + 1 = 18 by omega),
            Nat.zero_add]
          rfl
      · by_cases hz11 : z < 11
        · have hn := w1.1.1 (z - 3) (Nat.zero_le _) (by show z - 3 < 8; omega)
          refine path_node_step (o0 := sv (.c 3)) (o1 := sv (.c 4)) (c := 2) hc hz (by norm_num) hidx
            (by show 3 + (z - 3) + 1 = z + 1; omega) rfl ?_ ?_ ?_ rfl hn
          · show word ((3 + (z - 3) + 1) * 2 ^ 24 + beWordN (b1 % 2 ^ 8) 3 (3 + (z - 3) + 1)) 0 +
              ρ (.qt (3 + (z - 3) + 1 + 2)) = _
            rw [show 3 + (z - 3) + 1 = z + 1 by omega, q2 (z + 1) (by omega) (by omega),
              Nat.mod_eq_of_lt (show b1 < 2 ^ 8 by omega)]
            exact topW1_addr (b0 := b0) (by omega) (by omega) (by omega) (by omega)
          · rw [hL, topLeaf]
            interval_cases z <;> omega
          · show nodeOut (spCur 2) (3 + (z - 3) + 1)
              (if (1 : ℕ) = 2 ∧ z - 3 + 1 = 8 then some ([sv (.c 3), sv (.c 4)], 2) else none) = _
            rw [ite_eq_right (show ¬ ((1 : ℕ) = 2 ∧ z - 3 + 1 = 8) by omega),
              ite_eq_right (show ¬ z + 1 = 18 by omega), show 3 + (z - 3) + 1 = z + 1 by omega]
            rfl
        · have hn := w2.1.1 (z - 11) (Nat.zero_le _) (by show z - 11 < 7; omega)
          refine path_node_step (o0 := sv (.c 3)) (o1 := sv (.c 4)) (c := 2) hc hz (by norm_num) hidx
            (by show 11 + (z - 11) + 1 = z + 1; omega) rfl ?_ ?_ ?_ rfl hn
          · show word ((11 + (z - 11) + 1) * 2 ^ 24 + beWordN (b2 % 2 ^ 7) 11 (11 + (z - 11) + 1)) 0 = _
            rw [show 11 + (z - 11) + 1 = z + 1 by omega, show b2 % 2 ^ 7 = b2 % 128 by norm_num]
            exact topW2_addr (b0 := b0) (b1 := b1) (by omega) (by omega) (by omega)
          · rw [hL, topLeaf]
            interval_cases z <;> omega
          · show nodeOut (spCur 2) (11 + (z - 11) + 1)
              (if True ∧ z - 11 + 1 = 7 then some ([sv (.c 3), sv (.c 4)], 2) else none) = _
            by_cases h17 : z = 17
            · subst h17
              rw [ite_eq_left (show True ∧ 17 - 11 + 1 = 7 from ⟨trivial, rfl⟩), ite_eq_left rfl]
              rfl
            · rw [ite_eq_right (show ¬ (True ∧ z - 11 + 1 = 7) by omega), ite_eq_right (show ¬ z + 1 = 18 by omega),
                show 11 + (z - 11) + 1 = z + 1 by omega]
              rfl
  rw [h0'] at e
  rw [e]
  unfold pCur
  rw [ite_eq_left rfl]

end
end LeanVM.Guest.B1.Sig

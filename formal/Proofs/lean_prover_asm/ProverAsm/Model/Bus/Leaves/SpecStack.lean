module

public import ProverAsm.Model.Bus.Leaves.Final

/-!
# The targets are the specification's stacked leaves

`stackA ks tab D` lays the blocks' tables `tab b` end to end in `blockOrder ks` and pads with ones:
cell `p` of block `b`'s span holds `tab b` at `p - off b` (`stackA_getD`), and past the blocks `1`.
So when every block's leaf formula gives its table (`hleaf`), the cells' targets are `stackA`'s
cells (`target_stackA`).
-/

@[expose] public section

namespace ProverAsm.Model.Bus.Leaves

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover

theorem size_foldl_append (tab : Nat → Array E) :
    ∀ (l : List Nat) (acc : Array E), (l.foldl (fun a b ↦ a ++ tab b) acc).size =
      acc.size + (l.map fun b ↦ (tab b).size).sum
  | [], _ => by simp
  | b :: l, acc => by
    rw [List.foldl_cons, size_foldl_append tab l, Array.size_append, List.map_cons, List.sum_cons]; omega

theorem getD_foldl_append (tab : Nat → Array E) :
    ∀ (l : List Nat) (acc : Array E) (p : Nat), p < acc.size →
      (l.foldl (fun a b ↦ a ++ tab b) acc).getD p 1 = acc.getD p 1
  | [], _, _, _ => rfl
  | b :: l, acc, p, hp => by
    rw [List.foldl_cons, getD_foldl_append tab l _ p (by rw [Array.size_append]; omega)]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append_left hp]

/-- Block `l[r]`'s table in the concatenation, after the tables before it. -/
theorem getD_foldl_append_at (tab : Nat → Array E) :
    ∀ (l : List Nat) (acc : Array E) (r : Nat) (hr : r < l.length), ∀ z < (tab l[r]).size,
      (l.foldl (fun a b ↦ a ++ tab b) acc).getD (acc.size + ((l.take r).map fun b ↦ (tab b).size).sum + z) 1 =
        (tab l[r]).getD z 1
  | [], _, _, hr, _, _ => absurd hr (by simp)
  | b :: l, acc, 0, _, z, hz => by
    simp only [List.getElem_cons_zero] at hz ⊢
    rw [List.foldl_cons, getD_foldl_append tab l _ _ (by rw [Array.size_append]; simp; omega)]
    simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero, Array.getD_eq_getD_getElem?]
    rw [Array.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  | b :: l, acc, r + 1, hr, z, hz => by
    simp only [List.getElem_cons_succ] at hz ⊢
    rw [List.foldl_cons]
    have := getD_foldl_append_at tab l (acc ++ tab b) r (by simpa using hr) z hz
    rw [Array.size_append] at this
    rw [List.take_succ_cons, List.map_cons, List.sum_cons, ← this]
    congr 1
    omega

theorem getD_stackA_tail (ks : List Nat) (tab : Nat → Array E) (D : Nat)
    (hsz : ∀ b < ks.length, (tab b).size = 2 ^ kOf ks b) {p : Nat} (hp : total ks ≤ p) :
    (stackA ks tab D).getD p 1 = 1 := by
  unfold stackA
  dsimp only
  have hb : ((blockOrder ks).foldl (fun acc b ↦ acc ++ tab b) #[]).size = total ks := by
    rw [size_foldl_append, ← pre_length]
    unfold pre
    rw [← length_blockOrder, List.take_length]
    simp only [Array.size_empty, Nat.zero_add]
    congr 1
    apply List.map_congr_left
    intro b hb
    exact hsz b (blockOrder_lt ks hb)
  simp only [Array.getD_eq_getD_getElem?]
  rw [Array.getElem?_append_right (by omega)]
  by_cases h : p - ((blockOrder ks).foldl (fun acc b ↦ acc ++ tab b) #[]).size <
      (Array.replicate (2 ^ D - ((blockOrder ks).foldl (fun acc b ↦ acc ++ tab b) #[]).size) (1 : E)).size
  · rw [Array.getElem?_replicate, ite_t (by simpa using h)]; rfl
  · rw [Array.getElem?_eq_none (by omega)]; rfl

/-- **`stackA`'s cells**: cell `off b + z` of block `b`'s span is its table's entry `z`. -/
theorem getD_stackA (ks : List Nat) (tab : Nat → Array E) (D : Nat)
    (hsz : ∀ b < ks.length, (tab b).size = 2 ^ kOf ks b) {b z : Nat} (hb : b < ks.length)
    (hz : z < 2 ^ kOf ks b) :
    (stackA ks tab D).getD (off ks b + z) 1 = (tab b).getD z 1 := by
  obtain ⟨r, hr, rfl⟩ := exists_rank ks hb
  have hr' : r < (blockOrder ks).length := by rw [length_blockOrder]; exact hr
  rw [off_blockOrder ks r hr]
  unfold stackA
  dsimp only
  have hpre : pre ks r = (((blockOrder ks).take r).map fun b ↦ (tab b).size).sum := by
    unfold pre
    congr 1
    apply List.map_congr_left
    intro c hc
    exact (hsz c (blockOrder_lt ks (List.mem_of_mem_take hc))).symm
  have hzs : z < (tab (blockOrder ks)[r]).size := by rw [hsz _ (blockOrder_lt ks (List.getElem_mem _))]; exact hz
  have := getD_foldl_append_at tab (blockOrder ks) #[] r (by rw [length_blockOrder]; exact hr) z hzs
  simp only [Array.size_empty, Nat.zero_add] at this
  rw [hpre, Array.getD_eq_getD_getElem?, Array.getElem?_append_left, ← Array.getD_eq_getD_getElem?, this]
  rw [size_foldl_append]
  simp only [Array.size_empty, Nat.zero_add]
  have hlt : ((List.take r (blockOrder ks)).map fun b ↦ (tab b).size).sum + (tab (blockOrder ks)[r]).size ≤
      ((blockOrder ks).map fun b ↦ (tab b).size).sum := by
    conv => rhs; rw [← List.take_append_drop (r + 1) (blockOrder ks)]
    rw [List.take_add_one, List.getElem?_eq_getElem (by rw [length_blockOrder]; exact hr)]
    simp only [List.map_append, List.sum_append, Option.toList_some, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    omega
  omega

/-- **The targets are `stackA`'s cells**, when each block's leaves are its table. -/
theorem target_stackA (sides : List Side) (pub : Nat) (cols : Array (Array K))
    (hlay : ∀ (s : Nat) (hs : s < sides.length), sides[s].2.1.offsets = (stackOffsets (kappas sides[s])).1)
    {s : Nat} (hs : s < sides.length) (tab : Nat → Array E) (D : Nat)
    (hsz : ∀ b < (kappas sides[s]).length, (tab b).size = 2 ^ kOf (kappas sides[s]) b)
    (hleaf : ∀ (b : Nat) (hb : b < sides[s].1.length), ∀ z < 2 ^ sides[s].1[b].kappa,
      (leafBlock pub s (off (kappas sides[s]) b) sides[s].2.2.1 sides[s].2.2.2 sides[s].1[b]).leafAt cols z =
        (tab b).getD z 1) (p : Nat) :
    target (leafBlocks sides pub) cols s p = (stackA (kappas sides[s]) tab D).getD p 1 := by
  have ht := tiling_leafBlocks sides pub hlay
  have hoff : ∀ b, sides[s].2.1.offsets.getD b 0 = off (kappas sides[s]) b := fun b ↦ by rw [hlay s hs]; rfl
  have hlen : (kappas sides[s]).length = sides[s].1.length := by simp
  by_cases hp : p < total (kappas sides[s])
  · obtain ⟨b, hb, h1, h2⟩ := stack_cover _ hp
    rw [hlen] at hb
    rw [kOf_kappas _ hb] at h2
    have hm := leafBlock_mem (pub := pub) hs hb
    have := target_eq cols ht hm (z := p - off (kappas sides[s]) b) (by simp only [leafBlock_kappa]; omega)
    simp only [leafBlock_side, leafBlock_offset, hoff] at this
    rw [show p = off (kappas sides[s]) b + (p - off (kappas sides[s]) b) by omega, this]
    rw [hleaf b hb _ (by omega), getD_stackA _ _ _ hsz (by rw [hlen]; exact hb) (by rw [kOf_kappas _ hb]; omega)]
  · rw [getD_stackA_tail _ _ _ hsz (by omega)]
    apply target_of_none
    intro a ha
    obtain ⟨s', i, hs', hi, rfl⟩ := mem_leafBlocks ha
    rw [LeafBlock.holds, decide_eq_false_iff_not]
    rintro ⟨hss, -, h2⟩
    simp only [leafBlock_side] at hss
    subst hss
    simp only [leafBlock_offset, leafBlock_kappa, hoff] at h2
    have := off_add_le_total (kappas sides[s']) (b := i) (by rw [hlen]; exact hi)
    rw [kOf_kappas _ hi] at this
    omega

end ProverAsm.Model.Bus.Leaves

end

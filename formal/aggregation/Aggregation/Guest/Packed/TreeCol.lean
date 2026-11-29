/-
  Aggregation.Guest.Packed.TreeCol

  Columns folded from a range tree's leaves: a lane per leaf, or a run of lanes per leaf, over an
  aligned block of leaves.
-/

module

public import Aggregation.Guest.Packed.RTree

/-!
# Columns of a range tree

A range tree (`RTree`) holds records, a leaf each, read one at a time (`chunk`). A check over
every record reads columns instead: `col w F t h` packs the lanes `F v % 2^w` of the leaves `v`
in order, `occ w c G t h` the runs of lanes `G v 0, …, G v (c v - 1)` (mod `2^w`) of the leaves in
order, with their count. Each is a fold of the tree, a shift and an addition per node, so the
kernel builds a column in a few steps per leaf and never reads a leaf twice.

A column of the leaves of an aligned block of `2^k` leaves folds the block's subtree, `sub t h
(2^k) i` (`sub_spec`: it reads as the tree from leaf `i`). `col_spec`: lane `j` of `col` is `F`
of leaf `j`. `occ_spec`: `occ` is the column of the list `occs`, the leaves' runs concatenated.
-/

namespace LeanVM.Guest.Packed

@[expose] public section

namespace RTree

/-- The subtree of leaf `i` whose left subtree holds fewer than `n` leaves, in a tree whose left
subtree holds `h` (halved at each level): for `n = 2^k`, the block of `2^k` leaves holding `i`. -/
noncomputable def sub (t : RTree) : ℕ → ℕ → ℕ → RTree :=
  RTree.rec (motive := fun _ ↦ ℕ → ℕ → ℕ → RTree) (fun v _ _ _ ↦ leaf v)
    (fun l r sl sr h n i ↦ Bool.rec (Bool.rec (sr (Nat.div h 2) n (Nat.sub i h)) (sl (Nat.div h 2) n i) (Nat.blt i h))
      (node l r) (Nat.blt h n)) t

/-- The column of the lanes `F v % 2^w` of the leaves `v` in order, `h` the leaves in the left
subtree (halved at each level). -/
noncomputable def col (w : ℕ) (F : ℕ → ℕ) (t : RTree) : ℕ → ℕ :=
  RTree.rec (motive := fun _ ↦ ℕ → ℕ) (fun v _ ↦ Nat.mod (F v) (Nat.pow 2 w))
    (fun _ _ cl cr h ↦ Nat.add (cl (Nat.div h 2)) (Nat.shiftLeft (cr (Nat.div h 2)) (Nat.mul w h))) t

/-- The lanes `G v 0, …, G v (k - 1)` (mod `2^w`), packed. -/
def run (w : ℕ) (G : ℕ → ℕ) (k : ℕ) : ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ) 0 (fun i acc ↦ Nat.add acc (Nat.shiftLeft (Nat.mod (G i) (Nat.pow 2 w)) (Nat.mul w i))) k

/-- The column of each leaf `v`'s run of `c v` lanes `G v i` in order, and its number of lanes. -/
noncomputable def occ (w : ℕ) (c : ℕ → ℕ) (G : ℕ → ℕ → ℕ) (t : RTree) : ℕ × ℕ :=
  RTree.rec (motive := fun _ ↦ ℕ × ℕ) (fun v ↦ (run w (G v) (c v), c v))
    (fun _ _ pl pr ↦ (Nat.add pl.1 (Nat.shiftLeft pr.1 (Nat.mul w pl.2)), Nat.add pl.2 pr.2)) t

/-- The column of each leaf's run of lanes, given as the leaf's column and number of lanes `R v`, in order, and
the number of lanes (`occBy_eq`): `occ` with a leaf's run computed by `R`. -/
noncomputable def occBy (w : ℕ) (R : ℕ → ℕ × ℕ) (t : RTree) : ℕ × ℕ :=
  RTree.rec (motive := fun _ ↦ ℕ × ℕ) (fun v ↦ R v)
    (fun _ _ pl pr ↦ (Nat.add pl.1 (Nat.shiftLeft pr.1 (Nat.mul w pl.2)), Nat.add pl.2 pr.2)) t

/-- Leaf `v`'s run of lanes. -/
def runOf (w : ℕ) (c : ℕ → ℕ) (G : ℕ → ℕ → ℕ) (v : ℕ) : List ℕ := (List.range (c v)).map fun i ↦ G v i % 2 ^ w

/-- The leaves' runs of lanes, in order. -/
def occs (w : ℕ) (c : ℕ → ℕ) (G : ℕ → ℕ → ℕ) (vs : List ℕ) : List ℕ := vs.flatMap (runOf w c G)

end RTree

/-- The column of the lanes of a list. -/
def packL (w : ℕ) (L : List ℕ) : ℕ := pack (fun i ↦ L.getD i 0) w L.length

/-! ## Lanes of sums -/

variable {w : ℕ}

theorem lane_add_mul {L R D : ℕ} (hL : L < 2 ^ (w * D)) (j : ℕ) :
    lane (L + R * 2 ^ (w * D)) w j = if j < D then lane L w j else lane R w (j - D) := by
  rw [lane_eq, lane_eq]
  split_ifs with hj
  · have e1 : w * D = w * j + w * (D - j - 1 + 1) := by rw [← Nat.mul_add]; congr 1; omega
    have e2 : R * 2 ^ (w * D) = R * 2 ^ (w * (D - j - 1)) * 2 ^ w * 2 ^ (w * j) := by
      rw [e1, Nat.mul_succ, pow_add, pow_add]; ring
    rw [e2, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_right]
  · have e : 2 ^ (w * j) = 2 ^ (w * D) * 2 ^ (w * (j - D)) := by
      rw [← pow_add, ← Nat.mul_add]; congr 2; omega
    rw [e, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hL, Nat.zero_add,
      lane_eq]

theorem add_mul_lt {L R D E : ℕ} (hL : L < 2 ^ (w * D)) (hR : R < 2 ^ (w * E)) :
    L + R * 2 ^ (w * D) < 2 ^ (w * (D + E)) := by
  have : (R + 1) * 2 ^ (w * D) ≤ 2 ^ (w * E) * 2 ^ (w * D) := Nat.mul_le_mul_right _ hR
  rw [Nat.mul_add, pow_add, Nat.mul_comm (2 ^ (w * D))]
  rw [Nat.add_mul, Nat.one_mul] at this; omega

theorem pack_append (f : ℕ → ℕ) (w : ℕ) : ∀ a b : ℕ,
    pack f w (a + b) = pack f w a + pack (fun i ↦ f (a + i)) w b * 2 ^ (w * a)
  | 0, b => by simp
  | a + 1, b => by
    rw [show a + 1 + b = (a + b) + 1 by omega, pack_succ, pack_succ, pack_append _ w a b]
    simp only [Nat.add_assoc, Nat.add_comm 1]
    rw [show w * (a + 1) = w + w * a by rw [Nat.mul_succ, Nat.add_comm]]
    rw [pow_add]; ring_nf

theorem getD_lt {L : List ℕ} {i : ℕ} (h : i < L.length) : L.getD i 0 = L[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem getD_ge {L : List ℕ} {i : ℕ} (h : L.length ≤ i) : L.getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

theorem packL_append {L M : List ℕ} : packL w (L ++ M) = packL w L + packL w M * 2 ^ (w * L.length) := by
  unfold packL
  rw [List.length_append, pack_append]
  congr 1
  · exact pack_congr fun i hi ↦ by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
  · congr 1; exact pack_congr fun i hi ↦ by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
        Nat.add_sub_cancel_left]

theorem packL_cons (x : ℕ) (L : List ℕ) : packL w (x :: L) = x + packL w L * 2 ^ w := by
  rw [← List.singleton_append, packL_append]; simp [packL, pack]

theorem packL_lt {L : List ℕ} (h : ∀ x ∈ L, x < 2 ^ w) : packL w L < 2 ^ (w * L.length) :=
  pack_lt fun i hi ↦ by rw [getD_lt hi]; exact h _ (List.getElem_mem _)

theorem lane_packL {L : List ℕ} (h : ∀ x ∈ L, x < 2 ^ w) (o : ℕ) : lane (packL w L) w o = L.getD o 0 := by
  unfold packL
  rw [lane_pack fun i hi ↦ by rw [getD_lt hi]; exact h _ (List.getElem_mem _)]
  split_ifs with ho
  · rfl
  · rw [getD_ge (by omega)]

namespace RTree

theorem run_eq (G : ℕ → ℕ) : ∀ k, run w G k = packL w ((List.range k).map fun i ↦ G i % 2 ^ w)
  | 0 => rfl
  | k + 1 => by
    show run w G k + (G k % 2 ^ w) <<< (w * k) = _
    rw [run_eq G k, List.range_succ, List.map_append, packL_append, Nat.shiftLeft_eq, List.length_map, List.length_range]
    congr 1

theorem runOf_lt {c : ℕ → ℕ} {G : ℕ → ℕ → ℕ} (v : ℕ) : ∀ x ∈ runOf w c G v, x < 2 ^ w := by
  intro x hx; simp only [runOf, List.mem_map] at hx
  obtain ⟨_, _, rfl⟩ := hx; exact Nat.mod_lt _ (Nat.two_pow_pos w)

/-- **A fold of runs is the column of the runs' list**, and counts its lanes. -/
theorem occ_spec (c : ℕ → ℕ) (G : ℕ → ℕ → ℕ) : ∀ t : RTree,
    occ w c G t = (packL w (occs w c G t.leaves), (occs w c G t.leaves).length)
  | leaf v => by
    show (run w (G v) (c v), c v) = _
    simp [occs, leaves, run_eq, runOf]
  | node l r => by
    show ((occ w c G l).1 + (occ w c G r).1 <<< (w * (occ w c G l).2), (occ w c G l).2 + (occ w c G r).2) = _
    rw [occ_spec c G l, occ_spec c G r]
    simp only [leaves, occs, List.flatMap_append, packL_append, Nat.shiftLeft_eq, List.length_append]

theorem occs_lt {c : ℕ → ℕ} {G : ℕ → ℕ → ℕ} (vs : List ℕ) : ∀ x ∈ occs w c G vs, x < 2 ^ w := by
  intro x hx; simp only [occs, List.mem_flatMap] at hx
  obtain ⟨v, -, hv⟩ := hx; exact runOf_lt v x hv

/-- **A fold of lanes**: lane `j` is `F` of leaf `j`. -/
theorem col_spec (F : ℕ → ℕ) : ∀ (d : ℕ) (t : RTree), Complete d t →
    col w F t (2 ^ d / 2) < 2 ^ (w * 2 ^ d) ∧ ∀ j < 2 ^ d, lane (col w F t (2 ^ d / 2)) w j = F (chunk t (2 ^ d / 2) j) % 2 ^ w
  | 0, leaf v, _ => by
    refine ⟨show F v % 2 ^ w < 2 ^ (w * 2 ^ 0) by rw [pow_zero, Nat.mul_one]; exact Nat.mod_lt _ (Nat.two_pow_pos w),
      fun j hj ↦ ?_⟩
    have : j = 0 := by omega
    subst this
    show lane (F v % 2 ^ w) w 0 = F v % 2 ^ w
    rw [lane_zero_right, Nat.mod_mod]
  | d + 1, node l r, ⟨hl, hr⟩ => by
    have hh : 2 ^ (d + 1) / 2 = 2 ^ d := by rw [Nat.pow_succ]; omega
    obtain ⟨bl, ll⟩ := col_spec F d l hl
    obtain ⟨br, lr⟩ := col_spec F d r hr
    have e : col w F (node l r) (2 ^ (d + 1) / 2) = col w F l (2 ^ d / 2) + col w F r (2 ^ d / 2) * 2 ^ (w * 2 ^ d) := by
      rw [hh]; show col w F l (2 ^ d / 2) + col w F r (2 ^ d / 2) <<< (w * 2 ^ d) = _; rw [Nat.shiftLeft_eq]
    refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [e, show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by rw [Nat.pow_succ]; omega]; exact add_mul_lt bl br
    · rw [e, lane_add_mul bl, chunk_node, hh]
      split_ifs with h
      · exact ll j h
      · exact lr (j - 2 ^ d) (by rw [Nat.pow_succ] at hj; omega)

theorem add_le_of_dvd {a i D : ℕ} (hi : a ∣ i) (hD : a ∣ D) (h : i < D) : i + a ≤ D := by
  obtain ⟨x, rfl⟩ := hi; obtain ⟨y, rfl⟩ := hD
  have : x < y := by
    by_contra hxy
    exact absurd h (Nat.not_lt.mpr (Nat.mul_le_mul_left a (Nat.le_of_not_lt hxy)))
  have := Nat.mul_le_mul_left a (show x + 1 ≤ y by omega); rw [Nat.mul_succ] at this; exact this

/-- **A block's subtree** reads as the tree from the block's first leaf. -/
theorem sub_spec : ∀ (d : ℕ) (t : RTree), Complete d t → ∀ k ≤ d, ∀ i, 2 ^ k ∣ i → i < 2 ^ d →
    Complete k (sub t (2 ^ d / 2) (2 ^ k) i) ∧
      ∀ j < 2 ^ k, chunk (sub t (2 ^ d / 2) (2 ^ k) i) (2 ^ k / 2) j = chunk t (2 ^ d / 2) (i + j)
  | 0, leaf v, _, k, hk, i, _, hi => by
    have hk0 : k = 0 := by omega
    have hi0 : i = 0 := by omega
    subst hk0 hi0
    exact ⟨trivial, fun j _ ↦ rfl⟩
  | d + 1, node l r, ⟨hl, hr⟩, k, hk, i, hki, hi => by
    have hh : 2 ^ (d + 1) / 2 = 2 ^ d := by rw [Nat.pow_succ]; omega
    have es : sub (node l r) (2 ^ d) (2 ^ k) i = Bool.rec (Bool.rec (sub r (2 ^ d / 2) (2 ^ k) (i - 2 ^ d))
        (sub l (2 ^ d / 2) (2 ^ k) i) (Nat.blt i (2 ^ d))) (node l r) (Nat.blt (2 ^ d) (2 ^ k)) := rfl
    rw [hh, es]
    by_cases hkd : 2 ^ d < 2 ^ k
    · rw [show Nat.blt (2 ^ d) (2 ^ k) = true from Nat.blt_eq.mpr hkd]
      have hk' : k = d + 1 := by
        have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hkd; omega
      subst hk'
      have hi0 : i = 0 := by
        obtain ⟨x, rfl⟩ := hki
        rcases x with _ | x
        · rfl
        · exact absurd hi (Nat.not_lt.mpr (Nat.le_mul_of_pos_right _ (by omega)))
      subst hi0
      exact ⟨⟨hl, hr⟩, fun j _ ↦ by rw [hh, Nat.zero_add]⟩
    · rw [show Nat.blt (2 ^ d) (2 ^ k) = false from Bool.eq_false_iff.mpr fun h ↦ hkd (Nat.blt_eq.mp h)]
      have hkd' : k ≤ d := by
        by_contra h; exact hkd (Nat.pow_lt_pow_right (by omega) (by omega))
      have hdvd : 2 ^ k ∣ 2 ^ d := Nat.pow_dvd_pow 2 hkd'
      by_cases hil : i < 2 ^ d
      · rw [show Nat.blt i (2 ^ d) = true from Nat.blt_eq.mpr hil]
        obtain ⟨c1, c2⟩ := sub_spec d l hl k hkd' i hki hil
        have := add_le_of_dvd hki hdvd hil
        exact ⟨c1, fun j hj ↦ by rw [c2 j hj, chunk_node, ite_eq_left (by omega)]⟩
      · rw [show Nat.blt i (2 ^ d) = false from Bool.eq_false_iff.mpr fun h ↦ hil (Nat.blt_eq.mp h)]
        have hi' : i - 2 ^ d < 2 ^ d := by rw [Nat.pow_succ] at hi; omega
        obtain ⟨c1, c2⟩ := sub_spec d r hr k hkd' (i - 2 ^ d) (Nat.dvd_sub hki hdvd) hi'
        exact ⟨c1, fun j hj ↦ by rw [c2 j hj, chunk_node, ite_eq_right (by omega), Nat.sub_add_comm (by omega)]⟩

/-- **A fold of runs given leaf by leaf** is the column of the runs' list, and counts its lanes. -/
theorem occBy_eq {R : ℕ → ℕ × ℕ} {Lf : ℕ → List ℕ} (hR : ∀ v, R v = (packL w (Lf v), (Lf v).length)) :
    ∀ t : RTree, occBy w R t = (packL w (t.leaves.flatMap Lf), (t.leaves.flatMap Lf).length)
  | leaf v => by show R v = _; simp [leaves, hR]
  | node l r => by
    show ((occBy w R l).1 + (occBy w R r).1 <<< (w * (occBy w R l).2), (occBy w R l).2 + (occBy w R r).2) = _
    rw [occBy_eq hR l, occBy_eq hR r]
    simp only [leaves, List.flatMap_append, packL_append, Nat.shiftLeft_eq, List.length_append]

/-- The leaves of a complete tree are its reads. -/
theorem leaves_eq : ∀ (d : ℕ) (t : RTree), Complete d t → t.leaves = (List.range (2 ^ d)).map (chunk t (2 ^ d / 2)) := by
  intro d t ht
  apply List.ext_getElem
  · simp [leaves_length d t ht]
  · intro i h1 h2
    have := chunk_leaves d t ht i (by simpa using h2)
    rw [getD_lt h1] at this
    simp [this]

end RTree

end
end LeanVM.Guest.Packed

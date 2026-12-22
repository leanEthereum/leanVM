module

public import ProverAsm.Model.Gkr.Products.Levels

/-!
# The levels `build_layers` stores

From leaves that represent the tree's leaf level and the two levels above it (`LeavesOk`),
`build_layers` stores a representation of every even level and of the root
(`levelRep_buildLayers`). `Leaves::new` forms such leaves (`leavesOk_new`).
-/

@[expose] public section

namespace ProverAsm.Model.Gkr

open LeanVM.Parameters LeanVM.Prover

/-- A tree's leaves as the products' prover takes them: its stored leaves and the two levels above
them represent the levels of the leaves `P`, `2^mu` of them, and its runs of identity leaves are
sorted and valid. -/
structure LeavesOk (P : Array E) (mu : Nat) (l : Leaves) : Prop where
  size : P.size = 2 ^ mu
  values : LevelRep l.values P
  fours : 2 ≤ mu → LevelRep l.fours (treeLevel P 2)
  sixteens : 4 ≤ mu → LevelRep l.sixteens (treeLevel P 4)
  sorted : Sorted l.ones
  ones : LeafOnes P l.ones

theorem size_treeLevel_pow {P : Array E} {mu : Nat} (h : P.size = 2 ^ mu) {j : Nat} (hj : j ≤ mu) :
    (treeLevel P j).size = 2 ^ (mu - j) := by
  rw [size_treeLevel, h, Nat.pow_div hj (by omega)]

theorem pow_mod_four {k : Nat} (h : 2 ≤ k) : 2 ^ k % 4 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.pow_add]
  exact Nat.mul_mod_right 4 _

theorem getD_set! (a : Array (Array E)) (i j : Nat) (v : Array E) :
    (a.set! i v).getD j #[] = if j = i ∧ i < a.size then v else a.getD j #[] := by
  simp only [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases h1 : j = i
  · subst h1
    by_cases h2 : j < a.size
    · simp [h2]
    · simp [h2]
  · simp [Ne.symm h1, h1]

/-- The levels stored so far: up to `level`, every even one. -/
def Stored (P : Array E) (mu : Nat) (layers : Array (Array E)) (level : Nat) : Prop :=
  layers.size = mu + 1 ∧ level ≤ mu ∧ level % 2 = 0 ∧
    ∀ j ≤ level, j % 2 = 0 → LevelRep (layers.getD j #[]) (treeLevel P j)

theorem stored_climb {V : VerticalKernels} (hV : V.Sound) {P : Array E} {mu : Nat}
    (hP : P.size = 2 ^ mu) : ∀ (fuel : Nat) (layers : Array (Array E)) (level : Nat),
    Stored P mu layers level → mu ≤ level + 2 * fuel →
      Stored P mu (climbLayers V mu fuel layers level).1 (climbLayers V mu fuel layers level).2 ∧
        mu < (climbLayers V mu fuel layers level).2 + 2
  | 0, layers, level, h, hf => ⟨h, by simp only [climbLayers]; omega⟩
  | fuel + 1, layers, level, h, hf => by
    simp only [climbLayers]
    split
    · rename_i hl
      apply stored_climb hV hP fuel _ _ _ (by omega)
      obtain ⟨hsz, hle, hev, hrep⟩ := h
      refine ⟨by simp [hsz], hl, by omega, fun j hj hje ↦ ?_⟩
      rw [getD_set!]
      split
      · rename_i hji
        rw [hji.1]
        exact levelRep_nextLevel hV (hrep level le_rfl hev)
          (by rw [size_treeLevel_pow hP (by omega)]; exact pow_mod_four (by omega))
      · rename_i hji
        exact hrep j (by simp [hsz] at hji; omega) hje
    · exact ⟨h, by omega⟩

/-- The root from the one or two nodes below it. -/
theorem levelRep_root {s T : Array E} (h : LevelRep s T) (hT : T.size = 2) :
    LevelRep (if s.size = 1 then #[s.getD 0 0] else #[s.getD 0 0 * s.getD 1 0]) (mulPairsA T) := by
  obtain ⟨h0, hle, hval⟩ := h
  have hm : (mulPairsA T).size = 1 := by rw [size_mulPairsA, hT]
  refine ⟨by split <;> simp, by split <;> simp [hm], fun i hi ↦ ?_⟩
  rw [hm] at hi
  obtain rfl : i = 0 := by omega
  rw [getD_mulPairsA _ (by omega), hval 0 (by omega), hval 1 (by omega),
    getD_of_lt (show 0 < s.size by omega) 1 0]
  split
  · rename_i h1
    rw [getD_ge (by omega)]; simp
  · rw [getD_of_lt (show 1 < s.size by omega) 1 0]; simp

/-- **`build_layers` stores every even level and the root.** -/
theorem levelRep_buildLayers {V : VerticalKernels} (hV : V.Sound) {P : Array E} {mu : Nat}
    {l : Leaves} (h : LeavesOk P mu l) {j : Nat} (hj : j ≤ mu) (hje : j % 2 = 0 ∨ j = mu) :
    LevelRep ((buildLayers V l mu).getD j #[]) (treeLevel P j) := by
  have h0 : Stored P mu ((Array.replicate (mu + 1) #[]).set! 0 l.values) 0 :=
    ⟨by simp, by omega, rfl, fun j hj _ ↦ by
      obtain rfl : j = 0 := by omega
      rw [getD_set!, ite_eq_left (by simp)]; exact h.values⟩
  have hgiven : ∀ layers, Stored P mu layers 0 →
      let g := [(2, l.fours), (4, l.sixteens)].foldl (fun (acc : Array (Array E) × Nat) gb ↦
        if gb.1 ≤ mu then (acc.1.set! gb.1 gb.2, gb.1) else acc) (layers, 0)
      Stored P mu g.1 g.2 ∧ (mu < g.2 + 2 * mu + 2) := by
    intro layers hl
    obtain ⟨hsz, -, -, hrep⟩ := hl
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases h2 : 2 ≤ mu
    · by_cases h4 : 4 ≤ mu
      · simp only [h2, h4, ite_true]
        refine ⟨⟨by simp [hsz], h4, rfl, fun j hj hje ↦ ?_⟩, by omega⟩
        rw [getD_set!, getD_set!]
        by_cases e4 : j = 4
        · subst e4
          rw [ite_eq_left ⟨rfl, by simp [hsz]; omega⟩]
          exact h.sixteens h4
        rw [ite_eq_right fun hc ↦ e4 hc.1]
        by_cases e2 : j = 2
        · subst e2
          rw [ite_eq_left ⟨rfl, by omega⟩]
          exact h.fours h2
        rw [ite_eq_right fun hc ↦ e2 hc.1]
        exact hrep j (by omega) hje
      · simp only [h2, h4, ite_true, ite_false]
        refine ⟨⟨by simp [hsz], h2, rfl, fun j hj hje ↦ ?_⟩, by omega⟩
        rw [getD_set!]
        by_cases e2 : j = 2
        · subst e2
          rw [ite_eq_left ⟨rfl, by omega⟩]
          exact h.fours h2
        rw [ite_eq_right fun hc ↦ e2 hc.1]
        exact hrep j (by omega) hje
    · simp only [show ¬ 2 ≤ mu from h2, show ¬ 4 ≤ mu by omega, ite_false]
      exact ⟨⟨hsz, by omega, rfl, hrep⟩, by omega⟩
  obtain ⟨hg, -⟩ := hgiven _ h0
  simp only [buildLayers]
  generalize hgv : [(2, l.fours), (4, l.sixteens)].foldl (fun (acc : Array (Array E) × Nat) gb ↦
    if gb.1 ≤ mu then (acc.1.set! gb.1 gb.2, gb.1) else acc)
    ((Array.replicate (mu + 1) #[]).set! 0 l.values, 0) = g at hg
  obtain ⟨hc, hmu⟩ := stored_climb hV h.size mu g.1 g.2 hg (by omega)
  generalize hcl : climbLayers V mu mu g.1 g.2 = c at hc hmu
  obtain ⟨layers, level⟩ := c
  obtain ⟨hsz, hle, hev, hrep⟩ := hc
  dsimp only at hsz hle hev hrep hmu ⊢
  split
  · rename_i hlt
    rw [getD_set!]
    split
    · rename_i hji
      rw [hji.1, show mu = level + 1 by omega]
      exact levelRep_root (hrep level le_rfl hev)
        (by rw [size_treeLevel_pow h.size (by omega), show mu - level = 1 by omega]; rfl)
    · rename_i hji
      exact hrep j (by simp [hsz] at hji; omega) (by omega)
  · exact hrep j (by omega) (by omega)

/-- **`Leaves::new` forms leaves the products' prover takes.** -/
theorem leavesOk_new {V : VerticalKernels} (hV : V.Sound) {P : Array E} {mu : Nat}
    (hP : P.size = 2 ^ mu) {values : Array E} (hv : LevelRep values P) {ones : List (Nat × Nat)}
    (hs : Sorted ones) (ho : LeafOnes P ones) :
    LeavesOk P mu ⟨values, nextLevel V values, nextLevel V (nextLevel V values), ones⟩ := by
  have h2 : 2 ≤ mu → LevelRep (nextLevel V values) (treeLevel P 2) := fun h ↦
    levelRep_nextLevel hV hv (by simp only [treeLevel]; rw [hP]; exact pow_mod_four h)
  refine ⟨hP, hv, h2, fun h4 ↦ ?_, hs, ho⟩
  exact levelRep_nextLevel hV (h2 (by omega))
    (by rw [size_treeLevel_pow hP (j := 2) (by omega)]; exact pow_mod_four (by omega))

end ProverAsm.Model.Gkr

end

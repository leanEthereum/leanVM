module

public import LeanVM.Pcs.Zk.Alg.Conds

/-!
# Separation of the lines of a point against the conjugates of a challenge

The rank conditions on the lines of a point (`Conds.sepP`, `Conds.sepZ`) follow from conditions on
single coordinates by `linearIndependent_cubeEq`.

* `separates_of_hit`: a product separates a point when each factor is nonzero there and every
  other point meets some factor.
* `separated_linePts`: the points `R_j = (α_{<j}, c_{≥j})`, `j < D`, and the conjugates `φ^t(α)`
  of `E^D`, `D ≥ 4`, are separated when every `α_b` is outside `K` and is no conjugate of `c_b`.
-/

@[expose] public section

namespace LeanPcs.ZkAlg

open LeanVM.Parameters LeanPcs.Zk Finset

/-- The product `Π_{b ∈ B} (t_b - κ_b)` separates the point `i` from the others when each factor
is nonzero at `i` and every other point meets some factor. -/
theorem separates_of_hit {F : Type*} [Field F] {ι : Type*} {m : ℕ} (P : ι → Fin m → F) (i : ι)
    (B : Finset (Fin m)) (κ : Fin m → F) (h1 : ∀ b ∈ B, P i b ≠ κ b)
    (h2 : ∀ j, j ≠ i → ∃ b ∈ B, P j b = κ b) : Separates P i B κ :=
  ⟨Finset.prod_ne_zero_iff.2 fun b hb ↦ sub_ne_zero.2 (h1 b hb), fun j hj ↦
    let ⟨_, hb, he⟩ := h2 j hj
    Finset.prod_eq_zero hb (sub_eq_zero.2 he)⟩


/-- `φ^{3s}` is the identity. -/
theorem frob_iter_mul_three (s : ℕ) (x : E) : frob^[3 * s] x = x := by
  rw [Function.iterate_mul]
  have : frob^[3] = id := funext fun y ↦ frob_iter_three y
  rw [this, Function.iterate_id, id]

/-- `φ^s x = φ^{s'} y` gives `x` as a power of `φ` of `y`. -/
theorem iter_eq_aux {x y : E} {s s' : ℕ} (h : frob^[s] x = frob^[s'] y) :
    x = frob^[(s' + 2 * s) % 3] y := by
  have h2 := congrArg (frob^[2 * s]) h
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
    show 2 * s + s = 3 * s by ring, frob_iter_mul_three, show 2 * s + s' = s' + 2 * s by ring] at h2
  rw [h2]
  exact (frob_iter_mod_three _ _).symm

/-- If a power of `φ` of `x` is a power of `φ` of `y`, then `x` is a conjugate of `y`. -/
theorem conj_of_iter_eq {x y : E} {s s' : ℕ} (h : frob^[s] x = frob^[s'] y) : IsConjugate x y :=
  ⟨⟨(s' + 2 * s) % 3, Nat.mod_lt _ (by norm_num)⟩, iter_eq_aux h⟩


/-- Being a conjugate is symmetric. -/
theorem isConjugate_comm {x y : E} (h : IsConjugate x y) : IsConjugate y x := by
  obtain ⟨t, ht⟩ := h
  exact conj_of_iter_eq (s := t) (s' := 0) (by simpa using ht.symm)

/-- Powers of `φ` of `x` and of `y` differ when `x` is no conjugate of `y`. -/
theorem iter_ne_iter_of_not_conj {x y : E} (h : ¬ IsConjugate x y) (s s' : ℕ) :
    frob^[s] x ≠ frob^[s'] y := fun he ↦ h (conj_of_iter_eq he)

section Line

variable {D : ℕ}

/-- The point `R_j = (α_{<j}, c_{≥j})`, where line `j` (coordinate `j` free) meets line `j + 1`. -/
def linePt (c α : Fin D → E) (j : ℕ) : Fin D → E := fun b ↦ if b.val < j then α b else c b

/-- The points `R_0 … R_{D-1}` and the conjugates `φ^t(α)` (`α = R_D`). -/
noncomputable def linePts (c α : Fin D → E) : Fin D ⊕ Fin 3 → Fin D → E
  | .inl j => linePt c α j
  | .inr t => fun b ↦ frob^[t] (α b)

/-- A coordinate of `R_j`'s product that kills `φ(α)`, away from `j - 1` and `j`. -/
def kill1 (j : ℕ) : ℕ := if j = 0 then 1 else if j = 1 then 2 else if j = 2 then 3 else 0

/-- A coordinate of `R_j`'s product that kills `φ²(α)`, away from `j - 1` and `j`. -/
def kill2 (j : ℕ) : ℕ := if j = 0 then 2 else if j = 1 then 3 else if j = 2 then 0 else 1

/-- The two killing coordinates are below `4` and away from `j - 1` and `j`. -/
theorem kill_facts (j : ℕ) :
    kill1 j < 4 ∧ kill2 j < 4 ∧ kill1 j ≠ kill2 j ∧ kill1 j ≠ j ∧ kill2 j ≠ j ∧ kill1 j + 1 ≠ j ∧
      kill2 j + 1 ≠ j := by
  unfold kill1 kill2
  rcases Nat.lt_or_ge j 3 with h | h
  · interval_cases j <;> simp
  · simp only [show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega, ite_false]; omega

/-- **The lines of a point against the conjugates of `α` are separated**: the points
`R_0 … R_{D-1}, α, φ(α), φ²(α)` of `E^D` (`D ≥ 4`), when every `α_b` is outside `K` and no `α_b`
is a conjugate of `c_b`. -/
theorem separated_linePts (hD : 4 ≤ D) (c α : Fin D → E)
    (hα : ∀ b, α b ∉ Set.range (algebraMap K E))
    (hc : ∀ b, ¬ IsConjugate (α b) (c b)) : Separated (linePts c α) := by
  classical
  have hne : ∀ b s s', frob^[s] (α b) ≠ frob^[s'] (c b) := fun b ↦ iter_ne_iter_of_not_conj (hc b)
  rintro (j | s)
  · -- `R_j`: coordinates `j - 1` (kills `R_{<j}`), `j` (kills `R_{>j}` and `α`), `kill1 j`,
    -- `kill2 j`
    obtain ⟨_, _, h12, h1j, h2j, h1j', h2j'⟩ := kill_facts j.val
    refine ⟨univ.filter fun b : Fin D ↦ b.val = j.val ∨ b.val + 1 = j.val ∨ b.val = kill1 j.val ∨
        b.val = kill2 j.val,
      fun b ↦ if b.val = j.val then α b else if b.val + 1 = j.val then c b else
        if b.val = kill1 j.val then frob^[1] (α b) else frob^[2] (α b),
      separates_of_hit _ _ _ _ (fun b hb ↦ ?_) (fun i hi ↦ ?_)⟩
    · simp only [mem_filter, mem_univ, true_and] at hb
      simp only [linePts, linePt]
      rcases hb with hb | hb | hb | hb
      · simp only [hb, lt_irrefl, ite_false, ite_true]
        exact fun h ↦ hne b 0 0 h.symm
      · simp only [show b.val < j.val by omega, show b.val ≠ j.val by omega, hb, ite_true,
          ite_false]
        exact hne b 0 0
      · simp only [hb, ite_true]
        split_ifs
        · exact frob_ne_self_of_notMem (hα b) ∘ Eq.symm
        · exact fun h ↦ hne b 1 0 h.symm
      · have hbj : b.val ≠ j.val := by omega
        have hbj' : b.val + 1 ≠ j.val := by omega
        have hb1 : b.val ≠ kill1 j.val := by omega
        simp only [hbj, hbj', hb1, ite_false]
        split_ifs
        · exact fun h ↦ frob_frob_ne_self_of_notMem (hα b) h.symm
        · exact fun h ↦ hne b 2 0 h.symm
    · rcases i with j' | t
      · have hjj : j' ≠ j := fun h ↦ hi (by rw [h])
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hjj) with hlt | hgt
        · -- `j' < j`: coordinate `j - 1`
          refine ⟨⟨j.val - 1, by omega⟩, by simp only [mem_filter, mem_univ, true_and]; omega, ?_⟩
          simp only [linePts, linePt, show ¬ (j.val - 1 < j'.val) by omega,
            show j.val - 1 ≠ j.val by omega, show j.val - 1 + 1 = j.val by omega, ite_true,
            ite_false]
        · refine ⟨j, by simp, ?_⟩
          simp only [linePts, linePt, hgt, ite_true]
      · fin_cases t
        · refine ⟨j, by simp, ?_⟩
          simp [linePts]
        · refine ⟨⟨kill1 j.val, by omega⟩, by simp, ?_⟩
          simp [linePts, h1j, h1j']
        · refine ⟨⟨kill2 j.val, by omega⟩, by simp, ?_⟩
          simp [linePts, h2j, h2j', h12.symm]
  · -- `φ^s(α)`: coordinates `D - 1` (kills every `R_j`), `0`, `1` (kill the other conjugates)
    refine ⟨univ.filter fun b : Fin D ↦ b.val = D - 1 ∨ b.val = 0 ∨ b.val = 1,
      fun b ↦ if b.val = D - 1 then c b else if b.val = 0 then frob^[s + 1] (α b) else
        frob^[s + 2] (α b),
      separates_of_hit _ _ _ _ (fun b hb ↦ ?_) (fun i hi ↦ ?_)⟩
    · simp only [mem_filter, mem_univ, true_and] at hb
      simp only [linePts]
      rcases hb with hb | hb | hb
      · simp only [hb, ite_true]; exact hne b s 0
      · simp only [hb, show (0 : ℕ) ≠ D - 1 by omega, ite_true, ite_false]
        exact frob_iter_ne_succ (hα b) s
      · simp only [hb, show (1 : ℕ) ≠ D - 1 by omega, show (1 : ℕ) ≠ 0 by omega, ite_false]
        exact frob_iter_ne_succ_succ (hα b) s
    · rcases i with j | t
      · refine ⟨⟨D - 1, by omega⟩, by simp, ?_⟩
        simp only [linePts, linePt, show ¬ (D - 1 < j.val) by omega, ite_true, ite_false]
      · have hts : t ≠ s := fun h ↦ hi (by rw [h])
        have hst : (s.val + 1) % 3 = t.val ∨ (s.val + 2) % 3 = t.val := by
          have := s.isLt; have := t.isLt
          have : t.val ≠ s.val := fun h ↦ hts (Fin.ext h)
          omega
        rcases hst with h | h
        · refine ⟨⟨0, by omega⟩, by simp, ?_⟩
          simp only [linePts, show (0 : ℕ) ≠ D - 1 by omega, ite_true, ite_false]
          rw [← h, frob_iter_mod_three]
        · refine ⟨⟨1, by omega⟩, by simp, ?_⟩
          simp only [linePts, show (1 : ℕ) ≠ D - 1 by omega, show (1 : ℕ) ≠ 0 by omega, ite_false]
          rw [← h, frob_iter_mod_three]

/-- The `eq` vectors of the points of `separated_linePts` are independent over `E`. -/
theorem linearIndependent_linePts (hD : 4 ≤ D) (c α : Fin D → E)
    (hα : ∀ b, α b ∉ Set.range (algebraMap K E))
    (hc : ∀ b, ¬ IsConjugate (α b) (c b)) : LinearIndependent E (fun i ↦ cubeEq (linePts c α i)) :=
  linearIndependent_cubeEq (separated_linePts hD c α hα hc)


end Line

end LeanPcs.ZkAlg

end

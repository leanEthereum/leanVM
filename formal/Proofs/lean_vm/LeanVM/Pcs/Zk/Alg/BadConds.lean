module

public import LeanVM.Pcs.Zk.Alg.Conds
public import LeanVM.Pcs.Zk.Alg.Interp
public import LeanVM.Pcs.Zk.Alg.Sep

/-!
# The conditions of the cancelling mask outside the bad challenges

For data in the layout, a point that hides the data and challenges with no coordinate in `K`, the
conditions of the cancelling mask (`Conds`) hold unless the challenges are bad (`Bad`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Protocol.Whir LeanPcs.ZkAlg

/-! ## Helpers -/

private theorem one_mem_range : (1 : E) ∈ Set.range (algebraMap K E) := ⟨1, map_one _⟩

private theorem getD_eq {l : List E} {i : ℕ} (h : i < l.length) : l.getD i 0 = l[i] := by
  simp [List.getD_eq_getElem?_getD, h]

private theorem getD_mem {l : List E} {i : ℕ} (h : i < l.length) : l.getD i 0 ∈ l := by
  rw [getD_eq h]
  exact List.getElem_mem h

/-- A list with two elements that satisfy `q` has two positions that do. -/
private theorem exists_two_pos {L : List E} {q : E → Bool} (h : 2 ≤ (L.filter q).length) :
    ∃ i j : ℕ, ∃ (hi : i < L.length) (hj : j < L.length), i ≠ j ∧ q L[i] = true ∧
      q L[j] = true := by
  induction L with
  | nil => simp at h
  | cons x L ih =>
    by_cases hx : q x = true
    · rw [List.filter_cons_of_pos hx, List.length_cons] at h
      have h1 : 0 < (L.filter q).length := by omega
      obtain ⟨y, hy⟩ := List.exists_mem_of_length_pos h1
      rw [List.mem_filter] at hy
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy.1
      exact ⟨0, j + 1, by simp, by simp [hj], by omega, hx, hy.2⟩
    · rw [List.filter_cons_of_neg hx] at h
      obtain ⟨i, j, hi, hj, hij, hqi, hqj⟩ := ih h
      exact ⟨i + 1, j + 1, by simp [hi], by simp [hj], by omega, hqi, hqj⟩

/-- A point that hides the data has two distinct cell coordinates outside `K`. -/
private theorem exists_two_notK {e : ℕ} (p : Vector E (e + 5)) (hp : hides p = true) :
    ∃ b₁ b₂ : Fin e, b₁ ≠ b₂ ∧ p.toList.getD b₁ 0 ∉ Set.range (algebraMap K E) ∧
      p.toList.getD b₂ 0 ∉ Set.range (algebraMap K E) := by
  have h : 2 ≤ ((p.toList.take e).filter fun x ↦ !inK x).length := by
    simpa [hides] using hp
  obtain ⟨i, j, hi, hj, hij, hqi, hqj⟩ := exists_two_pos h
  have hlen : (p.toList.take e).length = e := by simp
  have key : ∀ (k : ℕ) (hk : k < (p.toList.take e).length),
      (!inK (p.toList.take e)[k]) = true → p.toList.getD k 0 ∉ Set.range (algebraMap K E) := by
    intro k hk hq
    have hk' : k < p.toList.length := by simp at hk ⊢; omega
    rw [getD_eq hk']
    refine notMem_range_of_inK_eq_false ?_
    simpa [List.getElem_take] using hq
  refine ⟨⟨i, by omega⟩, ⟨j, by omega⟩, fun h ↦ hij (by simpa using h), key i hi hqi, key j hj hqj⟩

/-- The lanes of `lowBits + s` cells are those of `lowBits` cells with `s` more. -/
private theorem hatW_add (s : ℕ) :
    Fin.append (hatW lowBits) (fun (i : Fin s) (y : K) ↦ normVanishingAt (lowBits + i) y) =
      hatW (lowBits + s) := by
  funext b y
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) b <;> simp [hatW]

/-- Half lanes that vanish on `Y`, with a nonzero lane on the low cell coordinates, reach every
value at a point whose two high coordinates are outside `K`. -/
private theorem odd_aux {s : ℕ} (hs : 2 ≤ s) (Y : Set K) {U : (Fin lowBits → Bool) → K}
    (hU : U ∈ GQ (hatW lowBits) Y) (zlo : Fin lowBits → E) (zhi : Fin s → E)
    (h0 : zhi ⟨0, by omega⟩ ∉ Set.range (algebraMap K E))
    (h1 : zhi ⟨1, by omega⟩ ∉ Set.range (algebraMap K E))
    (hz : mleK U zlo ≠ 0) (v : E) :
    ∃ G ∈ GQ (hatW (lowBits + s)) Y, mleK G (Fin.append zlo zhi) = v := by
  have hsurj : Function.Surjective (fun V : (Fin s → Bool) → K ↦ fun _ : Unit ↦ mleK V zhi) := by
    intro f
    obtain ⟨V, hV⟩ := mleK_surjective_of_two zhi (b₁ := ⟨0, by omega⟩) (b₂ := ⟨1, by omega⟩)
      (by simp [Fin.ext_iff]) h0 h1 (f ())
    exact ⟨V, funext fun _ ↦ hV⟩
  obtain ⟨G, hG, hGv⟩ := exists_GQ_values (κ := Unit)
    (fun (i : Fin s) (y : K) ↦ normVanishingAt (lowBits + i) y) hU (fun _ ↦ zlo) (fun _ ↦ zhi)
    (fun _ ↦ hz) hsurj (fun _ ↦ v)
  rw [hatW_add] at hG
  exact ⟨G, hG, hGv ()⟩

/-- A cube point of `6` bits whose last bit is clear is below `32`. -/
private theorem bitsToNat_lt_32 (u : Fin 6 → Bool) (hu : u 5 = false) : bitsToNat u < 32 := by
  simp only [bitsToNat, Fin.sum_univ_six, hu]
  have := Bool.toNat_le (u 0)
  have := Bool.toNat_le (u 1)
  have := Bool.toNat_le (u 2)
  have := Bool.toNat_le (u 3)
  have := Bool.toNat_le (u 4)
  simp
  omega

/-- The weights `eq(α, ·)` of the lanes below `47` span `E` over `K`: the lanes whose last bit is
clear are below `32`, and their weights are `1 - α_5` times those of the first five coordinates,
two of which are outside `K`. -/
private theorem blockSpan_aux (α : Fin 6 → E) (h0 : α 0 ∉ Set.range (algebraMap K E))
    (h1 : α 1 ∉ Set.range (algebraMap K E)) (h5 : α 5 ≠ 1) :
    ∀ x : E, ∃ lam : (Fin 6 → Bool) → K, (∀ u, 47 ≤ bitsToNat u → lam u = 0) ∧
      ∑ u, algebraMap K E (lam u) * cubeEq α u = x := by
  classical
  intro x
  have h5' : (1 : E) - α 5 ≠ 0 := sub_ne_zero.2 (Ne.symm h5)
  obtain ⟨V, hV⟩ := mleK_surjective_of_two (fun b : Fin 5 ↦ α (Fin.castAdd 1 b))
    (b₁ := 0) (b₂ := 1) (by decide) h0 h1 (x / (1 - α 5))
  simp only at hV
  refine ⟨fun u ↦ if u (Fin.natAdd 5 (0 : Fin 1)) = false then V (fun b ↦ u (Fin.castAdd 1 b))
    else 0, fun u hu ↦ ?_, ?_⟩
  · have : u (Fin.natAdd 5 (0 : Fin 1)) ≠ false := fun h ↦ by
      have := bitsToNat_lt_32 u h
      omega
    dsimp only
    split_ifs with h
    · exact absurd h this
    · rfl
  · have hα : α = Fin.append (fun b : Fin 5 ↦ α (Fin.castAdd 1 b)) (fun _ : Fin 1 ↦ α 5) := by
      funext b; fin_cases b <;> rfl
    rw [show (∑ u : Fin 6 → Bool, _) = ∑ u : Fin (5 + 1) → Bool,
        algebraMap K E (if u (Fin.natAdd 5 (0 : Fin 1)) = false then
          V (fun b ↦ u (Fin.castAdd 1 b)) else 0) *
          cubeEq (Fin.append (fun b : Fin 5 ↦ α (Fin.castAdd 1 b)) (fun _ : Fin 1 ↦ α 5)) u by
      rw [← hα]]
    rw [sum_cube_append]
    simp only [Fin.append_right, Fin.append_left, cubeEq_append]
    rw [Finset.sum_eq_single (fun _ ↦ false) (fun y _ hy ↦ ?_) (by simp)]
    · simp only [↓reduceIte]
      have hq : cubeEq (fun _ : Fin 1 ↦ α 5) (fun _ ↦ false) = 1 - α 5 := by simp [cubeEq]
      rw [hq]
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul]
      rw [show (∑ x : Fin 5 → Bool, algebraMap K E (V x) *
        cubeEq (fun b : Fin 5 ↦ α (Fin.castAdd 1 b)) x) =
        mleK V (fun b : Fin 5 ↦ α (Fin.castAdd 1 b)) from rfl, hV]
      exact div_mul_cancel₀ _ h5'
    · have hy0 : y 0 = true := by
        by_contra h
        exact hy (funext fun i ↦ by rw [Subsingleton.elim i 0]; simpa using h)
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      simp [hy0]

/-- A nonzero `vanishingLane` is a lane that vanishes on the points. -/
private theorem vanishingLane_mem {Y : Set K} (h : vanishingLane Y ≠ 0) :
    vanishingLane Y ∈ GQ (hatW lowBits) Y := by
  by_cases hex : ∃ U ∈ GQ (hatW lowBits) Y, U ≠ 0
  · simp only [vanishingLane, hex, ↓reduceDIte]
    exact hex.choose_spec.1
  · exact absurd (by simp [vanishingLane, hex]) h

/-- **The conditions of the cancelling mask hold outside the bad challenges**: for a point that
hides the data, fold challenges of level `0` and an out-of-domain point with no coordinate in
`K`, and query positions that give fewer than `2^lowBits` points. -/
theorem conds_of_not_bad {e : ℕ} (he : 11 ≤ e) (he' : e + 7 ≤ 64) (p : Vector E (e + 5))
    (hp : hides p = true) (αs z : List E) (hα : αs.length = 6) (hz : z.length = e + 7)
    (hαK : ∀ x ∈ αs, inK x = false) (hzK : ∀ x ∈ z, inK x = false) (Q : List ℕ)
    (hQ : Q.length + 2 ≤ 2 ^ lowBits) (hbad : ¬ Bad p αs z Q) :
    Conds (fun b : Fin 6 ↦ αs.getD b 0) (fun k : Fin (e + 7) ↦ z.getD k 0) (rowPoints Q)
      (fun k : Fin (e + 5) ↦ p.toList.getD k 0) := by
  have hlb : lowBits = 9 := rfl
  obtain ⟨s, rfl⟩ : ∃ s, e = lowBits + s := ⟨e - lowBits, by omega⟩
  have hs : 2 ≤ s := by omega
  have hαK' : ∀ b : Fin 6, αs.getD b 0 ∉ Set.range (algebraMap K E) := fun b ↦
    notMem_range_of_inK_eq_false (hαK _ (getD_mem (by have := b.2; omega)))
  have hzK' : ∀ k : Fin (lowBits + s + 7), z.getD k 0 ∉ Set.range (algebraMap K E) := fun k ↦
    notMem_range_of_inK_eq_false (hzK _ (getD_mem (by have := k.2; omega)))
  unfold Bad at hbad
  simp only [not_or, not_exists] at hbad
  obtain ⟨h1, h2, h3⟩ := hbad
  have hne : vanishingLane (rowPoints Q) ≠ 0 := fun h0 ↦ h3 (by rw [h0]; simp [mleK, mle])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine interp_of_card (by omega) (Q.toFinset.image K.ofBits) ?_ (rowPoints Q) ?_
    · calc _ ≤ Q.toFinset.card := Finset.card_image_le
        _ ≤ Q.length := List.toFinset_card_le Q
        _ ≤ 2 ^ lowBits := by omega
        _ ≤ 2 ^ (lowBits + s) := Nat.pow_le_pow_right (by norm_num) (by omega)
    · rintro y ⟨q, hq, rfl⟩
      simpa using ⟨q, hq, rfl⟩
  · exact mleK_surjective_of_two _ (b₁ := 0) (b₂ := 1) (by decide) (hαK' (Fin.succ 0))
      (hαK' (Fin.succ 1))
  · obtain ⟨b₁, b₂, hb, h₁, h₂⟩ := exists_two_notK p hp
    exact mleK_surjective_of_two _ hb h₁ h₂
  · have h := linearIndependent_linePts (D := 5) (by norm_num)
      (pB fun k : Fin (lowBits + s + 5) ↦ p.toList.getD k 0)
      (αB fun b : Fin 6 ↦ αs.getD b 0) (fun b ↦ hαK' b.succ) h1
    convert h using 1
    funext i
    rcases i with i | t <;> rfl
  · intro v
    obtain ⟨G, hG, hv⟩ := odd_aux hs (rowPoints Q) (vanishingLane_mem hne)
      (fun b : Fin lowBits ↦ z.getD b 0) (fun j : Fin s ↦ z.getD (lowBits + j) 0)
      (hzK' ⟨lowBits + 0, by omega⟩) (hzK' ⟨lowBits + 1, by omega⟩) h3 v
    refine ⟨G, hG, ?_⟩
    rw [← hv]
    congr 1
    funext b
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) b <;> simp [zLo, lo]
  · have h := linearIndependent_linePts (D := 6) (by norm_num)
      (fun b : Fin 6 ↦ z.getD (lowBits + s + 1 + b) 0) (fun b : Fin 6 ↦ αs.getD b 0) hαK'
      fun b hc ↦ h2 b (isConjugate_comm hc)
    convert h using 1
    funext i
    rcases i with i | t <;> rfl
  · intro h
    apply hzK' ⟨lowBits + s, by omega⟩
    rw [show z.getD (lowBits + s) 0 = 1 from h]
    exact one_mem_range
  · intro h
    apply hαK' 0
    rw [h]
    exact ⟨0, map_zero _⟩
  · exact fun b h ↦ h1 b ⟨0, h⟩
  · exact fun b h ↦ h2 b ⟨0, h.symm⟩
  · refine blockSpan_aux _ (hαK' 0) (hαK' 1) fun h ↦ hαK' 5 ?_
    rw [h]
    exact one_mem_range

end LeanPcs.Zk

end

module

public import LeanVM.Privacy.Probes

/-!
# Finding low rank combinations with two lists of probes

The two linear systems of `doc/zk/recursion/narrow.md` ask which combinations
have their whole image in the span found by probing. The rank assumptions are
on the distinguished subspace and on pairs with different first active rounds.
No assumption on the sampled span is needed for the dimension bounds.
-/

@[expose] public section

namespace LeanVM.Privacy

open LinearMap Module

noncomputable section

variable {𝕜 A F H : Type*} [Field 𝕜] [AddCommGroup A] [Module 𝕜 A]
    [AddCommGroup F] [Module 𝕜 F] [AddCommGroup H] [Module 𝕜 H]

/-- Coefficients whose entire range belongs to the space `S` of readings. -/
def withinRows (M : H →ₗ[𝕜] A →ₗ[𝕜] F) (S : Submodule 𝕜 F) : Submodule 𝕜 A :=
  ⨅ h, S.comap (M h)

/-- The linear system is equivalent to containment of the image. -/
theorem mem_withinRows (M : H →ₗ[𝕜] A →ₗ[𝕜] F) (S : Submodule 𝕜 F) (a : A) :
    a ∈ withinRows M S ↔ range (M.flip a) ≤ S := by
  rw [withinRows, Submodule.mem_iInf]
  constructor
  · rintro ha _ ⟨h, rfl⟩
    exact ha h
  · exact fun ha h ↦ ha ((M.flip a).mem_range_self h)

/-- The next probes use only the space `W` left by the first linear system. -/
def restrictCoeffs (M : H →ₗ[𝕜] A →ₗ[𝕜] F) (W : Submodule 𝕜 A) :
    H →ₗ[𝕜] W →ₗ[𝕜] F := (M.flip.domRestrict W).flip

/-- The second system keeps its solutions in the original coefficient space. -/
def twoSolves (M : H →ₗ[𝕜] A →ₗ[𝕜] F) {n : ℕ} (v w : Fin n → H) : Submodule 𝕜 A :=
  let W := withinRows M (responses M v)
  W ⊓ withinRows M (responses (restrictCoeffs M W) w)

variable [FiniteDimensional 𝕜 A] [FiniteDimensional 𝕜 F]

/-- A probe adds at most the dimension of the coefficient space. -/
theorem responses_bound (M : H →ₗ[𝕜] A →ₗ[𝕜] F) {n : ℕ} (v : Fin n → H) :
    finrank 𝕜 (responses M v) ≤ n * finrank 𝕜 A := by
  induction n with
  | zero =>
    rw [responses, Nat.zero_mul]
    exact (Submodule.finrank_eq_zero.mpr rfl).le
  | succ n ih =>
    rw [responses, Nat.succ_mul]
    have h := (responses M (Fin.tail v)).finrank_sup_add_finrank_inf_eq (range (M (v 0)))
    exact (Nat.le_add_right _ _).trans (h.le.trans
      (Nat.add_le_add (ih _) (M (v 0)).finrank_range_le))

/-- The codimension of `D` pays for all parameters outside the distinguished subspace. -/
theorem dim_intersection (W D : Submodule 𝕜 A) :
    finrank 𝕜 W + finrank 𝕜 D ≤ finrank 𝕜 A + finrank 𝕜 (W ⊓ D : Submodule 𝕜 A) := by
  rw [← W.finrank_sup_add_finrank_inf_eq D]
  exact Nat.add_le_add_right (Submodule.finrank_le _) _

variable {I P : Type*} [AddCommGroup P] [Module 𝕜 P] [FiniteDimensional 𝕜 P]

/-- In a small span the distinguished solutions inject into one round's coefficients. -/
theorem within_one_round (M : H →ₗ[𝕜] A →ₗ[𝕜] F) (S : Submodule 𝕜 F)
    (D : Submodule 𝕜 A) (first : A → I) (pair : I → A →ₗ[𝕜] P)
    (hp : ∀ a ∈ D, a ≠ 0 → pair (first a) a ≠ 0)
    (hd : ∀ a ∈ D, a ≠ 0 → ∀ b ∈ D, b ≠ 0 → first a ≠ first b →
      finrank 𝕜 S < finrank 𝕜 (range (M.flip a) ⊔ range (M.flip b) : Submodule 𝕜 F)) :
    finrank 𝕜 (withinRows M S ⊓ D : Submodule 𝕜 A) ≤ finrank 𝕜 P := by
  let W := withinRows M S ⊓ D
  by_cases h : W = ⊥
  · exact (Submodule.finrank_eq_zero.mpr h).le.trans (Nat.zero_le _)
  obtain ⟨a, ha, hna⟩ := W.ne_bot_iff.mp h
  let f := (pair (first a)).domRestrict W
  refine finrank_le_finrank_of_injective (f := f) (ker_eq_bot.mp (ker_eq_bot'.mpr ?_))
  intro b hb
  apply Subtype.ext
  change (b : A) = 0
  by_contra hnb
  have he : first a = first b := by
    by_contra hn
    exact (hd a ha.2 hna b b.prop.2 hnb hn).not_ge (Submodule.finrank_mono
      (sup_le ((mem_withinRows M S a).mp ha.1) ((mem_withinRows M S b).mp b.prop.1)))
  have hz : pair (first a) b = 0 := hb
  rw [he] at hz
  exact hp b b.prop.2 hnb hz

/-- For eleven coefficients two lists give spaces of dimensions at most seven and five. -/
theorem twoSolves_bound (M : H →ₗ[𝕜] A →ₗ[𝕜] F) (v w : Fin 7 → H)
    (D : Submodule 𝕜 A) (first : A → I) (pair : I → A →ₗ[𝕜] P)
    (hA : finrank 𝕜 A = 11) (hD : finrank 𝕜 D = 6) (hP : finrank 𝕜 P = 2)
    (hp : ∀ a ∈ D, a ≠ 0 → pair (first a) a ≠ 0)
    (hr : ∀ a ∈ D, a ≠ 0 → 51 ≤ finrank 𝕜 (range (M.flip a)))
    (hd : ∀ a ∈ D, a ≠ 0 → ∀ b ∈ D, b ≠ 0 → first a ≠ first b →
      102 ≤ finrank 𝕜 (range (M.flip a) ⊔ range (M.flip b) : Submodule 𝕜 F)) :
    finrank 𝕜 (withinRows M (responses M v)) ≤ 7 ∧ finrank 𝕜 (twoSolves M v w) ≤ 5 := by
  let W := withinRows M (responses M v)
  have h₁ : finrank 𝕜 W ≤ 7 := by
    have hs : finrank 𝕜 (responses M v) < 102 := by
      refine (responses_bound M v).trans_lt ?_
      rw [hA]
      decide
    have hm := within_one_round M (responses M v) D first pair hp
      (fun a ha na b hb nb hn ↦ hs.trans_le (hd a ha na b hb nb hn))
    have hu := (dim_intersection W D).trans (Nat.add_le_add_left hm _)
    rw [hA, hD, hP] at hu
    exact Nat.le_of_add_le_add_right hu
  refine ⟨h₁, ?_⟩
  let S := responses (restrictCoeffs M W) w
  have hs : finrank 𝕜 S ≤ 49 := (responses_bound _ w).trans (Nat.mul_le_mul_left 7 h₁)
  have hz : (twoSolves M v w ⊓ D : Submodule 𝕜 A) = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro a ha
    by_contra h
    have hle := (mem_withinRows M S a).mp ha.1.2
    exact (show ¬51 ≤ 49 by decide) ((hr a ha.2 h).trans ((Submodule.finrank_mono hle).trans hs))
  have hu := dim_intersection (twoSolves M v w) D
  rw [hA, hD, Submodule.finrank_eq_zero.mpr hz] at hu
  exact Nat.le_of_add_le_add_right hu

variable [Fintype 𝕜]

/-- If both lists pass their rank checks, every combination of rank at most n survives. -/
theorem low_mem_twoSolves (M : H →ₗ[𝕜] A →ₗ[𝕜] F) (hq : finrank 𝕜 A < Fintype.card 𝕜)
    {n : ℕ} (v w : Fin n → H) (hv : probeOK M v)
    (hw : probeOK (restrictCoeffs M (withinRows M (responses M v))) w) (a : A)
    (ha : finrank 𝕜 (range (M.flip a)) ≤ n) : a ∈ twoSolves M v w := by
  let W := withinRows M (responses M v)
  have h : a ∈ W := (mem_withinRows M _ _).mpr (probe_covers M hq v hv a ha)
  refine ⟨h, (mem_withinRows M _ _).mpr ?_⟩
  exact probe_covers (restrictCoeffs M W) (W.finrank_le.trans_lt hq) w hw ⟨a, h⟩ ha

open scoped Classical

variable [Fintype H]

/-- The second system uses the first solution space. The losses still add. -/
theorem twoSolves_loss (M : H →ₗ[𝕜] A →ₗ[𝕜] F) (hq : finrank 𝕜 A < Fintype.card 𝕜)
    (n m : ℕ) (hm : ∀ v : Fin n → H, finrank 𝕜 (withinRows M (responses M v)) ≤ m) :
    (Finset.univ.filter fun z : (Fin n → H) × (Fin n → H) ↦
      ∃ a : A, finrank 𝕜 (range (M.flip a)) ≤ n ∧ a ∉ twoSolves M z.1 z.2).card *
        Fintype.card 𝕜 ≤ Fintype.card ((Fin n → H) × (Fin n → H)) *
          (n * finrank 𝕜 A + n * m) := by
  let q := Fintype.card 𝕜
  let N := Fintype.card (Fin n → H)
  let bad (v : Fin n → H) : ℕ := if probeOK M v then 0 else 1
  let stage (v : Fin n → H) := restrictCoeffs M (withinRows M (responses M v))
  let missed (v w : Fin n → H) : ℕ :=
    if ∃ a : A, finrank 𝕜 (range (M.flip a)) ≤ n ∧ a ∉ twoSolves M v w then 1 else 0
  have one (v : Fin n → H) : (∑ w, missed v w) * q ≤ N * (bad v * q) + N * (n * m) := by
    have h (w : Fin n → H) :
        missed v w ≤ bad v + (if probeOK (stage v) w then 0 else 1) := by
      unfold missed
      split
      · next ha =>
        obtain ⟨a, hr, hn⟩ := ha
        by_cases hv : probeOK M v
        · have hw : ¬probeOK (stage v) w := fun h ↦ hn (low_mem_twoSolves M hq v w hv h a hr)
          rw [ite_eq_right hw]
          exact Nat.le_add_left _ _
        · simp [bad, hv]
      · exact Nat.zero_le _
    refine (Nat.mul_le_mul_right q (Finset.sum_le_sum fun w _ ↦ h w)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.add_mul,
      Nat.mul_assoc]
    exact Nat.add_le_add_left ((probes_loss (stage v) n).trans
      (Nat.mul_le_mul_left N (Nat.mul_le_mul_left n (hm v)))) _
  rw [← Nat.cast_id (Finset.card _), Finset.natCast_card_filter, Fintype.sum_prod_type,
    Finset.sum_mul, Fintype.card_prod]
  refine (Finset.sum_le_sum fun v _ ↦ one v).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left N (probes_loss M n)) _

end

end LeanVM.Privacy

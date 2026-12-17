module

public import LeanVM.Privacy.Ranks

/-!
# The 376-pair certificate and the full left projection

The sixteen test columns of `doc/zk/recursion/certificate.md` suffice to certify rank.
The difference count of `doc/zk/recursion/shared.md` uses all left columns. To pass
from the former to the latter, the right variations must produce only label outputs
against every left column.
-/

@[expose] public section

namespace LeanVM.Privacy

open LinearMap Module

noncomputable section

local notation "𝔽" => ZMod 2

variable {X C Y P L E : Type*} [AddCommGroup X] [Module 𝔽 X]
    [AddCommGroup Y] [Module 𝔽 Y] [AddCommGroup C] [Module 𝔽 C]
    {m : X →ₗ[𝔽] C} {B : X →ₗ[𝔽] X →ₗ[𝔽] Y} {left : P → X}

/-- Restrict the masked rows to all left columns, still fixing the disclosure
only in the shift argument. -/
def leftRows (m : X →ₗ[𝔽] C) (B : X →ₗ[𝔽] X →ₗ[𝔽] Y) (left : P → X)
    (t : Dual 𝔽 Y) : ker m →ₗ[𝔽] P → 𝔽 :=
  (LinearMap.pi fun p ↦ Dual.eval 𝔽 X (left p)).comp (polarRows m B t)

/-- Read an entry in the left projection. -/
theorem leftRows_apply (t : Dual 𝔽 Y) (h : ker m) (p : P) :
    leftRows m B left t h p = t (B h (left p)) := rfl

/-- The rank visible on all left columns. -/
def leftRank (m : X →ₗ[𝔽] C) (B : X →ₗ[𝔽] X →ₗ[𝔽] Y) (left : P → X)
    (t : Dual 𝔽 Y) : ℕ :=
  finrank 𝔽 (range (leftRows m B left t))

/-- Column restriction cannot raise the polar rank. -/
theorem leftRank_le [Finite X] (t : Dual 𝔽 Y) : leftRank m B left t ≤ polarRank m B t := by
  rw [leftRank, leftRows, range_comp]
  exact Submodule.finrank_map_le _ _

/-- A difference of two masks has rank at most the sum of their ranks. -/
theorem polarRank_sub_le [Finite X] (t u : Dual 𝔽 Y) :
    polarRank m B (t - u) ≤ polarRank m B t + polarRank m B u := by
  have he : polarRows m B (t - u) = polarRows m B t + polarRows m B u := by
    rw [ZModModule.sub_eq_add]
    rfl
  rw [polarRank, he]
  exact (Submodule.finrank_mono (range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

variable [Fintype L] {V : L → Type*} [∀ l, AddCommGroup (V l)] [∀ l, Module 𝔽 (V l)]
    [Field E] [∀ l, Module E (V l)] {e : (l : L) → V l →ₗ[𝔽] Y}
    {col : L → Fin 16 → E → P}

/-- Every table of sixteen responses per label can be realized by a shift preserving
the disclosure. Against every left column that same shift has zero earlier outputs,
expressed by membership in the sum of the label images. -/
def LeftRectangle (m : X →ₗ[𝔽] C) (B : X →ₗ[𝔽] X →ₗ[𝔽] Y)
    (e : (l : L) → V l →ₗ[𝔽] Y) (left : P → X) (col : L → Fin 16 → E → P) : Prop :=
  ∀ w : (l : L) → Fin 16 → V l, ∃ h : ker m,
    (∀ l i z, B h (left (col l i z)) = e l (z • w l i)) ∧
    (∀ p, ∃ v : (l : L) → V l, B h (left p) = ∑ l, e l (v l))

/-- The observed ranks on the 376 public pairs suffice if the local kernel variations
can be realized together, with no earlier outputs on the entire left projection.
The 200 linear readings are the live coordinates after the third position fold. -/
theorem rectangle_of_readout {O : L → Type*} [∀ l, AddCommGroup (O l)]
    [∀ l, Module E (O l)] [∀ l, FiniteDimensional E (V l)]
    (y : L → (Fin 376 → E) →ₗ[E] (Fin 200 → E))
    (b : (l : L) → (Fin 376 → E) →ₗ[E] (Fin 16 → V l))
    (read : (l : L) → (Fin 200 → E) × (Fin 16 → V l) →ₗ[E] O l)
    (hr : ∀ l, 200 + 16 * finrank E (V l) ≤
      finrank E (range ((read l).comp ((y l).prod (b l)))))
    (hj : ∀ d : L → Fin 376 → E, (∀ l, y l (d l) = 0) → ∃ h : ker m,
      (∀ l i z, B h (left (col l i z)) = e l (z • b l (d l) i)) ∧
      (∀ p, ∃ v : (l : L) → V l, B h (left p) = ∑ l, e l (v l))) :
    LeftRectangle m B e left col := by
  intro w
  obtain ⟨d, hy, hb⟩ := responses_of_readout (D := fun _ ↦ Fin 376 → E)
    (W := fun _ ↦ Fin 200 → E) y b read
    (fun l ↦ by simpa only [finrank_pi, Fintype.card_fin] using hr l) w
  obtain ⟨h, hh, hp⟩ := hj d hy
  exact ⟨h, fun l i z ↦ by rw [hh, hb], hp⟩

/-- Reading only the selected columns gives the response condition for rank. -/
theorem LeftRectangle.selected (hr : LeftRectangle m B e left col) :
    ResponseRectangle m B e (fun l i z ↦ left (col l i z)) := by
  intro w
  obtain ⟨h, hh, _⟩ := hr w
  exact ⟨h, hh⟩

variable [Finite X] [Finite E] [Module 𝔽 E]

/-- The common rows on all left columns include at least sixteen independent
field elements per active label if the two masks agree at the labels. -/
theorem LeftRectangle.shared (hr : LeftRectangle m B e left col)
    (hE : finrank 𝔽 E = 192) {t u : Dual 𝔽 Y} (he : ∀ l, t.comp (e l) = u.comp (e l)) :
    3072 * activeCount e t ≤
      finrank 𝔽 ↥(range (leftRows m B left t) ⊓ range (leftRows m B left u)) := by
  let S := range (leftRows m B left t) ⊓ range (leftRows m B left u)
  let read : (P → 𝔽) →ₗ[𝔽] (L → Fin 16 → E → 𝔽) :=
    LinearMap.pi fun l ↦ LinearMap.pi fun i ↦ LinearMap.pi fun z ↦
      LinearMap.proj (col l i z)
  have hs (w : (l : L) → Fin 16 → V l) :
      (fun l i z ↦ t (e l (z • w l i))) ∈ S.map read := by
    obtain ⟨h, hh, hp⟩ := hr w
    refine ⟨leftRows m B left t h, ⟨mem_range_self _ _, h, ?_⟩, ?_⟩
    · funext p
      obtain ⟨v, hv⟩ := hp p
      rw [leftRows_apply, leftRows_apply, hv, map_sum, map_sum]
      exact Finset.sum_congr rfl fun l _ ↦ DFunLike.congr_fun (he l).symm _
    · funext l i z
      change t (B h (left (col l i z))) = _
      rw [hh]
  have hd := (rank_of_responses e t (S.map read) hs).trans (Submodule.finrank_map_le read S)
  simpa only [hE, Nat.card_eq_fintype_card (α := Fin 16), Fintype.card_fin] using hd

/-- For equal label coefficients, subtract the common rows from the rank allowance
of the difference on the left. The full difference still uses the unshifted bound. -/
theorem LeftRectangle.difference (hr : LeftRectangle m B e left col)
    (hE : finrank 𝔽 E = 192) {t u : Dual 𝔽 Y} (he : ∀ l, t.comp (e l) = u.comp (e l)) :
    leftRank m B left (t - u) + 3072 * activeCount e t ≤
      polarRank m B t + polarRank m B u := by
  have hadd : leftRows m B left (t - u) = leftRows m B left t + leftRows m B left u := by
    rw [ZModModule.sub_eq_add]
    rfl
  rw [leftRank, hadd]
  refine (Nat.add_le_add (Submodule.finrank_mono (range_add_le _ _)) (hr.shared hE he)).trans ?_
  rw [Submodule.finrank_sup_add_finrank_inf_eq]
  exact Nat.add_le_add (leftRank_le t) (leftRank_le u)

end

end LeanVM.Privacy

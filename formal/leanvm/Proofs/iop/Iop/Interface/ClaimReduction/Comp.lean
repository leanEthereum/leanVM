/-
  Iop.Interface.ClaimReduction.Comp

  Composition of claim reductions: soundness and completeness.
-/

module

public import Iop.Interface.ClaimReduction.Basic
public import Iop.RoundByRound.RunBoth

/-!
# Composing claim reductions

* `Sound.comp`: `R₁` sound from `In` to `Mid` with continuation error `L₂`, `R₂` sound from `Mid` to `Out` with entry error `L₂`, both in a context that every extension of a history keeps, give `R₁.comp R₂` sound from `In` to `Out`, with `R₁`'s entry error, every later round within the larger of the two errors, and `R₂`'s continuation error. The entry error of `R₂` is charged inside `R₁`'s rounds that may return, through `R₁`'s continuation error, not added on top. The proof binds the two reductions' specifications (`Sound.toSpec`, `Spec.bind`).
* `ContinuationCovers.comp`: a round of the composite that may return is one of `R₁`'s, then `R₂`'s first round, or one of `R₂`'s.
* `Complete.comp`: `R₁`'s honest script, run beside `R₁` (`Script.alongside`), then `R₂`'s on the statement `R₁` returns (`runBoth_alongside`, `interact_bind_of_runBoth`).
-/

namespace Iop.ClaimReduction

open Common.Parameters Iop.VerifierProgram
open Iop.Prover (Script)
open scoped ENNReal

@[expose] public section

variable {X Y Z O : Type} {R₁ : ClaimReduction X Y} {R₂ : ClaimReduction Y Z}
  {Ctx : List Ev → Prop} {In : ClaimRel O X} {Mid : ClaimRel O Y} {Out : ClaimRel O Z}
  {L₁ L₂ ε₁ ε₂ τ : ℝ≥0∞}

/-- **The rounds of a composite that may return** are covered: within `R₁` through its
continuation error `L₂`, which covers `R₂`'s first round, and within `R₂` by `R₂`'s own. -/
theorem ContinuationCovers.comp (h₁ : R₁.ContinuationCovers L₁ ε₁ L₂) (h₂ : R₂.ContinuationCovers L₂ ε₂ τ) :
    (R₁.comp R₂).ContinuationCovers L₁ (max ε₁ ε₂) τ := by
  intro x l hb hr
  rcases MayReturnFrom.bind hr with ⟨m, y, hm, hy, h2⟩ | ⟨l₁, l₂, y, rfl, hne, -, h2⟩
  · have hτ : min 1 τ ≤ min 1 L₂ := by
      have := h₂ y [] (.inl rfl) h2
      simp only [grindDiscount_nil, one_mul, ↓reduceIte] at this
      exact le_min (min_le_left _ _) this
    refine (mul_le_mul_of_nonneg_left hτ zero_le).trans ((h₁ x l hb ⟨m, y, hm, hy⟩).trans ?_)
    split_ifs
    exacts [le_rfl, le_max_left _ _]
  · have hm : EndsMove l₂ := by
      rcases hb with h | h
      · exact absurd (List.append_eq_nil_iff.1 h).2 hne
      · exact (endsMove_append hne).1 h
    have h2' := h₂ y l₂ (.inr hm) h2
    have hd : grindDiscount (l₁ ++ l₂) = grindDiscount l₂ := by
      simp only [grindDiscount, grindBits_append hne]
    have hne' : l₁ ++ l₂ ≠ [] := fun h ↦ hne (List.append_eq_nil_iff.1 h).2
    simp only [hne, ↓reduceIte] at h2'
    simp only [hd, hne', ↓reduceIte]
    exact h2'.trans (le_max_right _ _)

/-- **Composition is sound**: `R₁` with continuation error `L₂`, then `R₂` with entry error `L₂`,
in a context every extension of a history keeps; the composite has `R₁`'s entry error, every later
round within the larger error, and `R₂`'s continuation error. -/
theorem Sound.comp (hCtx : ∀ h l, Ctx h → Ctx (h ++ l)) (h₁ : R₁.Sound Ctx In Mid L₁ ε₁ L₂)
    (h₂ : R₂.Sound Ctx Mid Out L₂ ε₂ τ) : (R₁.comp R₂).Sound Ctx In Out L₁ (max ε₁ ε₂) τ := by
  refine sound_of_spec (fun x o ↦ ?_) (fun x ↦ grind_le_bind (h₁.grind64 x) h₂.grind64)
    (h₁.continuation.comp h₂.continuation)
  let S₁ : Spec (R₁.prog x) (fun h ↦ Ctx h ∧ ¬ In x o)
      (fun y h ↦ ∃ h₀ l, h = h₀ ++ l ∧ Ctx h₀ ∧ ¬ Mid y o) (max ε₁ ε₂) L₁ L₂ :=
    (h₁.toSpec x o).mono (fun _ h ↦ h) (fun _ _ h ↦ h) (le_max_left _ _) le_rfl le_rfl
  let F : ∀ y, Spec (R₂.prog y) (fun h ↦ ∃ h₀ l, h = h₀ ++ l ∧ Ctx h₀ ∧ ¬ Mid y o)
      (fun z h ↦ ∃ h₀ l, h = h₀ ++ l ∧ Ctx h₀ ∧ ¬ Out z o) (max ε₁ ε₂) L₂ τ := fun y ↦
    (h₂.toSpec y o).mono (fun _ ⟨h₀, l, he, hc, hn⟩ ↦ ⟨he ▸ hCtx h₀ l hc, hn⟩) (fun _ _ h ↦ h)
      (le_max_right _ _) le_rfl le_rfl
  exact (S₁.bind F).mono (fun _ h ↦ h) (fun _ _ ⟨_, _, _, _, hn⟩ ↦ hn) le_rfl le_rfl le_rfl

/-- **Composition is complete**: `R₁`'s honest script beside `R₁`, then `R₂`'s on the statement
`R₁` returns. -/
theorem Complete.comp [Inhabited Y] {InH : ClaimRel O X} {MidH : ClaimRel O Y}
    {OutH : ClaimRel O Z} {P₁ : X → O → Script Unit} {P₂ : Y → O → Script Unit}
    (h₁ : R₁.Complete InH MidH P₁) (h₂ : R₂.Complete MidH OutH P₂) :
    (R₁.comp R₂).Complete InH OutH
      fun x o ↦ (Script.alongside (R₁.prog x) (P₁ x o)).bind fun y ↦ P₂ y o := by
  intro x o hx chal h
  obtain ⟨y, hy, hm⟩ := h₁ x o hx chal h
  obtain ⟨h', -, hr⟩ := runBoth_alongside chal (R₁.scalarOnly x) (P₁ x o) h y hy
  obtain ⟨z, hz, ho⟩ := h₂ y o hm chal h'
  exact ⟨z, (interact_bind_of_runBoth chal _ _ _ _ _ _ hr).trans hz, ho⟩

end

end Iop.ClaimReduction

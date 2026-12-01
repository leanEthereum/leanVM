/-
  Iop.Interface.ClaimReduction.ToReduction

  A linear Σ-IOP from no statement as a polynomial IOP: its soundness and completeness as
  `Reduction`'s.
-/

module

public import Iop.Interface.ClaimReduction.Basic
public import Iop.RoundByRound.Returns

/-!
# Linear Σ-IOPs as polynomial IOPs

A linear Σ-IOP from no statement (`LinearSigmaIop Unit`) is a polynomial IOP (`ClaimReduction.toReduction`), with the same program.

* `Sound.toReduction`: soundness from a relation `Valid` on stacks to every claim holding (`StackClaims`), in the context of a history after a commitment, with the shape of every claim list the program may return, is `Reduction.Sound`. That statement quantifies over sets `S` of at most one stack, none valid: at `S = {q}` the specification is the reduction's at `q`; at `S = ∅` nothing is refuted, the reduction is in doom throughout and only its returns flip, covered by `TailCovers` (`specOfTail`).
* `Complete.toReduction`: completeness from the one stack `q₀` to claims of the shape, all holding of the stack, is `Reduction.Complete`.

A generic reduction, sound in the context `True`, reaches `Sound.toReduction` through `Sound.ctx`.
-/

namespace Iop.VerifierProgram

open LeanVM.Parameters

public section

/-- A program returns along a history only a value it may return. -/
theorem Returns.of_after {α : Type} {a : α} :
    ∀ {p : VerifierProgram α} {l : List Ev}, p.after l = some (.ret a) → p.Returns a
  | _, [], h => by
    simp only [after, Option.some.injEq] at h
    subst h
    exact .ret a
  | .ret _, _ :: _, h => by simp [after] at h
  | .fail, _ :: _, h => by simp [after] at h
  | .read k, e :: es, h => by
    cases e <;> simp only [after, reduceCtorEq] at h
    exact .read _ (Returns.of_after h)
  | .sample k, e :: es, h => by
    cases e <;> simp only [after, reduceCtorEq] at h
    exact .sample _ (Returns.of_after h)
  | .grind b k, e :: es, h => by
    cases e <;> simp only [after, reduceCtorEq] at h
    split at h
    · exact .grind _ (Returns.of_after h)
    · simp at h
  | .commit ht w k, e :: es, h => by
    cases e <;> simp only [after, reduceCtorEq] at h
    split at h
    · exact .commit _ _ (Returns.of_after h)
    · simp at h
  | .query i ps k, e :: es, h => by
    cases e <;> simp only [after, reduceCtorEq] at h
    exact .query _ _ _ (Returns.of_after h)

end

end Iop.VerifierProgram

namespace Iop.ClaimReduction

open LeanVM.Parameters Iop.VerifierProgram Iop.EndToEnd
open Iop.Prover (Script)
open scoped ENNReal

@[expose] public section

variable {R : LinearSigmaIop Unit} {J μ : ℕ} {L ε τ : ℝ≥0∞}

/-- **A sound linear Σ-IOP is a sound polynomial IOP**: soundness from `Valid` to every claim
holding, after a commitment, with fewer than `J` claims of multiaffine weights wherever the
program returns. -/
theorem Sound.toReduction {Valid : Column μ → Prop}
    (hR : R.Sound (fun h ↦ commits h ≠ []) (fun _ q ↦ Valid q) (StackClaims μ) L ε τ)
    (hshape : ∀ cs, (R.prog ()).Returns cs → cs.length < J ∧ ∀ c ∈ cs, IsMultiaffine μ c.1) :
    R.toReduction.Sound J μ Valid ε L τ := by
  intro S hS hS1 hinv T hT
  have hQ : ∀ l cs, (R.prog ()).after l = some (.ret cs) →
      cs.length < J ∧ ∀ c ∈ cs, IsMultiaffine μ c.1 := fun _ _ h ↦ hshape _ (Returns.of_after h)
  rcases (Set.ncard_le_one_iff_eq hS).1 hS1 with rfl | ⟨q, rfl⟩
  · exact ⟨(EndToEnd.Sound.Spec.retInv (specOfTail hR.tail ()) _ hQ).mono (fun _ _ ↦ trivial)
      (fun _ _ h ↦ ⟨h.2.1, h.2.2, fun _ hq ↦ absurd hq (Set.notMem_empty _)⟩) le_rfl le_rfl hT⟩
  · refine ⟨(EndToEnd.Sound.Spec.retInv (hR.toSpec () q) _ hQ).mono
      (fun _ hp ↦ ⟨hp, hinv q (Set.mem_singleton q)⟩)
      (fun cs _ h ↦ ⟨h.2.1, h.2.2, fun q' hq' ↦ ?_⟩) le_rfl le_rfl hT⟩
    obtain ⟨_, _, _, _, hn⟩ := h.1
    rw [Set.mem_singleton_iff.1 hq']
    by_contra hc
    exact hn fun c hc' ↦ by_contra fun hh ↦ hc ⟨c, hc', hh⟩

/-- **A complete linear Σ-IOP is a complete polynomial IOP**: from the one stack `q₀`, fewer than
`J` claims of multilinear weights, all holding of it. -/
theorem Complete.toReduction {q₀ : Column μ} {P : Unit → Column μ → Script Unit}
    (h : R.Complete (fun _ q ↦ q = q₀)
      (fun cs q ↦ cs.length < J ∧ ∀ c ∈ cs, IsMultilinearFn μ c.1 ∧ StackClaim.Holds μ c q) P) :
    R.toReduction.Complete J μ q₀ (P () q₀) := fun chal hist ↦ h () q₀ rfl chal hist

end

end Iop.ClaimReduction

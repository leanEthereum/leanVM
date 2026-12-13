/-
  Iop.Interface.ClaimReduction.Refuting

  A linear Σ-IOP from no statement read on candidate sets of stacks: its soundness refutes, round
  by round, every stack of a set of at most one, none valid.
-/

module

public import Iop.Interface.ClaimReduction.Basic
public import Iop.RoundByRound.Returns
public import Mathlib.Data.Set.Card

/-!
# Linear Σ-IOPs on candidate sets

The compiler's proofs run a linear Σ-IOP from no statement (`LinearSigmaIop Unit`) on the candidates the root and its out-of-domain sample leave: a set of at most one stack, none valid. `ClaimReduction.Refuting` is that reading: for every such set `S`, a specification of the program after a commitment ending in an invalid state only with claims of the shape, some of them false of every stack of `S` (`Refutes`).

* `Sound.refuting`: soundness from a relation `Valid` on stacks to every claim holding (`StackClaims`), in the context of a history after a commitment, with the shape of every claim list the program may return, gives `Refuting`. At `S = {q}` the specification is the reduction's at `q`; at `S = ∅` nothing is refuted, the reduction is in an invalid state throughout and only its returns flip, covered by `ContinuationCovers` (`specOfContinuation`).

A generic reduction, sound in the context `True`, reaches `Sound.refuting` through `Sound.ctx`.
-/

namespace Iop

open Common.Parameters

@[expose] public section

/-- **Every stack of `S` violates one of the claims `cs`.** -/
def Refutes (μ : ℕ) (S : Set (Column μ)) (cs : List StackClaim) : Prop :=
  ∀ q ∈ S, ∃ c ∈ cs, ¬ StackClaim.Holds μ c q

/-- **The linear Σ-IOP refutes the candidates, round by round**, for the relation `Valid` on stacks
of `μ` variables: for every finite set `S` of at most one stack, none valid, and every
continuation error `T ≤ τ`, from any history after a commitment, every group of challenges leaves
the invalid state within `ε` after its grind, with entry error `L`, and where the program returns
in an invalid state its claims are fewer than `J`, with multiaffine weights, some of them false of
every stack of `S`. -/
def ClaimReduction.Refuting (R : LinearSigmaIop Unit) (J μ : ℕ) (Valid : Column μ → Prop)
    (ε L τ : ENNReal) : Prop :=
  ∀ S : Set (Column μ), S.Finite → S.ncard ≤ 1 → (∀ q ∈ S, ¬ Valid q) → ∀ T ≤ τ,
    Nonempty (Spec (R.prog ()) (fun h ↦ commits h ≠ [])
      (fun cs _ ↦ cs.length < J ∧ (∀ c ∈ cs, IsMultiaffine μ c.1) ∧ Refutes μ S cs) ε L T)

end

end Iop

namespace Iop.ClaimReduction

open Common.Parameters Iop.VerifierProgram
open scoped ENNReal

@[expose] public section

variable {R : LinearSigmaIop Unit} {J μ : ℕ} {L ε τ : ℝ≥0∞}

/-- **A sound linear Σ-IOP refutes the candidates**: soundness from `Valid` to every claim
holding, after a commitment, with fewer than `J` claims of multiaffine weights wherever the
program returns. -/
theorem Sound.refuting {Valid : Column μ → Prop}
    (hR : R.Sound (fun h ↦ commits h ≠ []) (fun _ q ↦ Valid q) (StackClaims μ) L ε τ)
    (hQ : ∀ l cs, (R.prog ()).after l = some (.ret cs) →
      cs.length < J ∧ ∀ c ∈ cs, IsMultiaffine μ c.1) :
    R.Refuting J μ Valid ε L τ := by
  intro S hS hS1 hinv T hT
  rcases (Set.ncard_le_one_iff_eq hS).1 hS1 with rfl | ⟨q, rfl⟩
  · exact ⟨(Iop.Spec.retInv (specOfContinuation hR.continuation ()) _ hQ).mono (fun _ _ ↦ trivial)
      (fun _ _ h ↦ ⟨h.2.1, h.2.2, fun _ hq ↦ absurd hq (Set.notMem_empty _)⟩) le_rfl le_rfl hT⟩
  · refine ⟨(Iop.Spec.retInv (hR.toSpec () q) _ hQ).mono
      (fun _ hp ↦ ⟨hp, hinv q (Set.mem_singleton q)⟩)
      (fun cs _ h ↦ ⟨h.2.1, h.2.2, fun q' hq' ↦ ?_⟩) le_rfl le_rfl hT⟩
    obtain ⟨_, _, _, _, hn⟩ := h.1
    rw [Set.mem_singleton_iff.1 hq']
    by_contra hc
    exact hn fun c hc' ↦ by_contra fun hh ↦ hc ⟨c, hc', hh⟩

end

end Iop.ClaimReduction

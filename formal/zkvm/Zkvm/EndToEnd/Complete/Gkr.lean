/-
  Zkvm.EndToEnd.Complete.Gkr

  The honest prover of the verifier program's batched GKR over three grand-product trees: the
  roots, then the generic walk's honest prover, against which `verifyGkrGrandProducts` returns the
  leaves' extensions at its point.
-/

module

public import Snark.Piop.GkrComplete
public import Zkvm.Verifier.Gkr
public import Zkvm.EndToEnd.Claims
public import Isa.Semantics.Lemmas
public import Pcs.Statement.Scheme
public import Zkvm.FiatShamir.RunWithHash

/-!
# Completeness of the batched GKR

The verifier is `verifyGkrGrandProducts` (`crates/verifier/src/bus.rs`). It reads one root shared
by the first two trees and the third tree's root, then walks the three trees: the generic walk
over three trees (`verifyGkrGrandProducts_walk`, `Zkvm/Verifier/Gkr.lean`). Its honest prover
(`hGkr`) sends the two roots, then runs the generic walk's honest prover (`Snark.Piop.hLayers`,
`Snark/Piop/GkrComplete.lean`) on the three leaf lists. Nothing here is specific to the bus: the
trees are any three lists of `2^D` leaves whose first two have the same product.

* `stepF_three`: the generic step's batched products at three trees, in `polyEval`'s order;
* `follows_verifyGkrGrandProducts`: the honest prover follows the verifier to the third tree's
  root, a point of `D` coordinates and the three leaf lists' extensions there. No `require` of the
  GKR fails on the honest prover.
-/

open Iop.EndToEnd Snark.EndToEnd.Complete

namespace LeanVM.Protocol.EndToEnd.Complete

open Iop.Prover (Script)
open LeanVM.Parameters LeanVM.Protocol.Compile Iop LeanVM.Protocol.Verifier
open Iop.Whir.Complete

@[expose] public section

/-- The generic step's batched products at three trees, in the Horner order of `polyEval`. -/
theorem stepF_three (C₀ C₁ C₂ : List E) (step : ℕ) (c : E) (x : List E) :
    Snark.Piop.stepF ![C₀, C₁, C₂] step c x =
      polyEval [(Snark.Piop.child C₀ step x).prod, (Snark.Piop.child C₁ step x).prod,
        (Snark.Piop.child C₂ step x).prod] c :=
  rfl

/-- **The honest prover of the batched GKR** over the leaves `L₀, L₁, L₂`: the shared root (the
first two trees' product), the third tree's root, then the walk from the roots. -/
noncomputable def hGkr (D : ℕ) (L₀ L₁ L₂ : List E) : Script (E × List E × List E) :=
  (Script.sendE L₀.prod).bind fun _ ↦ (Script.sendE L₂.prod).bind fun _ ↦
    (Snark.Piop.hLayers ![L₀, L₁, L₂] D ⟨[L₀.prod, L₀.prod, L₂.prod], []⟩).bind fun s ↦
      .ret (L₂.prod, s.point, s.values)

/-- **Perfect completeness of the batched GKR.** For three lists of `2^D` leaves whose first two
have the same product, the honest prover follows `verifyGkrGrandProducts D`: every `require`
holds, and the verifier returns the third tree's root, a point of `D` coordinates, and the three
leaf lists' extensions at it. -/
theorem follows_verifyGkrGrandProducts (D : ℕ) (L₀ L₁ L₂ : List E)
    (h₀ : L₀.length = 2 ^ D) (h₁ : L₁.length = 2 ^ D) (h₂ : L₂.length = 2 ^ D)
    (hshared : L₀.prod = L₁.prod) (cs : Commits) :
    Follows (fun cs' a b ↦ cs' = cs ∧ a = b ∧ b.1 = L₂.prod ∧ b.2.1.length = D ∧
        b.2.2 = [multilinearEval L₀ b.2.1, multilinearEval L₁ b.2.1, multilinearEval L₂ b.2.1])
      (hGkr D L₀ L₁ L₂) (verifyGkrGrandProducts D) cs := by
  rw [verifyGkrGrandProducts_walk]
  unfold hGkr
  simp only [VerifierProgram.bind_eq]
  refine Follows.bind (fun cs₁ _ a h ↦ ?_) _ _ _ (Follows.sendE_readE L₀.prod cs)
  obtain ⟨rfl, rfl⟩ := h
  refine Follows.bind (fun cs₂ _ b h ↦ ?_) _ _ _ (Follows.sendE_readE L₂.prod cs₁)
  obtain ⟨rfl, rfl⟩ := h
  have hL : ∀ t, (![L₀, L₁, L₂] t).length = 2 ^ D := fun t ↦ by
    fin_cases t
    exacts [h₀, h₁, h₂]
  have hI : Snark.Piop.GkrInv ![L₀, L₁, L₂] D D ⟨[L₀.prod, L₀.prod, L₂.prod], []⟩ := by
    refine ⟨le_rfl, by simp, ?_⟩
    show [L₀.prod, L₀.prod, L₂.prod] = [multilinearEval (Snark.Piop.up D L₀) [],
      multilinearEval (Snark.Piop.up D L₁) [], multilinearEval (Snark.Piop.up D L₂) []]
    rw [Snark.Piop.multilinearEval_up_root h₀, Snark.Piop.multilinearEval_up_root h₁,
      Snark.Piop.multilinearEval_up_root h₂, hshared]
  refine Follows.bind (fun cs₄ s s' h ↦ ?_) _ _ _
    (Snark.Piop.follows_gkrLayers hL D _ cs₂ hI)
  obtain ⟨rfl, rfl, ⟨_, hpl, hv⟩⟩ := h
  refine ⟨rfl, rfl, rfl, by simpa using hpl, ?_⟩
  rw [hv]
  rfl

end
end LeanVM.Protocol.EndToEnd.Complete

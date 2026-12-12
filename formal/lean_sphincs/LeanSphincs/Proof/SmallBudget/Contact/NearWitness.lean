module

public import LeanSphincs.Proof.CoverPotential.GenericWitness
public import LeanSphincs.Proof.CoverBound.PerIndex

@[expose] public section

/-! Near covering. A target is near covered at tree `κ` when the leaf it selects in every other tree is
disclosed by a disclosed view at its index (`NearSub`); and the mean of a finite sum. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.ForsPotential

variable [Params]

open leanSphincs.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner leanSphincs.Base.Domination

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable

def NearSub (target : View) (κ : FTree) (D : Multiset View) : Prop :=
  ∀ κ', κ' ≠ κ → TreeCovered target κ' D

theorem nearSub_mono {target : View} {κ : FTree} {small large : Multiset View} (hle : small ≤ large)
    (h : NearSub target κ small) : NearSub target κ large :=
  fun κ' hκ => treeCovered_mono hle (h κ' hκ)

theorem treeCovered_of_treeCov {R : List Coordinate} {d : Multiset View} (hD : DInv R d) (view : FullDigestView)
    (κ : FTree) (hcov : TreeCov (HiddenBridge.revealedSet R) view κ) : TreeCovered (localIdx view.1, view.2) κ d := by
  unfold TreeCov at hcov
  simp only [HiddenBridge.revealedSet, Finset.mem_filter, Finset.mem_univ, true_and] at hcov
  exact hD _ _ _ hcov

end leanSphincs.Security.ForsPotential

namespace leanSphincs.Security.H0

variable [Params]

open Concrete ForsPrice leanSphincs.Base.Domination H0Avg ForsPotential

theorem freshAvg_sum' {V β : Type} (U : Finset V) (s : Finset β) (g : β → V → ℝ≥0∞) :
    freshAvg U (fun u => ∑ b ∈ s, g b u) = ∑ b ∈ s, freshAvg U (g b) := by
  unfold freshAvg
  rw [Finset.sum_comm, Finset.mul_sum]

end leanSphincs.Security.H0

/-
  Rv64mcFaithful.ProofF.Whir.Closure1.P2

  **Closure 1's loop body** (`evaluate_basis`, B2, labels 47 to 147): `B2Goal` from `B2PRGoal`, by the variant of claim
  `k`'s weight. `Eq` and `Ring` run their arm (`B2.b2_eq_run`, `B2.b2_ring_run`) between the decode and the tail;
  `PlacedRing` is `B2PRGoal` (`b2_pr_proof`).

  ## Main results

  * `b2_of`: `B2Goal` from `B2PRGoal`
  * `b2_proof`: `B2Goal`
-/

import Rv64mcFaithful.ProofF.Whir.Closure1.P2e
import Rv64mcFaithful.ProofF.Whir.Closure1.P2r
import Rv64mcFaithful.ProofF.Whir.Closure1.P2p

namespace Rv64mc.ProofF.Whir.Closure1

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir Rv64mc.ProofF.Heap
open Rv64mc.GenF.Verifier.VerifyStackedOpening.Closure1 (Link tmpl)
open B2

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

/-- **B2 from its `PlacedRing` case**: claim `k`'s `Eq` or `Ring` weight by its arm, a `PlacedRing` one by `hPR`. -/
theorem b2_of (hPR : B2PRGoal env p i L n need) : B2Goal env p i L n need := by
  intro X Q ret top rest wp bW k ws hH kL kT r M h
  have hk : k < X.cs.length := h.2.2.2.1
  have kS : ∀ v r M, S53 X k wp ws bW v r M → AtV p i Q ret top rest 106 r M := fun _ _ _ hS => b2_tail hH kL kT hS
  rcases hc : X.cs[k].1 with pt | w | ⟨pl, w⟩
  · exact b2_dec hH hk (fun _ he _ _ h => b2_eq_run hH hk he kS h) (fun _ he => absurd (he.symm.trans hc) (by simp))
      (fun _ _ he => absurd (he.symm.trans hc) (by simp)) h
  · exact b2_dec hH hk (fun _ he => absurd (he.symm.trans hc) (by simp)) (fun _ he _ _ h => b2_ring_run hH hk he kS h)
      (fun _ _ he => absurd (he.symm.trans hc) (by simp)) h
  · exact hPR X Q ret top rest wp bW k ws pl w hH (by rw [List.getElem?_eq_getElem hk, Option.map_some, hc]) kL kT r M h

/-- info: 'Rv64mc.ProofF.Whir.Closure1.b2_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Whir.Closure1.b2_of

/-- **B2**, closure 1's loop body (labels 47 to 147). -/
theorem b2_proof : B2Goal env p i L n need := b2_of b2_pr_proof

/-- info: 'Rv64mc.ProofF.Whir.Closure1.b2_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Whir.Closure1.b2_proof

end Rv64mc.ProofF.Whir.Closure1

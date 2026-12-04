/-
  Rv64mcFaithful.ProofF.Whir.Closure1.P2p

  **Closure 1's loop body at a `PlacedRing` claim** (`evaluate_basis`, B2, labels 74 to 142): `B2PRGoal`, by
  `b2_pr_of` from the arm's three runs (`B2.b2_pr_run1`, `B2.b2_pr_run2`, `B2.b2_pr_run3`).

  ## Main results

  * `b2_pr_proof`: `B2PRGoal`
-/

import Rv64mcFaithful.ProofF.Whir.Closure1.P2pb

namespace Rv64mc.ProofF.Whir.Closure1

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir Rv64mc.ProofF.Heap
open Rv64mc.GenF.Verifier.VerifyStackedOpening.Closure1 (Link tmpl)

open B2

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

/-- **B2 at a `PlacedRing` claim**: `eq_above`, the prefix's evaluation, their product, then the tail (`b2_pr_of`). -/
theorem b2_pr_proof : B2PRGoal env p i L n need :=
  b2_pr_of fun _ _ _ _ _ _ _ _ _ hH hk _ _ hpw kS _ _ h =>
    b2_pr_run1 hH hk hpw (fun _ _ _ h1 => b2_pr_run2 hH hk hpw (fun _ _ _ h2 => b2_pr_run3 hH kS h2) h1) h

/-- info: 'Rv64mc.ProofF.Whir.Closure1.b2_pr_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Whir.Closure1.b2_pr_proof

end Rv64mc.ProofF.Whir.Closure1

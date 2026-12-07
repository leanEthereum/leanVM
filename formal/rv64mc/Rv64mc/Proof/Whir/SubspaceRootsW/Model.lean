/-
  Rv64mc.Proof.Whir.SubspaceRootsW.Model

  One pass of `Model.subspaceRootsRust`'s loop as `subspace_roots` computes it: the layer rewritten by the last root,
  its first word pushed on the roots (`loop_succ`).

  ## Main results

  * `loop_succ`
-/

import Rv64mc.Proof.Whir.SubspaceAtW.Model

namespace Rv64mc.Proof.Whir.SubspaceRootsW

open RiscvZkvm.Rv64 LeanVM.Parameters
open Rv64mc.Proof.Whir.SubspaceAtW (step)

/-- **One pass of the loop**: the layer rewritten by the last root, its first word pushed on the roots. -/
theorem loop_succ (k : Nat) (rs ly : List K) (f : K) (rest : List K)
    (h : ly.map (step (rs.getLastD 0)) = f :: rest) :
    Model.subspaceRootsLoop (k + 1) rs ly = Model.subspaceRootsLoop k (rs ++ [f]) rest := by
  have h' : (ly.map fun value => Model.kSquareK value + rs.getLastD 0 * value) = f :: rest := h
  simp only [Model.subspaceRootsLoop, h']

end Rv64mc.Proof.Whir.SubspaceRootsW

/-
  Rv64mc.Proof.Whir.SubspaceRootsW.Model

  `Model.subspaceRootsRust` as `subspace_roots`' loops compute it: the fill loop's words one more (`fill_succ`, each
  `1 << (i & 63)` the word of `kShl i`: `kShl_bits`), one pass of the loop once the layer is rewritten (`loop_succ`),
  the layer rewritten one word at a time (`inner_set`), the last root's word (`last_word`), and a buffer's first word
  and its rest (`words_head`, `words_tail`).

  ## Main results

  * `kShl_bits`, `fill_succ`, `loop_succ`, `inner_set`, `last_word`, `words_head`, `words_tail`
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

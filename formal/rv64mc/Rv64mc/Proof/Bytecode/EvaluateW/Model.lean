/-
  Rv64mc.Proof.Bytecode.EvaluateW.Model

  The length of `Model.eqKernelRust` (`length_eqKernelRust`), from `Multilinear.EqKernelW`'s.

  ## Main results

  * `length_eqKernelRust`
-/

import Rv64mc.Proof.Multilinear.EqKernelW.Vals
import Rv64mc.Model.Extra.Transcript
import Rv64mc.Spec.Runtime.Mem
import Rv64mc.Proof.Runtime.Alloc
import Rv64mc.Model.Extra.Field
import Rv64mc.Tactic.SymT
import Rv64mc.Proof.Field.Reverse
import Rv64mc.Proof.Field.ClmulLow
import Rv64mc.Spec.Field.KInv
import Rv64mc.Proof.Runtime.SavedT
import Lprog.Contract
import Rv64mc.Spec.Field.EMul
import Rv64mc.Spec.Walk.Repr

namespace Rv64mc.Proof.Bytecode.EvaluateW

open LeanVM.Parameters

theorem length_eqKernelRust (pt : List E) : (Model.eqKernelRust pt).length = 2 ^ (pt.length % 64) := by
  rw [← Multilinear.EqKernelW.outAt_length, Multilinear.EqKernelW.length_outAt]

end Rv64mc.Proof.Bytecode.EvaluateW

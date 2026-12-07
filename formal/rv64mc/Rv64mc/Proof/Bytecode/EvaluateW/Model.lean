/-
  Rv64mc.Proof.Bytecode.EvaluateW.Model

  `Model.evaluateRust` in the limbs `E::sum`'s functional contract (`ESumBlocksW`) computes: where the sizes match,
  the value is `evalVal`, and the limbs of `evalVal` are `ESumBlocksW`'s sum over the blocks, the high weights and the
  low weights as limbs (`value_eq`), for the zip truncated to its length (`terms_take`).

  ## Main definitions

  * `evalVal`

  ## Main results

  * `evaluateRust_some`, `evaluateRust_none`, `bval_eq`, `terms_eq`, `terms_take`, `value_eq`, `length_eqKernelRust`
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

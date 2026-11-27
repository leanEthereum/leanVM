/-
  Rv64mc.Table.BytecodeT7e

  `bytecode.rs`'s total contracts at the image (`liftProg Gen.fns`), new in wave 7 (track T5), each at its index with
  the generated link, the stack `Gen.Needs` gives, and its callees' total theorems (`RuntimeT`); a class-A function
  also takes its partial `Table` instance (`Table.Bytecode`), whose panic hypothesis `Table.Runtime` discharges.

  ## Main results

  * `isValidEncoding`
-/

import Rv64mc.Table.RuntimeT
import Rv64mc.Table.Runtime
import Rv64mc.Table.Bytecode
import Rv64mc.Proof.Bytecode.IsValidEncodingT

namespace Rv64mc.Table.BytecodeT7e

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Bytecode

variable (env : Env)

/-- **`is_valid_encoding_of_a_leanisa_program` at the image** (function 216). -/
theorem isValidEncoding :
    IsValidEncodingT.specT env (liftProg fns) Idx.Verifier.Bytecode.IsValidEncodingOfALeanisaProgram
      Needs.Verifier.Bytecode.IsValidEncodingOfALeanisaProgram :=
  IsValidEncodingT.total env _ _ _ Verifier.Bytecode.IsValidEncodingOfALeanisaProgram.tmpl_eq
    Verifier.Bytecode.IsValidEncodingOfALeanisaProgram.wf (needP := Needs.Core.Panicking.PanicBoundsCheck)
    (by decide) (Table.RuntimeT.panicBoundsCheck env)
    (Table.Bytecode.isValidEncoding env (Table.Runtime.panicBoundsCheck env))

end Rv64mc.Table.BytecodeT7e

/-- info: 'Rv64mc.Table.BytecodeT7e.isValidEncoding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BytecodeT7e.isValidEncoding

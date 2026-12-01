/-
  Rv64mc.Table.BytecodeT7e

  `bytecode.rs`'s total contracts at the image (`liftProg Gen.fns`), new in wave 7 (track T5), each at its index with
  the generated link, the stack `Gen.Needs` gives, and its callees' total theorems (`RuntimeT`); a class-A function
  also takes its partial `Table` instance (`Table.Bytecode`), whose panic hypothesis `Table.Runtime` discharges. Left as
  hypotheses, environment facts: `alloc`'s two (`RuntimeT.alloc`), where a callee allocates.

  ## Main results

  * `isValidEncoding`, `groupByWord`
-/

import Rv64mc.Table.RuntimeT
import Rv64mc.Table.Runtime
import Rv64mc.Table.Bytecode
import Rv64mc.Table.AllocT
import Rv64mc.Table.BytecodeT
import Rv64mc.Proof.Bytecode.IsValidEncodingT
import Rv64mc.Proof.Bytecode.GroupByWordT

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

/-- **`group_by_word` at the image** (function 218). -/
theorem groupByWord (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    GroupByWordT.SpecT env (liftProg fns) Idx.Verifier.Bytecode.GroupByWord Needs.Verifier.Bytecode.GroupByWord :=
  GroupByWordT.total env _ _ Verifier.Bytecode.GroupByWord.link Verifier.Bytecode.GroupByWord.tmpl_eq
    Verifier.Bytecode.GroupByWord.wf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (Table.RuntimeT.alloc env hnext hend) (Table.AllocT.doReserve env hnext hend)
    (Table.BytecodeT.countingSortPairs env hnext hend) (Table.AllocT.growOneU16 env hnext hend)
    (Table.AllocT.growOneKVecU16 env hnext hend) (Table.RuntimeT.panicNounwindFmt env) (Table.RuntimeT.handleError env)

end Rv64mc.Table.BytecodeT7e

/-- info: 'Rv64mc.Table.BytecodeT7e.isValidEncoding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BytecodeT7e.isValidEncoding

/-- info: 'Rv64mc.Table.BytecodeT7e.groupByWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BytecodeT7e.groupByWord

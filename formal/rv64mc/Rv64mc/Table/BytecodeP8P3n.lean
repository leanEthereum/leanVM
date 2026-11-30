/-
  Rv64mc.Table.BytecodeP8P3n

  Wave 8, track P3n's functional contracts of the bytecode's functions at the image (`liftProg Gen.fns`): the two
  `counting_sort`s (functions 220 and 219) return the model's counting sort, total (`countingSortPairsF`,
  `countingSortUsizeF`) and windowed (`countingSortPairsW`, `countingSortUsizeW`), over the total theorems of
  `alloc`, `memset`, `try_allocate_in` (its zeroing contract) and `memcpy`, so over `env`'s facts only.

  ## Main results

  * `countingSortPairsF`, `countingSortPairsW`, `countingSortUsizeF`, `countingSortUsizeW`
-/

import Rv64mc.Table.RuntimeT
import Rv64mc.Table.VecT
import Rv64mc.Table.CopyUseT
import Rv64mc.Proof.Bytecode.CountingSortPairsW
import Rv64mc.Proof.Bytecode.CountingSortUsizeW
import Rv64mc.Gen.Link.Verifier.Bytecode

namespace Rv64mc.Table.BytecodeP8P3n

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Bytecode

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- **`counting_sort::<(u64, u16), group_by_word::{closure#2}>` at the image, functional and total** (function
    220). -/
theorem countingSortPairsF :
    CountingSortPairsW.FnT env (liftProg fns) Idx.Verifier.Bytecode.CountingSortTU64U16EGroupByWordClosure2
      Needs.Verifier.Bytecode.CountingSortTU64U16EGroupByWordClosure2 :=
  CountingSortPairsW.total env _ _ Verifier.Bytecode.CountingSortTU64U16EGroupByWordClosure2.link
    Verifier.Bytecode.CountingSortTU64U16EGroupByWordClosure2.tmpl_eq
    Verifier.Bytecode.CountingSortTU64U16EGroupByWordClosure2.wf (by decide) (by decide) (by decide) (by decide)
    (by decide) (Table.RuntimeT.alloc env hnext hend) (Table.VecT.memset env) (Table.CopyUseT.memcpy env)
    (Table.RuntimeT.panicBoundsCheck env) (Table.RuntimeT.handleError env)

/-- **The same, windowed and partial.** -/
theorem countingSortPairsW :
    CountingSortPairsW.specW env (liftProg fns) Idx.Verifier.Bytecode.CountingSortTU64U16EGroupByWordClosure2
      Needs.Verifier.Bytecode.CountingSortTU64U16EGroupByWordClosure2 :=
  CountingSortPairsW.ofT (countingSortPairsF env hnext hend)

/-- **`counting_sort::<usize, block_members::{closure#0}>` at the image, functional and total** (function 219). -/
theorem countingSortUsizeF :
    CountingSortUsizeW.FnT env (liftProg fns) Idx.Verifier.Bytecode.CountingSortUsizeBlockMembersClosure0
      Needs.Verifier.Bytecode.CountingSortUsizeBlockMembersClosure0 :=
  CountingSortUsizeW.total env _ _ Verifier.Bytecode.CountingSortUsizeBlockMembersClosure0.link
    Verifier.Bytecode.CountingSortUsizeBlockMembersClosure0.tmpl_eq
    Verifier.Bytecode.CountingSortUsizeBlockMembersClosure0.wf (by decide) (by decide) (by decide) (by decide)
    (by decide) (Table.VecT.tryAllocateIn env hnext hend) (Table.RuntimeT.alloc env hnext hend)
    (Table.CopyUseT.memcpy env) (Table.RuntimeT.panicBoundsCheck env) (Table.RuntimeT.handleError env)

/-- **The same, windowed and partial.** -/
theorem countingSortUsizeW :
    CountingSortUsizeW.specW env (liftProg fns) Idx.Verifier.Bytecode.CountingSortUsizeBlockMembersClosure0
      Needs.Verifier.Bytecode.CountingSortUsizeBlockMembersClosure0 :=
  CountingSortUsizeW.ofT (countingSortUsizeF env hnext hend)

end Rv64mc.Table.BytecodeP8P3n

/-- info: 'Rv64mc.Table.BytecodeP8P3n.countingSortPairsF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BytecodeP8P3n.countingSortPairsF

/-- info: 'Rv64mc.Table.BytecodeP8P3n.countingSortPairsW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BytecodeP8P3n.countingSortPairsW

/-- info: 'Rv64mc.Table.BytecodeP8P3n.countingSortUsizeF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BytecodeP8P3n.countingSortUsizeF

/-- info: 'Rv64mc.Table.BytecodeP8P3n.countingSortUsizeW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BytecodeP8P3n.countingSortUsizeW

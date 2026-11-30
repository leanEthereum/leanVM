/-
  Rv64mc.Table.BytecodeP8P3n

  Wave 8, track P3n's functional contracts of the bytecode's functions at the image (`liftProg Gen.fns`): the pairs'
  `counting_sort` (function 220) returns the model's counting sort, total (`countingSortPairsF`) and windowed
  (`countingSortPairsW`), over `alloc`'s, `memset`'s and `memcpy`'s total theorems, so over `env`'s facts only.

  ## Main results

  * `countingSortPairsF`, `countingSortPairsW`
-/

import Rv64mc.Table.RuntimeT
import Rv64mc.Table.VecT
import Rv64mc.Table.CopyUseT
import Rv64mc.Proof.Bytecode.CountingSortPairsW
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

end Rv64mc.Table.BytecodeP8P3n

/-- info: 'Rv64mc.Table.BytecodeP8P3n.countingSortPairsF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BytecodeP8P3n.countingSortPairsF

/-- info: 'Rv64mc.Table.BytecodeP8P3n.countingSortPairsW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BytecodeP8P3n.countingSortPairsW

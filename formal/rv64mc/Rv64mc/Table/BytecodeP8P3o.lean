/-
  Rv64mc.Table.BytecodeP8P3o

  Wave 8, track P3o's functional contracts of the bytecode's functions at the image (`liftProg Gen.fns`):
  `group_by_word` (function 218) returns the model's groups, total (`groupByWordF`) and windowed (`groupByWordW`),
  over the total theorems of `alloc`, `do_reserve_and_handle`, the two `grow_one`s and the pairs' functional
  `counting_sort` (`BytecodeP8P3n.countingSortPairsF`), so over `env`'s facts only.

  ## Main results

  * `groupByWordF`, `groupByWordW`
-/

import Rv64mc.Table.BytecodeT7e
import Rv64mc.Table.BytecodeP8P3n
import Rv64mc.Proof.Bytecode.GroupByWordW.Total

namespace Rv64mc.Table.BytecodeP8P3o

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Bytecode

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- **`group_by_word` at the image, functional and total** (function 218). -/
theorem groupByWordF :
    GroupByWordW.FnT env (liftProg fns) Idx.Verifier.Bytecode.GroupByWord Needs.Verifier.Bytecode.GroupByWord :=
  GroupByWordW.total env _ _ Verifier.Bytecode.GroupByWord.link Verifier.Bytecode.GroupByWord.tmpl_eq
    Verifier.Bytecode.GroupByWord.wf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (Table.RuntimeT.alloc env hnext hend) (Table.AllocT.doReserve env hnext hend)
    (BytecodeP8P3n.countingSortPairsF env hnext hend) (Table.AllocT.growOneU16 env hnext hend)
    (Table.AllocT.growOneKVecU16 env hnext hend) (Table.RuntimeT.panicNounwindFmt env) (Table.RuntimeT.handleError env)

/-- **The same, windowed and partial.** -/
theorem groupByWordW :
    GroupByWordW.specW env (liftProg fns) Idx.Verifier.Bytecode.GroupByWord Needs.Verifier.Bytecode.GroupByWord :=
  GroupByWordW.ofT (groupByWordF env hnext hend)

end Rv64mc.Table.BytecodeP8P3o

/-- info: 'Rv64mc.Table.BytecodeP8P3o.groupByWordF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BytecodeP8P3o.groupByWordF

/-- info: 'Rv64mc.Table.BytecodeP8P3o.groupByWordW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BytecodeP8P3o.groupByWordW

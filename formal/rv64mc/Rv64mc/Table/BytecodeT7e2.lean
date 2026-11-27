/-
  Rv64mc.Table.BytecodeT7e2

  `bytecode.rs`'s total contracts at the image (`liftProg Gen.fns`), wave 7, track T5, batch 2: each at its index with
  the generated link, the stack `Gen.Needs` gives, and its callees' total theorems. Left as hypotheses, environment
  facts: `alloc`'s two (`RuntimeT.alloc`), where a callee allocates.

  ## Main results

  * `blockMembers`
-/

import Rv64mc.Table.BytecodeT7e
import Rv64mc.Proof.Bytecode.BlockMembersT

namespace Rv64mc.Table.BytecodeT7e2

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Bytecode

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- **`block_members` at the image** (function 217). -/
theorem blockMembers :
    BlockMembersT.SpecT env (liftProg fns) Idx.Verifier.Bytecode.BlockMembers Needs.Verifier.Bytecode.BlockMembers :=
  BlockMembersT.total env _ _ Verifier.Bytecode.BlockMembers.link Verifier.Bytecode.BlockMembers.tmpl_eq
    Verifier.Bytecode.BlockMembers.wf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (BytecodeT7e.groupByWord env hnext hend) (Table.RuntimeT.alloc env hnext hend)
    (Table.AllocT.reserveUsize env hnext hend) (Table.BytecodeT.countingSortUsize env hnext hend)
    (Table.RuntimeT.panicBoundsCheck env) (Table.RuntimeT.handleError env)

end Rv64mc.Table.BytecodeT7e2

/-- info: 'Rv64mc.Table.BytecodeT7e2.blockMembers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BytecodeT7e2.blockMembers

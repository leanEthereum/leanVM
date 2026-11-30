/-
  Rv64mc.Table.BytecodeP8P3o2

  Wave 8, track P3o: `Bytecode::new` (function 215) at the image (`liftProg Gen.fns`) returns `Model.newRust ws`,
  total (`bytecodeNewF`) and windowed (`bytecodeNewW`), over `block_members`' functional contract with the empty
  result's pointer (`BytecodeP8P3o.blockMembersFE`),
  `keccak_hash`'s total and partial contracts (`HashT.keccakHashT`, `HashP8P2c.keccakHashS`) and the total theorems
  `BytecodeT7e2.bytecodeNew` uses. Left as hypotheses, environment facts: `alloc`'s two and `keccak_f`'s tables.

  ## Main results

  * `bytecodeNewF`, `bytecodeNewW`
-/

import Rv64mc.Table.BytecodeP8P3o
import Rv64mc.Table.BytecodeT7e2
import Rv64mc.Table.HashP8P2c
import Rv64mc.Proof.Bytecode.BytecodeNewW
import Rv64mc.Proof.Bytecode.BytecodeNewW.Empty

namespace Rv64mc.Table.BytecodeP8P3o2

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Bytecode

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- **`Bytecode::new` at the image, functional and total** (function 215), over `keccak_f`'s tables. -/
theorem bytecodeNewF (hd : Table.HashT.KeccakTables env) :
    BytecodeNewW.FnT env (liftProg fns) Idx.Verifier.Bytecode.Bytecode.New Needs.Verifier.Bytecode.Bytecode.New :=
  BytecodeNewW.total env _ _ Verifier.Bytecode.Bytecode.New.link Verifier.Bytecode.Bytecode.New.tmpl_eq
    Verifier.Bytecode.Bytecode.New.wf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (BytecodeT7e.isValidEncoding env) (Table.RuntimeT.handleError env)
    (Table.RuntimeT.alloc env hnext hend) (Table.AllocT.reserveU8 env hnext hend) (Table.CopyUseT.memcpy env)
    (Table.HashT.keccakHashT env hd) (HashP8P2c.keccakHashS env hd hnext)
    (BytecodeNewW.bmT_ofE (BytecodeP8P3o.blockMembersFE env hnext hend))

/-- **The same, windowed and partial.** -/
theorem bytecodeNewW (hd : Table.HashT.KeccakTables env) :
    BytecodeNewW.specW env (liftProg fns) Idx.Verifier.Bytecode.Bytecode.New Needs.Verifier.Bytecode.Bytecode.New :=
  BytecodeNewW.ofT (bytecodeNewF env hnext hend hd)

end Rv64mc.Table.BytecodeP8P3o2

/-- info: 'Rv64mc.Table.BytecodeP8P3o2.bytecodeNewF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BytecodeP8P3o2.bytecodeNewF

/-- info: 'Rv64mc.Table.BytecodeP8P3o2.bytecodeNewW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BytecodeP8P3o2.bytecodeNewW

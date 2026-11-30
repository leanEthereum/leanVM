/-
  Rv64mc.Proof.Bytecode.BytecodeNewW.Empty

  `BmT`, the contract of `block_members` that `Bytecode::new`'s functional proof takes, from the one its proof gives,
  `BlockMembersW.FnTE` (`PostF` and the empty result's pointer at most `NEXT`): the two are the same statement.

  ## Main results

  * `bmT_ofE`
-/

import Rv64mc.Proof.Bytecode.BytecodeNewW.Base
import Rv64mc.Proof.Bytecode.BlockMembersW.Empty

namespace Rv64mc.Proof.Bytecode.BytecodeNewW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

theorem bmT_ofE {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : BlockMembersW.FnTE env p i need) :
    BmT env p i need :=
  h

end Rv64mc.Proof.Bytecode.BytecodeNewW

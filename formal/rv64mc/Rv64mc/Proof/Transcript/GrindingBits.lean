/-
  Rv64mc.Proof.Transcript.GrindingBits

  An unsigned comparison as the code computes it: `1` when below, else `0` (`ult_eval`).
-/

import Rv64mc.Model.Extra.GrindingBits
import Rv64mc.Tactic.Sym

namespace Rv64mc.Proof.Transcript.GrindingBits

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

theorem ult_eval (a b : Word) : BinOp.ult.eval a b = if a.toNat < b.toNat then 1#64 else 0#64 := by
  simp [BinOp.eval, BitVec.ult]

end Rv64mc.Proof.Transcript.GrindingBits

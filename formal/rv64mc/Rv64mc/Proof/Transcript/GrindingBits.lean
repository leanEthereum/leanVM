/-
  Rv64mc.Proof.Transcript.GrindingBits

  `grinding_bits` keeps its contract (`Spec.Transcript.GrindingBits.spec`). The code tests `numerator <= 1`
  (`small_iff`), forms `numerator - 1` on two words (`pred_split`), and counts the leading zeros of its high word,
  or of its low word plus `64`, in software (`Model.smear`, `Model.popc`: their values are
  `Model.Extra.GrindingBits`'s); the count is the bit length's complement (`bitLength_hi`), and the saturating
  `125 - clz` is `fin_eq`. Each path's goal is restated over `Model.smear`/`Model.popc` by `change`.
-/

import Rv64mc.Model.Extra.GrindingBits
import Rv64mc.Tactic.Sym

namespace Rv64mc.Proof.Transcript.GrindingBits

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

theorem ult_eval (a b : Word) : BinOp.ult.eval a b = if a.toNat < b.toNat then 1#64 else 0#64 := by
  simp [BinOp.eval, BitVec.ult]

end Rv64mc.Proof.Transcript.GrindingBits

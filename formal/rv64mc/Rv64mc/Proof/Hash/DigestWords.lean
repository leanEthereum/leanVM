/-
  Rv64mc.Proof.Hash.DigestWords

  `Digest::words` keeps its contract (`Spec.Hash.DigestWords.spec`), over any program holding its template, from
  `memcpy`'s: a tail call copying the 32 bytes into the aligned slot, whose doublewords are then the bytes packed
  little-endian (`getMem_of_bytes`), `Model.fromLeBytes`'s.
-/

import Rv64mc.Spec.Runtime.Mem
import Rv64mc.Core.ReprBytes
import Rv64mc.Model.Merkle
import Rv64mc.Tactic.Sym

namespace Rv64mc.Proof.Hash.DigestWords

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime

/-- `u64::from_le_bytes` is riscv-zkvm's little-endian packing. -/
theorem fromLeBytes_eq_packBytes {l : List (BitVec 8)} (h : l.length = 8) : Model.fromLeBytes l = packBytes l := by
  have e : Model.toLeBytes (packBytes l) = l := by
    apply List.ext_getElem (by simp [Model.toLeBytes, h])
    intro k hk1 hk2
    have hk : k < 8 := by simpa [Model.toLeBytes] using hk1
    have := extractByte_packBytes l k hk hk2
    simp only [extractByte, BitVec.truncate_eq_setWidth] at this
    simp [Model.toLeBytes, ← this, Nat.mul_comm]
  conv_lhs => rw [← e]
  rw [Model.fromLeBytes_toLeBytes]

end Rv64mc.Proof.Hash.DigestWords

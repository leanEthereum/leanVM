/-
  Rv64mc.Proof.Runtime.GrownWords

  At aligned addresses eight bytes are one doubleword (`getMem_eq_of_getByte`), so a grown buffer whose bytes are
  the old buffer's keeps its doublewords.

  ## Main results

  * `getMem_eq_of_getByte`
-/

import Rv64mc.Core.ReprBytes

namespace Rv64mc.Proof.Runtime.GrownWords

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

/-- **The doublewords at two aligned addresses are equal when their eight bytes are.** -/
theorem getMem_eq_of_getByte {m m' : MachineState} {a b : Word} (ha : a.toNat % 8 = 0) (hb : b.toNat % 8 = 0)
    (h : ∀ k, k < 8 → m'.getByte (a + BitVec.ofNat 64 k) = m.getByte (b + BitVec.ofNat 64 k)) :
    m'.getMem a = m.getMem b :=
  eq_of_forall_extractByte fun k hk => by rw [← getByte_aligned ha hk, ← getByte_aligned hb hk, h k hk]

end Rv64mc.Proof.Runtime.GrownWords

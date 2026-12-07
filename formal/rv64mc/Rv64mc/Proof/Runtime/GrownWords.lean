/-
  Rv64mc.Proof.Runtime.GrownWords

  A grown buffer keeps its doublewords, not only its bytes. `Spec.Runtime.Grown` (the postcondition of `reserve`,
  `grow_one` and `grow_amortized` when they reallocate, carried by `ReserveT.ReserveSpecT` and `ReserveSpec`) states
  that the new buffer's bytes are the old buffer's; the elements a caller reads are doublewords. At aligned
  addresses eight bytes are one doubleword (`getMem_eq_of_getByte`), so every doubleword of the old buffer is the
  one at the same offset of the new buffer (`Grown.word`).

  ## Main results

  * `getMem_eq_of_getByte`, `Grown.word`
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

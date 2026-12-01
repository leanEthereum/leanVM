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
import Rv64mc.Spec.Runtime.RawVec

namespace Rv64mc.Proof.Runtime.GrownWords

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime

/-- **The doublewords at two aligned addresses are equal when their eight bytes are.** -/
theorem getMem_eq_of_getByte {m m' : MachineState} {a b : Word} (ha : a.toNat % 8 = 0) (hb : b.toNat % 8 = 0)
    (h : ∀ k, k < 8 → m'.getByte (a + BitVec.ofNat 64 k) = m.getByte (b + BitVec.ofNat 64 k)) :
    m'.getMem a = m.getMem b :=
  eq_of_forall_extractByte fun k hk => by rw [← getByte_aligned ha hk, ← getByte_aligned hb hk, h k hk]

/-- **A grown buffer keeps its doublewords**: the one at offset `o` of the old buffer, a multiple of 8 within the old
    capacity, is the one at offset `o` of the new buffer, both buffers 8-byte aligned. -/
theorem Grown.word {env : Env} {m m' : MachineState} {a : Word} {need size o : Nat}
    (h : Grown env m m' a need size) (hq : (m.getMem (rvPtrAt a)).toNat % 8 = 0)
    (hq' : (m'.getMem (rvPtrAt a)).toNat % 8 = 0) (ho : o % 8 = 0) (hoc : o + 8 ≤ (m.getMem (rvCapAt a)).toNat * size)
    (hb : (m.getMem (rvPtrAt a)).toNat + (m.getMem (rvCapAt a)).toNat * size < 2 ^ 64)
    (hb' : (m'.getMem (rvPtrAt a)).toNat + (m.getMem (rvCapAt a)).toNat * size < 2 ^ 64) :
    m'.getMem (m'.getMem (rvPtrAt a) + BitVec.ofNat 64 o) = m.getMem (m.getMem (rvPtrAt a) + BitVec.ofNat 64 o) := by
  have e : ∀ q : Word, q.toNat + (m.getMem (rvCapAt a)).toNat * size < 2 ^ 64 → ∀ k, k < 8 →
      q + BitVec.ofNat 64 o + BitVec.ofNat 64 k = q + BitVec.ofNat 64 (o + k) := fun q hq k hk => by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_lt (by rw [toNat_add_lt (by omega)]; omega), toNat_add_lt (by omega), toNat_add_lt (by omega)]
    omega
  refine getMem_eq_of_getByte ?_ ?_ fun k hk => ?_
  · rw [toNat_add_lt (by omega)]; omega
  · rw [toNat_add_lt (by omega)]; omega
  · rw [e _ hb' k hk, e _ hb k hk]
    exact h.2.2 (o + k) (by omega)

end Rv64mc.Proof.Runtime.GrownWords

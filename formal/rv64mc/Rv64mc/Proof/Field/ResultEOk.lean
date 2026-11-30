/-
  Rv64mc.Proof.Field.ResultEOk

  `Ok` of an `E` stored into a `Result<E, VerifierError>` slot as the code does it (the tag `0`, then the two limbs)
  is `Spec.Transcript.ResultEAt` of `some`.

  ## Main results

  * `res_ok`
-/

import Rv64mc.Spec.Transcript.Repr
import Rv64mc.Tactic.Heap

namespace Rv64mc.Proof.Field

open RiscvZkvm.Rv64 LeanVM.Parameters
open Rv64mc.Spec.Transcript (ResultEAt)

/-- **`Ok` of `v` at the slot `a`**: the tag `0`, then `v`'s limbs. -/
theorem res_ok {m : MachineState} {a x y : Word} {v : E} (ha : a.toNat + 24 < 2 ^ 64) (hv : Model.limbs v = (x, y)) :
    ResultEAt (((m.setMem a 0#64).setMem (a + 8#64) x).setMem (a + 16#64) y) a (some v) := by
  have e8 : (a + 8#64).toNat = a.toNat + 8 := toNat_add_ofNat (k := 8) (by omega)
  have e16 : (a + 16#64).toNat = a.toNat + 16 := toNat_add_ofNat (k := 16) (by omega)
  have n8 : a ≠ a + 8#64 := Tactic.ne_of_toNat (by omega)
  have n16 : a ≠ a + 16#64 := Tactic.ne_of_toNat (by omega)
  have n816 : a + 8#64 ≠ a + 16#64 := Tactic.ne_of_toNat (by omega)
  have a0 : a + BitVec.ofNat 64 Layouts.ResultE.tagOffset = a := BitVec.add_zero a
  have a8 : a + BitVec.ofNat 64 Layouts.ResultE.Ok.f0 + BitVec.ofNat 64 Layouts.E.c0 = a + 8#64 :=
    BitVec.add_zero _
  have a16 : a + BitVec.ofNat 64 Layouts.ResultE.Ok.f0 + BitVec.ofNat 64 Layouts.E.c1 = a + 16#64 := by
    rw [BitVec.add_assoc]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [a0, MachineState.getMem_setMem_ne n16, MachineState.getMem_setMem_ne n8, MachineState.getMem_setMem_eq]
  · rw [a8, MachineState.getMem_setMem_ne n816, MachineState.getMem_setMem_eq, hv]
  · rw [a16, MachineState.getMem_setMem_eq, hv]

end Rv64mc.Proof.Field

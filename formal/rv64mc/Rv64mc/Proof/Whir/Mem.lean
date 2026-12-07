/-
  Rv64mc.Proof.Whir.Mem

  A prefix of an `E` slice (`EListAt.take`).
-/

import Rv64mc.Core.Repr
import Rv64mc.Tactic.Frame

namespace Rv64mc.Proof.Whir

open RiscvZkvm.Rv64

/-- A prefix of an `E` slice. -/
theorem EListAt.take {m : MachineState} {a : Word} {es : List (Word × Word)} (h : EListAt m a es) (k : Nat) :
    EListAt m a (es.take k) :=
  ⟨by have := h.1; simp only [List.length_take]; have : min k es.length ≤ es.length := Nat.min_le_right _ _;
      simp only [Gen.Layouts.E.byteSize] at *; omega,
    fun j hj => by
      simp only [List.length_take] at hj
      simpa using h.2 j (by omega)⟩

end Rv64mc.Proof.Whir

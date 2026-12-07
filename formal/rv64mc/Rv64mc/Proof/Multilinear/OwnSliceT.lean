/-
  Rv64mc.Proof.Multilinear.OwnSliceT

  The last elements of a slice of `E`s in memory, from the `k`th (`EListAt.drop`).

  ## Main results

  * `EListAt.drop`
-/

import Rv64mc.Spec.Field.EMul
import Rv64mc.Model.Multilinear
import Rv64mc.Proof.Field.Reverse
import Rv64mc.Proof.Field.ClmulLow
import Rv64mc.Tactic.SymT
import Rv64mc.Spec.Runtime.Mem
import Rv64mc.Proof.Runtime.Alloc

namespace Rv64mc.Proof.Multilinear.OwnSliceT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters

/-- The last elements of a slice, from the `k`th. -/
theorem EListAt.drop {m : MachineState} {a : Word} {es : List (Word × Word)} (h : EListAt m a es) (k : Nat) :
    EListAt m (a + BitVec.ofNat 64 (16 * k)) (es.drop k) := by
  by_cases hk : es.length ≤ k
  · rw [List.drop_eq_nil_of_le hk]
    exact ⟨by have := h.1; simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]; exact BitVec.isLt _, nofun⟩
  have h1 := h.1
  simp only [Gen.Layouts.E.byteSize] at h1
  have ha : (a + BitVec.ofNat 64 (16 * k)).toNat = a.toNat + 16 * k := toNat_add_ofNat (by omega)
  refine ⟨by simp only [Gen.Layouts.E.byteSize, List.length_drop]; rw [ha]; omega, fun j hj => ?_⟩
  simp only [List.length_drop] at hj
  have e := h.2 (k + j) (by omega)
  rw [List.getElem_drop]
  have : a + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 (Gen.Layouts.E.byteSize * j) =
      a + BitVec.ofNat 64 (Gen.Layouts.E.byteSize * (k + j)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; simp only [Gen.Layouts.E.byteSize]; omega
  rw [this]; exact e

end Rv64mc.Proof.Multilinear.OwnSliceT

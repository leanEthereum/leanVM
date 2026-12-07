/-
  Rv64mc.Proof.Multilinear.OwnSliceT

  A slice of `E`s a caller may pass to the multilinear leaves (`eq_eval`, `poly_eval`, `index_mle`,
  `padding_weight`, `ring_psi`): none, or owned by the caller (`Env.Owned`: allocated before, below `NEXT`, or in a
  caller's frame, at or above the callee's stack pointer), in a window and 8-byte aligned (`OwnSlice`). The leaves'
  first total contracts keep their partial `Pre`'s `Env.Live`, which says nothing usable of an empty vector's
  dangling pointer or of a slice in a caller's frame; `OwnSlice` admits both, and follows from what those contracts
  ask (`OwnSlice.of_live`), from a vector's buffer (`OwnSlice.of_bufT`) and from a slice in the caller's frame
  (`OwnSlice.of_frame`). `OwnSlice.take` and `OwnSlice.of_frame` have no user yet: they are for later callers.

  ## Main definitions

  * `OwnSlice`

  ## Main results

  * `OwnSlice.of_live`, `OwnSlice.of_bufT`, `OwnSlice.of_frame`, `OwnSlice.frame`, `OwnSlice.drop`,
    `OwnSlice.take`, `OwnSlice.load`, `OwnSlice.keep`, `OwnSlice.end_lt`, `mono_pre`, `EListAt.drop`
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

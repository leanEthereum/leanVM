module

public import X86.Model.Aggregation.NodeChildRead2

/-!
# Reads of a machine holding a child's values: the Merkle openings

What `NewCall0CModel.mh` (`merkle_hints`) reads of the proof's openings, on a machine that holds the child's values
(`Node.Holds`), as the proof's phases: level `l`'s path count (`Holds.pl`) and path `j` (`Holds.path`: `pathAt` at
`pA`, so `leafW`, `nSib`, `sib`, `lIdx` are its leaf, its siblings' count, its siblings, its leaf index).
-/

namespace X86.Model.Aggregation.Node

open X86 X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees
open X86.Pilot.NewCall0CModel (cIn pl pA leafW nSib sib lIdx)

@[expose] public section

/-! ## A path's fields as `merkle_hints` reads them -/

theorem leafW_eq (P : X86.Pilot.NewCall0CModel.CP) (l j : Nat) :
    leafW P l j = (X86.Pilot.ToBytes.pathAt P.z.d (pA P l j)).leaf := rfl
theorem nSib_eq (P : X86.Pilot.NewCall0CModel.CP) (l j : Nat) :
    nSib P l j = (X86.Pilot.ToBytes.pathAt P.z.d (pA P l j)).sibs.length := by
  simp [X86.Pilot.ToBytes.pathAt, nSib]
theorem lIdx_eq (P : X86.Pilot.NewCall0CModel.CP) (l j : Nat) :
    lIdx P l j = (X86.Pilot.ToBytes.pathAt P.z.d (pA P l j)).idx := rfl
theorem sib_eq (P : X86.Pilot.NewCall0CModel.CP) (l j k : Nat) (hk : k < nSib P l j) :
    sib P l j k = (X86.Pilot.ToBytes.pathAt P.z.d (pA P l j)).sibs[k]'(by
      rw [nSib_eq] at hk; exact hk) := by
  simp [X86.Pilot.ToBytes.pathAt, sib]
  rfl

section
variable [XHost] {m : MachineData} {i nT : Nat} {iv : List UInt8} {kb : Nat} {pi : List V} {pv : ProofV}

theorem Holds.phases (h : Holds m i nT iv kb pi pv) : pv.phases =
    (List.range (word m.dmem ((cIn m i).pr + BitVec.ofNat 64 40)).toNat).map fun l =>
      (List.range (pl (cIn m i) l)).map fun j => X86.Pilot.ToBytes.pathAt m.dmem (pA (cIn m i) l j) := by
  rw [← h.pv]
  simp only [proofOf, pl, pA, X86.Pilot.NewCall0CModel.pp, X86.Pilot.NewCall0CModel.ob, add_ofNat_assoc]
  rfl

/-- **Level `l`'s path count** is the proof's phase's. -/
theorem Holds.pl (h : Holds m i nT iv kb pi pv) {l : Nat} (hl : l < pv.phases.length) :
    pl (cIn m i) l = (pv.phases[l]'hl).length := by
  have e := h.phases
  simp only [e, List.getElem_map, List.getElem_range, List.length_map, List.length_range]

/-- **Path `j` of level `l`** is the proof's. -/
theorem Holds.path (h : Holds m i nT iv kb pi pv) {l j : Nat} (hl : l < pv.phases.length)
    (hj : j < (pv.phases[l]'hl).length) :
    X86.Pilot.ToBytes.pathAt m.dmem (pA (cIn m i) l j) = (pv.phases[l]'hl)[j]'hj := by
  have e := h.phases
  simp only [e, List.getElem_map, List.getElem_range]

end

end

end X86.Model.Aggregation.Node

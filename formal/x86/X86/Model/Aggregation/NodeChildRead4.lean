module

public import X86.Model.Aggregation.NodeChildRead2

/-!
# Reads of a machine holding a child's values: the openings as `replay_whir` reads them

`verifier::replay`'s `merkle_paths` reads the proof record's phases as `RV2.WP` does (the phases' pointer at word 32,
24-byte headers `phW` with the paths' pointer at 8 and count at 16, 56-byte paths); on a machine holding the child's
values each phase's count is the proof's (`Holds.phLenW`) and each path is the proof's (`Holds.pathW`,
`ToBytes.pathAt`: the leaf's length at 16, the siblings' count at 40, the leaf index at 48).
-/

namespace X86.Model.Aggregation.Node

open X86 X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees

@[expose] public section

/-- Phase `k`'s header, as `RV2.WP.hd` addresses it. -/
def phW (m : MachineData) (i k : Nat) : BitVec 64 :=
  word m.dmem ((X86.Pilot.NewCall0CModel.cIn m i).pr + BitVec.ofNat 64 32) + BitVec.ofNat 64 (24 * k)

section
variable [XHost] {m : MachineData} {i nT : Nat} {iv : List UInt8} {kb : Nat} {pi : List V} {pv : ProofV}

theorem Holds.phasesW (h : Holds m i nT iv kb pi pv) :
    ((List.range (word m.dmem ((X86.Pilot.NewCall0CModel.cIn m i).pr + BitVec.ofNat 64 40)).toNat).map fun k =>
      (List.range (word m.dmem (phW m i k + BitVec.ofNat 64 16)).toNat).map fun j =>
        X86.Pilot.ToBytes.pathAt m.dmem (word m.dmem (phW m i k + BitVec.ofNat 64 8) + BitVec.ofNat 64 (56 * j))) =
      pv.phases := by
  rw [← h.pv]
  simp [X86.Pilot.NewCall0CModel.cIn, proofOf, TaskH.prA, X86.Pilot.NewCall0CModel.prA,
    X86.Pilot.NewCall0CModel.chA, TaskH.chA, phW]

/-- **Phase `k`'s path count** is the proof's. -/
theorem Holds.phLenW (h : Holds m i nT iv kb pi pv) {k : Nat} (hk : k < pv.phases.length) :
    (word m.dmem (phW m i k + BitVec.ofNat 64 16)).toNat = pv.phases[k].length := by
  have e := h.phasesW
  have hk' : k < (word m.dmem ((X86.Pilot.NewCall0CModel.cIn m i).pr + BitVec.ofNat 64 40)).toNat := by
    have := congrArg List.length e
    simp only [List.length_map, List.length_range] at this
    omega
  have := congrArg (fun L => (L[k]?).map List.length) e
  simp only [List.getElem?_map, List.getElem?_range hk', Option.map_some, List.length_map, List.length_range,
    List.getElem?_eq_getElem hk, Option.some.injEq] at this
  exact this

/-- **Path `j` of phase `k`** is the proof's. -/
theorem Holds.pathW (h : Holds m i nT iv kb pi pv) {k j : Nat} (hk : k < pv.phases.length)
    (hj : j < pv.phases[k].length) :
    X86.Pilot.ToBytes.pathAt m.dmem (word m.dmem (phW m i k + BitVec.ofNat 64 8) + BitVec.ofNat 64 (56 * j)) =
      pv.phases[k][j] := by
  have e := h.phasesW
  have hk' : k < (word m.dmem ((X86.Pilot.NewCall0CModel.cIn m i).pr + BitVec.ofNat 64 40)).toNat := by
    have := congrArg List.length e
    simp only [List.length_map, List.length_range] at this
    omega
  have hj' : j < (word m.dmem (phW m i k + BitVec.ofNat 64 16)).toNat := by
    rw [h.phLenW hk]
    exact hj
  have := congrArg (fun L => (L[k]?).bind fun ph => ph[j]?) e
  simp only [List.getElem?_map, List.getElem?_range hk', Option.map_some, Option.bind_some,
    List.getElem?_range hj', List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hj, Option.some.injEq] at this
  exact this

end

end

end X86.Model.Aggregation.Node

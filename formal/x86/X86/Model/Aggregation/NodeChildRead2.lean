module

public import X86.Model.Aggregation.NodeChildRead

/-!
# Reads of a machine holding a child's values: the openings' count

`verifier::replay`'s `finish` compares the opening offset with the proof record's phase count (word 40 of the proof,
`NewCall0CModel.oc`, `RV2.WP.oc`); on a machine holding the child's values it is the proof's phases' count
(`Holds.oc`).
-/

namespace X86.Model.Aggregation.Node

open X86 X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees

@[expose] public section

section
variable [XHost] {m : MachineData} {i nT : Nat} {iv : List UInt8} {kb : Nat} {pi : List V} {pv : ProofV}

/-- **The phases' count** the replay's `finish` reads is the proof's. -/
theorem Holds.oc (h : Holds m i nT iv kb pi pv) :
    (word m.dmem ((X86.Pilot.NewCall0CModel.cIn m i).pr + BitVec.ofNat 64 40)).toNat = pv.phases.length := by
  rw [← h.pv]
  simp [X86.Pilot.NewCall0CModel.cIn, proofOf, TaskH.prA, X86.Pilot.NewCall0CModel.prA,
    X86.Pilot.NewCall0CModel.chA, TaskH.chA]

end

end

end X86.Model.Aggregation.Node

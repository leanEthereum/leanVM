module

public import X86.Model.Aggregation.NodeChild

/-!
# The child task's model against the node's task contract (x86 side)

`TaskH` (`NodeAggCallees`) states a child slot as `F.witC` of the values it reads; the binary's arm is proved over
`NewCall0CModel.RVc` and `BLc` (`chRes`). For `F.witC = childTask` and the congruence `ChCongr`, the node's
precondition makes the machine hold the slot's values (`holds_of`), so the arm's meaning is `TaskH.RV`'s (`rv_c`) with
`TaskH.BL`'s blocks (`bl_c`): the `hrc`, `hbc` of `NewCall0AdTask.post_of`.
-/

namespace X86.Model.Aggregation.Node

open X86 X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.ADCallees X86.Pilot.NewCall0Model
open X86.Pilot.NewCall0CModel (chRes RVc BLc errWs)

@[expose] public section

section
variable [XHost] [AllocModel] {F : Fns}

omit [XHost] [AllocModel] in
/-- At a child slot, the ranges `TaskH` reads are `chRd`'s. -/
theorem rdI_child {m : MachineData} {i : Nat} (hc : i < nC m) : TaskH.rdI m i = chRd m i := by
  unfold TaskH.rdI chRd
  simp only [hc, ↓reduceIte]

/-- **The node's task precondition holds child slot `i`'s values.** -/
theorem holds_of {m : MachineData} (hp : TaskH.TaskP F m) {i : Nat} (h1 : sOf m ≤ i) (h2 : i < eOf m)
    (hc : i < nC m) :
    Holds m i (TaskH.nT m) (TaskH.ivT m) (TaskH.kbcT m) (elV m.dmem (TaskH.piA m i) 2)
      (proofOf m.dmem (TaskH.prA m i)) where
  img := hp.img
  rd r hr := (hp.rd i h1 h2 r (by rw [rdI_child hc]; exact hr)).1
  nT := rfl
  iv := rfl
  kb := rfl
  pi := rfl
  pv := rfl

theorem resW_child (hF : F.witC = childTask) (hcg : ChCongr) {m : MachineData} (hp : TaskH.TaskP F m) {i : Nat}
    (h1 : sOf m ≤ i) (h2 : i < eOf m) (hc : i < nC m) : TaskH.resW F m i = (chRes m i).map fresh := by
  unfold TaskH.resW
  simp only [hc, ↓reduceIte, hF]
  exact childTask_eq hcg hp.bin hp.lab (holds_of hp h1 h2 hc)

/-- **A child slot's arm meaning is `TaskH.RV`'s.** -/
theorem rv_c (hF : F.witC = childTask) (hcg : ChCongr) {m : MachineData} (hp : TaskH.TaskP F m) {i : Nat}
    (h1 : sOf m ≤ i) (h2 : i < eOf m) (hc : i < nC m) (D : DataMem) (ws : List (BitVec 64)) :
    RVc m i D ws → TaskH.RV F m i D ws := by
  unfold RVc TaskH.RV
  rw [resW_child hF hcg hp h1 h2 hc]
  rcases chRes m i with _ | ⟨pt, hs⟩
  · intro h
    simpa only [Option.map_none, hc, ite_true, errWs] using h
  · rintro ⟨e1, e2, e3, e4⟩
    simp only [Option.map_some, fresh, hc, ite_true, List.length_map]
    exact ⟨⟨e1, e2, e3⟩, e4⟩

/-- **A child slot's blocks are `TaskH.BL`'s.** -/
theorem bl_c (hF : F.witC = childTask) (hcg : ChCongr) {m : MachineData} (hp : TaskH.TaskP F m) {i : Nat}
    (h1 : sOf m ≤ i) (h2 : i < eOf m) (hc : i < nC m) (D : DataMem) (ws : List (BitVec 64)) :
    TaskH.BL F m i D ws = BLc m i D ws := by
  unfold BLc TaskH.BL
  rw [resW_child hF hcg hp h1 h2 hc]
  rcases chRes m i with _ | ⟨pt, hs⟩
  · rfl
  · simp only [Option.map_some, fresh, hc, ite_true, List.singleton_append]

end

end

end X86.Model.Aggregation.Node

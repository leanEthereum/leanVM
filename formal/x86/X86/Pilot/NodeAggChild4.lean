module

public import X86.Pilot.NodeAggChild3

/-!
# `Node::__aggregate_with`: the children's loop, what child `i`'s callees read

The read-only ranges after a walk below the saves (`ro_map1`, `ro_word1`); the table (`tbl_eq`) and child `i`'s point
(`pt_eq`, `pt_map`) as the model's; `ok_childM`: child `i`'s carried sums, claim and statement are the callees'
values (from the Rust's success).
-/

namespace X86.Pilot.NodeAggChild

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw X86.Pilot.NodeAggPlan

@[expose] public section

variable [XHostV] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

/-- A read-only range after a walk below the saves: mapped, not wrapping. -/
theorem ro_map1 (hpre : Pre K Kc F m) {st : MachineState} (hB : Body K m st) {d' : DataMem}
    {lim : List (Nat × Nat × Nat)} (hf : SameOutside st.data.dmem d' (InLim m lim))
    (hl : lim.all (fun p => decide (0 ≤ p.2.1) && decide (p.2.2 ≤ 1408)) = true) {r : BitVec 64 × Nat}
    (hr : r ∈ roL m) : Mapped d' r.1 r.2 ∧ NoWrap r.1 r.2 :=
  ⟨fun i hi => by rw [ro_lim hpre hB hf hl hr hi]; exact (hpre.roMap r hr).1 i hi, (hpre.roMap r hr).2⟩

/-- A word of a read-only range after a walk below the saves is the entry's. -/
theorem ro_word1 (hpre : Pre K Kc F m) {st : MachineState} (hB : Body K m st) {d' : DataMem}
    {lim : List (Nat × Nat × Nat)} (hf : SameOutside st.data.dmem d' (InLim m lim))
    (hl : lim.all (fun p => decide (0 ≤ p.2.1) && decide (p.2.2 ≤ 1408)) = true) {r : BitVec 64 × Nat}
    (hr : r ∈ roL m) {a : Nat} (ha : a + 8 ≤ r.2) :
    word d' (r.1 + BitVec.ofNat 64 a) = word m.dmem (r.1 + BitVec.ofNat 64 a) :=
  word_congr fun j hj => by rw [add3]; exact ro_lim hpre hB hf hl hr (by omega)

omit [XHostV] [AllocModel] in
theorem child_some {i : Nat} (hi : i < nCh m) : (inOf m).children[i]? = some (childOf m i) := by
  simp [inOf, hi]

omit [XHostV] [AllocModel] in
theorem ptB_mem {i : Nat} (hi : i < nCh m) : blkR m.dmem (chA m i + 88#64) 16 ∈ roL m :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp⟩)

/-- **The table after a walk below the saves** is the model's. -/
theorem tbl_eq (hpre : Pre K Kc F m) {st : MachineState} (hB : Body K m st) {d' : DataMem}
    {lim : List (Nat × Nat × Nat)} (hf : SameOutside st.data.dmem d' (InLim m lim))
    (hl : lim.all (fun p => decide (0 ≤ p.2.1) && decide (p.2.2 ≤ 1408)) = true) :
    ((List.range (nTbl m)).map fun j => word d' (tblP m + BitVec.ofNat 64 (8 * j))) = (inOf m).table :=
  List.map_congr_left fun j hj => by
    rw [List.mem_range] at hj
    exact ro_word1 hpre hB hf hl (r := (tblP m, 8 * nTbl m)) (by simp [roL]) (by dsimp only; omega)

/-- **Child `i`'s point after a walk below the saves**, read through its header at the entry, is the model's. -/
theorem pt_eq (hpre : Pre K Kc F m) {st : MachineState} (hB : Body K m st) {d' : DataMem}
    {lim : List (Nat × Nat × Nat)} (hf : SameOutside st.data.dmem d' (InLim m lim))
    (hl : lim.all (fun p => decide (0 ≤ p.2.1) && decide (p.2.2 ≤ 1408)) = true) {i : Nat} (hi : i < nCh m) :
    elV d' (ptrAt m.dmem (chA m i + 88#64)) (lenAt m.dmem (chA m i + 88#64)) = (childOf m i).point := by
  have hv := (hpre.vecs.2.2 i hi).2.2
  show _ = elV m.dmem (ptrAt m.dmem (chA m i + 88#64)) (lenAt m.dmem (chA m i + 88#64))
  unfold elV
  refine List.map_congr_left fun t ht => ?_
  rw [List.mem_range] at ht
  have hle := hv.le
  have h0 : capAt m.dmem (chA m i + 88#64) ≠ 0 := by omega
  have hs : blkAt m.dmem (chA m i + 88#64) 16 = capAt m.dmem (chA m i + 88#64) * 16 := by
    unfold blkAt; rw [ite_eq_right h0]
  refine word128_congr fun b hb => ?_
  rw [add3]
  have := ro_lim hpre hB hf hl (ptB_mem hi) (i := 16 * t + b) (by simp only [blkR, hs]; omega)
  simpa only [blkR] using this

/-- Child `i`'s point's elements after a walk below the saves: mapped, not wrapping. -/
theorem pt_map (hpre : Pre K Kc F m) {st : MachineState} (hB : Body K m st) {d' : DataMem}
    {lim : List (Nat × Nat × Nat)} (hf : SameOutside st.data.dmem d' (InLim m lim))
    (hl : lim.all (fun p => decide (0 ≤ p.2.1) && decide (p.2.2 ≤ 1408)) = true) {i : Nat} (hi : i < nCh m) :
    Mapped d' (ptrAt m.dmem (chA m i + 88#64)) (16 * lenAt m.dmem (chA m i + 88#64)) ∧
      NoWrap (ptrAt m.dmem (chA m i + 88#64)) (16 * lenAt m.dmem (chA m i + 88#64)) := by
  have hv := (hpre.vecs.2.2 i hi).2.2
  by_cases h0 : lenAt m.dmem (chA m i + 88#64) = 0
  · rw [h0]; exact mz _ _
  · have hle := hv.le
    have hc : capAt m.dmem (chA m i + 88#64) ≠ 0 := by omega
    have hs : blkAt m.dmem (chA m i + 88#64) 16 = capAt m.dmem (chA m i + 88#64) * 16 := by
      unfold blkAt; rw [ite_eq_right hc]
    obtain ⟨hM, hN⟩ := ro_map1 hpre hB hf hl (ptB_mem hi)
    simp only [blkR, hs] at hM hN
    exact ⟨hM.mono (by omega), by unfold NoWrap at hN ⊢; omega⟩

/-- **Child `i`'s carried claim in the model**: its sums, its value and its statement are the callees' values. -/
theorem ok_childM (hpre : Pre K Kc F m) {i : Nat} (hi : i < nCh m) :
    ∃ s v p, (cSumsM F m)[i]? = some s ∧ F.sums (inOf m).table (childOf m i).point = some s ∧
      (carried F m)[i]? = some ((childOf m i).point, v) ∧ F.value (childOf m i).point s = some v ∧
      (pisM F m)[i]? = some p ∧ F.digest (inOf m).iv (childOf m i).xmss (childOf m i).sphincs (childOf m i).da
        ((childOf m i).point, v) = some p :=
  ok_child hpre.ok (child_some hi)

end

end X86.Pilot.NodeAggChild

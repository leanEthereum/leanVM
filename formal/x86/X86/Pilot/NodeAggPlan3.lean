module

public import X86.Pilot.NodeAggPlan2

/-!
# `Node::__aggregate_with`: the first `Region::plan` returned (398)

`Region::plan` writes its slot at 384, its stack and blocks new to it (`frame_safeP`); the frame words outside the slot
are kept (`fwordC`); `after_plan1` gives 398's facts: the region is `rgX` (the model's leanXMSS region), its blocks
new since the entry.
-/

namespace X86.Pilot.NodeAggPlan

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw

@[expose] public section

variable [XHostV] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

/-- The slot at 384 as numbers. -/
theorem slot_in (hpre : Pre K Kc F m) {q : BitVec 64} (h : InRange (fa m 384) 96 q) :
    (G m).toNat + 384 ≤ q.toNat ∧ q.toNat < (G m).toNat + 480 := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have h384 := fa_nat hpre (o := 384) (by omega)
  rw [inRange_iff (by omega), h384] at h
  omega

/-- **The callee's frame is safe**: the slot, the registry, its stack below `G`, bytes not data memory. -/
theorem frame_safeP (hpre : Pre K Kc F m) {d : MachineData} (hsp : rspOf d = R0 m + BitVec.ofNat 64 24) :
    SafeP m d.dmem (Frame Kc d [(fa m 384, 96)]) := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  obtain ⟨hsp', hW⟩ := w_kc (Kc := Kc) hpre hsp
  intro q hx
  rcases hx with ⟨r, hr', hin⟩ | h | h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    subst hr'
    have := slot_in hpre hin
    exact .inl ⟨win_some hpre (by omega) (by omega), .inr (.inr (.inr this))⟩
  · exact .inr (.inl h)
  · rw [inRange_iff (by omega), hW] at h
    exact .inl ⟨win_some hpre (by omega) (by omega), .inl (by omega)⟩
  · exact .inr (.inr h)

/-- A frame byte outside the slot misses the callee's frame. -/
theorem fbyteC (hpre : Pre K Kc F m) {d : MachineData} (hk : Kept m.dmem d.dmem)
    (hsp : rspOf d = R0 m + BitVec.ofNat 64 24) {o : Nat} (ho : o < 1376) (hok : o < 384 ∨ 480 ≤ o) :
    ¬Frame Kc d [(fa m 384, 96)] (fa m o) := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  obtain ⟨hsp', hW⟩ := w_kc (Kc := Kc) hpre hsp
  have hq := fa_nat hpre (o := o) (by omega)
  rintro (⟨r, hr', hin⟩ | h | h | h)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    subst hr'
    have := slot_in hpre hin
    omega
  · obtain ⟨i, hi, e⟩ := base_q h
    exact win_reg hpre (q := fa m o) (by rw [hq]; omega) (by rw [hq]; omega) i hi e
  · rw [inRange_iff (by omega), hW, hq] at h
    omega
  · have := fr_some hpre hk ho; rw [h] at this; exact absurd this (by decide)

theorem fwordC (hpre : Pre K Kc F m) {d : MachineData} {d' : DataMem} (hk : Kept m.dmem d.dmem)
    (hsp : rspOf d = R0 m + BitVec.ofNat 64 24) (hf : SameOutside d.dmem d' (Frame Kc d [(fa m 384, 96)]))
    {o : Nat} (ho : o + 8 ≤ 1376) (hok : o + 8 ≤ 384 ∨ 480 ≤ o) : word d' (fa m o) = word d.dmem (fa m o) :=
  hf.word fun i hi => by rw [fa_add]; exact fbyteC hpre hk hsp (by omega) (by omega)

omit [XHostV] [AllocModel] in
theorem newblk_entry {d : DataMem} (hk : Kept m.dmem d) {r : BitVec 64 × Nat} (h : NewBlk d 0 0 r) :
    NewBlk m.dmem 0 0 r := fun i hi hn => by
  cases e : m.dmem.get? (r.1 + BitVec.ofNat 64 i) with
  | none => rfl
  | some _ =>
    have := hk _ (by rw [e]; rfl)
    rw [h i hi hn] at this
    exact absurd this (by decide)

/-- The first plan's inputs are the model's. -/
theorem raw1 (hpre : Pre K Kc F m) {st : MachineState} {d : MachineData} (hA : AtP1 K m st d) :
    PlanH.raw d = (inOf m).xmss := by
  unfold PlanH.raw
  rw [show a3 d = d.regs.get64 .rbp from hA.rdx, show a4 d = _ from hA.rcx, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by have := nrx_lt hpre; omega)]
  exact rawX_eq hA.mp.mem.xraw

omit [XHostV] in
theorem lists1 {st : MachineState} {d : MachineData} (hA : AtP1 K m st d) :
    PlanH.lists d = (inOf m).children.map (·.xmss) := by
  unfold PlanH.lists PlanH.lv
  rw [show a2 d = 0 from hA.rsi, show a5 d = _ from hA.r8, show a6 d = _ from hA.r9]
  exact (lists_eq hA.mp.mem.ls).1

end

end X86.Pilot.NodeAggPlan

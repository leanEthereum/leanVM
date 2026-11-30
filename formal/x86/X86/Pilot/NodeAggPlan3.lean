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

variable [XHost] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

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

omit [XHost] [AllocModel] in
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

omit [XHost] in
theorem lists1 {st : MachineState} {d : MachineData} (hA : AtP1 K m st d) :
    PlanH.lists d = (inOf m).children.map (·.xmss) := by
  unfold PlanH.lists PlanH.lv
  rw [show a2 d = 0 from hA.rsi, show a5 d = _ from hA.r8, show a6 d = _ from hA.r9]
  exact (lists_eq hA.mp.mem.ls).1

/-- **The first plan returned** (398). -/
theorem after_plan1 (hc : Calls F Kc D) (hpre : Pre K Kc F m) {st st1 : MachineState} {env : Env}
    (hA : AtP1 K m st st1.data) (hpc : Stop.Ok env k st1 (.call X86.Code.F.Plan.sym 398)) :
    Eventually stepX (At k K m 398 (IPlan1 F m)) st1 := by
  refine call_leaf hpc hc.plan (plan1Pre hpre hA) fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  obtain ⟨hR, hf, hsv, hlv⟩ := hq
  have ha1 : a1 st1.data = fa m 384 := hA.rdi
  have hwr : PlanH.wr st1.data = [(fa m 384, 96)] := by unfold PlanH.wr; rw [ha1]
  rw [hwr] at hf
  have hk0 : Kept m.dmem st1.data.dmem := hA.bd.ko.trans hA.k1
  have hkC : Kept st1.data.dmem st2.data.dmem := fun q hq' => hsv.2.1 q (fun ⟨_, h, _⟩ => by simp at h) hq'
  have hlvC : ∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st1.data.dmem q :=
    fun q hq' => hlv q hq' fun ⟨_, h, _⟩ => by simp at h
  have hS := frame_safeP (Kc := Kc) hpre hA.sp
  obtain ⟨hsp', hW⟩ := w_kc (Kc := Kc) hpre hA.sp
  have hsp2' : rspOf st2.data = G m := by rw [hsp2, hA.sp, BitVec.add_assoc, ← BitVec.ofNat_add, r0_g]
  have hB2 : Body K m st2 := body_new hpre hA.bd (hA.f1.trans hf) (fun q h => by
      rcases h with h | h
      · have := inLim_le (lo := 24) (hi := 200) (by decide) h
        exact .inl ⟨by omega, by omega⟩
      · rcases h with ⟨r, hr', hin⟩ | b | b | b
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
          subst hr'
          have := slot_in hpre hin
          exact .inl ⟨by omega, by omega⟩
        · exact .inr (.inl b)
        · rw [inRange_iff (by omega), hW] at b
          exact .inl ⟨by omega, by omega⟩
        · refine .inr (.inr ?_)
          cases e : m.dmem.get? q with
          | none => rfl
          | some _ => have := hk0 q (by rw [e]; rfl); rw [b] at this; exact absurd this (by decide))
    (hA.k1.trans hkC) (hsv.2.2.trans hA.df) hsp2'
    fun q hq' => (hlvC q (hk0 q hq')).trans (live_lim hpre hA.f1 (by decide) q)
  have hsv1 := hsv.1
  have hraw := raw1 hpre hA
  have hls := lists1 hA
  obtain ⟨r, hr', hreg, hfr⟩ := hR
  rw [hraw, hls] at hr'
  have hrX : rgX F m = r := by unfold rgX; rw [hr']; rfl
  have hM := hA.mp
  refine ⟨hpc2, hB2, hA.srt, (hsv1 .rbx rfl).trans hA.rbx, (hsv1 .r12 rfl).trans hA.r12,
    (hsv1 .r14 rfl).trans hA.r14, ?_, ?_, ?_⟩
  · exact (hsv1 .r15 rfl).trans (hA.r15.trans (fwordC hpre hk0 hA.sp hf (by omega) (by omega)).symm)
  · have hbp : st2.data.regs.get64 .rbp = st1.data.regs.get64 .rbp := hsv1 .rbp rfl
    rw [hbp]
    exact ⟨m362_keepP hpre hM.mem hk0 hS hf hkC hlvC, rawS_keepP hpre hM.mem hk0 hS hf hM.raw,
      (fwordC hpre hk0 hA.sp hf (by omega) (by omega)).trans hM.w72,
      (fwordC hpre hk0 hA.sp hf (by omega) (by omega)).trans hM.w160⟩
  · rw [hrX, ← ha1]
    refine ⟨hreg, fun s hs => ?_⟩
    simp only [regVs, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · have f := (hfr 0 (List.mem_cons_self ..)).2
      rw [show (if (0 : Nat) < 48 then 64 else 8) = 64 from rfl] at f
      exact newblk_entry hk0 f
    · have f := (hfr 24 (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2
      rw [show (if (24 : Nat) < 48 then 64 else 8) = 64 from rfl] at f
      exact newblk_entry hk0 f
    · have f := (hfr 48 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))).2
      rw [show (if (48 : Nat) < 48 then 64 else 8) = 8 from rfl] at f
      exact newblk_entry hk0 f
    · have f := (hfr 72 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_self ..))))).2
      rw [show (if (72 : Nat) < 48 then 64 else 8) = 8 from rfl] at f
      exact newblk_entry hk0 f

end

end X86.Pilot.NodeAggPlan

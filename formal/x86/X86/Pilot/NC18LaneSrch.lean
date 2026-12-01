module

public import X86.Pilot.NC18LaneStep

/-!
# `build_leaves`' pool task: a lane's search started

`laneFx_of`: a lane head walk that writes nothing keeps the lane. `srchConts`: the lane head's three search leaves:
one formula (the last step), none (refuted), more (the search's head).
-/

namespace X86.Pilot.NC18LaneSrch

open X86.Sym X86.Code.F.New_call_d408634f X86.Pilot.NC18Model X86.Pilot.NC18Walks X86.Pilot.NC18Kit X86.Pilot.NC18Entry
open X86.Pilot.NC18Row X86.Pilot.NC18Search X86.Pilot.NC18Turn X86.Pilot.NC18Call X86.Pilot.NC18Disp
open X86.Pilot.NC18Out X86.Pilot.NC18After X86.Pilot.NC18Lane X86.Pilot.NC18RowOut X86.Pilot.NC18LaneStep X86.Cfg

@[expose] public section

variable [XHostV]

/-- A lane head walk that writes nothing and keeps the lane's registers keeps the lane, its index below `len`. -/
theorem laneFx_of {k : Nat} {m : MachineData} {r j : Nat} {st : MachineState} (hL : Lane k m r j st)
    {S : SState} {st' : MachineState} (hm : Match (EL m r st.data) S st'.data) (hwf : (EL m r st.data).WF)
    (hmem : S.mem = []) (hks : regsAre S keptL = true) (hsp : S.reg .rsp = some (.ptr 0 8))
    (h15 : S.reg .r15 = some (.lit j)) (hlive : 8 * r + j < lenN m) : LaneFx m r j st'.data := by
  have hfx := hL.fx
  simp only [regsAre, keptL, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hks
  obtain ⟨kbp, kbx, k12, k13, k14⟩ := hks
  have hd := Match.dmem_eq hm hwf hmem
  refine ⟨Fix.of_eq hfx hd hm.df ((hm.regs .rbx _ kbx).trans ((ptr0 rfl).trans hfx.rbx.symm)) (hm.regs .r12 _ k12)
    ((hm.regs .r13 _ k13).trans ((ptr0 rfl).trans hfx.r13.symm)) (hm.regs .r14 _ k14)
    ((hm.regs .rsp _ hsp).trans ((eval_ptr rfl 8).trans hfx.rsp.symm)), hL.j8, hm.regs .r15 _ h15,
    (hm.regs .rbp _ kbp).trans hL.rbp, hL.small, fun l hl c hc => ?_, hlive⟩
  rw [hd]
  exact hL.slots l hl c hc

/-- **The lane head's search leaves.** -/
theorem srchConts {k : Nat} {m : MachineData} (hpre : Pre m) {r j : Nat} {st : MachineState}
    (hL : Lane k m r j st) (hwf : (EL m r st.data).WF) {l1 l2 l3 : Leaf} (hs : srch j l1 l2 l3 = true)
    {R : MachineState → Prop} (hR2 : ∀ st', Last2 k m r j st' → R st')
    (hR3 : ∀ st', Srch2 k m r j 0 (nF m) st' → R st') :
    (∀ st', l1.Holds (EL m r st.data) k st' → Eventually (stepX) R st') ∧
    (∀ st', l2.Holds (EL m r st.data) k st' → Eventually (stepX) R st') ∧
    (∀ st', l3.Holds (EL m r st.data) k st' → Eventually (stepX) R st') := by
  have hv := lvals hpre hL
  have hnL := nF_lt m
  have hnP := hpre.nPos
  unfold srch at hs
  ok_split hs with c1 c2 c3 s1 g1 k1' m1 s2 s3 g3 k3 m3
  simp only [regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at g1 g3
  obtain ⟨ax1, cx1, dx1, sp1, r81, r151⟩ := g1
  obtain ⟨ax3, cx3, dx3, si3, sp3, r83, r153⟩ := g3
  refine ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (hR2 _ ?_), fun st' ⟨hm', hc, hpc'⟩ => ?_,
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (hR3 _ ?_)⟩
  · rw [c1] at hc
    have q1 : oneF.eval (EL m r st.data) = true := hc.1
    have q2 : (pastS j).eval (EL m r st.data) = false := hc.2.1
    rw [hv.one, decide_eq_true_eq] at q1
    rw [hv.past, decide_eq_false_iff_not] at q2
    rw [s1] at hpc'
    refine ⟨hpc', laneFx_of hL hm' hwf m1 k1' sp1 r151 (by omega), (hm'.regs .rax _ ax1).trans hv.fs,
      (hm'.regs .rcx _ cx1).trans hv.nfv, (hm'.regs .r8 _ r81).trans hv.z, (hm'.regs .rdx _ dx1).trans ?_⟩
    rw [q1]
    rfl
  · exfalso
    rw [c2] at hc
    have q1 : zeroF.eval (EL m r st.data) = true := hc.1
    rw [hv.zero, decide_eq_true_eq] at q1
    omega
  · rw [c3] at hc
    have q1 : zeroF.eval (EL m r st.data) = false := hc.1
    have q2 : oneF.eval (EL m r st.data) = false := hc.2.1
    have q3 : (pastS j).eval (EL m r st.data) = false := hc.2.2.1
    rw [hv.zero, decide_eq_false_iff_not] at q1
    rw [hv.one, decide_eq_false_iff_not] at q2
    rw [hv.past, decide_eq_false_iff_not] at q3
    rw [s3] at hpc'
    exact ⟨hpc', laneFx_of hL hm' hwf m3 k3 sp3 r153 (by omega), (hm'.regs .rax _ ax3).trans hv.fs,
      (hm'.regs .rcx _ cx3).trans hv.nfv, (hm'.regs .r8 _ r83).trans hv.z, (hm'.regs .rdx _ dx3).trans rfl,
      (hm'.regs .rsi _ si3).trans hv.nfv, ⟨nF m, rfl, by omega⟩, by omega, by omega⟩

end

end X86.Pilot.NC18LaneSrch

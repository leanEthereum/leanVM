module

public import X86.Pilot.DlogBaby

/-!
# `GPow::dlog`: a baby step's walk and call

`goiStep`: `w22` from the head, the call to `get_or_insert` (`goiPre`, `goiPost`), back at 27.
-/

namespace X86.Pilot.Dlog

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.GetOrInsert X86.Pilot.GPowX X86.Cfg X86.Code.F.Dlog_53c7eb9e
  X86.Pilot.DlogWalks X86.Pilot.RustAllocKit

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **A baby step**: from the head at turn `j`, `get_or_insert(g^j, j)`, back at 27. -/
theorem goiStep {k : Nat} (hp : Placed code k)
    (hgoi : Spec (Labels.label goiL) GetOrInsert.Pre GetOrInsert.PostNz) {m : MachineData} (hpre : Pre m) {j : Nat}
    {st : MachineState} (hH : At22 k m j st) : Eventually (stepX) (At27 k m j) st := by
  have g := hpre.geo
  have gf := g.f
  have gh := g.h
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  obtain ⟨fM, fN⟩ := hpre.frame hH.cf.kept
  have fN' := fN
  unfold NoWrap at fN'
  let E := Env.ofMachine st.data [(F m, 104)] (fun _ => 0) (Host.addrOf (k + 27)).toBitVec
  have hwf : E.WF := by env_auto
  have hr12 : st.data.regs.get64 .r12 = F m + BitVec.ofNat 64 16 := hH.r12
  have hm : Match E S22 st.data := by match_auto using [S22] [hH.rsp, hr12]
  ok_split w22_ok with e1 e2 e3 e4 e5 e6 e7 e8 e9
  walk_leaves hp w22 hwf hH.pc hm []
  have hf1 : SameOutside st.data.dmem st'.data.dmem (InRange (F m) 8) := by
    have h := hm'.sameOutside_range hwf e8 (r := 0) (lo := 0) (hi := 8) rfl (fN.mono (by decide)) (by decide)
    rw [BitVec.add_zero] at h
    exact h
  have hk1 := hm'.kept hwf
  have hcf1 : CallFrame m (F m) (ws m) st'.data := by cf_walk hH.cf hm' hwf e8
  have hsp1 : rspOf st'.data = F m := by rauto []
  obtain ⟨hM1, -, -⟩ := Mem22.win hpre hH.mem hf1 hk1 (fN.mono (by decide)) (by omega) (by omega)
    (by unfold Apart; omega)
  have hrdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 j := hH.rdx
  have hrbp : st.data.regs.get64 .rbp = babyPow j := hH.rbp
  have hlt : j < 131072 := hH.lt
  have hC : Call22 m j st'.data := by
    refine ⟨hsp1, ?_, ?_, ?_, hm'.df.trans (hH.cf.df.trans hpre.df), hM1, hH.lt⟩
    · unfold GetOrInsert.selfOf; rauto [H]
    · unfold GetOrInsert.keyOf; rauto [hrbp]
    · unfold GetOrInsert.valOf
      rw [show reg st'.data .rdx = st.data.regs.get64 .rdx from reg_all hm' e6 (by simp), hrdx]
      exact trunc_lt (by omega)
  refine CallFrame.free (env := E) hcf1 hpc' hgoi (goiPre hpre hC)
    (X := fun q => ¬InRange (F m + BitVec.ofNat 64 8) 96 q ∨ InRange (H m) 32 q)
    (Rf := InRange (GetOrInsert.ptrW st'.data) (24 * GetOrInsert.nOf st'.data))
    (fun d' hq => ⟨?_, hq.1.2.2.2.2.2.2.2.2.2.2⟩)
    (fun p hp i hi hx => ?_) fun st2 hpc2 hsp2 hq hcfo hcs2 => .done _ ?_
  · have w296 : NoWrap (WD m) (stack + 296) := hpre.wNw
    have wn := hpre.wNw
    have wG := hpre.wG
    unfold NoWrap at wn
    unfold Apart at wG
    have hbn := base_nw (self := inferInstance)
    unfold NoWrap at hbn
    have e8 : (F m + BitVec.ofNat 64 8).toNat = (F m).toNat + 8 := toNat_add_ofNat _ _ (by omega)
    have n8 : NoWrap (F m + BitVec.ofNat 64 8) 96 := nwOf (by omega)
    refine hq.1.2.2.2.2.2.2.2.2.2.1.mono fun q hx => ?_
    rcases goiWr hpre hC hq hx with h | h | h | h
    · exact .inr h
    · left
      rw [inRange_iff n8, e8]
      rw [inRange_iff (nwOf (by omega))] at h
      omega
    · left
      rw [inRange_iff n8, e8]
      rw [inRange_iff base_nw] at h
      omega
    · left
      intro hx
      rw [inRange_iff n8, e8] at hx
      obtain ⟨e, hlt⟩ := inRange_at ((inRange_iff w296).mpr (by omega) : InRange (WD m) (stack + 296) q)
      have := hpre.wMap _ hlt
      rw [← e, h] at this
      exact absurd this (by simp)
  · have hn : NoWrap (F m) 104 := fN
    have ho : 8 ≤ p.1 ∧ p.1 ≤ 96 ∧ (p.1 = 8 ∨ 48 ≤ p.1) := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have e : (F m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i).toNat = (F m).toNat + p.1 + i := by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    rcases hx with hx | hx
    · apply hx
      rw [inRange_iff (nwOf (by rw [toNat_add_ofNat _ _ (by omega)]; omega)), toNat_add_ofNat _ _ (by omega), e]
      omega
    · rw [inRange_iff hH.mem.ok.hNw, e] at hx
      omega
  · obtain ⟨hM2, hk2⟩ := goiPost hpre hC hq
    have hrbx : st'.data.regs.get64 .rbx = BitVec.ofNat 64 (j + 1) := by
      rw [reg_of hm' e3]
      show UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (st.data.regs.get64 .rdx) (BitVec.ofNat 64 1)) = _
      rw [hrdx, add1, trunc_lt (by omega)]
    have hr13 : st.data.regs.get64 .r13 = selfOf m := hH.r13
    have hr14 : st.data.regs.get64 .r14 = trunc32 (reg m .rcx) := hH.r14
    have hr15 : st.data.regs.get64 .r15 = xOf m := hH.r15
    refine ⟨hpc2, hH.lt, ?_, ?_, (hcs2 .rbx rfl).trans hrbx, ?_, ?_, ?_, ?_, ⟨hcfo.words, hcfo.df, hk2⟩, hM2⟩
    · rw [hsp2, hsp1]
    · exact (hcs2 .r12 rfl).trans (by rauto [H])
    · exact (hcs2 .rbp rfl).trans ((reg_all hm' e6 (by simp)).trans hrbp)
    · exact (hcs2 .r13 rfl).trans ((reg_all hm' e6 (by simp)).trans hr13)
    · exact (hcs2 .r14 rfl).trans ((reg_all hm' e6 (by simp)).trans hr14)
    · exact (hcs2 .r15 rfl).trans ((reg_all hm' e6 (by simp)).trans hr15)

end

end

end X86.Pilot.Dlog

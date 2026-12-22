module

public import NativeRustcVmArm.Layout.Evaluate.Common

/-! `evaluate`'s outer term loop loads each packed cubic coefficient and adds its product to
X26/X25/X24. An inner iteration consumes one of the term's at most two packed halfwords. -/

namespace NativeRustcVmArm.Layout.Evaluate

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.Evaluate
open NativeVm.Model NativeRustcVm.Layout
open NativeRustcVm (EWAt WordAt addr_add_add addr_add_zero)
open NativeRustcVmArm.Arrays (entry_match frame_aligned pc_cond regs_eq_of)

public section

variable [Host] {k : Nat}

abbrev InnerStep (k : Nat) : Prop := ∀ {f : FormW} {m0 : MachineData} {i j : Nat} {st : MachineState},
  Facts f m0 → AtInner k f m0 i j st →
  Eventually (step1 Host.exe) (fun s ↦ AtAdd k f m0 i s ∨ AtInner k f m0 i (j + 1) s) st

private theorem hb3 (hp : Placed code k) : b3a.IsInfixAt Host.prog (k + b3Offset) ∧
    b3b.IsInfixAt Host.prog (k + b3Offset + 2) := by
  have h := b3_in_code.trans hp.1 (by simp [b3])
  rw [← List.take_append_drop 2 b3] at h
  exact h.append

private theorem finish (hp : Placed code k) {f : FormW} {m0 : MachineData} (hF : Facts f m0)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b12Offset))
    (hc : Ctx m0 st.data) (hs : acc st.data = f.evaluate (rw0 m0)) :
    Eventually (step1 Host.exe) (Post f m0) st := by
  let rs := [(fb m0, 192), (out m0, 24)]
  let env := Env.ofMachine st.data rs
  have hwf : env.WF := suffix_wf hF.stack hc ⟨fun i hi ↦ hc.fr.kept _ (hF.outR.1 i hi), hF.outR.2⟩ hF.outOff
  have hm : Match env outS st.data := by
    refine match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hF.stack frame_le rfl, rfl, nofun, trivial⟩
      (by rw [hc.fr.sp, ptr0]; rfl) trivial trivial trivial ?_
    refine ⟨?_, trivial⟩
    change (Sym.load 0 8 8).eval env = env.base 1 + BitVec.ofInt 64 0
    rw [Layout.ofInt_zero, BitVec.add_zero]
    exact Transcript.load_ofMachine (rs := rs) (r := 0) rfl hc.outPtr
  refine exec_at (infix_of b12_in_code (by simp [b12]) hp) run_b12 hwf hpc hm fun s hm' hpc' ↦ .done _ ?_
  obtain ⟨hr, hmem, hw0, hw1, hw2⟩ := after_eq run_b12 ▸ b12_ok
  obtain ⟨hsv, hx30⟩ := hc.fr.saved hm' hwf (by simp [slots]) hr
  have hout := storeEW hm' (r := 1) (o := 0) rfl (by native_decide) hw0 hw1 hw2
    (x := acc st.data) rfl rfl rfl
  rw [addr_add_zero, hs] at hout
  have hd := same_of_region hm' hwf (r := 1) rfl hmem
  refine ⟨?_, hout, ?_, hsv⟩
  · simp only [PcOk] at hpc'; rw [hpc']; simp only [retOf, hx30]
  · intro p hp
    rw [hd p (fun h ↦ hp (.inl h))]
    exact hc.fr.same p (fun h ↦ h.elim id (fun e ↦ hp (.inr e)))

private theorem jump_b2 (hp : Placed code k) {f : FormW} {m0 : MachineData} {i : Nat}
    {st : MachineState} (hF : Facts f m0) (hpc : st.pc = Host.addrOf (k + b4Offset))
    (hr : Regs f m0 i st.data)
    (hprod : EWAt st.data.dmem (loc m0 16) (prodT (rw0 m0) (f[i]'hr.lt))) :
    Eventually (step1 Host.exe) (AtAdd k f m0 i) st := by
  obtain ⟨hwf, hm⟩ := frame_match hF.stack hr.ctx
  refine exec_at (infix_of b4_in_code (by simp [b4]) hp) run_b4 hwf hpc hm fun s hm' hpc' ↦ .done _ ?_
  have hok := after_eq run_b4 ▸ b4_ok
  have hc := hr.ctx.step hF.stack hm hm' hwf rfl hok.1
  have he := regs_eq_of hm hm' inner hok.2
  have hr' := hr.mono hc fun r h ↦ he r (List.mem_append_right _ h)
  exact ⟨hpc'.trans (hp.label label_2_at), hr', hm'.dmem_eq hwf rfl ▸ hprod⟩

private theorem head (hp : Placed code k) (hinner : InnerStep k)
    {f : FormW} {m0 : MachineData} (hF : Facts f m0) {i : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b3Offset)) (hR : Regs f m0 i st.data) :
    Eventually (step1 Host.exe) (AtAdd k f m0 i) st := by
  obtain ⟨hwf, hm⟩ := frame_match hF.stack hR.ctx
  refine exec_at (hb3 hp).1 run_b3a hwf hpc hm fun s1 hm1 hpc1 ↦ ?_
  have hok := after_eq run_b3a ▸ b3a_ok
  have hc1 := hR.ctx.step hF.stack hm hm1 hwf rfl hok.1
  have hr1 := hR.mono hc1 (regs_eq_of hm hm1 outer hok.2)
  let ad := tt m0 + BitVec.ofNat 64 (32 * i)
  have had : s1.data.regs.X8.toBitVec = ad := by
    have he := hm1.regs .X8 _ rfl
    sym_simp at he
    change s1.data.regs.X8.toBitVec = _ at he
    rw [he]
    change (st.data.regs.X23.toBitVec + (st.data.regs.X27.toBitVec <<< 5)) = _
    rw [hR.x23, hR.x27]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]
  have hi := hR.lt
  have hT := hF.term hc1 hi
  have hd := hT.degree_le
  obtain ⟨hread, hsep⟩ := hF.termInfo hc1 hi (o := 0) (n := 32) (by native_decide) (by native_decide)
  rw [Nat.add_zero] at hread hsep
  let rs := [(fb m0, 192), (ad, 32)]
  let env := Env.ofMachine s1.data rs
  have hwf1 : env.WF := suffix_wf hF.stack hc1 hread hsep
  have hmT : Match env termS s1.data := by
    refine match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hF.stack frame_le rfl, rfl, nofun, trivial⟩
      (by rw [hc1.fr.sp, ptr0]; rfl) ⟨?_, trivial⟩ trivial trivial trivial
    show _ = (Sym.ptr 1 0).eval env
    rw [ptr0]
    exact had
  simp only [PcOk, show b3a.length = 2 from rfl] at hpc1
  refine exec_at (hb3 hp).2 run_b3b hwf1 hpc1 hmT fun s2 hm2 hpc2 ↦ ?_
  obtain ⟨hok2, hkeeps, hw0, hw1, hw2⟩ := after_eq run_b3b ▸ b3b_ok
  have hc2 := hc1.step hF.stack hmT hm2 hwf1 rfl hok2
  have hR2 := hr1.mono hc2 (regs_eq_of hmT hm2 outer hkeeps)
  have l0 : env.load 1 0 2 = BitVec.ofNat 64 f[i].cols.size := load_short (by omega)
    (by change NativeRustcVm.BytesAt s1.data.dmem (ad + BitVec.ofNat 64 0) _; rw [addr_add_zero]; exact hT.degree)
  obtain ⟨l8, l16, l24⟩ := readEW (rs := rs) (r := 1) (o := 8) rfl hT.coeff
  have hprod := storeEW hm2 (r := 0) (o := 16) rfl (by native_decide) hw0 hw1 hw2 l8 l16 l24
  have h28 := hm2.regs .X28 _ rfl
  have h19 := hm2.regs .X19 _ rfl
  simp only [PcOk] at hpc2
  sym_simp at h28 h19 hpc2
  rw [l0] at h28 h19 hpc2
  obtain ⟨yes, no⟩ := pc_cond hpc2
  by_cases hz : f[i].cols.size = 0
  · have hpc4 : s2.pc = Host.addrOf (k + b4Offset) := (no (by rw [hz]; native_decide)).trans rfl
    refine jump_b2 hp hF hpc4 hR2 ?_
    rw [← part_size, hz, part_zero]
    exact hprod
  · have hpc7 : s2.pc = Host.addrOf (k + b7Offset) := by
      refine (yes ?_).trans (hp.label label_5_at)
      rcases (show f[i].cols.size = 1 ∨ f[i].cols.size = 2 by omega) with h | h <;> rw [h] <;> native_decide
    have hnext : s2.data.regs.X28.toBitVec = colAddr m0 i 0 := by
      change s2.data.regs.X28.toBitVec = _ at h28
      rw [h28]
      have hn : env.base 1 + BitVec.ofInt 64 2 = colAddr m0 i 0 := addr_add_add _ _ _
      rw [← hn]
      rcases (show f[i].cols.size = 1 ∨ f[i].cols.size = 2 by omega) with h | h <;> rw [h] <;> rfl
    have hleft : s2.data.regs.X19.toBitVec = BitVec.ofNat 64 f[i].cols.size := by
      change s2.data.regs.X19.toBitVec = _ at h19
      rw [h19]
    refine Sym.loop (fun n st' ↦ ∃ j, f[i].cols.size - j = n ∧ AtInner k f m0 i j st')
      (fun n st' ⟨j, hn, hI⟩ ↦ ?_) (s := s2)
      ⟨0, Nat.sub_zero _, hpc7, ⟨hR2, (part_zero _ _).symm ▸ hprod⟩, by omega,
        by simpa only [Nat.sub_zero] using hleft, hnext⟩
    refine Eventually.mono (hinner hF hI) fun st' h ↦ ?_
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨f[i].cols.size - (j + 1), by have := hI.2.more; omega, j + 1, rfl, h⟩

private theorem add_product (hp : Placed code k) {f : FormW} {m0 : MachineData} (hF : Facts f m0)
    {i : Nat} {st : MachineState} (hA : AtAdd k f m0 i st) :
    Eventually (step1 Host.exe) (fun s ↦ Post f m0 s ∨
      (s.pc = Host.addrOf (k + b3Offset) ∧ Regs f m0 (i + 1) s.data)) st := by
  obtain ⟨hpc, hr, hprod⟩ := hA
  obtain ⟨hwf, hm⟩ := frame_match hF.stack hr.ctx
  refine exec_at (infix_of b2_in_code (by simp [b2]) hp) run_b2 hwf hpc hm fun s hm' hpc' ↦ ?_
  have hc' := hr.ctx.step hF.stack hm hm' hwf rfl (after_eq run_b2 ▸ b2_ok)
  let env := Env.ofMachine st.data [(fb m0, 192)]
  obtain ⟨w0,w1,w2⟩ := readEW (rs := [(fb m0, 192)]) (r := 0) (o := 16) rfl hprod
  have hsum : acc s.data = sumAcc f (rw0 m0) (i+1) := by
    rw [sumAcc_succ _ _ hr.lt, ← hr.sum]
    have h0 := hm'.regs .X26 _ rfl
    have h1 := hm'.regs .X25 _ rfl
    have h2 := hm'.regs .X24 _ rfl
    sym_simp at h0 h1 h2
    change env.load 0 16 8 = _ at w0
    change env.load 0 24 8 = _ at w1
    change env.load 0 32 8 = _ at w2
    rw [w0] at h0; rw [w1] at h1; rw [w2] at h2
    change (⟨s.data.regs.getXReg .X26, s.data.regs.getXReg .X25, s.data.regs.getXReg .X24⟩ : EW) =
      ⟨_, _, _⟩
    congr 1
    · exact UInt64.toBitVec_inj.mp (h0.trans (BitVec.xor_comm _ _))
    · exact UInt64.toBitVec_inj.mp (h1.trans (BitVec.xor_comm _ _))
    · exact UInt64.toBitVec_inj.mp (h2.trans (BitVec.xor_comm _ _))
  have hx27 : s.data.regs.X27.toBitVec = BitVec.ofNat 64 (i+1) := by
    have h := hm'.regs .X27 _ rfl
    sym_simp at h
    change s.data.regs.X27.toBitVec = _ at h
    rw [h, show env.regs .X27 = _ from hr.x27, BitVec.ofNat_add]
  simp only [PcOk] at hpc'
  sym_simp at hpc'
  rw [show env.regs .X27 = _ from hr.x27, show env.regs .X22 = _ from hr.x22, ← BitVec.ofNat_add] at hpc'
  obtain ⟨yes, no⟩ := pc_cond hpc'
  by_cases he : i + 1 = f.size
  · refine Eventually.mono (finish hp hF ((yes (by rw [he]; simp)).trans (hp.label label_8_at)) hc' ?_) fun _ h ↦ Or.inl h
    rw [hsum, he, ← evaluate_eq]
  · refine .done _ (.inr ⟨(no ?_).trans rfl, hc', by have := hr.lt; omega, ?_, ?_, ?_, ?_, hx27, ?_, hsum⟩)
    · simp only [beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := size_lt hF; have := hr.lt; omega : i + 1 < 2 ^ 64), Nat.mod_eq_of_lt (size_lt hF)]
      exact he
    · exact (Match.reg_eq hm hm' (r := .X20) rfl rfl).trans hr.x20
    · exact (Match.reg_eq hm hm' (r := .X21) rfl rfl).trans hr.x21
    · exact (hm'.regs .X22 _ rfl).trans hr.x22
    · exact (hm'.regs .X23 _ rfl).trans hr.x23
    · exact (Match.reg_eq hm hm' (r := .X29) rfl rfl).trans hr.x29

/-- The prologue, term loop, result store, and epilogue compose the function contract. -/
theorem evaluate_outer (hp : Placed code k) (hinner : InnerStep k) {f : FormW} :
    Spec (Labels.label NativeRustcVmArm.Vm.Evaluate.entryLabel) (EvaluatePre f) (EvaluatePost f) := by
  intro m0 hpre
  have hF := Facts.of_pre hpre
  obtain ⟨hwf, hm⟩ := entry_match hF.stack (F := 192) frame_le (by native_decide)
  rw [show Labels.label NativeRustcVmArm.Vm.Evaluate.entryLabel = Host.addrOf (k + b0Offset) from
    hp.label (j := NativeRustcVmArm.Vm.Evaluate.entryOffset) NativeRustcVmArm.Vm.Evaluate.entry_at]
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) run_b0 hwf hm fun s0 hm0 hpc0 ↦ ?_
  obtain ⟨hw, hmem, hregs, hout⟩ := after_eq run_b0 ▸ b0_frame
  have hm00 : Match (Env.ofMachine m0 [(fb m0, 192)]) _ s0.data := hm0
  have hfr0 : Fr m0 s0.data := Frame.of_entry (rs := []) hF.stack frame_le hm00 hwf rfl hw hregs hmem
  have hptr := Match.wordAt_write hm00 (r := 0) (o := 8) (b := fb m0) (sz := 192) rfl (by native_decide) hout
  have hc0 : Ctx m0 s0.data := ⟨hfr0, hptr⟩
  simp only [PcOk] at hpc0
  sym_simp at hpc0
  have es : m0.regs.X2.toBitVec = BitVec.ofNat 64 f.size := by
    rw [← hF.size]; simp
  rw [show (Arrays.frameEnv m0 m0 192).regs .X2 = _ from es] at hpc0
  obtain ⟨yes, no⟩ := pc_cond hpc0
  obtain ⟨hwf0, hm0'⟩ := frame_match hF.stack hc0
  by_cases hz : f.size = 0
  · have hpc11 : s0.pc = Host.addrOf (k + b11Offset) := (yes (by rw [hz]; native_decide)).trans (hp.label label_7_at)
    refine exec_at (infix_of b11_in_code (by simp [b11]) hp) run_b11 hwf0 hpc11 hm0' fun s hm' hpc' ↦ ?_
    refine finish hp hF (hpc'.trans rfl) (hc0.step hF.stack hm0' hm' hwf0 rfl (after_eq run_b11 ▸ b11_ok)) ?_
    rw [evaluate_eq, hz, sumAcc_zero]
    change (⟨s.data.regs.getXReg .X26, s.data.regs.getXReg .X25, s.data.regs.getXReg .X24⟩ : EW) = ⟨0, 0, 0⟩
    rw [UInt64.toBitVec_inj.mp ((hm'.regs .X26 _ rfl).trans rfl),
      UInt64.toBitVec_inj.mp ((hm'.regs .X25 _ rfl).trans rfl), UInt64.toBitVec_inj.mp ((hm'.regs .X24 _ rfl).trans rfl)]
    rfl
  · have hpc1 : s0.pc = Host.addrOf (k + b1Offset) := (no (by
      simp only [beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (size_lt hF)]
      exact hz)).trans rfl
    refine exec_at (infix_of b1_in_code (by simp [b1]) hp) run_b1 hwf0 hpc1 hm0' fun s hm' hpc' ↦ ?_
    have hc := hc0.step hF.stack hm0' hm' hwf0 rfl (after_eq run_b1 ▸ b1_ok)
    have hR : Regs f m0 0 s.data := by
      refine ⟨hc, by omega, ?_, ?_, ?_, ?_, hm'.regs .X27 _ rfl, ?_, ?_⟩
      · exact UInt64.toBitVec_inj.mp ((hm'.regs .X20 _ rfl).trans (hm0.regs .X4 _ rfl))
      · exact UInt64.toBitVec_inj.mp ((hm'.regs .X21 _ rfl).trans (hm0.regs .X3 _ rfl))
      · exact (hm'.regs .X22 _ rfl).trans ((hm0.regs .X2 _ rfl).trans es)
      · exact (hm'.regs .X23 _ rfl).trans (hm0.regs .X1 _ rfl)
      · exact UInt64.toBitVec_inj.mp (hm'.regs .X29 _ rfl)
      · rw [sumAcc_zero]
        change (⟨s.data.regs.getXReg .X26, s.data.regs.getXReg .X25, s.data.regs.getXReg .X24⟩ : EW) = ⟨0, 0, 0⟩
        rw [UInt64.toBitVec_inj.mp ((hm'.regs .X26 _ rfl).trans rfl),
          UInt64.toBitVec_inj.mp ((hm'.regs .X25 _ rfl).trans rfl), UInt64.toBitVec_inj.mp ((hm'.regs .X24 _ rfl).trans rfl)]
        rfl
    refine Sym.loop (fun n s' ↦ s'.pc = Host.addrOf (k + b3Offset) ∧ ∃ i, f.size - i = n ∧
      Regs f m0 i s'.data) (fun n s' ⟨hpc, i, hn, hR'⟩ ↦ ?_)
      ⟨hpc'.trans (hp.label label_3_at), 0, Nat.sub_zero _, hR⟩
    refine Eventually.bind (head hp hinner hF hpc hR') fun st' hA ↦ ?_
    refine Eventually.mono (add_product hp hF hA) fun st'' h ↦ ?_
    rcases h with h | ⟨hpc', hR''⟩
    · exact Or.inl h
    · exact Or.inr ⟨f.size - (i + 1), by have := hR'.lt; omega, hpc', i + 1, rfl, hR''⟩

end

end NativeRustcVmArm.Layout.Evaluate

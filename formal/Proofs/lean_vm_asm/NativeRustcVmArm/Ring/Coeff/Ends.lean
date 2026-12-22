module

public import NativeRustcVmArm.Ring.Coeff.Steps
public import Bridge.NativeRustcVmArm.Code.Vm.Memcpy.Names

namespace NativeRustcVmArm.Ring.Coeff

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Ring
open NativeRustcVmArm.Vm.RingCoefficients

public section

variable [Host] {m0 m : MachineData} {k : Nat}

theorem hb {ds : List Directive} {i : Nat} (h : ds.IsInfixAt code i) (hne : ds ≠ [])
    (hp : Placed code k) : ds.IsInfixAt Host.prog (k+i) := h.trans hp.1 hne

omit [Host] in
private theorem start_wf (h : P m0) (hf : CFr m0 m) : (Env.ofMachine m [(fb m0,288)]).WF :=
  Env.wf_of ⟨⟨fun i hi ↦ hf.kept _ (h.frame.1 i hi), h.frame.2⟩, trivial⟩ (List.pairwise_singleton _ _)

private theorem start_match (h : P m0) (hf : CFr m0 m) : Match (Env.ofMachine m [(fb m0,288)]) startS m :=
  match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.st (by decide : 288 ≤ ringCoefficientsStack) (by native_decide), trivial⟩
    (by simpa [Sym.eval] using hf.sp) trivial trivial trivial trivial

theorem step_entry (hp : Placed code k) (h : P m0)
    (hs : Spec (Labels.label Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost) {R : MachineState → Prop}
    (cont : ∀ m', Head m0 0 m' → Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k+b2Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m0, Host.addrOf (k+b0Offset)⟩ := by
  have hwf : (Env.ofMachine m0 [(fb m0,288)]).WF :=
    Env.wf_of ⟨h.frame, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match (Env.ofMachine m0 [(fb m0,288)]) entryS m0 :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.st (by decide : 288 ≤ ringCoefficientsStack) (by native_decide), trivial⟩
      (by change m0.regs.SP.toBitVec = fb m0 + BitVec.ofNat 64 288; exact base_add_eq.symm)
      trivial trivial trivial trivial
  refine exec_then (hb b0_in_code (by native_decide) hp) run_b0 hwf hm fun st hm' hpc ↦ ?_
  have hf : CFr m0 st.data := Fr.ofPrologue h.hN (by native_decide) hm' hwf rfl (by native_decide) slots_le (by native_decide)
    (fun r hr ↦ by
      simp only [keep, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
  have e0 : st.data.regs.X0.toBitVec = fb m0 := by
    change (st.data.regs.getXReg .X0).toBitVec = _
    simpa [Sym.eval] using hm'.regs .X0 (.ptr 0 0) rfl
  have e1 : st.data.regs.X1.toBitVec = gA m0 := hm'.regs .X1 (.reg .X1) rfl
  have e2 : st.data.regs.X2.toNat = 192 := congrArg BitVec.toNat (hm'.regs .X2 (.lit 192) rfl)
  have hpre : MemcpyPre st.data := by
    unfold MemcpyPre
    rw [e0, e1, e2]
    exact ⟨fun i hi ↦ hf.kept _ (h.frame.1 i (by omega)), fun i hi ↦ hf.kept _ (h.g.1 i hi),
      (by have hw := h.frame.2; unfold NoWrap at *; omega), h.g.2,
      by
        have ha := apart_frame h.hN (by decide : 288 ≤ ringCoefficientsStack) h.gs
        change Apart (gA m0) 192 (fb m0) 288 at ha
        unfold Apart at *
        omega⟩
  refine call_then hpc hs hpre fun st' hpc' hq ↦ ?_
  obtain ⟨_, hcopy, hs', hsave⟩ := hq
  rw [e0, e1, e2] at hcopy
  rw [e0, e2] at hs'
  have hcop : CFr m0 st'.data := hf.callIn (N' := 0) (lo := 0) (n := 192) (outs' := fun _ ↦ False)
    h.hN (by native_decide) (by native_decide) keep_cs (fun p hp ↦ ⟨slots_le p hp, .inr (by have := slots_ge p hp; omega)⟩)
    (fun _ hx ↦ hx.elim) (fun _ hx ↦ h.off hx) hsave
    (NativeRustcVm.SameOutside.mono hs' fun _ hx ↦ .inr (.inl (by simpa using hx)))
  have hG : GG m0 0 0 st'.data := by
    intro j hj
    rw [ite_eq_right (by omega), gG_zero hj]
    have he := NativeRustcVm.ewAt_of_mapped (NativeRustcVm.Mapped.sub h.g.1 (by omega : 24*j+24≤192))
    have he' := NativeRustcVm.BytesAt.of_sameOutside he hf.same (by
      intro i hi hx
      rw [NativeRustcVm.length_ewBytes] at hi
      rw [NativeRustcVm.addr_add_add] at hx
      rcases hx with hx | hx
      · exact NativeRustcVm.Apart.not_inRange_add h.gs h.g.2 (base_noWrap h.hN) (by omega) hx
      · exact NativeRustcVm.Apart.not_inRange_add h.og.symm h.g.2 h.o.2 (by omega) hx)
    exact KeccakGkr.bytes_copy he' hcopy (by rw [NativeRustcVm.length_ewBytes]; omega)
  have h19 := (hsave.1 .X19 rfl).trans (UInt64.toBitVec_inj.mp (hm'.regs .X19 (.reg .X0) rfl))
  have h20 := (hsave.1 .X20 rfl).trans (UInt64.toBitVec_inj.mp (hm'.regs .X20 (.reg .X2) rfl))
  have h21 := (hsave.1 .X21 rfl).trans (UInt64.toBitVec_inj.mp (hm'.regs .X21 (.ptr 0 0) rfl))
  rw [Nat.add_assoc, b0_next] at hpc'
  refine exec_at (hb b1_in_code (by native_decide) hp) run_b1 (start_wf h hcop) hpc' (start_match h hcop) fun st'' hm'' hpc'' ↦ ?_
  have hfr := hcop.ofBlock (start_match h hcop) hm'' (start_wf h hcop) rfl rfl rfl (fun r hr ↦ by
    simp only [keep, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, rfl⟩)
  have hmem := hm''.dmem_eq (start_wf h hcop) rfl
  have hh : Head m0 0 st''.data := {
    fr := hfr
    lt := by native_decide
    x19 := by
      rw [hm''.regs .X19 (.reg .X19) rfl]
      change (st'.data.regs.getXReg .X19).toBitVec = fA m0 + BitVec.ofNat 64 0
      rw [NativeRustcVm.addr_add_zero]
      exact congrArg UInt64.toBitVec h19
    x20 := by
      rw [hm''.regs .X20 (.bin .add .W64 (.reg .X20) (.lit 96)) rfl]
      simp only [Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64, Env.ofMachine_regs]
      rw [congrArg UInt64.toBitVec h20]
      simp [rowA, oA]
      rfl
    x21 := by simpa [Sym.eval, Env.ofMachine_regs, h21] using hm''.regs .X21 (.reg .X21) rfl
    x22 := congrArg BitVec.toNat (hm''.regs .X22 (.lit 8) rfl)
    g := fun j hj ↦ by rw [hmem]; exact hG j hj
    out := by
      change NativeRustcVm.EWsAt _ _ ((rcAt (fl m0) (gl m0).toArray 0).1.toList ++ [])
      rw [rcAt_zero, List.append_nil]
      exact NativeRustcVm.ewsAt_nil _ _ }
  have hpc'' : st''.pc = Host.addrOf (k+b1Offset+b1.length) := hpc''
  rw [Nat.add_assoc, b1_next] at hpc''
  cases st'' with
  | mk d pc => cases hpc''; exact cont d hh

theorem step_tail {p : Nat} (h : P m0) (hp : Placed code k) (b : SqD m0 p 7 m) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k+b2Offset) ∧ Head m0 (p+1) st.data) ∨
      (st.pc = Host.addrOf (k+b19Offset) ∧ Done m0 st.data)) ⟨m, Host.addrOf (k+b18Offset)⟩ := by
  refine exec_then (hb b18_in_code (by native_decide) hp) run_b18 (body_wf h b.toBody) (body_match h b.toBody) fun st hm hpc ↦ ?_
  have hf := body_block h b.toBody hm rfl (by native_decide) (flo := 168) (fhi := 192) (olo := 192) (ohi := 192)
    (by native_decide) (by native_decide) (by native_decide)
  have hg := commit_g h (by decide : 7 < 8) b hm (xs := []) rfl (by simp)
  have hwin : ∀ w ∈ copy3 0 168 192, window 168 192 192 192 w := fun w hw ↦
    Or.inl ⟨(copy_window hw).1, .inl (copy_window hw).2⟩
  have ho : Produced m0 p 8 st.data := out_block h b.toBody hm hwin (by native_decide)
    (by rw [produced_len b.lt]; omega) (by rw [produced_len b.lt]; have := b.lt; omega) b.out
  unfold Produced at ho
  rw [← rc_succ_fst b.lt] at ho
  have z : ((Sym.reg .X22).eval (envB m0 p m)).toNat = 8 - p := b.x22
  change st.pc = (if _ then Labels.label label_1 else Host.addrOf (k+b18Offset+b18.length)) at hpc
  have hh : ((SBool.cmp .eq .W64 (.reg .X22) (.lit 1)).not.eval (envB m0 p m)) = decide (p+1 < 8) := by
    simp only [SBool.eval, CmpOp.apply, Sym.low_W64]
    have hz : (Sym.reg .X22).eval (envB m0 p m) = BitVec.ofNat 64 (8-p) := by
      apply BitVec.eq_of_toNat_eq
      rw [z, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hz]
    change (!(BitVec.ofNat 64 (8-p) == BitVec.ofNat 64 1)) = decide (p+1 < 8)
    have hlt := b.lt
    interval_cases p <;> native_decide
  rw [hh] at hpc
  by_cases hn : p+1 < 8
  · have hlabel : Labels.label label_1 = Host.addrOf (k+b2Offset) := hp.label label_1_at
    have hpc' : st.pc = Host.addrOf (k+b2Offset) := by simpa [hn, hlabel] using hpc
    refine .done _ (.inl ⟨hpc', ?_⟩)
    refine ⟨⟨hf, hn, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [hm.regs .X19 (.bin .add .W64 (.reg .X19) (.lit 24)) rfl]
      simp only [Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64, Env.ofMachine_regs, b.x19]
      rw [NativeRustcVm.addr_add_add]
      exact congrArg (fun n ↦ fA m0 + BitVec.ofNat 64 n) (Nat.mul_succ 24 p).symm
    · rw [hm.regs .X20 (.ptr 1 288) rfl]
      simp only [Sym.eval]
      change rowA m0 p + BitVec.ofNat 64 288 = rowA m0 (p+1) + BitVec.ofNat 64 96
      rw [rowA, rowA, NativeRustcVm.addr_add_add, NativeRustcVm.addr_add_add, Nat.mul_succ, Nat.add_assoc]
    · simpa [Sym.eval] using hm.regs .X21 (.ptr 0 0) rfl
    · change ((st.data.regs.getXReg .X22).toBitVec).toNat = _
      rw [hm.regs .X22 (.bin .sub .W64 (.reg .X22) (.lit 1)) rfl]
      simp only [Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64]
      rw [NativeRustcVm.toNat_sub_ofNat]
      · change (m.regs.getXReg .X22).toNat - 1 = _
        rw [b.x22]; omega
      · change 1 ≤ (m.regs.getXReg .X22).toNat
        rw [b.x22]; omega
    · intro j hj; simpa [show j < 8 from hj] using hg j hj
    · simpa [Produced, prods] using ho
  · have he : p+1 = 8 := by have := b.lt; omega
    simp [hn, Nat.add_assoc, b18_next] at hpc
    exact .done _ (.inr ⟨hpc, hf, he ▸ ho⟩)

theorem step_exit (h : P m0) (hp : Placed code k) (b : Done m0 m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m0 ∧ RingCoefficientsPost m0 st.data)
      ⟨m, Host.addrOf (k+b19Offset)⟩ := by
  have hwf := start_wf h b.fr
  refine exec_then (hb b19_in_code (by native_decide) hp) run_b19 hwf (start_match h b.fr) fun st hm hpc ↦ ?_
  obtain ⟨hr, hs⟩ := b.fr.exit hm hwf (by native_decide)
  have hd := hm.dmem_eq hwf rfl
  refine .done _ ⟨hpc.trans hr, ?_, ?_, hs⟩
  · rw [hd]
    have he := rcAt_length (fl m0) (gl m0).toArray
    rw [fl_length] at he
    exact he ▸ b.out
  · intro a ha
    rw [hd]
    exact b.fr.same a (fun h ↦ ha (h.elim Or.inr Or.inl))

end

end NativeRustcVmArm.Ring.Coeff

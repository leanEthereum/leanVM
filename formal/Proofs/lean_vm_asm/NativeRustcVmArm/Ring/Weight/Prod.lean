module

public import Bridge.NativeRustcVmArm.Code.Vm.EWMul.Names
public import NativeRustcVmArm.Ring.Weight.Square

/-! Each turn folds multiplication by `1 + power + challenge` into the scratch coefficient. -/

namespace NativeRustcVmArm.Ring.Weight

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Vm.RingWeight
open NativeRustcVmArm.Arrays (after)
open NativeRustcVm (EWAt)

set_option linter.concreteInstances false

@[expose] public section

abbrev MulSpec [Host] := Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost

structure Product (m0 : MachineData) (P : Array EW) (c : EW) (ref : MachineData)
    (i : Nat) (m : MachineData) : Prop where
  fr : WFr m0 m
  args : Meta m0 m
  powers : PowAt m0 m.dmem (P.getD · 0)
  coeff : EWAt m.dmem (atF m0 904) (prodPart P (qL m0) c i)
  sum : total m = total ref
  idx : m.regs.X28 = ref.regs.X28

structure ProdI (m0 : MachineData) (P : Array EW) (c : EW) (ref : MachineData)
    (i : Nat) (m : MachineData) : Prop extends Product m0 P c ref i m where
  pw : m.regs.X22.toBitVec = slotA m0 i
  q : m.regs.X29.toBitVec = atA m0.regs.X3 i
  n : m.regs.X27.toBitVec = BitVec.ofNat 64 (limit m0-i)

end

public section

variable [Host] {k : Nat} {m0 : MachineData}

private theorem stepProduct (hp : Placed code k) (h : RingWeightPre m0) (hmul : MulSpec)
    {P : Array EW} (hP : P.size = nR m0) {c : EW} {ref : MachineData} {R : MachineState → Prop}
    (cont : ∀ m, Product m0 P c ref (limit m0) m → Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k+b9Offset)⟩)
    (i : Nat) (m : MachineData) (hi : i < limit m0) (hI : ProdI m0 P c ref i m) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k+b7Offset)⟩ := by
  have hn := n36 h
  have hil : i < nR m0 := Nat.lt_of_lt_of_le hi (Nat.min_le_left ..)
  have hiq : i < m0.regs.X4.toNat := Nat.lt_of_lt_of_le hi (Nat.min_le_right ..)
  have hlim : limit m0 ≤ nR m0 := Nat.min_le_left ..
  have hf := hI.fr
  have hF := match_frame h hf
  have hwF := wf_frame h hf
  have hA : (b7.take 2).IsInfixAt b7 0 := ⟨b7.drop 2, by simp⟩
  have hkA := hb (show (b7.take 2).IsInfixAt code b7Offset from hA.trans b7_in_code (by native_decide)) (by native_decide) hp
  refine exec_then hkA run_b7_first hwF hF fun st0 hm0 hpc0 ↦ ?_
  have hf0 : WFr m0 st0.data := hf.ofBlock hF hm0 hwF rfl rfl rfl (fun _ hr ↦ False.elim (List.not_mem_nil hr))
  have hd0 : st0.data.dmem = m.dmem := hm0.dmem_eq hwF rfl
  have preserve0 (r : XReg) (hr : r ≠ .X8) : st0.data.regs.getXReg r = m.regs.getXReg r := by
    apply reg_of hm0 (v := .reg r) ?_ rfl
    cases r <;> first | rfl | exact False.elim (hr rfl)
  have hc := NativeRustcVm.ewOf_of_ewAt hI.coeff
  have hx8 : st0.data.regs.X8.toBitVec = (prodPart P (qL m0) c i).c0.toBitVec := by
    change (st0.data.regs.getXReg .X8).toBitVec = _
    rw [hm0.regs .X8 (.load 0 904 8) rfl, load_c0 rfl, hc]
  let rs := [(atF m0 912,80),(slotA m0 i,24),(atA m0.regs.X3 i,24)]
  have hq := h.2.2.2.1
  have hwf : (Env.ofMachine st0.data rs).WF := wf_three
    (frame_win h hf0 (by native_decide) (by native_decide)) (frame_win h hf0 (by omega) (by native_decide))
    (arg_win hf0 hq.1 (by omega) (by native_decide)) (scratchApart h hil)
    (win_apart h hq.2 hq.1.2 (by omega) (by native_decide) (by native_decide)).symm
    (win_apart h hq.2 hq.1.2 (by omega) (by native_decide) (by omega)).symm
  have hm : Match (Env.ofMachine st0.data rs) prodS st0.data :=
    match_ofMachine ⟨rfl,fun _ ↦ scratchAlign h,rfl,nofun,rfl,nofun,trivial⟩ (scratchSP hf0)
      ⟨by change (st0.data.regs.getXReg .X22).toBitVec = slotA m0 i + 0#64
          rw [preserve0 .X22 (by native_decide),BitVec.add_zero]; exact hI.pw,
       by change (st0.data.regs.getXReg .X29).toBitVec = atA m0.regs.X3 i + 0#64
          rw [preserve0 .X29 (by native_decide),BitVec.add_zero]; exact hI.q,trivial⟩ trivial trivial trivial
  simp only [PcOk] at hpc0
  have hB : (b7.drop 2).IsInfixAt b7 2 := ⟨[], by simp⟩
  have hkB := hb (hB.trans b7_in_code (by native_decide)) (by native_decide) hp
  rw [show k+b7Offset+(b7.take 2).length = k+(b7Offset+2) by rw [Nat.add_assoc]; rfl] at hpc0
  refine exec_at hkB run_b7_rest hwf hpc0 hm fun st hm' hpc ↦ ?_
  have hW : ∀ w ∈ (after (b7.drop 2) prodS).mem, w.r = 0 ∧ w.off+w.n ≤ 80 := by native_decide
  have hf' := blockFr h hf0 hm hm' hwf rfl (r := 0) (lo := 912) rfl (by native_decide) (by native_decide) hW
  have hs' := blockSame h hm' hwf (r := 0) (lo := 912) rfl (by native_decide) hW
  have e0 : st.data.regs.X0.toBitVec = atF m0 904 := by
    change (st.data.regs.getXReg .X0).toBitVec = _
    rw [hm'.regs .X0 (.ptr 0 (-8)) rfl]
    change fb m0 + 912#64 + BitVec.ofInt 64 (-8) = fb m0 + 904#64
    rw [BitVec.add_assoc]; rfl
  have e1 : st.data.regs.X1.toBitVec = atF m0 928 := by
    change (st.data.regs.getXReg .X1).toBitVec = _
    rw [hm'.regs .X1 (.ptr 0 16) rfl]
    exact atF_add 912 16
  have e2 : st.data.regs.X2.toBitVec = atF m0 968 := by
    change (st.data.regs.getXReg .X2).toBitVec = _
    rw [hm'.regs .X2 (.ptr 0 56) rfl]
    exact atF_add 912 56
  have harg1 : EWAt st.data.dmem (atF m0 928) (prodPart P (qL m0) c i) := by
    rw [← atF_add 912 16]
    apply ew_write hm' (r := 0) (o := 16) rfl (by native_decide) (s₀ := .reg .X8)
      (s₁ := .load 0 0 8) (s₂ := .load 0 8 8) (by native_decide) (by native_decide) (by native_decide)
    · exact hx8
    · apply load_word (env := Env.ofMachine st0.data rs) (r := 0) (off := 0)
      change NativeRustcVm.WordAt st0.data.dmem (atF m0 912 + BitVec.ofNat 64 0) _
      rw [hd0,NativeRustcVm.addr_add_zero, ← atF_add 904 8]
      exact (NativeRustcVm.ewAt_iff.mp hI.coeff).2.1
    · apply load_word (env := Env.ofMachine st0.data rs) (r := 0) (off := 8)
      change NativeRustcVm.WordAt st0.data.dmem (atF m0 912 + BitVec.ofNat 64 8) _
      rw [hd0,atF_add, ← atF_add 904 16]
      exact (NativeRustcVm.ewAt_iff.mp hI.coeff).2.2
  have hpv : NativeRustcVm.ewOf st0.data.dmem (slotA m0 i) = P.getD i 0 := by
    rw [hd0]; exact NativeRustcVm.ewOf_of_ewAt (hI.powers i hil)
  have hqv : NativeRustcVm.ewOf st0.data.dmem (atA m0.regs.X3 i) = (qL m0).getD i 0 := elem_q h hf0 hiq
  have pp : rs[1]? = some (slotA m0 i,24) := rfl
  have pq : rs[2]? = some (atA m0.regs.X3 i,24) := rfl
  have harg2 : EWAt st.data.dmem (atF m0 968) (1 + P.getD i 0 + (qL m0).getD i 0) := by
    rw [← atF_add 912 56]
    apply ew_write hm' (r := 0) (o := 56) rfl (by native_decide)
      (s₀ := .bin .eor .W64 (.bin .eor .W64 (.load 1 0 8) (.load 2 0 8)) (.lit 1))
      (s₁ := .bin .eor .W64 (.load 2 8 8) (.load 1 8 8))
      (s₂ := .bin .eor .W64 (.load 2 16 8) (.load 1 16 8))
      (by native_decide) (by native_decide) (by native_decide)
    · have hp0 := load_c0 (m := st0.data) pp 0
      have hq0 := load_c0 (m := st0.data) pq 0
      rw [NativeRustcVm.addr_add_zero,hpv] at hp0
      rw [NativeRustcVm.addr_add_zero,hqv] at hq0
      simp only [Sym.eval] at hp0 hq0
      simp only [Sym.eval,eval_xor,hp0,hq0]
      change _ = (1#64 ^^^ (P.getD i 0).c0.toBitVec) ^^^ ((qL m0).getD i 0).c0.toBitVec
      rw [BitVec.xor_comm _ 1#64, BitVec.xor_assoc]
    · have hp1 := load_c1 (m := st0.data) pp 0
      have hq1 := load_c1 (m := st0.data) pq 0
      rw [NativeRustcVm.addr_add_zero,hpv] at hp1
      rw [NativeRustcVm.addr_add_zero,hqv] at hq1
      simp only [Sym.eval] at hp1 hq1
      simp only [Sym.eval,eval_xor,hp1,hq1]
      change _ = (0#64 ^^^ (P.getD i 0).c1.toBitVec) ^^^ ((qL m0).getD i 0).c1.toBitVec
      rw [BitVec.zero_xor,BitVec.xor_comm]
    · have hp2 := load_c2 (m := st0.data) pp 0
      have hq2 := load_c2 (m := st0.data) pq 0
      rw [NativeRustcVm.addr_add_zero,hpv] at hp2
      rw [NativeRustcVm.addr_add_zero,hqv] at hq2
      simp only [Sym.eval] at hp2 hq2
      simp only [Sym.eval,eval_xor,hp2,hq2]
      change _ = (0#64 ^^^ (P.getD i 0).c2.toBitVec) ^^^ ((qL m0).getD i 0).c2.toBitVec
      rw [BitVec.zero_xor,BitVec.xor_comm]
  have hpre : EWMulPre st.data := by
    unfold EWMulPre; rw [e0,e1,e2]
    exact ⟨hf'.stackOk h.1 (by native_decide) (by native_decide), frame_win h hf' (by native_decide) (by native_decide),
      apartCall h hf' (by native_decide) (by native_decide), frame_win h hf' (by native_decide) (by native_decide),
      apartCall h hf' (by native_decide) (by native_decide), frame_win h hf' (by native_decide) (by native_decide),
      apartCall h hf' (by native_decide) (by native_decide)⟩
  refine Fr.leafIn hf' (hN h) (N' := ewMulStack) (lo := 904) (n := 24) (by native_decide) (by native_decide)
    keep_nil (by native_decide) (fun _ h ↦ h.elim) hmul hpc hpre ?_ fun m2 hf2 hpost hcs ↦ ?_
  · intro _ hq
    refine ⟨NativeRustcVm.SameOutside.mono hq.2.1 fun _ hq ↦ hq.elim ?_ Or.inl, hq.2.2⟩
    intro hq
    right; left
    change InRange (atF m0 904) 24 _
    rwa [← e0]
  rw [show k+(b7Offset+2)+(b7.drop 2).length = k+b8Offset by rw [Nat.add_assoc]; rfl]
  have hprod := hpost.1 _ _ (e1.symm ▸ harg1) (e2.symm ▸ harg2)
  rw [e0] at hprod
  have hmulEq : prodPart P (qL m0) c (i+1) =
      prodPart P (qL m0) c i * (1 + P.getD i 0 + (qL m0).getD i 0) := by
    have hl : i < P.size := hP.symm ▸ hil
    have hq : i < (qL m0).size := size_qL.symm ▸ hiq
    rw [prodPart_succ hl hq]
    simp [Array.getD,hl,hq]
  rw [← hmulEq] at hprod
  have hsm := callSame h hf' (o := 904) (n := 24) (by native_decide) (by decide : 1088 + ewMulStack ≤ ringWeightStack)
    (e0 ▸ hpost.2.1)
  have reg2 (r : XReg) (hcs' : calleeSaved r = true) (hr : r ≠ .X8) (v : Sym)
      (h0 : prodS.reg r = some v) (h1 : (after (b7.drop 2) prodS).reg r = some v) :
      m2.regs.getXReg r = m.regs.getXReg r := by
    rw [hcs r hcs', Match.reg_eq hm hm' h0 h1, preserve0 r hr]
  have h20 : m2.regs.X20 = m.regs.X20 := reg2 .X20 rfl (by native_decide) (.reg .X20) rfl rfl
  have h23 : m2.regs.X23 = m.regs.X23 := reg2 .X23 rfl (by native_decide) (.reg .X23) rfl rfl
  have h24 : m2.regs.X24 = m.regs.X24 := reg2 .X24 rfl (by native_decide) (.reg .X24) rfl rfl
  have h26 : m2.regs.X26 = m.regs.X26 := reg2 .X26 rfl (by native_decide) (.reg .X26) rfl rfl
  have h28 : m2.regs.X28 = m.regs.X28 := reg2 .X28 rfl (by native_decide) (.reg .X28) rfl rfl
  have h22 : m2.regs.X22.toBitVec = slotA m0 i := by
    change (m2.regs.getXReg .X22).toBitVec = _
    rw [reg2 .X22 rfl (by native_decide) (.ptr 1 0) rfl rfl]; exact hI.pw
  have h29 : m2.regs.X29.toBitVec = atA m0.regs.X3 i := by
    change (m2.regs.getXReg .X29).toBitVec = _
    rw [reg2 .X29 rfl (by native_decide) (.ptr 2 0) rfl rfl]; exact hI.q
  have h27 : m2.regs.X27.toBitVec = BitVec.ofNat 64 (limit m0-i) := by
    change (m2.regs.getXReg .X27).toBitVec = _
    rw [reg2 .X27 rfl (by native_decide) (.reg .X27) rfl rfl]; exact hI.n
  have hargs : Meta m0 m2 := by
    have h0 : Meta m0 st0.data := ⟨(preserve0 .X20 (by native_decide)).trans hI.args.x20,
      hd0.symm ▸ hI.args.bytes, hd0.symm ▸ hI.args.count⟩
    have h1 : Meta m0 st.data := h0.frame (reg_of hm' (r := .X20) (v := .reg .X20) rfl rfl) hs' (by native_decide)
    exact h1.frame (hcs .X20 rfl) hsm (by native_decide)
  have hpow : PowAt m0 m2.dmem (P.getD · 0) := fun j hj ↦
    hsm.ew (hs'.ew (hd0.symm ▸ hI.powers j hj) (by omega) (.inl (by omega))) (by omega) (.inl (by omega))
  refine exec_then (hb b8_in_code (by simp [b8]) hp) run_b8 (Env.wf_nil m2) (match_regs m2) fun st3 hm3 hpc3 ↦ ?_
  have hf3 := regs_fr hf2 hm3 rfl rfl
  have hd3 : st3.data.dmem = m2.dmem := hm3.dmem_eq (Env.wf_nil m2) rfl
  have hsum : total st3.data = total ref := by
    have e23 : st3.data.regs.X23 = m2.regs.X23 := reg_of hm3 (r := .X23) (v := .reg .X23) rfl rfl
    have e24 : st3.data.regs.X24 = m2.regs.X24 := reg_of hm3 (r := .X24) (v := .reg .X24) rfl rfl
    have e26 : st3.data.regs.X26 = m2.regs.X26 := reg_of hm3 (r := .X26) (v := .reg .X26) rfl rfl
    unfold total; rw [e23,e24,e26,h23,h24,h26]; exact hI.sum
  have hD : Product m0 P c ref (i+1) st3.data := ⟨hf3,
    ⟨(reg_of hm3 (r := .X20) (v := .reg .X20) rfl rfl).trans hargs.x20,
      hd3.symm ▸ hargs.bytes,hd3.symm ▸ hargs.count⟩,hd3.symm ▸ hpow,hd3.symm ▸ hprod,hsum,
    ((reg_of hm3 (r := .X28) (v := .reg .X28) rfl rfl).trans h28).trans hI.idx⟩
  have hc' : (SBool.not (.cmp .eq .W64 (.reg .X27) (.lit 1))).eval (Env.ofMachine m2 []) =
      decide (i+1 ≠ limit m0) := by
    simp only [SBool.eval,CmpOp.apply,low_W64,Sym.eval,Env.ofMachine_regs]
    change Bool.not (m2.regs.X27.toBitVec == BitVec.ofNat 64 1) = _
    rw [h27,beq_nat (by omega) (by native_decide)]
    by_cases he : i+1 = limit m0 <;> simp [he,show limit m0-i = 1 ↔ i+1 = limit m0 by omega]
  simp only [PcOk,hc',decide_eq_true_eq] at hpc3
  by_cases he : i+1 = limit m0
  · rw [ite_eq_right (not_not_intro he), show k+b8Offset+b8.length = k+b9Offset by rw [Nat.add_assoc,b8_next]] at hpc3
    exact at_pc hpc3 (cont _ (he ▸ hD))
  · rw [ite_eq_left he, hp.label (j := b7Offset) label_6_at] at hpc3
    refine at_pc hpc3 (stepProduct hp h hmul hP cont (i+1) st3.data (by omega) ⟨hD,?_,?_,?_⟩)
    · change (st3.data.regs.getXReg .X22).toBitVec = _
      rw [hm3.regs .X22 _ rfl]
      simp only [Sym.eval,Env.ofMachine_regs,eval_add]
      change m2.regs.X22.toBitVec + 24#64 = _
      rw [h22,slot_next]
    · change (st3.data.regs.getXReg .X29).toBitVec = _
      rw [hm3.regs .X29 _ rfl]
      simp only [Sym.eval,Env.ofMachine_regs,eval_add]
      change m2.regs.X29.toBitVec + 24#64 = _
      rw [h29,arg_next]
    · change (st3.data.regs.getXReg .X27).toBitVec = _
      rw [hm3.regs .X27 _ rfl]
      simp only [Sym.eval,Env.ofMachine_regs,eval_sub]
      change m2.regs.X27.toBitVec - BitVec.ofNat 64 1 = _
      rw [h27,subNat (by omega) (by omega),show limit m0-i-1 = limit m0-(i+1) by omega]
termination_by limit m0-i

/-- The nonempty common prefix's complete product. -/
theorem productLoop (hp : Placed code k) (h : RingWeightPre m0) (hmul : MulSpec)
    {P : Array EW} (hP : P.size = nR m0) {c : EW} {m : MachineData} (hI : ProdI m0 P c m 0 m)
    (hn : 0 < limit m0) {R : MachineState → Prop}
    (cont : ∀ m', Product m0 P c m (limit m0) m' →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k+b9Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k+b7Offset)⟩ :=
  stepProduct hp h hmul hP cont 0 m hn hI

end

end NativeRustcVmArm.Ring.Weight

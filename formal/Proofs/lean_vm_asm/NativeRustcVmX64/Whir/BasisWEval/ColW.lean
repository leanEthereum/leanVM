module

public import NativeRustcVmX64.Whir.BasisWEval.Col

/-! Read the selected column's point and placement, and add its scaled cubic weight. -/

namespace NativeRustcVmX64.Whir.BasisWEval

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Whir NativeRustcVm.Layout
open NativeRustcVmX64.Transcript NativeRustcVmX64.Vm.BasisWEval
open NativeRustcVmX64.KeccakGkr (label_of_infix)
open NativeRustcVm.Transcript (off off_add off_zero toNat_off)
open LeanVM.Protocol.Verifier (Placement)

public section

variable [Host] {k : Nat} {m0 : MachineData} {ba : BasisAddrs} {b : BasisW} {v : Vals}

private theorem In.cw_wf (h : In m0 ba b v) {d : MachineData} {ret : BitVec 64}
    (hf : Fb m0 24 d) {i c : Nat} (hi : i < v.cs.size) (hc : c < columnCountW) :
    (envB m0 d [(cA ba i, 904), (pA ba c, 24), (ba.layout, 24)] ret).WF := by
  have hL := h.layoutIn
  have hC := h.claimsIn
  have hle : v.cs.size ≤ 160 := h.claims.len_le
  have hci : 8 + 904 * i + 904 ≤ claimsBytes := by rw [claimsBytes_eq]; omega
  have hli : 128 + 24 * c + 24 ≤ layoutBytes := by unfold layoutBytes placementBytes; omega
  have hcp : NativeRustcVm.Apart (cA ba i) 904 (pA ba c) 24 :=
    Apart.symm' (apart_sub h.aparts.2.2.2 hL.1.2 hC.1.2 hli hci)
  have hcL : NativeRustcVm.Apart (cA ba i) 904 ba.layout 24 := by
    simpa only [off_zero, cA] using Apart.symm' (apart_sub (o := 0) h.aparts.2.2.2 hL.1.2 hC.1.2
      (by decide : 0 + 24 ≤ layoutBytes) hci)
  have hpL : NativeRustcVm.Apart (pA ba c) 24 ba.layout 24 := by
    have hn : ba.layout.toNat + layoutBytes ≤ 2 ^ 64 := hL.1.2
    have he := toNat_off (b := ba.layout) (j := 128 + 24 * c) (by omega)
    exact .inr (by change ba.layout.toNat + 24 ≤ (off ba.layout (128 + 24 * c)).toNat; rw [he]; omega)
  refine h.wf hf.frame.kept ?_ ?_
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact h.claimIn hi
    · exact h.placeIn hc
    · exact WhirIn.mono' hL (show 24 ≤ layoutBytes by native_decide)
  · refine .cons ?_ (List.pairwise_pair.mpr hpL)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hcp
    · exact hcL

/-- The selected placement calls 'column_weight', then multiplies its successful result. -/
theorem col_weight (hp : Placed code k) (h : In m0 ba b v)
    (hcw : Spec (Labels.label NativeRustcVmX64.Vm.ColumnWeight.entryLabel) ColumnWeightPre ColumnWeightPost)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost) {i : Nat} {pl : Placement}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b16Offset)) (ha : A16 m0 ba b v i pl st.data)
    {R : MachineState → Prop}
    (cont : ∀ st' : MachineState, st'.pc = Host.addrOf (k + b10Offset) →
      Mid m0 ba b v i (i + 1) st'.data → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hf := ha.outer.base.fr
  have hi := ha.ilt
  let col := v.cs[i].column
  have hc : col < columnCountW := by
    by_contra! hge
    have hnone : (v.L.placements[col]?).getD none = none :=
      getD_ge (by rw [h.layout.placements_size]; exact hge)
    have hn : (none : Option Placement) = some pl := hnone.symm.trans ha.hpl
    cases hn
  have hpp := h.placeAt hf hc
  have epl := getD_lt (L := v.L) (c := col) (by rw [h.layout.placements_size]; exact hc)
  rw [← epl, ha.hpl] at hpp
  have hcl := h.claimAt hf hi
  have hLa := h.layoutAt hf
  let env := envB m0 st.data [(cA ba i, 904), (pA ba col, 24), (ba.layout, 24)]
    (Host.addrOf (k + b16Offset + b16.length)).toBitVec
  have hwf : env.WF := h.cw_wf hf hi hc
  have pa : pentSym.eval env = pA ba col := by
    change env.regs .rsi + env.regs .rax * 8#64 = _
    rw [show env.regs .rsi = _ from ha.rsi, show env.regs .rax = _ from ha.rax]
    exact pA_eval ba col
  have hm : Match env cwS st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hf.frame.rsp_eval, ha.r14, trivial⟩
      trivial trivial ⟨pa.trans (eval_ptr (i := 2) rfl).symm,
        ha.outer.base.w72.load.trans (eval_ptr (i := 3) rfl).symm, trivial⟩
  have plen : v.cs[i].point.toList.length ≤ 36 := hcl.point.1
  have len64 : v.cs[i].point.toList.length < 2 ^ 64 := by omega
  have l8 : env.load 1 8 8 = v.cs[i].point.toList.length.toUInt64.toBitVec :=
    load_ofMachine (r := 1) (o := 8) rfl hcl.point.2.1
  have l16 : env.load 3 16 8 = v.L.stackLog.toUInt64.toBitVec :=
    load_ofMachine (r := 3) (o := 16) rfl hLa.stack_log
  obtain ⟨hmid, hws, hmiss, hk, hr14, hrbx, hrdi, hrsi, hrdx, hrcx, hr8, hr9, w8, w16⟩ := ok_b16
  refine at_pc hpc (h.block hf hwf (inf hp b16_in_code (by simp [b16])) exit_b16 (fun _ _ ↦ rfl)
    hm hmid (fun w hw ↦ (hws w hw).1) fun st1 hm1 hc1 hf1 ↦ ?_)
  have b1 := ha.outer.base.block hf1 hwf hm1 hmid hmiss (by simp) (by simp) (by simp)
  have o1 := ha.outer.block b1 hwf hm1 hmid hmiss (by simp) (by simp) (by simp)
  have s1 := ha.scale.block hwf hm1 hmid (by native_decide) hmiss (by simp) (by simp) (by simp)
  have hb : CmpOp.apply .ult .W64 (v.cs[i].point.toList.length.toUInt64.toBitVec) 37#64 = true := by
    simp only [CmpOp.apply, low_W64, ult_ofNat (by decide : 37 < 2 ^ 64), toNat_bv_toUInt64 len64]
    exact decide_eq_true (by omega)
  have e8 : reg st1.data .r8 = v.cs[i].point.toList.length.toUInt64.toBitVec := by
    rw [reg_eval hm1 hr8]; change r816.eval env = _
    simp only [r816, Sym.eval, SBool.eval, l8, hb, Bool.not_true, Bool.false_eq_true, ite_false]
  have ecx : reg st1.data .rcx = off (cA ba i) 16 := by
    rw [reg_eval hm1 hrcx]; change rcx16.eval env = _
    simp only [rcx16, Sym.eval, SBool.eval, l8, hb, ite_true]
    rfl
  have edi := (reg_eval hm1 hrdi).trans (eval_ptr0 200)
  have esi := (reg_eval hm1 hrsi).trans (load_ofMachine (r := 2) (o := 8) rfl hpp.2.2.2.1)
  have edx := (reg_eval hm1 hrdx).trans (load_ofMachine (r := 2) (o := 16) rfl hpp.2.2.2.2)
  have e9 := (reg_eval hm1 hr9).trans l16
  have a0 : stackArg st1.data 0 = reg m0 .rdx :=
    stackArg_of hf1 (FW.wrote hm1 (by native_decide) w8 ha.outer.base.w40.load)
  have a1 : stackArg st1.data 1 = reg m0 .rcx :=
    stackArg_of hf1 (FW.wrote hm1 (by native_decide) w16 ha.outer.base.w48.load)
  have hle : 336 + columnWeightStack ≤ basisWEvalStack := stack_le.2.2.1
  have hpre : ColumnWeightPre st1.data := by
    refine ⟨h.stackOk_at hf1 (by native_decide) hle, h.argsOk hf1, ?_, ?_, ?_, ?_⟩
    · unfold SliceOk
      rw [ecx, e8, toNat_bv_toUInt64 len64]
      exact h.argIn hf1 (by native_decide) hle (WhirIn.sub (h.claimIn hi) (by omega))
    · rw [a0, a1]; exact h.argIn hf1 (by native_decide) hle h.point
    · rw [edi]; exact h.optOut hf1 hle
    · rw [e8, toNat_bv_toUInt64 len64]; omega
  refine Fr.call (c := 0) (Nc := columnWeightStack) (lo := 200) (len := 32)
    (X := NativeRustcVm.InRange (off (fb m0) 200) 32) h.stackOk N_ge (by native_decide) hle slots_c0 (by native_decide)
    (fun _ hx ↦ hx.elim) (fun _ hx ↦ .inr hx) hcw hf1 hc1 hpre
    (fun _ hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.1 (fun _ hq ↦ by
      rw [edi] at hq; exact hq.elim Or.inr Or.inl), hq.2.2⟩) fun m2 hf2 hq2 hk2 hs2 ↦ ?_
  let w := eqEval (stackPoint pl v.cs[i].point v.L.stackLog) (xpt m0)
  have hfit : (reg st1.data .r8).toNat + ((reg st1.data .r9).toNat - (reg st1.data .rsi).toNat)
      ≤ stackPointOut := by
    rw [e8, e9, toNat_bv_toUInt64 len64, toNat_bv_toUInt64 hLa.stack_log_lt]
    have := h.log
    unfold stackPointOut; omega
  have ep : placementArg st1.data = pl := placementArg_eq ⟨hpp.2.1, hpp.2.2.1⟩ esi edx
  have ept : slice st1.data (reg st1.data .rcx) (reg st1.data .r8) = v.cs[i].point := by
    have hpt := (h.claimAt hf1 hi).point.2.2
    rw [off_add] at hpt
    unfold slice
    rw [ecx, e8, toNat_bv_toUInt64 len64, NativeRustcVm.ewsOf_of_ewsAt hpt, Array.toArray_toList]
  have ex := h.xpt_eq hf1 a0 a1
  have hq := hq2.1
  simp only [hfit, ite_true] at hq
  rw [ep, ept, ex, e9, toNat_bv_toUInt64 hLa.stack_log_lt, edi] at hq
  have hout : NativeRustcVm.Transcript.OptEWAt m2.dmem (off (fb m0) 200) (some w) := hq
  obtain ⟨tag, weight⟩ := optSome hout
  have o2 := o1.call hf2 hk2 (by native_decide) (by native_decide) (by native_decide)
  have sc2 := s1.call hk2 (by native_decide) (by native_decide) (.inl (by native_decide))
  have f2 := (ha.w56.block hwf hm1 hmid (by native_decide) (by native_decide)).call hk2
    (by native_decide) (by native_decide) (.inl (by native_decide))
  have cs2 r hr hcs := (hs2 r hcs).trans (keeps_reg hm1 hk hr)
  have r142 : reg m2 .r14 = off (cA ba i) 16 := (hs2 .r14 rfl).trans (reg_eval hm1 hr14)
  have rbx2 := (hs2 .rbx rfl).trans ((reg_eval hm1 hrbx).trans ha.rsi)
  rw [show k + b16Offset + b16.length = k + b17Offset by rw [Nat.add_assoc, b16_next]]
  obtain ⟨m7, mem7, hk7⟩ := ok_b17
  have wf7 := h.wf0 hf2 (ret := 0)
  refine h.block hf2 wf7 (inf hp b17_in_code (by simp [b17])) exit_b17 nofun
    (match_body hf2 ⟨rfl, trivial⟩) m7 (h0_of_nil mem7) fun st3 hm3 hc3 hf3 ↦ ?_
  simp only [PcOk, tag_false tag, Bool.false_eq_true, ite_false] at hc3
  have o3 := o2.nil hf3 wf7 hm3 mem7
  have f3 := f2.nil wf7 hm3 mem7
  have wf3 := hm3.dmem_eq wf7 mem7
  have sc3 : FE m0 st3.data 176 (sAt b.scales (ws v (xpt m0) i).size) := by unfold FE; rw [wf3]; exact sc2
  have wt3 : FE m0 st3.data 208 w := by unfold FE; rw [wf3]; exact weight
  obtain ⟨t0, t1, t2⟩ := wt3.words
  obtain ⟨m8, ws8, miss8, hk8, di8, si8, dx8, w0, w1, w2⟩ := ok_b18
  have wf8 := h.wf0 hf3 (ret := (Host.addrOf (k + b18Offset + b18.length)).toBitVec)
  refine at_pc (hc3.trans (by rw [Nat.add_assoc, b17_next]))
    (h.block hf3 wf8 (inf hp b18_in_code (by simp [b18])) exit_b18 (fun _ _ ↦ rfl)
      (match_body hf3 ⟨rfl, trivial⟩) m8 (fun w hw ↦ (ws8 w hw).1) fun st4 hm4 hc4 hf4 ↦ ?_)
  have b4 := o3.base.block hf4 wf8 hm4 m8 miss8 (by simp) (by simp) (by simp)
  have o4 := o3.block b4 wf8 hm4 m8 miss8 (by simp) (by simp) (by simp)
  have f4 := f3.block wf8 hm4 m8 (by native_decide) (by native_decide)
  have msc8 : missWs [176, 184, 192] (after b18 (bodyS 24)) = true := by rw [after_eq run_b18]; native_decide
  have e4 := sc3.block wf8 hm4 m8 (by native_decide) msc8 (by simp) (by simp) (by simp)
  have w4 := FE.wrote hm4 (by native_decide) w0 w1 w2 t0.load t1.load t2.load
  refine h.mul_call hmul hc4 hf4 (o := 104) (a := 176) (b' := 264) (by native_decide) (by native_decide) (by native_decide)
    ((reg_eval hm4 di8).trans (eval_ptr0 104)) ((reg_eval hm4 si8).trans (eval_ptr0 176))
    ((reg_eval hm4 dx8).trans (eval_ptr0 264)) e4 w4 fun m5 hf5 hp5 hk5 hs5 ↦ ?_
  have o5 := o4.call hf5 hk5 (by native_decide) (by native_decide) (by native_decide)
  have f5 := f4.call hk5 (by native_decide) (by native_decide) (.inl (by native_decide))
  have kr r hr hcs := (hs5 r hcs).trans ((keeps_reg hm4 hk8 hr).trans (keeps_reg hm3 hk7 hr))
  have r155 := (kr .r15 (by simp) rfl).trans ((cs2 .r15 (by simp) rfl).trans ha.r15)
  have r135 := (kr .r13 (by simp) rfl).trans ((cs2 .r13 (by simp) rfl).trans ha.r13)
  have rbp5 := (kr .rbp (by simp) rfl).trans ((cs2 .rbp (by simp) rfl).trans ha.rbp)
  have r125 := (kr .r12 (by simp) rfl).trans ((cs2 .r12 (by simp) rfl).trans ha.r12)
  have r145 := (kr .r14 (by simp) rfl).trans r142
  have rbx5 := (kr .rbx (by simp) rfl).trans rbx2
  rw [show k + b18Offset + b18.length = k + b19Offset by rw [Nat.add_assoc, b18_next]]
  obtain ⟨m9, ws9, miss9, hk9, rsi9, rcx9, r159, r139, w56⟩ := ok_b19
  have wf9 := h.wf0 hf5 (ret := 0)
  refine h.block hf5 wf9 (inf hp b19_in_code (by simp [b19])) exit_b19 nofun
    (match_body hf5 ⟨rfl, trivial⟩) m9 (fun w hw ↦ (ws9 w hw).1) fun st6 hm6 hc6 hf6 ↦ ?_
  have b6 := o5.base.block hf6 wf9 hm6 m9 miss9 (by simp) (by simp) (by simp)
  have o6 := o5.block b6 wf9 hm6 m9 miss9 (by simp) (by simp) (by simp)
  have hw : ws v (xpt m0) (i + 1) = (ws v (xpt m0) i).push w := by rw [ws_succ _ _ hi, ha.hpl]
  obtain ⟨p0, p1, p2⟩ := hp5.words
  have push := dot_push_c b.scales (ws v (xpt m0) i) w
  have sum6 : Acc m0 ba b (ws v (xpt m0) (i + 1)) st6.data := by
    rw [hw]
    exact ⟨FW.wrote hm6 (by native_decide) w56 ((xor_eval (env := envB m0 m5 [] 0) (a := .load 0 56 8) (b := .load 0 104 8) f5.load p0.load).trans (congrArg UInt64.toBitVec push.1.symm)),
      (reg_eval hm6 r159).trans ((xor_eval (env := envB m0 m5 [] 0) (a := .reg .r15) (b := .load 0 112 8) r155 p1.load).trans (congrArg UInt64.toBitVec push.2.1.symm)),
      (reg_eval hm6 r139).trans ((xor_eval (env := envB m0 m5 [] 0) (a := .reg .r13) (b := .load 0 120 8) r135 p2.load).trans (congrArg UInt64.toBitVec push.2.2.symm)),
      (by rw [Array.size_push]; exact (keeps_reg hm6 hk9 (by simp)).trans rbp5)⟩
  exact cont st6 (hc6.trans (label_of_infix hp b10_in_code rfl))
    ⟨o6, sum6, hi, (keeps_reg hm6 hk9 (by simp)).trans r125,
      (keeps_reg hm6 hk9 (by simp)).trans r145, (reg_eval hm6 rsi9).trans rbx5, (reg_eval hm6 rcx9).trans o5.w32.load⟩

end

end NativeRustcVmX64.Whir.BasisWEval

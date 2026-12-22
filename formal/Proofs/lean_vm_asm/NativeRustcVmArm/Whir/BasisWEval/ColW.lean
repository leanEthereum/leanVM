module

public import Bridge.NativeRustcVmArm.Code.Vm.ColumnWeight.Names
public import Bridge.NativeRustcVmArm.Code.Vm.EWMul.Names
public import NativeRustcVmArm.Whir.BasisWEval.Col

/-! Evaluate the placed column, multiply by the selected cubic scale, and accumulate. -/

namespace NativeRustcVmArm.Whir.BasisWEval

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model LeanVM.Parameters
open NativeRustcVmArm.Ring NativeRustcVm.Whir NativeRustcVm.Layout NativeRustcVm.Ring
open NativeRustcVm.KeccakGkr NativeRustcVmArm.Vm.BasisWEval
open NativeRustcVm (EWAt)
open LeanVM.Protocol.Verifier (qkeccak Placement)

public section

variable {m0 : MachineData} {ba : BasisAddrs} {b : BasisW} {v : Vals} [Host] {k : Nat}

omit [Host] in
/-- The areas `b15` reads, pairwise apart. -/
theorem b15_apart (h : In m0 ba b v) {i : Nat} (hi : i < v.cs.size) {c : Nat} (hc : c < 210) :
    [(base m0 320, 320), (cA ba i, 904), (pA ba c, 24), (ba.layout, 24)].Pairwise
      fun e e' ↦ Apart e.1 e.2 e'.1 e'.2 := by
  have hL := h.layoutIn
  have hC := h.claimsIn
  have hLC := h.aparts.2.2.2
  have hle := h.claims.len_le
  unfold claimCap at hle
  have a1 : Apart (cA ba i) 904 (pA ba c) 24 :=
    (apart_sub (o := 128 + 24 * c) (n' := 24) (o' := 8 + 904 * i) (m' := 904) hLC hL.1.2 hC.1.2
      (by unfold layoutBytes placementBytes columnCountW; omega)
      (by unfold claimsBytes columnClaimBytes columnClaimValueOff pointCap claimCap; omega)).symm
  have a2 : Apart (cA ba i) 904 ba.layout 24 := by
    have := (apart_sub (o := 0) (o' := 8 + 904 * i) (n' := 24) (m' := 904) hLC hL.1.2 hC.1.2
      (by unfold layoutBytes; omega) (by unfold claimsBytes columnClaimBytes columnClaimValueOff pointCap claimCap; omega)).symm
    simp only [NativeRustcVm.Transcript.off, NativeRustcVm.addr_add_zero] at this
    exact this
  have a3 : Apart (pA ba c) 24 ba.layout 24 := by
    have := NativeRustcVm.apart_of_le (o := 128 + 24 * c) (n := 24) (o' := 0) (n' := 24) hL.1.2
      (by unfold layoutBytes placementBytes columnCountW; omega)
      (by unfold layoutBytes; omega) (by omega)
    rwa [NativeRustcVm.addr_add_zero] at this
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true]
  exact ⟨⟨(frame_apart h (h.claimIn hi)).symm, (frame_apart h (h.placeIn hc)).symm,
    (frame_apart h (WhirIn.mono hL (by unfold layoutBytes; omega))).symm⟩, ⟨a1, a2⟩, a3,
    fun _ h ↦ h.elim⟩

/-- **Column claim `i`'s weight**, from `b15` to `b9`. -/
theorem col_weight (hp : Placed code k) (h : In m0 ba b v)
    (hcw : Spec (Labels.label NativeRustcVmArm.Vm.ColumnWeight.entryLabel) ColumnWeightPre ColumnWeightPost)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost) {i : Nat} {pl : Placement}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmArm.Vm.BasisWEval.b15Offset)) (ha : AtB15 m0 ba b v i pl st.data)
    {R : MachineState → Prop}
    (hb9 : ∀ st' : MachineState, st'.pc = Host.addrOf (k + NativeRustcVmArm.Vm.BasisWEval.b9Offset) → AtB9 m0 ba b v i st'.data →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hS := h.stackOk
  have hN := h.hN
  obtain ⟨-, -, hs3, -, -, hs6⟩ := stack_le
  have hf := ha.keep.fr
  have hi := ha.ilt
  have hc := ha.clt
  let env := Env.ofMachine st.data
    [(base m0 320, 320), (cA ba i, 904), (pA ba v.cs[i].column, 24), (ba.layout, 24)]
  obtain ⟨hfmap, hfnw⟩ := frame_of h hf
  have hwf : env.WF :=
    Env.wf_of ⟨⟨hfmap, hfnw⟩, mapped_of hf (h.claimIn hi), mapped_of hf (h.placeIn hc),
      mapped_of hf (WhirIn.mono h.layoutIn (by unfold layoutBytes; omega)), trivial⟩
      (b15_apart h hi hc)
  have hm : Match env cwS st.data := by
    refine match_ofMachine ⟨rfl, fun _ ↦ Ring.frame_aligned hS hs6 rfl, rfl,
        fun h ↦ absurd h (by native_decide), rfl, fun h ↦ absurd h (by native_decide), rfl,
        fun h ↦ absurd h (by native_decide), trivial⟩
      (by rw [hf.sp]; simp [Sym.eval]) ⟨?_, ?_, ?_, trivial⟩ trivial trivial trivial
    · show st.data.regs.X20.toBitVec = _
      rw [ha.x20, cA_16]; rfl
    · show st.data.regs.X8.toBitVec = _
      rw [ha.x8]; simp [Sym.eval]
    · show st.data.regs.X23.toBitVec = _
      rw [ha.keep.x23]; simp [Sym.eval]
  refine exec_at (inf hp b15_in_code (by simp [b15])) run_b15 hwf hpc hm fun st1 hm1 hpc1 ↦ ?_
  simp only [PcOk] at hpc1
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf rfl
  have hf1 : Fr1 m0 st1.data :=
    Fr.ofBlock hf hm hm1 hwf rfl rfl rfl (fun _ h ↦ absurd h (by simp))
  have hca := h.claimAt hf hi
  obtain ⟨hplen, hpw, hpts⟩ := hca.point
  have hidx : v.cs[i].column < v.L.placements.size := by
    rw [h.layout.placements_size]; unfold columnCountW; omega
  have hpl : v.L.placements[v.cs[i].column] = some pl := by
    have := ha.pl
    rwa [Array.getElem?_eq_getElem hidx] at this
  have hLa := h.layoutAt hf
  have hplw := hLa.placements _ hidx
  rw [hpl] at hplw
  obtain ⟨-, hvc, hix, hwv, hwi⟩ := hplw
  have lLen : env.load 1 8 8 = v.cs[i].point.toList.length.toUInt64.toBitVec :=
    Ring.load_word (env := env) (r := 1) (off := 8) hpw
  have lVc : env.load 2 8 8 = pl.variableCount.toUInt64.toBitVec :=
    Ring.load_word (env := env) (r := 2) (off := 8) hwv
  have lIx : env.load 2 16 8 = pl.index.toUInt64.toBitVec :=
    Ring.load_word (env := env) (r := 2) (off := 16) hwi
  have lLog : env.load 3 16 8 = v.L.stackLog.toUInt64.toBitVec :=
    Ring.load_word (env := env) (r := 3) (off := 16) hLa.stack_log
  have lX3 : env.load 0 16 8 = m0.regs.X3.toBitVec :=
    Ring.load_word (env := env) (r := 0) (off := 16) (hf.slots (16, .X3) (by simp [slots, slots0]))
  have hlen : v.cs[i].point.toList.length ≤ 36 := hplen
  have hlen' : v.cs[i].point.toList.length.toUInt64.toNat = v.cs[i].point.toList.length :=
    natCast_toUInt64_toNat (by omega)
  have hlt := count_ult (N := 36) hlen (by native_decide)
  have hx0 : st1.data.regs.X0.toBitVec = base m0 320 + BitVec.ofNat 64 72 := by
    refine (hm1.regs .X0 _ rfl).trans ?_
    simp [Sym.eval]; rfl
  have hx1 : st1.data.regs.X1 = pl.variableCount.toUInt64 := reg_of hm1 (r := .X1) rfl lVc
  have hx2 : st1.data.regs.X2 = pl.index.toUInt64 := reg_of hm1 (r := .X2) rfl lIx
  have hx3 : st1.data.regs.X3 = UInt64.ofBitVec (cA ba i + BitVec.ofNat 64 16) := reg_eq <| by
    refine (hm1.regs .X3 _ rfl).trans ?_
    sym_simp
    rw [lLen, hlt]
    simp only [↓reduceIte]
    rfl
  have hx4 : st1.data.regs.X4 = v.cs[i].point.toList.length.toUInt64 := reg_eq <| by
    refine (hm1.regs .X4 _ rfl).trans ?_
    sym_simp
    rw [lLen, hlt]
    simp only [↓reduceIte]
    rfl
  have hx5 : st1.data.regs.X5 = v.L.stackLog.toUInt64 := reg_of hm1 (r := .X5) rfl lLog
  have hx6 : st1.data.regs.X6 = m0.regs.X2 :=
    (reg_of hm1 (r := .X6) (v := .reg .X21) rfl rfl).trans ha.keep.x21
  have hx7 : st1.data.regs.X7 = m0.regs.X3 := reg_of hm1 (r := .X7) rfl lX3
  have hpre : ColumnWeightPre st1.data := by
    refine ⟨hf1.stackOk hS (by native_decide) hs3, ?_, ?_, ?_, ?_⟩
    · unfold SliceOk
      rw [hx3, hx4, hlen', UInt64.toBitVec_ofBitVec]
      exact h.argOk hf1 (WhirIn.sub (h.claimIn hi) (by omega)) hs3
    · rw [hx6, hx7]; exact h.argOk hf1 h.point hs3
    · show Readable _ _ _ ∧ OffStack _ _ _ _
      rw [hx0]; exact frame_arg h hf1 (by native_decide) hs3
    · rw [hx4, hlen']; omega
  have hk1 : ∀ r, calleeSaved r = true → st1.data.regs.getXReg r = st.data.regs.getXReg r := by
    intro r hr
    cases r <;> simp [calleeSaved] at hr <;> first
      | exact reg_of hm1 rfl rfl
      | exact reg_of hm1 (r := .X20) (v := .ptr 1 16) rfl (by
          show _ = st.data.regs.X20.toBitVec
          rw [ha.x20, cA_16]; rfl)
      | exact reg_of hm1 (r := .X23) (v := .ptr 3 0) rfl (by
          show env.base 3 + BitVec.ofInt 64 0 = st.data.regs.X23.toBitVec
          rw [ha.keep.x23, UInt64.toBitVec_ofBitVec, show BitVec.ofInt 64 0 = 0#64 from rfl,
            BitVec.add_zero]
          rfl)
  refine Fr.leafIn hf1 hN hs3 (lo := 72) (n := 32) (by native_decide) (fun _ h ↦ absurd h (by simp))
    (by native_decide) (fun _ h ↦ h.elim) hcw hpc1 hpre (fun _ hq ↦ ⟨?_, hq.2.2⟩)
    fun m2 hf2 hq2 hcs2 ↦ ?_
  · refine NativeRustcVm.SameOutside.mono hq.2.1 fun q hq ↦ ?_
    rcases hq with hq | hq
    · rw [hx0] at hq; exact .inr (.inl hq)
    · exact .inl hq
  have hlog := h.log
  have hcond : st1.data.regs.X4.toNat + (st1.data.regs.X5.toNat - st1.data.regs.X1.toNat) ≤ 66 := by
    rw [hx4, hx5, hlen', natCast_toUInt64_toNat (by omega)]
    omega
  have hpa : placementArg st1.data = pl :=
    placementArg_eq ⟨hvc, hix⟩ hx1 hx2
  have hpt : slice st1.data st1.data.regs.X3 st1.data.regs.X4 = v.cs[i].point := by
    unfold slice
    rw [hx3, hx4, hlen', UInt64.toBitVec_ofBitVec, hd1,
      show cA ba i + BitVec.ofNat 64 16 = NativeRustcVm.Transcript.off (cA ba i) 8 + 8#64 from
        by rw [NativeRustcVm.Transcript.off, NativeRustcVm.addr_add_add],
      NativeRustcVm.ewsOf_of_ewsAt hpts, Array.toArray_toList]
  have hw2 := hq2.1
  simp only [hcond, ↓reduceIte] at hw2
  rw [hx0, hpa, hpt, hx5, natCast_toUInt64_toNat (by omega), h.xpt_eq hf1 hx6 hx7] at hw2
  simp only [StackWeight.eval] at hw2
  let w := eqEval (stackPoint pl v.cs[i].point v.L.stackLog) (xpt m0)
  obtain ⟨htag, hval⟩ := hw2
  have scale2 : EWAt m2.dmem (addr m0 200) (sAt b.scales (ws v (xpt m0) i).size) := by
    have hs : EWAt st1.data.dmem (addr m0 200) (sAt b.scales (ws v (xpt m0) i).size) := by rw [hd1]; exact ha.scale
    have hc := hq2.2.1
    rw [hx0] at hc
    exact call_keep (le_trans hs3 hN) hf1.sp (by native_decide) (by native_decide) (by native_decide) hs hc
  have hk2 (r : XReg) (hr : calleeSaved r = true) := (hcs2 r hr).trans (hk1 r hr)
  obtain ⟨hwf2, hm2⟩ := frame_env h hf2
  let env2 := Env.ofMachine m2 [(base m0 320, 320)]
  have t2 := Ring.load_word (env := env2) (r := 0) (off := 72) htag
  refine exec_at (inf hp b16_in_code (by native_decide)) run_b16 hwf2 rfl hm2 fun s3 ms3 p3 ↦ ?_
  simp only [PcOk] at p3
  sym_simp at p3
  rw [t2] at p3
  have p17 : s3.pc = Host.addrOf (k + b17Offset) := p3
  have f3 : Fr1 m0 s3.data := Fr.ofBlock hf2 hm2 ms3 hwf2 rfl rfl rfl (fun _ h ↦ False.elim (List.not_mem_nil h))
  have hd3 := ms3.dmem_eq hwf2 rfl
  have r3 (r : XReg) (h8 : r ≠ .X8) (hs : calleeSaved r = true) :=
    (reg_of ms3 (r := r) (v := .reg r) (by cases r <;> first | rfl | contradiction) rfl).trans (hk2 r hs)
  let e3 := Env.ofMachine s3.data [(base m0 320, 320)]
  have hx19 : s3.data.regs.X19.toBitVec = addr m0 72 :=
    (congrArg UInt64.toBitVec (r3 .X19 (by native_decide) rfl)).trans ha.x19
  obtain ⟨wf3, mat3⟩ := frame_env h f3
  have mat17 : Match e3 mulColS s3.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.stackOk hs6 rfl, trivial⟩
      (by rw [f3.sp]; simp [Sym.eval]) ⟨hx19, trivial⟩ trivial trivial trivial
  have val3 : EWAt s3.data.dmem (addr m0 80) w := by
    rw [hd3]; change EWAt m2.dmem (addr m0 80) w
    simpa only [NativeRustcVm.Transcript.off, addr, NativeRustcVm.addr_add_add] using hval
  obtain ⟨w0, w1, w2⟩ := KeccakGkr.load_ew (env := e3) (r := 0) (o := 80) val3
  refine body hp b17_in_code (by native_decide) run_b17 p17 h f3 (by native_decide) wf3 mat17 rfl
    (lo := 104) (n := 24) (by native_decide) (by native_decide) (by native_decide) fun s4 f4 ms4 p4 hs4 ↦ ?_
  have scale4 : EWAt s4.data.dmem (addr m0 200) (sAt b.scales (ws v (xpt m0) i).size) :=
    scratch_keep (le_trans hs6 hN) (by native_decide) (by native_decide) (by native_decide) (by rwa [hd3]) hs4
  have val4 : EWAt s4.data.dmem (addr m0 104) w := by
    have h := KeccakGkr.Match.ewAt_write ms4 (r := 0) (o := 104) rfl (by native_decide)
      (v0 := .load 0 80 8) (v1 := .load 0 88 8) (v2 := .load 0 96 8) (by native_decide) (by native_decide) (by native_decide)
    change EWAt s4.data.dmem (addr m0 104) ⟨UInt64.ofBitVec (e3.load 0 80 8),
      UInt64.ofBitVec (e3.load 0 88 8), UInt64.ofBitVec (e3.load 0 96 8)⟩ at h
    rw [w0, w1, w2, UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec] at h
    generalize w = z at h ⊢; cases z; exact h
  refine mul_call h hmul f4 p4 (o := 128) (l := 200) (r := 104) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (ms4.regs .X0 _ rfl) (ms4.regs .X1 _ rfl) (ms4.regs .X2 _ rfl) scale4 val4
    fun s5 f5 prod h5 _ ↦ ?_
  obtain ⟨wf5, mat5⟩ := frame_env h f5
  let e5 := Env.ofMachine s5 [(base m0 320, 320)]
  let W := ws v (xpt m0) i
  obtain ⟨a0, a1, a2⟩ := KeccakGkr.load_ew (env := e5) (r := 0) (o := 128) prod
  have stepReg (r : XReg) (hr : r ≠ .X19) (hs : calleeSaved r = true) :
      s5.regs.getXReg r = st.data.regs.getXReg r := by
    have e : s4.data.regs.getXReg r = s3.data.regs.getXReg r :=
      reg_of ms4 (v := .reg r) (by cases r <;> simp [calleeSaved] at hs <;> first | rfl | contradiction) rfl
    exact (h5 r hs).trans (e.trans (r3 r (by rintro rfl; simp [calleeSaved] at hs) hs))
  have wstep : ws v (xpt m0) (i + 1) = W.push w := by
    rw [ws_succ _ _ hi, ha.pl]
  refine body hp b18_in_code (by native_decide) run_b18 rfl h f5 (by native_decide) wf5 mat5 rfl
    (lo := 48) (n := 24) (by native_decide) (by native_decide) (by native_decide) fun t ft mt pt _ ↦ ?_
  have rg (r : XReg) (hne : r ∉ [.X19,.X25,.X26,.X27]) (hs : calleeSaved r = true) :=
    (reg_of mt (r := r) (v := .reg r)
      (by cases r <;> simp [calleeSaved] at hs <;> first | rfl | (exfalso; exact hne (by simp))) rfl).trans
      (stepReg r (by rintro rfl; exact hne (by simp)) hs)
  have q25 : s5.regs.X25 = (dot b.scales W).c0 := (stepReg .X25 (by native_decide) rfl).trans ha.x25
  have q26 : s5.regs.X26 = (dot b.scales W).c1 := (stepReg .X26 (by native_decide) rfl).trans ha.x26
  have q27 : s5.regs.X27 = (dot b.scales W).c2 := (stepReg .X27 (by native_decide) rfl).trans ha.x27
  refine hb9 t (pt.trans (hp.label label_6_at)) ⟨⟨ft, (rg .X21 (by simp) rfl).trans ha.keep.x21,
    (rg .X22 (by simp) rfl).trans ha.keep.x22, (rg .X23 (by simp) rfl).trans ha.keep.x23⟩,
    ?_, hi, (congrArg UInt64.toNat (rg .X29 (by simp) rfl)).trans ha.x29,
    (congrArg UInt64.toBitVec (rg .X20 (by simp) rfl)).trans ha.x20,
    (mt.regs .X19 _ rfl).trans ((congrArg UInt64.toBitVec (h5 .X19 rfl)).trans (ms4.regs .X19 _ rfl))⟩
  rw [wstep]
  refine ⟨?_, ?_, ?_, ?_, (congrArg UInt64.toBitVec (rg .X28 (by simp) rfl)).trans ha.x28⟩
  · apply UInt64.toBitVec_inj.mp
    rw [show t.data.regs.X25 = t.data.regs.getXReg .X25 from rfl, mt.regs .X25 _ rfl]
    sym_simp
    change e5.load 0 128 8 ^^^ s5.regs.X25.toBitVec = _
    rw [a0, q25, dot_push]
    change _ = ((dot b.scales W).c0 ^^^ (sAt b.scales W.size * w).c0).toBitVec
    rw [UInt64.toBitVec_xor, BitVec.xor_comm]
  · apply UInt64.toBitVec_inj.mp
    rw [show t.data.regs.X26 = t.data.regs.getXReg .X26 from rfl, mt.regs .X26 _ rfl]
    sym_simp
    change e5.load 0 136 8 ^^^ s5.regs.X26.toBitVec = _
    rw [a1, q26, dot_push]
    change _ = ((dot b.scales W).c1 ^^^ (sAt b.scales W.size * w).c1).toBitVec
    rw [UInt64.toBitVec_xor, BitVec.xor_comm]
  · apply UInt64.toBitVec_inj.mp
    rw [show t.data.regs.X27 = t.data.regs.getXReg .X27 from rfl, mt.regs .X27 _ rfl]
    sym_simp
    change e5.load 0 144 8 ^^^ s5.regs.X27.toBitVec = _
    rw [a2, q27, dot_push]
    change _ = ((dot b.scales W).c2 ^^^ (sAt b.scales W.size * w).c2).toBitVec
    rw [UInt64.toBitVec_xor, BitVec.xor_comm]
  · rw [Array.size_push]
    exact (congrArg UInt64.toBitVec (rg .X24 (by simp) rfl)).trans ha.x24

end

end NativeRustcVmArm.Whir.BasisWEval

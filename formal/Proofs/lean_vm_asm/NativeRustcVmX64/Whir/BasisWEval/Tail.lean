module

public import NativeRustcVmX64.Whir.BasisWEval.First

/-! Read the out-of-domain point, weight it, and store the cubic tagged result. -/

namespace NativeRustcVmX64.Whir.BasisWEval

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Whir NativeRustcVm.Layout
open NativeRustcVmX64.Transcript NativeRustcVmX64.Vm.BasisWEval
open NativeRustcVmX64.KeccakGkr (label_of_infix)
open NativeRustcVm.Transcript (off off_zero off_off OptEWAt inRange_iff')

@[expose] public section

abbrev Goal (m0 : MachineData) (b : BasisW) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ BasisWEvalPost b m0 st.data

end

public section

variable [Host] {k : Nat} {m0 : MachineData} {ba : BasisAddrs} {b : BasisW} {v : Vals}

structure Ood (m0 : MachineData) (ba : BasisAddrs) (b : BasisW) (v : Vals) (d : MachineData) : Prop where
  outer : Outer m0 ba 24 d
  w56 : FW m0 d 56 (dot b.scales (ws v (xpt m0) v.cs.size)).c0.toBitVec
  r15 : reg d .r15 = (dot b.scales (ws v (xpt m0) v.cs.size)).c1.toBitVec
  r13 : reg d .r13 = (dot b.scales (ws v (xpt m0) v.cs.size)).c2.toBitVec

theorem ood_scale (hp : Placed code k) (h : In m0 ba b v) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b22Offset)) (he : End m0 ba b v st.data) {R : MachineState → Prop}
    (cont : ∀ st' : MachineState, st'.pc = Host.addrOf (k + b25Offset) → Ood m0 ba b v st'.data →
      FE m0 st'.data 152 (sAt b.scales (ws v (xpt m0) v.cs.size).size) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  let j := (ws v (xpt m0) v.cs.size).size
  have hf := he.outer.base.fr
  obtain ⟨hm, hmem, hkeep⟩ := ok_b22
  have wf := h.wf0 hf (ret := 0)
  refine at_pc hpc (h.block hf wf (inf hp b22_in_code (by simp [b22])) exit_b22 nofun
    (match_body hf ⟨rfl, trivial⟩) hm (h0_of_nil hmem) fun st1 hm1 hc1 hf1 ↦ ?_)
  have he1 : End m0 ba b v st1.data := ⟨he.outer.nil hf1 wf hm1 hmem,
    ⟨he.acc.w56.nil wf hm1 hmem, (keeps_reg hm1 hkeep (by simp)).trans he.acc.r15,
      (keeps_reg hm1 hkeep (by simp)).trans he.acc.r13, (keeps_reg hm1 hkeep (by simp)).trans he.acc.rbp⟩,
    (keeps_reg hm1 hkeep (by simp)).trans he.rcx⟩
  simp only [PcOk, h.cScale he.acc.rbp he.rcx] at hc1
  by_cases hj : ba.count ≤ j
  · have hh : ba.count ≤ (ws v (xpt m0) v.cs.size).size := hj
    simp only [hh, decide_true, ite_true] at hc1
    have wf1 := h.wf0 hf1 (ret := 0)
    obtain ⟨hm1, hw1, hs1, hk1, w0, w1, w2⟩ := ok_b24
    refine at_pc (hc1.trans (label_of_infix hp b24_in_code rfl))
      (h.block hf1 wf1 (inf hp b24_in_code (by simp [b24])) exit_b24 nofun
      (match_body hf1 ⟨rfl, trivial⟩) hm1 (fun w hw ↦ (hw1 w hw).1) fun st2 hm2 hc2 hf2 ↦ ?_)
    have base := he1.outer.base.block hf2 wf1 hm2 hm1 hs1 (by simp) (by simp) (by simp)
    have outer := he1.outer.block base wf1 hm2 hm1 hs1 (by simp) (by simp) (by simp)
    have hz : sAt b.scales j = 0 := sAt_ge (by have := h.pre.2.1.scales_size; omega)
    have sc : FE m0 st2.data 152 (sAt b.scales j) := by
      rw [hz]; exact FE.wrote hm2 (by native_decide) w0 w1 w2 rfl rfl rfl
    exact cont st2 (hc2.trans (by rw [Nat.add_assoc, b24_next]))
      ⟨outer, he1.acc.w56.block wf1 hm2 hm1 (by native_decide) (by native_decide),
        (keeps_reg hm2 hk1 (by simp)).trans he1.acc.r15, (keeps_reg hm2 hk1 (by simp)).trans he1.acc.r13⟩ sc
  · have hh : ¬ ba.count ≤ (ws v (xpt m0) v.cs.size).size := hj
    simp only [hh, decide_false, Bool.false_eq_true, ite_false] at hc1
    have hlt : j < ba.count := Nat.lt_of_not_ge hj
    have e : reg st1.data .rbp = sA ba j := he1.acc.rbp.trans (by rw [Nat.min_eq_left hlt.le])
    have wf1 := h.wf1 (ret := 0) hf1.frame.kept (h.scaleIn hlt)
    have hm : Match (envB m0 st1.data [(sA ba j, 24)] 0) (scaleS .rbp) st1.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hf1.frame.rsp_eval, known_ptr rfl e, trivial⟩ trivial trivial trivial
    obtain ⟨hm1, hw1, hs1, hk1, w0, w1, w2⟩ := ok_b23
    refine at_pc (hc1.trans (by rw [Nat.add_assoc, b22_next]))
      (h.block hf1 wf1 (inf hp b23_in_code (by simp [b23])) exit_b23 nofun hm hm1
      (fun w hw ↦ (hw1 w hw).1) fun st2 hm2 hc2 hf2 ↦ ?_)
    have base := he1.outer.base.block hf2 wf1 hm2 hm1 hs1 (by simp) (by simp) (by simp)
    have outer := he1.outer.block base wf1 hm2 hm1 hs1 (by simp) (by simp) (by simp)
    obtain ⟨s0, s1, s2⟩ := h.scaleAt hf1 hlt
    exact cont st2 (hc2.trans (label_of_infix hp b25_in_code rfl))
      ⟨outer, he1.acc.w56.block wf1 hm2 hm1 (by native_decide) (by native_decide),
        (keeps_reg hm2 hk1 (by simp)).trans he1.acc.r15, (keeps_reg hm2 hk1 (by simp)).trans he1.acc.r13⟩
      (FE.wrote hm2 (by native_decide) w0 w1 w2 (load_ofMachine (r := 1) (o := 0) rfl s0)
        (load_ofMachine (r := 1) (o := 8) rfl s1) (load_ofMachine (r := 1) (o := 16) rfl s2))

/-- The OOD equality weight and the product pushed onto the column sum. -/
theorem finish (hp : Placed code k) (h : In m0 ba b v)
    (heq : Spec (Labels.label NativeRustcVmX64.Vm.EqEval.entryLabel) EqEvalPre EqEvalPost)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b25Offset)) (ha : Ood m0 ba b v st.data)
    (scale : FE m0 st.data 152 (sAt b.scales (ws v (xpt m0) v.cs.size).size)) :
    Eventually (step1 Host.exe) (Goal m0 b) st := by
  have hf := ha.outer.base.fr
  let W := ws v (xpt m0) v.cs.size
  let env := envB m0 st.data [(reg m0 .rsi, 56), (ba.ood, 8)] (Host.addrOf (k + b25Offset + b25.length)).toBitVec
  have hwf : env.WF := h.wf2 hf.frame.kept h.basis (WhirIn.mono' h.oodIn (by native_decide))
    (NativeRustcVm.Apart.mono h.aparts.2.2.1 (Nat.le_refl _) (by unfold basisBytes; omega)
      (Nat.le_refl _) (by unfold eqClaimBytes; omega))
  have hZ := NativeRustcVm.Layout.BufEWAt.of_same h.ood.1 (h.same_of hf h.oodIn) (by native_decide)
  have hzl : v.z.toList.length ≤ 30 := hZ.1
  have l48 : env.load 1 48 8 = ba.ood := load_ofMachine (r := 1) rfl (h.word hf 6 (by native_decide))
  have l20 : env.load 2 0 8 = v.z.toList.length.toUInt64.toBitVec :=
    load_ofMachine (r := 2) (o := 0) rfl (by rw [off_zero]; exact hZ.2.1)
  have hm : Match env oodS st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hf.frame.rsp_eval, trivial⟩ trivial trivial
      ⟨ha.outer.w232.load.trans (eval_ptr (i := 1) rfl).symm,
        l48.trans (eval_ptr (i := 2) rfl).symm, trivial⟩
  obtain ⟨hmid, hws, hmiss, hk, h12, hdi, hsi, hdx, hcx, h8⟩ := ok_b25
  refine at_pc hpc (h.block hf hwf (inf hp b25_in_code (by simp [b25])) exit_b25 (fun _ _ ↦ rfl)
    hm hmid (fun w hw ↦ (hws w hw).1) fun st1 hm1 hc1 hf1 ↦ ?_)
  have hn : v.z.toList.length < 2 ^ 64 := by omega
  have hb : CmpOp.apply .ult .W64 (v.z.toList.length.toUInt64.toBitVec) 31#64 = true := by
    simp only [CmpOp.apply, low_W64, ult_ofNat (by decide : 31 < 2 ^ 64), toNat_bv_toUInt64 hn]
    exact decide_eq_true (by omega)
  have edi := (reg_eval hm1 hdi).trans (eval_ptr0 200)
  have esi : reg st1.data .rsi = off ba.ood 8 := by
    rw [reg_eval hm1 hsi]; change rsi25.eval env = _
    simp only [rsi25, Sym.eval, SBool.eval, l20, hb, ite_true, BinOp.apply, low_W64, ext_W64, l48]
    exact BitVec.add_comm _ _
  have edx : reg st1.data .rdx = v.z.toList.length.toUInt64.toBitVec := by
    rw [reg_eval hm1 hdx]; change rdx25.eval env = _
    simp only [rdx25, Sym.eval, SBool.eval, l20, hb, ite_true]
  have ecx := (reg_eval hm1 hcx).trans ha.outer.base.w40.load
  have e8 := (reg_eval hm1 h8).trans ha.outer.base.w48.load
  have hle : 336 - 16 + eqEvalStack ≤ basisWEvalStack := stack_le.2.2.2.1
  have hzin : WhirIn m0 (off ba.ood 8) (24 * v.z.toList.length) basisWEvalStack :=
    WhirIn.sub h.oodIn (by unfold eqClaimBytes NativeRustcVm.Layout.stackCap; omega)
  have apart' {a : BitVec 64} {n : Nat} (ha : WhirIn m0 a n basisWEvalStack) :
      NativeRustcVm.Apart (off (fb m0) 200) 24 a n := by
    simpa only [off_zero] using apart_sub (Apart.symm' (h.frame_apart ha)) h.frame_noWrap ha.1.2
      (by decide : 200 + 24 ≤ 344) (by omega : 0 + n ≤ n)
  have pre : EqEvalPre st1.data := by
    unfold EqEvalPre SliceOk EWResultOk EWResultApart
    rw [edi, esi, edx, ecx, e8, toNat_bv_toUInt64 hn]
    exact ⟨h.stackOk_at hf1 (by native_decide) hle, h.argIn hf1 (by native_decide) hle hzin,
      h.argIn hf1 (by native_decide) hle h.point, (let ho := h.localArg hf1 (o := 200) (by native_decide) (by native_decide) hle; ⟨⟨ho.1, ho.2.1⟩, ho.2.2⟩),
      apart' hzin, apart' h.point⟩
  refine Fr.call (c := 16) (Nc := eqEvalStack) (lo := 200) (len := 24)
    (X := NativeRustcVm.InRange (off (fb m0) 200) 24) h.stackOk N_ge (by native_decide) hle
    (fun p hp ↦ ⟨(by decide : ∀ p ∈ slots, 16 ≤ p.1) p hp,
      (by decide : ∀ p ∈ slots, 224 ≤ p.1) p hp, slots_le p hp⟩) (by native_decide)
    (fun _ hx ↦ hx.elim) (fun _ hx ↦ .inr hx) heq hf1 hc1 pre
    (fun _ hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.1 (fun _ hq ↦ by
      rw [edi] at hq; exact hq.elim Or.inr Or.inl), hq.2.2⟩) fun m2 hf2 hq2 hk2 hs2 ↦ ?_
  have hz : slice st1.data (reg st1.data .rsi) (reg st1.data .rdx) = v.z := by
    unfold slice
    rw [esi, edx, toNat_bv_toUInt64 hn, h.ewsOf_eq hf1 hzin le_rfl,
      NativeRustcVm.ewsOf_of_ewsAt h.ood.1.2.2, Array.toArray_toList]
  have hx := h.xpt_eq hf1 ecx e8
  let w := eqEval v.z (xpt m0)
  have eq2 : FE m0 m2 200 w := by
    have hq := hq2.1
    rw [hz, hx, edi] at hq; exact hq
  have bp := ha.outer.base.block hf1 hwf hm1 hmid hmiss (by simp) (by simp) (by simp)
  have o2 := (ha.outer.block bp hwf hm1 hmid hmiss (by simp) (by simp) (by simp)).call hf2 hk2
    (by native_decide) (by native_decide) (by native_decide)
  have msc := (scale.block hwf hm1 hmid (by native_decide) hmiss (by simp) (by simp) (by simp)).call hk2
    (by native_decide) (by native_decide) (.inl (by native_decide))
  have f56 := (ha.w56.block hwf hm1 hmid (by native_decide) (by native_decide)).call hk2
    (by native_decide) (by native_decide) (.inl (by native_decide))
  have c1 := (hs2 .r15 rfl).trans ((keeps_reg hm1 hk (by simp)).trans ha.r15)
  have c2 := (hs2 .r13 rfl).trans ((keeps_reg hm1 hk (by simp)).trans ha.r13)
  have r12 := (hs2 .r12 rfl).trans ((reg_eval hm1 h12).trans (eval_ptr0 200))
  rw [show k + b25Offset + b25.length = k + b26Offset by rw [Nat.add_assoc, b25_next]]
  obtain ⟨m6, ws6, hk6, d6, s6, x6⟩ := ok_b26
  have wf6 := h.wf0 hf2 (ret := (Host.addrOf (k + b26Offset + b26.length)).toBitVec)
  refine h.block hf2 wf6 (inf hp b26_in_code (by simp [b26])) exit_b26 (fun _ _ ↦ rfl)
    (match_body hf2 ⟨rfl, trivial⟩) m6 (fun w hw ↦ (ws6 w hw).1) fun st3 hm3 hc3 hf3 ↦ ?_
  have mc3 : missWs [56, 64, 152, 160, 168, 200, 208, 216] (after b26 (bodyS 24)) = true := by
    rw [after_eq run_b26]; native_decide
  have es := msc.block wf6 hm3 m6 (by native_decide) mc3 (by simp) (by simp) (by simp)
  have ex := eq2.block wf6 hm3 m6 (by native_decide) mc3 (by simp) (by simp) (by simp)
  have f56' := f56.block wf6 hm3 m6 (by native_decide) (by native_decide)
  have f64' := o2.w64.block wf6 hm3 m6 (by native_decide) (by native_decide)
  refine h.mul_call hmul hc3 hf3 (o := 104) (a := 152) (b' := 200) (by native_decide) (by native_decide) (by native_decide)
    ((reg_eval hm3 d6).trans (eval_ptr0 104)) ((reg_eval hm3 s6).trans (eval_ptr0 152))
    ((reg_eval hm3 x6).trans r12) es ex fun m4 hf4 hp4 hk4 hsv4 ↦ ?_
  have f56'' := f56'.call hk4 (by native_decide) (by native_decide) (.inl (by native_decide))
  have f64'' := f64'.call hk4 (by native_decide) (by native_decide) (.inl (by native_decide))
  have rc1 := (hsv4 .r15 rfl).trans ((keeps_reg hm3 hk6 (by simp)).trans c1)
  have rc2 := (hsv4 .r13 rfl).trans ((keeps_reg hm3 hk6 (by simp)).trans c2)
  rw [show k + b26Offset + b26.length = k + b27Offset by rw [Nat.add_assoc, b26_next]]
  let out := reg m0 .rdi
  let env7 := envB m0 m4 [(out, 32)] 0
  have wf7 : env7.WF := h.wf1 hf4.frame.kept h.out
  have mt7 : Match env7 outS m4 := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hf4.frame.rsp_eval, trivial⟩ trivial trivial ⟨f64''.load.trans (eval_ptr (i := 1) rfl).symm, trivial⟩
  obtain ⟨ws7, sp7, t0, t1, t2, t3⟩ := ok_b27
  refine exec_then (inf hp b27_in_code (by simp [b27])) exit_b27 wf7 nofun mt7 fun st5 hm5 hc5 ↦ ?_
  have mid7 : MidOk 336 24 slots (after b27 outS) = true := by rw [after_eq run_b27]; native_decide
  have fr7 : Fr m0 336 basisWEvalStack slots (NativeRustcVm.InRange out 32) 24 st5.data :=
    (hf4.mono_outs fun _ hx ↦ hx.elim).block h.stackOk N_ge wf7 hm5 mid7 slots_le fun q hq ↦ by
      obtain ⟨ww, hww, a, sz, hh, hin, hle⟩ := hq
      obtain ⟨rr, ll⟩ := ws7 ww hww
      rw [rr] at hh
      change some (out, 32) = some (a, sz) at hh
      cases hh
      have hno : NativeRustcVm.NoWrap out 32 := h.out.1.2
      exact .inr ((inRange_iff' hno).mpr (by omega))
  have hdot := dot_push_c b.scales W w
  obtain ⟨p0, p1, p2⟩ := hp4.words
  have w0 := wordAt_write hm5 (r := 1) (o := 0) rfl (by native_decide) (wrote_spec t0)
  have w1 := wordAt_write hm5 (r := 1) (o := 8) rfl (by native_decide) (wrote_spec t1)
  have w2 := wordAt_write hm5 (r := 1) (o := 16) rfl (by native_decide) (wrote_spec t2)
  have w3 := wordAt_write hm5 (r := 1) (o := 24) rfl (by native_decide) (wrote_spec t3)
  rw [show sum0.eval env7 = _ from xor_eval f56''.load p0.load] at w1
  rw [show sum1.eval env7 = _ from xor_eval rc1 p1.load] at w2
  rw [show sum2.eval env7 = _ from xor_eval rc2 p2.load] at w3
  simp only [UInt64.ofBitVec_toBitVec, off_zero, ← off_off out 8 8, ← off_off out 8 16] at w0 w1 w2 w3
  rw [← hdot.1] at w1
  rw [← hdot.2.1] at w2
  rw [← hdot.2.2] at w3
  have hout : OptEWAt st5.data.dmem out (some (b.eval (xpt m0))) := by
    rw [h.eval_eq]
    exact ⟨w0, NativeRustcVm.Transcript.ewAt_iff.mpr ⟨w1, w2, w3⟩⟩
  have wf8' : (envB m0 st5.data [] 0).WF := h.wf fr7.frame.kept (by simp) List.Pairwise.nil
  obtain ⟨epi, nil⟩ := ok_b28
  refine fr7.exit h.stackOk N_ge (inf hp b28_in_code (by simp [b28])) exit_b28 wf8'
    (hc5.trans (by rw [Nat.add_assoc, b27_next])) (match_ofMachine ⟨rfl, trivial⟩ ⟨fr7.frame.rsp_eval, trivial⟩ trivial trivial trivial) epi
    (fun q hq ↦ False.elim (by rcases hq with ⟨_, hw, _⟩; rw [nil] at hw; cases hw))
    fun st6 hm6 hc6 hs6 ho6 hsv6 ↦ ?_
  have dh := hm6.dmem_eq wf8' nil
  have dh' : st6.data.dmem = st5.data.dmem := dh
  refine .done _ ⟨hc6, hs6, ?_, ?_, hsv6⟩
  · change OptEWAt st6.data.dmem out (some (b.eval (xpt m0)))
    rw [dh']; exact hout
  · exact NativeRustcVm.SameOutside.mono ho6 fun q hq ↦ hq.elim Or.inr
      (fun hq ↦ .inl ⟨_, List.mem_singleton_self _, hq⟩)

end

end NativeRustcVmX64.Whir.BasisWEval

module

public import NativeRustcVmX64.Field.EqKernelScaled.Loop
public import Bridge.NativeRustcVmX64.Code.Vm.FieldEqKernelScaled.Names

/-! x86-64 `eq_kernel_scaled` calls the plain kernel for its first eight coordinates,
then uses the cubic scaled pair loop, with capacity fixed at 8192 by rustc. -/

namespace NativeRustcVmX64.Field.EqKernelScaled

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Vm.FieldEqKernelScaled
  NativeRustcVmX64.Field NativeRustcVmX64.Arrays
open NativeRustcVm (ewsOf EWsAt WordAt)

public section

set_option linter.concreteInstances false

private structure Plain (m0 : MachineData) (s : MachineData) : Prop where
  body : BK m0 s
  rsp : rspOf s = fb m0 + BitVec.ofInt 64 8
  outw : WordAt s.dmem (fb m0 + BitVec.ofNat 64 16) (UInt64.ofBitVec (out m0))
  rbx : reg s .rbx = sc m0
  rbp : reg s .rbp = reg m0 .rsi
  r13 : reg s .r13 = pt m0
  r14 : reg s .r14 = BitVec.ofNat 64 (plain m0)
  rax : reg s .rax = 1#64
  rdx : reg s .rdx = BitVec.ofNat 64 (2 ^ plain m0)
  weights : EWsAt s.dmem (out m0) (KS m0 (plain m0)).toList

private abbrev Ret (m0 : MachineData) (s : MachineState) :=
  s.pc = retOf m0 ∧ rspOf s.data = rspOf m0 + 8#64 ∧ EqKernelScaledPost m0 s.data

private theorem plain_eval [Kraken.Labels] (m0 : MachineData) {E : Env} (h : E.regs .rsi = reg m0 .rsi) :
    plainS.eval E = BitVec.ofNat 64 (plain m0) := by
  simp only [plainS, Sym.eval, SBool.eval, CmpOp.apply, low_W64, h]
  have he : (reg m0 .rsi).ult (BitVec.ofNat 64 8) = decide (np m0 < 8) := by simp [BitVec.ult]
  rw [he]
  by_cases hn : np m0 < 8
  · simp only [hn, decide_true, ↓reduceIte]
    rw [show plain m0 = np m0 from Nat.min_eq_left (by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [show plain m0 = 8 from Nat.min_eq_right (by omega)]

private theorem ewsOf_take (d : DataMem) (a : BitVec 64) {k n : Nat} (h : k ≤ n) :
    (ewsOf d a n).take k = ewsOf d a k := by
  unfold ewsOf
  rw [← List.map_take, List.take_range, Nat.min_eq_left h]

private theorem ofs_eval [Kraken.Labels] {E : Env} {r : Reg64} {n : Nat}
    (hr : E.regs r = BitVec.ofNat 64 n) : (ofsS r).eval E = BitVec.ofNat 64 (24 * n) := by
  change BinOp.apply .mul .W64 (BinOp.apply .add .W64 (E.regs r)
    (BinOp.apply .mul .W64 (E.regs r) 2#64)) 8#64 = _
  rw [Lin.mul_apply, Lin.add_apply, Lin.mul_apply, hr]
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
  congr 1
  omega

variable [Host] {k : Nat}

private theorem epi (hp : Placed code k) {m0 : MachineData} (hpre : EqKernelScaledPre m0)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b16Offset)) (hb : BK m0 st.data)
    (hsp : rspOf st.data = fb m0 + BitVec.ofInt 64 8) (hax : reg st.data .rax = 1#64)
    (hdx : reg st.data .rdx = BitVec.ofNat 64 (2 ^ np m0))
    (hw : EWsAt st.data.dmem (out m0) (KS m0 (np m0)).toList) : Eventually (step1 Host.exe) (Ret m0) st := by
  let E := frameEnv m0 st.data 112
  have hn := nums hpre
  have he : E.WF := mid_wf hpre hb
  have hm : Match E (midS 112) st.data := mid_match hsp
  obtain ⟨hx, hmem, hrest, eAX, eDX⟩ := cert16
  have hblock := b16_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_at hblock k16.run he (by rw [hx]; nofun) hpc hm fun s hm' hc ↦ ?_
  rw [hx] at hc
  simp only [PcOk] at hc
  have hdm : s.data.dmem = st.data.dmem := hm'.dmem_eq he hmem
  simp only [restores, Bool.and_eq_true, beq_iff_eq] at hrest
  obtain ⟨hregs, hsp'⟩ := hrest
  have hr : s.pc = retOf m0 := by
    refine hc.trans (load_ret (stackOk_mono hpre.1 (by decide)) fun j hj ↦ hb.same _ (fun hout ↦ ?_))
    have he : (rspOf m0 + BitVec.ofNat 64 j).toNat = (rspOf m0).toNat + j := by
      apply toNat_add_ofNat
      have := hn.top
      omega
    have hf : fb m0 + BitVec.ofNat 64 (112 + j) = rspOf m0 + BitVec.ofNat 64 j := frame_add 112 j
    rcases hout with hout | hsc | hstk
    · exact (frame_not hn (show 112 + j < 120 by omega)).1 (hf ▸ hout)
    · exact (frame_not hn (show 112 + j < 120 by omega)).2 (hf ▸ hsc)
    · have := hn.top; have := hn.rsp
      rw [eqKernelScaledStack_eq, Sym.inRange_iff (by rw [stackBelow_toNat hn.rsp]; omega),
        stackBelow_toNat hn.rsp, he] at hstk
      omega
  refine .done _ ⟨hr, (hm'.regs .rsp _ hsp').trans (frame_rsp 112 8),
    ⟨(hm'.regs .rax _ eAX).trans hax, ?_, ?_⟩, ?_, ?_, ?_⟩
  · show (s.data.regs.get64 .rdx).toNat = _
    rw [hm'.regs .rdx _ eDX, eval_reg, show E.regs .rdx = reg st.data .rdx from rfl, hdx,
      toNat_ofNat_lt (by have := pow_cap hn (le_refl (np m0)); simp only [len, eqKernelScaledCapacity] at this; omega)]
  · rw [hdm, ← KS_np]
    exact hw
  · intro p hp'
    rw [hdm]
    exact hb.same p hp'
  · intro r hs
    simp only [restoredRegs, List.all_eq_true, beq_iff_eq] at hregs
    have h := hm'.regs r _ (hregs r (mem_calleeRegs hs))
    cases hf : slots.find? (·.2 == r) with
    | some p =>
      obtain ⟨hp', rfl⟩ := find?_mem hf
      rw [hf] at h
      exact h.trans (slot_load (r := 0) hb.frame hp')
    | none =>
      have h := find?_none hf
      exact absurd (mem_calleeRegs hs) (by cases r <;> simp_all [slots, calleeRegs])
  · rw [hdm]
    exact hb.kept

omit [Host] in
private theorem plain_pre {m0 s : MachineData} (hpre : EqKernelScaledPre m0) (hb : BK m0 s)
    (hs : rspOf s = fb m0) (hi : reg s .rdi = pt m0)
    (hn' : reg s .rsi = BitVec.ofNat 64 (plain m0)) (ho : reg s .rdx = out m0)
    (hc : reg s .rcx = BitVec.ofNat 64 (len m0)) : EqKernelPre s := by
  have hn := nums hpre
  have pil : plain m0 ≤ np m0 := Nat.min_le_left _ _
  have h8 : plain m0 ≤ 8 := Nat.min_le_right _ _
  have plN : (BitVec.ofNat 64 (plain m0)).toNat = plain m0 := toNat_ofNat_lt (by omega)
  have capN : (BitVec.ofNat 64 (len m0)).toNat = len m0 := rfl
  unfold EqKernelPre SliceOk
  simp only [hi, hn', ho, hc, plN, capN]
  refine ⟨stackOk_call hpre.1 hb.kept hs (by decide), by omega,
    ⟨⟨fun i h ↦ hb.kept _ (hpre.2.2.1.1.1 i (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left 24 pil))), ?_⟩, ?_⟩,
    ⟨⟨fun _ h ↦ hb.kept _ (hpre.2.2.2.1.1.1 _ h), hn.ow⟩,
      callee_off hn hs (by decide) hpre.2.2.2.1.2⟩, ?_⟩
  · unfold NoWrap; have := hn.pw; omega
  · unfold OffStack Apart
    rw [callee_base hn hs (show eqKernelStack ≤ 296 by decide), show eqKernelStack = 296 from rfl]
    have := hn.ps; have := hn.rsp
    omega
  · unfold Apart
    have := hn.po
    omega

omit [Host] in
private theorem plain_post {m0 s t : MachineData} (hpre : EqKernelScaledPre m0) (hb : BK m0 s)
    (hs : rspOf s = fb m0) (hi : reg s .rdi = pt m0)
    (hn' : reg s .rsi = BitVec.ofNat 64 (plain m0)) (ho : reg s .rdx = out m0)
    (hc : reg s .rcx = BitVec.ofNat 64 (len m0))
    (hout : WordAt s.dmem (fb m0 + BitVec.ofNat 64 16) (UInt64.ofBitVec (out m0)))
    (hrsp : rspOf t = rspOf s + 8#64)
    (hbx : reg s .rbx = sc m0) (hbp : reg s .rbp = reg m0 .rsi) (h13 : reg s .r13 = pt m0)
    (h14 : reg s .r14 = BitVec.ofNat 64 (plain m0)) (hpost : EqKernelPost s t) : Plain m0 t := by
  have hn := nums hpre
  have pil : plain m0 ≤ np m0 := Nat.min_le_left _ _
  have h8 : plain m0 ≤ 8 := Nat.min_le_right _ _
  have plN : (BitVec.ofNat 64 (plain m0)).toNat = plain m0 := toNat_ofNat_lt (by omega)
  have capN : (BitVec.ofNat 64 (len m0)).toNat = len m0 := rfl
  obtain ⟨hret, hso, hsv⟩ := hpost
  have hpw : 2 ^ plain m0 ≤ len m0 := pow_cap hn pil
  have hcap : 2 ^ (reg s .rsi).toNat ≤ (reg s .rcx).toNat := by rwa [hn', hc, plN, capN]
  rw [ite_eq_left hcap] at hret
  obtain ⟨ht, hz, hk⟩ := hret
  rw [ho, hc, capN] at hso
  obtain ⟨hb2, hf⟩ := hb.call hn hs (by decide : eqKernelStack ≤ 296) (fun _ h ↦ Or.inl h)
    (fun j _ hj ↦ (frame_not hn (by omega)).1) hso hsv.2
  have hwords : WordAt t.dmem (fb m0 + BitVec.ofNat 64 16) (UInt64.ofBitVec (out m0)) :=
    keep_word hout fun j hj hj' ↦ hf j (by omega) (frame_not hn (by omega)).1
  have hptKeep : ewsOf s.dmem (pt m0) (plain m0) = ewsOf m0.dmem (pt m0) (plain m0) :=
    NativeRustcVm.ewsOf_congr fun _ hx ↦ hb.pt_same hn (by omega)
  have hslice : NativeRustcVmX64.slice s (reg s .rdi) (reg s .rsi) =
      ((pts m0).take (plain m0)).toArray := by
    rw [NativeRustcVmX64.slice, hi, hn', plN, hptKeep]
    exact congrArg List.toArray (ewsOf_take _ _ pil).symm
  have hz' : reg t .rdx = BitVec.ofNat 64 (2 ^ plain m0) := by
    apply BitVec.eq_of_toNat_eq
    rw [hz, hn', plN, toNat_ofNat_lt (by simp only [len, eqKernelScaledCapacity] at hpw; omega)]
  have hweights : EWsAt t.dmem (out m0) (KS m0 (plain m0)).toList := by
    rw [KS_plain, ← hslice, ← ho]
    exact hk
  exact ⟨hb2, by rw [hrsp, hs]; rfl, hwords, (hsv.1 .rbx rfl).trans hbx, (hsv.1 .rbp rfl).trans hbp,
    (hsv.1 .r13 rfl).trans h13, (hsv.1 .r14 rfl).trans h14, ht, hz', hweights⟩

private theorem entry (hp : Placed code k)
    (hek : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    {m0 : MachineData} (hpre : EqKernelScaledPre m0) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + b1Offset) ∧ Plain m0 s.data)
      ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  have hn := nums hpre
  have hS : StackOk m0 112 := stackOk_mono hpre.1 (by decide)
  let E := frameEnv m0 m0 112 (fun _ ↦ 0) (Host.addrOf (k + b1Offset)).toBitVec
  have he : E.WF := frame_wf hS fun _ h ↦ h
  have hm : Match E (frameS 112) m0 := match_frame
  obtain ⟨hx, hwslot, hwr, wo, hsp, hdi, hsi, hdx, hcx, hbx, hbp, h13, h14⟩ := cert0
  have hb := b0_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hb k0.run he (fun _ _ ↦ by
    change (Host.addrOf (k + b1Offset)).toBitVec = (Host.addrOf (k + b0Offset + b0.length)).toBitVec
    rw [Nat.add_assoc, b0_next]) hm fun s hm1 hp1 ↦ ?_
  rw [hx] at hp1
  have hs : rspOf s.data = fb m0 := by
    have h := hm1.regs .rsp _ hsp
    change rspOf s.data = fb m0 + BitVec.ofInt 64 0 at h
    simpa using h
  have hb1 : BK m0 s.data := by
    refine ⟨fun p hp ↦ hm1.bytesAt_write (r := 0) (b := fb m0) (sz := 120) rfl
      (by have := slots_ok p hp; omega) (hwslot p hp), fun p hp ↦ frame_block hm1 he hwr (p := p) ?_, hm1.kept he⟩
    rintro ⟨h1, h2⟩
    have := hn.fbv; have := hn.rsp
    exact hp (out_stack hn (by omega) (by omega))
  have hi : reg s.data .rdi = pt m0 := hm1.regs .rdi _ hdi
  have hn' : reg s.data .rsi = BitVec.ofNat 64 (plain m0) := (hm1.regs .rsi _ hsi).trans (plain_eval m0 rfl)
  have ho : reg s.data .rdx = out m0 := hm1.regs .rdx _ hdx
  have hc : reg s.data .rcx = BitVec.ofNat 64 (len m0) := hm1.regs .rcx _ hcx
  have hp1' := plain_pre hpre hb1 hs hi hn' ho hc
  have hout := wordAt_of_write hm1 (r := 0) (o := 16) (b := fb m0) (sz := 120) rfl (by decide) wo
  have eout : (Sym.reg .rdx).eval E = out m0 := rfl
  rw [eout] at hout
  refine call_then hp1 hek hp1' fun s' hp2 hrsp hpost ↦ ?_
  have hZ : Plain m0 s'.data := plain_post hpre hb1 hs hi hn' ho hc hout hrsp
      (hm1.regs .rbx _ hbx) (hm1.regs .rbp _ hbp) (hm1.regs .r13 _ h13)
      ((hm1.regs .r14 _ h14).trans (plain_eval m0 rfl)) hpost
  exact .done _ ⟨by rw [hp2, Nat.add_assoc, b0_next], hZ⟩

private theorem finish_levels (hp : Placed code k) {m0 : MachineData} (hpre : EqKernelScaledPre m0)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b15Offset)) (hI : Outer m0 (np m0) st.data) :
    Eventually (step1 Host.exe) (Ret m0) st := by
  let E := frameEnv m0 st.data 112
  have he : E.WF := mid_wf hpre hI.level.body
  have hm : Match E (midS 112) st.data := mid_match hI.level.rsp
  obtain ⟨hx, hdm, hax, hdx, hrsp⟩ := cert15
  have hb := b15_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_at hb k15.run he (by rw [hx]; nofun) hpc hm fun s hm' hp' ↦ ?_
  rw [hx] at hp'
  simp only [PcOk] at hp'
  have hd : s.data.dmem = st.data.dmem := hm'.dmem_eq he hdm
  refine epi hp hpre (by rw [hp', Nat.add_assoc, b15_next]) (hI.level.body.of_mem hd)
    (hm'.regs .rsp _ hrsp) (hm'.regs .rax _ hax) ?_ (by rw [hd]; exact hI.weights)
  exact (hm'.regs .rdx _ hdx).trans ((load_word (r := 0) (o := 8) hI.level.loc.size).trans (UInt64.toBitVec_ofBitVec _))

private theorem after_plain (hp : Placed code k)
    (hfill : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.ScaledFill.entryLabel) ScaledFillPre ScaledFillPost)
    (hmul : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    {m0 : MachineData} (hpre : EqKernelScaledPre m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b1Offset)) (hI : Plain m0 st.data) :
    Eventually (step1 Host.exe) (Ret m0) st := by
  have hn := nums hpre
  let E := frameEnv m0 st.data 112
  have he : E.WF := mid_wf hpre hI.body
  have hm : Match E (midS 112) st.data := mid_match hI.rsp
  obtain ⟨x1, d1, r1⟩ := cert1
  have hb1 := b1_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_at hb1 k1.run he (by rw [x1]; nofun) hpc hm fun s hm1 hp1 ↦ ?_
  rw [x1] at hp1
  have eAX : E.regs .rax = 1#64 := hI.rax
  simp only [PcOk, eval_not, eval_cmp_eq, eval_reg, eAX, eval_lit, beq_self_eq_true,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp1
  have hd1 : s.data.dmem = st.data.dmem := hm1.dmem_eq he d1
  have rk1 := regs_eq_of hm hm1 r1
  let E1 := frameEnv m0 s.data 112
  have he1 : E1.WF := mid_wf hpre (hI.body.of_mem hd1)
  have hrbp : reg s.data .rbp = BitVec.ofNat 64 (np m0) := by
    rw [rk1 .rbp (by simp [keptLoop]), hI.rbp]
    simp
  have hm' : Match E1 (shiftS (np m0)) s.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨(rk1 .rsp (by simp)).trans hI.rsp, hrbp, trivial⟩ trivial trivial trivial
  obtain ⟨h2, x2, d2, hax, hdx, h12, r2⟩ := cert2 (np m0) hn.ncap
  have hb2 := b2_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_at (S' := (shifted (np m0)).1) (x := (shifted (np m0)).2) hb2 h2 he1
    (by rw [x2]; nofun) (by rw [hp1, Nat.add_assoc, b1_next]) hm' fun t hm2 hp2 ↦ ?_
  rw [x2] at hp2
  simp only [PcOk, SBool.eval, decide_eq_true_eq] at hp2
  have hd2 : t.data.dmem = st.data.dmem := (hm2.dmem_eq he1 d2).trans hd1
  have rk2 := regs_eq_of hm' hm2 r2
  have hbT := hI.body.of_mem hd2
  have hsT : rspOf t.data = fb m0 + BitVec.ofInt 64 8 := (rk2 .rsp (by simp)).trans ((rk1 .rsp (by simp)).trans hI.rsp)
  by_cases h : np m0 < 9
  · have hl : label_11Offset = b16Offset := by decide
    have hp2 : t.pc = Kraken.Labels.label! label_11 := by simpa only [h, ↓reduceIte] using hp2
    refine epi hp hpre (by simpa only [hl] using hp2.trans (hp.label label_11_at)) hbT hsT
      (hm2.regs .rax _ hax) (hm2.regs .rdx _ hdx) ?_
    rw [hd2, ← show plain m0 = np m0 from Nat.min_eq_left (by omega)]
    exact hI.weights
  · have h8 : plain m0 = 8 := Nat.min_eq_right (by omega)
    have hp3 : t.pc = Host.addrOf (k + b3Offset) := by
      simpa only [h, ↓reduceIte, Nat.add_assoc, b2_next] using hp2
    let E2 := frameEnv m0 t.data 112
    have he2 : E2.WF := mid_wf hpre hbT
    have hmT : Match E2 (midS 112) t.data := mid_match hsT
    obtain ⟨x3, w3, w8, w24, hbp, h14, r3⟩ := cert3
    have hb3 := b3_in_code.trans hp.1 (List.cons_ne_nil _ _)
    refine exec_at hb3 k3.run he2 (by rw [x3]; nofun) hp3 hmT fun u hm3 hp4 ↦ ?_
    rw [x3] at hp4
    simp only [PcOk] at hp4
    have rT (r : Reg64) (hr : r ∈ [.rbx, .rbp, .r13, .r14]) (hr' : r ∈ keptLoop) : reg t.data r = reg st.data r :=
      (rk2 r (List.mem_cons_of_mem _ hr)).trans (rk1 r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr')))
    have rk3 := regs_eq_of hmT hm3 r3
    have hB := hbT.of_frame hn hm3 he2 w3 (by decide)
    have e8 : (Sym.reg .rdx).eval E2 = BitVec.ofNat 64 (2 ^ np m0) := hm2.regs .rdx _ hdx
    have e24 : (Sym.bin .add .W64 (.reg .r13) (ofsS .rbp)).eval E2 = coordPtr m0 (np m0) := by
      rw [eval_add, eval_reg, ofs_eval ((rk2 .rbp (by simp)).trans hrbp)]
      exact congrArg (· + BitVec.ofNat 64 (24 * np m0)) ((rT .r13 (by simp) (by simp [keptLoop])).trans hI.r13)
    have hu14 : (Sym.bin .add .W64 (.reg .r13) (ofsS .r14)).eval E2 = coordPtr m0 8 := by
      rw [eval_add, eval_reg, ofs_eval ((rT .r14 (by simp) (by simp [keptLoop])).trans (h8 ▸ hI.r14))]
      exact congrArg (· + BitVec.ofNat 64 (24 * 8)) ((rT .r13 (by simp) (by simp [keptLoop])).trans hI.r13)
    have hw8 := wordAt_of_write hm3 (r := 0) (o := 8) (b := fb m0) rfl (by decide) w8
    have hw24 := wordAt_of_write hm3 (r := 0) (o := 24) (b := fb m0) rfl (by decide) w24
    rw [e8] at hw8
    rw [e24] at hw24
    have wo : WordAt t.data.dmem (fb m0 + BitVec.ofNat 64 16) (UInt64.ofBitVec (out m0)) := by
      rw [hd2]
      exact hI.outw
    have huo : WordAt u.data.dmem (fb m0 + BitVec.ofNat 64 16) (UInt64.ofBitVec (out m0)) := by
      refine keep_word wo fun j hj hj' ↦ hm3.get?_mem0 he2 fun ⟨w, hw, b, sz, hb, hlo, hhi⟩ ↦ ?_
      obtain ⟨h0, hw'⟩ := cert3_gap w hw
      rw [h0] at hb
      change some (fb m0, 120) = some (b, sz) at hb
      cases hb
      rw [frame_addr hn (by omega)] at hlo hhi
      omega
    have hcnt : reg u.data .r12 = BitVec.ofNat 64 (2 ^ 8) := by
      rw [rk3 .r12 (by simp)]
      exact (hm2.regs .r12 _ h12).trans ((rk1 .rdx (by simp)).trans (h8 ▸ hI.rdx))
    have hIu : Outer m0 8 u.data := by
      refine ⟨⟨hB, ⟨hw8, huo, hw24⟩, (rk3 .rsp (by simp)).trans hsT,
        (rk3 .rbx (by simp)).trans ((rT .rbx (by simp) (by simp [keptLoop])).trans hI.rbx),
        hm3.regs .rbp _ hbp, hcnt⟩, (hm3.regs .r14 _ h14).trans hu14, ?_⟩
      rw [← h8]
      refine ewsAt_congr hI.weights fun x hx ↦ ?_
      rw [Array.length_toList, size_KS m0 le_rfl (Nat.min_le_left _ _), h8] at hx
      have hcap : x < 24 * len m0 := by change x < 24 * 8192; omega
      have e := addr_out hn hcap
      have := hn.os; have := hn.fbv; have := hn.rsp; have := hn.top
      exact (frame_block hm3 he2 w3 (by rw [e]; omega)).trans (by rw [hd2])
    have hl : label_4Offset = b6Offset := by decide
    refine Eventually.bind (levels hp hfill hmul hpre (np m0 - 8) 8 le_rfl (by omega) ?_ hIu)
      fun v ⟨hv, hvI⟩ ↦ finish_levels hp hpre hv hvI
    simpa only [show 8 ≠ np m0 by omega, ↓reduceIte, hl] using hp4.trans (hp.label label_4_at)

/-- The placed specialization returns the capped kernel and confines its writes. -/
theorem eqKernelScaled_spec (hp : Placed code k)
    (hek : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    (hfill : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.ScaledFill.entryLabel) ScaledFillPre ScaledFillPost)
    (hmul : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost) :
    Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.FieldEqKernelScaled.entryLabel) EqKernelScaledPre EqKernelScaledPost := by
  intro m hpre
  rw [hp.label NativeRustcVmX64.Vm.FieldEqKernelScaled.entry_at]
  exact Eventually.bind (entry hp hek hpre) fun s ⟨hp', hi⟩ ↦ after_plain hp hfill hmul hpre hp' hi

end

end NativeRustcVmX64.Field.EqKernelScaled

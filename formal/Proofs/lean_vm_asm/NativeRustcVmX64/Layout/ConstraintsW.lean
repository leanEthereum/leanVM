module

public import NativeRustcVmX64.Layout.ConstraintsW.Load
public import Bridge.NativeRustcVmX64.Code.Vm.EWMul.Names

/-! `constraints_w` reads the three JUMP operands before writing either result. -/

namespace NativeRustcVmX64.Layout.ConstraintsW

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.ConstraintsW NativeVm.Model
open NativeRustcVm (EWAt EWsAt WordAt ewOf ewOf_of_ewAt)
open NativeRustcVmX64.Field (frameEnv frame_wf frame_noWrap match_frame leaf_done)
open NativeRustcVmX64.Arrays (Body after_eq exec_after ewAt_of_writes eval_reg eval_load eval_lit
  eval_xor eval_cmp_eq eval_not ewArg_xor one_add_ewArg ew_add_comm load_word written_region0
  written_region not_inRange_of_apart)

public section

theorem constraintsW_jump (r : Array EW) :
    constraintsW 4 r = #[r.getD 13 0 + r.getD 5 0 * r.getD 12 0,
      r.getD 5 0 * (r.getD 13 0 + 1)] := by
  unfold constraintsW LeanVM.Protocol.Verifier.opJump
  rfl

theorem constraintsW_other {op : Nat} (h : op ≠ 4) (r : Array EW) : constraintsW op r = #[] := by
  simp [constraintsW, LeanVM.Protocol.Verifier.opJump, h]

abbrev Post (m : MachineData) (s : MachineState) :=
  s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧ ConstraintsWPost m s.data

variable {m : MachineData}

private theorem limbs (a : EW) : ewArg a.c0.toBitVec a.c1.toBitVec a.c2.toBitVec = a := by
  cases a; rfl

private theorem loadLocal {st : MachineData} {env : Env} (hm : env.mem0 = st.dmem)
    (hb : env.base 0 = fb m) {o : Nat} {v : EW} (h : EWAt st.dmem (scratch m o) v) :
    env.load 0 o 8 = v.c0.toBitVec ∧ env.load 0 (o + 8) 8 = v.c1.toBitVec ∧
      env.load 0 (o + 16) 8 = v.c2.toBitVec := by
  obtain ⟨h0, h1, h2⟩ := NativeRustcVm.ewAt_iff.mp h
  refine ⟨load_word (by rwa [hm, hb]), load_word (by rwa [hm, hb, ← addr_add]),
    load_word (by rwa [hm, hb, ← addr_add])⟩

private theorem onOut {st : MachineData} (hf : InBody m st) : OutBody m st :=
  ⟨hf.rsp, hf.frame, hf.regs,
    fun p hp ↦ hf.same p (fun h ↦ h.elim (Arrays.not_inRange_zero p) (fun h ↦ hp (.inr h))), hf.kept⟩

private abbrev outEnv (m st : MachineData) := Env.ofMachine st [(fb m, 152), (out m, 48)]

private theorem outMatch [Labels] {st : MachineData} (h : ConstraintsWPre m) (hf : OutBody m st)
    (hr : reg st .rbx = out m) : (outEnv m st).WF ∧ Match (outEnv m st) outS st := by
  have hS := Arrays.stackOk_mono h.1 frame_le
  obtain ⟨hm, hn⟩ := h.2.2.1
  refine ⟨Env.wf_of ⟨⟨fun j hj ↦ hf.kept _ (hS.2.2 j hj), frame_noWrap hS⟩,
    ⟨fun j hj ↦ hf.kept _ (hm j hj), hn⟩, trivial⟩
    (List.pairwise_pair.mpr (Arrays.offStack_apart_frame h.1 frame_le h.2.2.2)),
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hf.rsp, hr.trans (BitVec.add_zero _).symm, trivial⟩
      trivial trivial trivial⟩

private theorem mul_le : F + ewMulStack ≤ S := le_rfl

private theorem local_range (h : ConstraintsWPre m) {a p : BitVec 64} {o L : Nat}
    (ha : a = scratch m o) (ho : o + 24 ≤ L) (hL : L ≤ 144)
    (hp : InRange a 24 p) : InRange (fb m) L p := by
  have hn : (fb m).toNat + 152 ≤ 2 ^ 64 := frame_noWrap (Arrays.stackOk_mono h.1 frame_le)
  have he := toNat_add_ofNat (fb m) o (by omega)
  rw [ha, Sym.inRange_iff (x := fb m + BitVec.ofNat 64 o) (n := 24) (by rw [he]; omega), he] at hp
  rw [Sym.inRange_iff (by omega)]
  omega

private theorem mulPre (h : ConstraintsWPre m) {d : MachineData} (hsp : rspOf d = fb m)
    (hk : Kept m.dmem d.dmem) (hs : StackOk d ewMulStack) {o₀ o₁ o₂ : Nat}
    (h₀ : reg d .rdi = scratch m o₀) (h₁ : reg d .rsi = scratch m o₁) (h₂ : reg d .rdx = scratch m o₂)
    (ho₀ : 8 ≤ o₀ ∧ o₀ + 24 ≤ 144) (ho₁ : 8 ≤ o₁ ∧ o₁ + 24 ≤ 144)
    (ho₂ : 8 ≤ o₂ ∧ o₂ + 24 ≤ 144) : EWMulPre d := by
  refine ⟨hs, ?_, ?_, ?_⟩
  · rw [h₀]; exact Arrays.ewArgOk_local h.1 mul_le ho₀.1 ho₀.2 hsp hk
  · rw [h₁]; exact Arrays.ewArgOk_local h.1 mul_le ho₁.1 ho₁.2 hsp hk
  · rw [h₂]; exact Arrays.ewArgOk_local h.1 mul_le ho₂.1 ho₂.2 hsp hk

private theorem keepCondition (h : ConstraintsWPre m) {d d' : MachineData} (hsp : rspOf d = fb m)
    (hs : Changes d d' ewMulStack (scratch m 8) 24)
    (hv : EWAt d.dmem (scratch m 56) (value m 5)) : EWAt d'.dmem (scratch m 56) (value m 5) := by
  refine NativeRustcVm.BytesAt.of_sameOutside hv hs fun j hj ↦ ?_
  rw [NativeRustcVm.length_ewBytes] at hj
  rw [addr_add]
  rintro (ho | hd)
  · have hn : (fb m).toNat + 152 ≤ 2 ^ 64 := frame_noWrap (Arrays.stackOk_mono h.1 frame_le)
    exact Arrays.not_inRange_above (by omega) (by omega) (local_range h rfl (L := 32) (by decide) (by decide) ho)
  · have hcall := h.1.1
    have hb : (fb m).toNat = (rspOf m).toNat - 144 := Arrays.stackBelow_toNat (frame_le.trans hcall)
    have hn : (fb m).toNat + 152 ≤ 2 ^ 64 := frame_noWrap (Arrays.stackOk_mono h.1 frame_le)
    unfold stackBelow at hd
    rw [hsp] at hd
    exact Arrays.not_inRange_below (by rw [hb]; change 144 + ewMulStack ≤ (rspOf m).toNat at hcall; omega)
      (by omega) hd

private theorem bytesOfFirst {d d' : MachineData} (h : ConstraintsWPre m)
    (hd : SameOutside d.dmem d'.dmem (InRange (stackBelow m S) S)) {v : EW}
    (h₀ : EWAt d.dmem (out m) v) : EWAt d'.dmem (out m) v := by
  refine NativeRustcVm.BytesAt.of_sameOutside h₀ hd fun i hi ↦ ?_
  rw [NativeRustcVm.length_ewBytes] at hi
  have hn : NoWrap (stackBelow m S) (S + 8) := frame_noWrap h.1
  exact not_inRange_of_apart (Arrays.apart_mono h.2.2.2 (by omega : S ≤ S + 8))
    h.2.2.1.2 (NativeRustcVm.NoWrap.mono hn (by omega)) (by omega : i < 48)

variable [Host] {k : Nat}

private theorem storeSecond (hp : Placed code k) (h : ConstraintsWPre m) (hop : (reg m .rdi).toNat = 4)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b11Offset))
    (hf : OutBody m st.data) (hb : reg st.data .rbx = out m)
    (h₀ : EWAt st.data.dmem (out m) (value m 13 + value m 5 * value m 12))
    (h₁ : EWAt st.data.dmem (scratch m 80) (value m 5 * (value m 13 + 1))) :
    Eventually (step1 Host.exe) (Post m) st := by
  obtain ⟨hwf, hm⟩ := outMatch h hf hb
  have hin := b11_in_code.trans hp.1 (by simp [b11])
  rw [← List.take_append_drop 6 b11] at hin
  have hparts := hin.append
  refine exec_at hparts.1 run_secondStore hwf (by intro l h; cases h) hpc hm fun s hm' hc ↦ ?_
  obtain ⟨hk, hw, hnone, hwrite⟩ := after_eq run_secondStore ▸ second_store
  have hfb := Layout.body_of_store hf hwf hm hm' hk (r := 1) (by decide) rfl hw
    (fun _ hp ↦ hp) (fun p hp ↦ (slots_ok p hp).2)
  have h₀' : EWAt s.data.dmem (out m) (value m 13 + value m 5 * value m 12) := by
    rw [← BitVec.add_zero (out m)]
    refine Arrays.bytesAt_keep hm' (r := 1) (o := 0) rfl (by rw [NativeRustcVm.length_ewBytes]; decide)
      (by rwa [NativeRustcVm.length_ewBytes]) ?_
    rw [BitVec.add_zero]; exact h₀
  have h₁' := ewAt_of_writes hm' (r := 1) (o := 24) rfl (by decide) hwrite.1 hwrite.2.1 hwrite.2.2
  obtain ⟨w0, w1, w2⟩ := loadLocal (env := outEnv m st.data) rfl rfl h₁
  rw [eval_load, eval_load, eval_load, w0, w1, w2, limbs] at h₁'
  have hs := hfb.wf (vars := fun _ ↦ 0) (ret := 0) h.1 frame_le
  refine exec_at hparts.2 run_epilogue hs (by intro l h; cases h) hc hfb.mid_match fun s' hm'' hc' ↦ .done _ ?_
  obtain ⟨hrest, hmem, hrax⟩ := after_eq run_epilogue ▸ epilogue_restores
  obtain ⟨hpc', hrsp, hd, hsv⟩ := hfb.done h.1 frame_le hm'' hc' hrest hmem
    (Arrays.ret_not_in h.1 h.2.2.1.2 h.2.2.2)
  have he : constraintsW (reg m .rdi).toNat (row m) =
      #[value m 13 + value m 5 * value m 12, value m 5 * (value m 13 + 1)] := by
    rw [hop, constraintsW_jump]
  refine ⟨hpc', hrsp, ?_, ?_, fun p hp ↦ by rw [hd]; exact hfb.same p hp, hsv⟩
  · rw [he, show reg s'.data .rax = 2#64 from hm''.regs .rax (.lit 2) hrax]; rfl
  · rw [he, hd]
    show EWsAt _ _ ([_] ++ [_])
    rw [NativeRustcVm.ewsAt_append_iff, NativeRustcVm.ewsAt_singleton_iff,
      NativeRustcVm.ewsAt_singleton_iff]
    exact ⟨h₀', h₁'⟩

private theorem callSecond (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (h : ConstraintsWPre m) (hop : (reg m .rdi).toNat = 4)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b10Offset + firstStore.length))
    (hf : OutBody m st.data) (hb : reg st.data .rbx = out m)
    (hflag : flagRegs st.data = value m 13)
    (hcond : EWAt st.data.dmem (scratch m 56) (value m 5))
    (hcondReg : reg st.data .r14 = scratch m 56)
    (h₀ : EWAt st.data.dmem (out m) (value m 13 + value m 5 * value m 12)) :
    Eventually (step1 Host.exe) (Post m) st := by
  have hin := b10_in_code.trans hp.1 (by simp [b10])
  rw [← List.take_append_drop 9 b10] at hin
  have hparts := hin.append
  let r := (Host.addrOf (k + b11Offset)).toBitVec
  have hwf := hf.wf (vars := fun _ ↦ 0) (ret := r) h.1 frame_le
  have hm := hf.mid_match (vars := fun _ ↦ 0) (ret := r)
  refine exec_at hparts.2 run_secondCall hwf (by intro l hl; rfl) hpc hm fun sc hc hcc ↦ ?_
  obtain ⟨hk, hsp, hw, hstores⟩ := after_eq run_secondCall ▸ second_call
  have hro : reg sc.data .rdi = scratch m 80 := hc.regs .rdi (.ptr 0 80) rfl
  have hr₁ : reg sc.data .rsi = scratch m 56 := (hc.regs .rsi (.reg .r14) rfl).trans hcondReg
  have hr₂ : reg sc.data .rdx = scratch m 8 := hc.regs .rdx (.ptr 0 8) rfl
  have hP := fun hsp hk hs ↦ mulPre h hsp hk hs hro hr₁ hr₂ (by decide) (by decide) (by decide)
  have hcc' : PcOk (frameEnv m st.data F (ret := r)) (.call NativeRustcVmX64.Vm.EWMul.entryLabel)
      (Host.addrOf (k + b11Offset)) sc := by
    simpa only [Nat.add_assoc, show (b10.take 9).length + (b10.drop 9).length = b10.length by decide,
      b10_next] using hcc
  have ha := keepLocal hc hwf rfl rfl (by decide) (by decide) hcond hw
  have hflag' : EWAt sc.data.dmem (scratch m 8) (value m 13 + 1) := by
    have hwv := ewAt_of_writes hc (r := 0) (o := 8) rfl (by decide) hstores.1 hstores.2.1 hstores.2.2
    rw [eval_xor, eval_reg, eval_reg, eval_reg, eval_lit, Env.ofMachine_regs,
      Env.ofMachine_regs, Env.ofMachine_regs, one_add_ewArg, ← flagRegs, hflag, ew_add_comm] at hwv
    exact hwv
  refine hf.callEW hmul h.1 mul_le (by decide) (L := 104) (by decide) slots_ok hwf hm hc hcc'
    hk hsp (fun w hmem ↦ ⟨(hw w hmem).1, (hw w hmem).2.trans (by decide)⟩) hP
    (fun p hg ↦ .inl (local_range h hro (L := 104) (by decide) (by decide) hg)) (arg_out_frame h) ?_
  intro sd hpc' hfd hv hsv hchanges
  have ho : reg sd.data .rbx = out m := (hsv.1 .rbx rfl).trans ((hc.regs .rbx (.reg .rbx) rfl).trans hb)
  have h₀' : EWAt sc.data.dmem (out m) (value m 13 + value m 5 * value m 12) := by
    apply bytesOfFirst h (d := st.data) _ h₀
    intro p hp
    refine hc.get?_mem0 hwf fun hw' ↦ hp ?_
    have hwr := written_region0 rfl hwf (k := 32) (by decide) hw hw'
    exact Arrays.inRange_stack (F := F) (n := 0) (k := 32) h.1.1 (by simpa using frame_le) (by decide)
      (by simpa using hwr)
  have h₀'' : EWAt sd.data.dmem (out m) (value m 13 + value m 5 * value m 12) := by
    apply bytesOfFirst h (d := sc.data) _ h₀'
    intro p hp
    refine hchanges p fun hc' ↦ hp ?_
    rcases hc' with ho | hst
    · have hwr := local_range h hro (L := 104) (by decide) (by decide) ho
      exact Arrays.inRange_stack (F := F) (n := 0) (k := 104) h.1.1 (by simpa using frame_le) (by decide)
        (by simpa using hwr)
    · have hrsp : rspOf sc.data = fb m := (hc.regs .rsp (.ptr 0 0) rfl).trans (BitVec.add_zero _)
      unfold stackBelow at hst
      rw [hrsp] at hst
      exact Arrays.inRange_stack (F := F) (n := ewMulStack) h.1.1 mul_le (Nat.zero_le _)
        (by simpa using hst)
  have h₁ : EWAt sd.data.dmem (scratch m 80) (value m 5 * (value m 13 + 1)) := by
    rwa [hro, hr₁, hr₂, ewOf_of_ewAt ha, ewOf_of_ewAt hflag'] at hv
  exact storeSecond hp h hop hpc' hfd ho h₀'' h₁

private theorem storeFirst (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (h : ConstraintsWPre m) (hop : (reg m .rdi).toNat = 4)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b10Offset))
    (hf : OutBody m st.data) (hb : reg st.data .rbx = out m)
    (hflag : flagRegs st.data = value m 13) (hcond : EWAt st.data.dmem (scratch m 56) (value m 5))
    (hcondReg : reg st.data .r14 = scratch m 56)
    (hprod : EWAt st.data.dmem (scratch m 8) (value m 5 * value m 12)) :
    Eventually (step1 Host.exe) (Post m) st := by
  obtain ⟨hwf, hm⟩ := outMatch h hf hb
  have hin := b10_in_code.trans hp.1 (by simp [b10])
  rw [← List.take_append_drop 9 b10] at hin
  refine exec_at hin.append.1 run_firstStore hwf (by intro l h; cases h) hpc hm fun s hm' hc ↦ ?_
  obtain ⟨hk, hw, hv⟩ := after_eq run_firstStore ▸ first_store
  have hw48 := fun w hmem ↦ And.intro (hw w hmem).1 ((hw w hmem).2.trans (by decide : 24 ≤ 48))
  have hfb := Layout.body_of_store hf hwf hm hm' hk (r := 1) (by decide) rfl hw48
    (fun _ hp ↦ hp) (fun p hp ↦ (slots_ok p hp).2)
  have hcond' : EWAt s.data.dmem (scratch m 56) (value m 5) := by
    intro j hj
    have hj' : j < 24 := by rwa [NativeRustcVm.length_ewBytes] at hj
    rw [addr_add, hm'.get?_mem0 hwf (fun hw' ↦ ?_), ← addr_add]
    · exact hcond j hj
    · exact arg_out_frame h _ (by change 56 + j < 152; omega)
        (written_region (r := 1) rfl hwf le_rfl hw48 hw')
  have hflag' : flagRegs s.data = value m 13 := by
    unfold flagRegs at hflag ⊢
    rw [show reg s.data .r15 = reg st.data .r15 from Match.reg_eq (r := .r15) hm hm' rfl rfl,
      show reg s.data .r12 = reg st.data .r12 from Match.reg_eq (r := .r12) hm hm' rfl rfl,
      show reg s.data .r13 = reg st.data .r13 from Match.reg_eq (r := .r13) hm hm' rfl rfl, hflag]
  have h₀ := ewAt_of_writes hm' (r := 1) (o := 0) rfl (by decide) hv.1 hv.2.1 hv.2.2
  obtain ⟨w0, w1, w2⟩ := loadLocal (env := outEnv m st.data) rfl rfl hprod
  rw [eval_xor, eval_xor, eval_xor, eval_reg, eval_reg, eval_reg, eval_load, eval_load, eval_load,
    w0, w1, w2, Env.ofMachine_regs, Env.ofMachine_regs, Env.ofMachine_regs,
    ewArg_xor, limbs, ← flagRegs, hflag, ew_add_comm, BitVec.add_zero] at h₀
  exact callSecond hp hmul h hop hc hfb ((Match.reg_eq (r := .rbx) hm hm' rfl rfl).trans hb)
    hflag' hcond' ((Match.reg_eq (r := .r14) hm hm' rfl rfl).trans hcondReg) h₀

private theorem callFirst (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (h : ConstraintsWPre m) (hop : (reg m .rdi).toNat = 4) {st : MachineState}
    (hready : Ready m k st) : Eventually (step1 Host.exe) (Post m) st := by
  obtain ⟨hpc, hi⟩ := hready
  have hf := onOut hi.body
  let r := (Host.addrOf (k + b10Offset)).toBitVec
  have hwf := hf.wf (vars := fun _ ↦ 0) (ret := r) h.1 frame_le
  have hm := hf.mid_match (vars := fun _ ↦ 0) (ret := r)
  refine exec_at (b9_in_code.trans hp.1 (by simp [b9])) run_b9 hwf
    (by intro l hl; simp only [r, frameEnv, Env.ofMachine_ret, Nat.add_assoc, b9_next]) hpc hm
    fun sc hc hcc ↦ ?_
  obtain ⟨hk, hsp, hw⟩ := after_eq run_b9 ▸ b9_call
  have hro : reg sc.data .rdi = scratch m 8 := hc.regs .rdi (.ptr 0 8) rfl
  have hr₁ : reg sc.data .rsi = scratch m 56 := hc.regs .rsi (.ptr 0 56) rfl
  have hr₂ : reg sc.data .rdx = scratch m 32 := hc.regs .rdx (.ptr 0 32) rfl
  have hP := fun hsp hk hs ↦ mulPre h hsp hk hs hro hr₁ hr₂ (by decide) (by decide) (by decide)
  have hcc' : PcOk (frameEnv m st.data F (ret := r)) (.call NativeRustcVmX64.Vm.EWMul.entryLabel)
      (Host.addrOf (k + b10Offset)) sc := by simpa only [Nat.add_assoc, b9_next] using hcc
  have ha := keepLocal hc hwf rfl rfl (by decide) (by decide) hi.condition hw
  have hb := keepLocal hc hwf rfl rfl (by decide) (by decide) hi.inverse hw
  refine hf.callEW hmul h.1 mul_le (by decide) (L := 32) (by decide)
    (fun p hp ↦ ⟨(by have hs := (slots_ok p hp).1; omega), (slots_ok p hp).2⟩)
    hwf hm hc hcc' hk hsp (fun w hmem ↦ ⟨(hw w hmem).1, (hw w hmem).2.trans (by decide)⟩)
    hP (fun p hg ↦ .inl (local_range h hro (L := 32) (by decide) (by decide) hg))
    (arg_out_frame h) ?_
  intro sd hpc' hfd hv hsv hchanges
  have hsp' : rspOf sc.data = fb m := (hc.regs .rsp (.ptr 0 0) rfl).trans (BitVec.add_zero _)
  have hflag : flagRegs sd.data = value m 13 := by
    unfold flagRegs
    rw [show reg sd.data .r15 = reg st.data .r15 from (hsv.1 .r15 rfl).trans (hc.regs .r15 (.reg .r15) rfl),
      show reg sd.data .r12 = reg st.data .r12 from (hsv.1 .r12 rfl).trans (hc.regs .r12 (.reg .r12) rfl),
      show reg sd.data .r13 = reg st.data .r13 from (hsv.1 .r13 rfl).trans (hc.regs .r13 (.reg .r13) rfl)]
    exact hi.flag
  have hcond := keepCondition h hsp' (by rwa [← hro]) ha
  have hprod : EWAt sd.data.dmem (scratch m 8) (value m 5 * value m 12) := by
    rwa [hro, hr₁, hr₂, ewOf_of_ewAt ha, ewOf_of_ewAt hb] at hv
  exact storeFirst hp hmul h hop hpc' hfd
    ((hsv.1 .rbx rfl).trans ((hc.regs .rbx (.reg .rbx) rfl).trans hi.outReg)) hflag hcond
    ((hsv.1 .r14 rfl).trans (hc.regs .r14 (.ptr 0 56) rfl)) hprod

/-- The placed `constraints_w` returns exactly two cubic constraints for JUMP and none otherwise. -/
theorem constraintsW_spec (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost) :
    Spec (Labels.label entryLabel) ConstraintsWPre ConstraintsWPost := by
  intro m h
  rw [show Labels.label entryLabel = Host.addrOf (k + b0Offset) from hp.label entry_at]
  have hS := Arrays.stackOk_mono h.1 frame_le
  have hwf := frame_wf (m := m) (vars := fun _ ↦ 0) (ret := 0) hS fun _ hp ↦ hp
  refine exec_then (b0_in_code.trans hp.1 (by simp [b0])) run_b0 hwf (by intro l h; cases h) match_frame
    fun s hm hc ↦ ?_
  simp only [PcOk, Nat.add_assoc, b0_next] at hc
  rw [eval_not, eval_cmp_eq, eval_reg, eval_lit, Env.ofMachine_regs, beq_ofNat _ (by decide)] at hc
  obtain ⟨ht, hf⟩ := Arrays.pc_cond hc
  by_cases hop : (reg m .rdi).toNat = 4
  · refine exec_at (b1_in_code.trans hp.1 (by simp [b1])) (exec_after run_b0 run_b1) hwf
      (by intro l h; cases h) (hf (by simp [hop])) hm fun s1 hm1 hc1 ↦ ?_
    obtain ⟨hslots, hregs, hmem, hsp⟩ := after_eq (exec_after run_b0 run_b1) ▸ b1_entry
    have hfb : InBody m s1.data := Body.of_entry h.1 frame_le hm1 hsp hslots hregs hmem
    have hr : InputRegs m s1.data := ⟨hm1.regs .rbx (.reg .rcx) rfl,
      hm1.regs .rsi (.reg .rsi) rfl, hm1.regs .rdx (.reg .rdx) rfl⟩
    simp only [PcOk, Nat.add_assoc, b1_next] at hc1
    rw [eval_len_le _ (by decide), Env.ofMachine_regs] at hc1
    obtain ⟨ht, hf⟩ := Arrays.pc_cond hc1
    have hready : Eventually (step1 Host.exe) (Ready m k) s1 := by
      by_cases hn : n m ≤ 5
      · exact defaultCond hp h ((ht (by simp [show (reg m .rdx).toNat ≤ 5 from hn])).trans
          (hp.label label_3_at)) hfb hr hn
      · exact readCond hp h (hf (by simp [show ¬(reg m .rdx).toNat ≤ 5 from hn])) hfb hr (by omega)
    exact hready.bind fun _ h' ↦ callFirst hp hmul h hop h'
  · refine exec_at (b5_in_code.trans hp.1 (by simp [b5])) (exec_after run_b0 run_b5) hwf
      (by intro l h; cases h) ((ht (by simp [hop])).trans (hp.label label_1_at)) hm fun s1 hm1 hc1 ↦ .done _ ?_
    obtain ⟨hsp, hk, hmem, hrax⟩ := after_eq (exec_after run_b0 run_b5) ▸ b5_ret
    obtain ⟨hc, hs, hd, hsv⟩ := leaf_done hS hm1 hc1 hsp hk (by rw [hmem]; simp)
    refine ⟨hc, hs, ?_, ?_, fun p hp ↦ hd p fun hpr ↦ hp (.inr ?_), hsv⟩
    · rw [constraintsW_other hop, show reg s1.data .rax = 0#64 from hm1.regs .rax (.lit 0) hrax]
      rfl
    · rw [constraintsW_other hop]; intro i hi; simp at hi
    · exact Arrays.inRange_stack (F := F) (n := 0) h.1.1 (by simpa using frame_le) le_rfl
        (by simpa using hpr)

end
end NativeRustcVmX64.Layout.ConstraintsW

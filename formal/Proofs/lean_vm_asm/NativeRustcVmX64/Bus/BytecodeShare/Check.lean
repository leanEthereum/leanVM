module

public import NativeRustcVmX64.Bus.BytecodeShare.Compare
public import NativeRustcVmX64.Bus.Common
public import NativeRustcVm.Arrays.EqKernel

namespace NativeRustcVmX64.Bus.BytecodeShare

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.BytecodeShare NativeRustcVmX64.Transcript
open NativeRustcVmX64.Sumcheck NativeRustcVmX64.Bus NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVm (EWAt EWsAt WordAt ewOf ewsOf)

set_option linter.concreteInstances false

public section

variable [Host] {a : NativeRustcVm.Region} {s0 s : TState} {m0 d d' : MachineData} {k : Nat}

private theorem local_slice (h : BytecodeSharePre a s0 m0) (hf : BF m0 (OT m0) 0 d)
    {Nc o n : Nat} (hle : 656 + Nc ≤ bytecodeShareStack) (ho : 8 ≤ o) (hn : o + 24 * n ≤ 656) :
    SliceOk d (off (fa m0) o) (BitVec.ofNat 64 n) Nc := by
  have hnum : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold SliceOk
  rw [hnum]
  have hw := (ctx_of h).outOk_frame (hf.at h OT_OA) hle ho hn
  exact ⟨⟨hw.1,hw.2.1⟩, hw.2.2.2.2.1⟩

private theorem local_ew (h : BytecodeSharePre a s0 m0) (hf : BF m0 (OT m0) 0 d)
    {Nc o : Nat} (hle : 656 + Nc ≤ bytecodeShareStack) (ho : 8 ≤ o) (hn : o + 24 ≤ 656) :
    EWArgOk d (off (fa m0) o) Nc := by
  have hw := (ctx_of h).outOk_frame (hf.at h OT_OA) hle ho hn
  exact ⟨hw.1,hw.2.1,hw.2.2.2.2.1⟩

private theorem local_change (h : BytecodeSharePre a s0 m0) (hf : BF m0 (OT m0) 0 d)
    {Nc o n : Nat} (hle : 656 + Nc ≤ bytecodeShareStack) (hlo : o + n ≤ 608)
    (hsv : Saved d d') (hrsp : rspOf d' = rspOf d + 8#64)
    (hc : NativeRustcVm.SameOutside d.dmem d'.dmem (fun q ↦ NativeRustcVm.InRange (off (fa m0) o) n q ∨
      NativeRustcVm.InRange (stackBelow d Nc) Nc q)) : BF m0 (OT m0) 8 d' :=
  hf.call h OT_OA hle hsv hrsp (fun q hq ↦ ⟨.inr (stk_local h (by omega) hq), notHigh_local h hlo hq⟩) hc

private theorem local_keep (h : BytecodeSharePre a s0 m0) (hf : BF m0 (OT m0) 0 d)
    {Nc o n : Nat} (hle : 656 + Nc ≤ bytecodeShareStack) (hlo : o + n ≤ 656)
    (hc : NativeRustcVm.SameOutside d.dmem d'.dmem (fun q ↦ NativeRustcVm.InRange (off (fa m0) o) n q ∨
      NativeRustcVm.InRange (stackBelow d Nc) Nc q))
    {l r : Nat} (hl : 8 ≤ l) (hr : r ≤ 656) (ha : r ≤ o ∨ o + n ≤ l) : Keep m0 d d' l r :=
  fun h1 h2 hb ↦ keep_call h (hf.at h OT_OA) hle hc (by omega) (by omega)
    (fun i hi hq ↦ not_local h (by omega) (by omega) (by omega) hq) hb

private theorem local_ts (h : BytecodeSharePre a s0 m0) (hf : BF m0 (OT m0) 0 d)
    {Nc o n : Nat} (hle : 656 + Nc ≤ bytecodeShareStack) (hlo : o + n ≤ 656) (hsv : Saved d d')
    (hc : NativeRustcVm.SameOutside d.dmem d'.dmem (fun q ↦ NativeRustcVm.InRange (off (fa m0) o) n q ∨
      NativeRustcVm.InRange (stackBelow d Nc) Nc q)) (ht : TStateAt d.dmem (tAt m0) a s) :
    TStateAt d'.dmem (tAt m0) a s :=
  tstate_keep h hc hsv.2 (fun _ hq ↦ .inr (.inr (hq.elim (stk_local h hlo)
    fun e ↦ ((ctx_of h).inRange_callee (hf.at h OT_OA) hle e).1))) ht

private theorem block_ts (h : BytecodeSharePre a s0 m0)
    (hc : NativeRustcVm.SameOutside d.dmem d'.dmem (NativeRustcVm.InRange (fa m0) 656))
    (hk : Kept d.dmem d'.dmem) (ht : TStateAt d.dmem (tAt m0) a s) : TStateAt d'.dmem (tAt m0) a s :=
  tstate_keep h hc hk (fun _ hq ↦ .inr (.inr ((ctx_of h).inRange_frame hq))) ht

private theorem closed_weights (h : BytecodeSharePre a s0 m0) (hf : BF m0 (OT m0) 0 d) :
    SliceOk d (wAt m0) 16#64 dotStack ∧ slice d (wAt m0) 16#64 = wts m0 := by
  have hw := (pre_parts h).2.2.2.2.1
  have hap := (pre_parts h).2.2.2.2.2.2.2.2.2.2.2.1
  have c := ctx_of h
  have hat := hf.at h OT_OA
  refine ⟨⟨⟨Mapped.keeps hw.1.1 hf.frame.kept, hw.1.2⟩, c.apart hat le_dot hw.2⟩, ?_⟩
  apply congrArg List.toArray
  exact NativeRustcVm.ewsOf_congr fun j hj ↦ hf.same _ fun hq ↦ by
    rcases hq with hq | hq
    · exact NativeRustcVm.Apart.not_inRange_add hap hw.1.2 c.fp.1.2 hj hq
    · exact NativeRustcVm.Apart.not_inRange_add hw.2 hw.1.2 c.noWrap_stack hj (inRange_mono hq (by omega))

private theorem kernel_dot (hp : Placed code k) (h : BytecodeSharePre a s0 m0) (hdot : DotSpec) (hmul : MulSpec)
    (hf : BF m0 (OT m0) 8 d) {sh cl v : EW} {sp : Array EW} (hd : Checked a m0 d s sh cl v sp)
    (hk : EWsAt d.dmem (off (fa m0) 224) (eqKernel sp).toList)
    (hr : res s0 m0 = if cl == dot (eqKernel sp) (wts m0) * v then
      some ((sh, slice m0 (bAt m0) (reg m0 .r8) ++ sp, v), s) else none) :
    Eventually (step1 Host.exe) (Goal a s0 m0) ⟨d, Host.addrOf (k + b9Offset)⟩ := by
  let ret := (Host.addrOf (k + b9Offset + b9.length)).toBitVec
  have wf := wf_envB h hf.frame.kept ret
  have ex : exec b9 bodyS = some (after b9 bodyS, .call NativeRustcVmX64.Vm.Dot.entryLabel) :=
    run_b9.trans (by rw [after_eq run_b9])
  refine exec_then (infix_of b9_in_code (by simp [b9]) hp) ex wf (fun _ _ ↦ rfl)
    (match_bodyS hf ret) fun st hm pc ↦ ?_
  obtain ⟨hmid, e1, eb, e2, e3, e4, e5, hkp, hws⟩ := ok_b9
  obtain ⟨hf', so⟩ := hf.block h hm hmid hkp
  have hl : Keep m0 d st.data 8 656 := fun h1 h2 hb ↦
    keep_block wf hm hmid hws (l := 8) (r := 656) (by decide) (by decide) (.inr (by decide)) h1 h2 hb
  have hd' := hd.keep (fun h1 h2 hb ↦ hl h1 (by omega) hb) (fun h1 h2 hb ↦ hl (by omega) (by omega) hb) (block_ts h so (hm.kept wf) hd.ts)
  have hk' := hl (by decide) (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, NativeRustcVm.size_eqKernel, hd.size]; decide) hk
  have ek : (eqKernel sp).toList.length = 16 := by rw [Array.length_toList, NativeRustcVm.size_eqKernel, hd.size]; rfl
  have e1' : reg st.data .rdi = off (fa m0) 80 := (hm.regs _ _ e1).trans (eval_ptr0 80)
  have e2' : reg st.data .rsi = off (fa m0) 224 := (hm.regs _ _ e2).trans (eval_ptr0 224)
  have e3' : reg st.data .rdx = 16#64 := hm.regs _ _ e3
  have e4' : reg st.data .rcx = wAt m0 := (hm.regs _ _ e4).trans hf.r13
  have e5' : reg st.data .r8 = 16#64 := hm.regs _ _ e5
  have eb' : reg st.data .rbp = off (fa m0) 80 := (hm.regs _ _ eb).trans (eval_ptr0 80)
  have hat := hf'.at h OT_OA
  have c := ctx_of h
  have hw := closed_weights h hf'
  have ho := local_ew h hf' le_dot (o := 80) (by decide) (by decide)
  have pre : DotPre st.data := by
    unfold DotPre EWResultOk EWResultApart
    rw [e1',e2',e3',e4',e5']
    exact ⟨c.stackOk hat le_dot, local_slice h hf' le_dot (n := 16) (by decide) (by decide), hw.1,
      ⟨⟨ho.1,ho.2.1⟩,ho.2.2⟩,
      c.apart_local (by decide) (by decide) (by decide),
      Apart.symm' (c.apart_of_stack (pre_parts h).2.2.2.2.1.2 (by decide)), by decide⟩
  refine call_then pc hdot pre fun st2 pc2 sp2 ⟨hDot, ch, sv⟩ ↦ ?_
  rw [e1',e2',e3',e4',e5',hw.2, slice_of_ewsAt hk' (show (16#64).toNat = _ from ek.symm), Array.toArray_toList] at hDot
  rw [e1'] at ch
  have hf2 := local_change h hf' le_dot (by decide) sv sp2 ch
  have hd2 := hd'.keep (local_keep h hf' le_dot (by decide) ch (by decide) (by decide) (.inl (by decide)))
    (local_keep h hf' le_dot (by decide) ch (by decide) (by decide) (.inr (by decide))) (local_ts h hf' le_dot (by decide) sv ch hd'.ts)
  have eb2 := (sv.1 .rbp rfl).trans eb'
  have wf2 := wf_envB h hf2.frame.kept (Host.addrOf (k + b10Offset + b10.length)).toBitVec
  have ex2 : exec b10 bodyS = some (after b10 bodyS, .call NativeRustcVmX64.Vm.EWMul.entryLabel) :=
    run_b10.trans (by rw [after_eq run_b10])
  refine exec_at (infix_of b10_in_code (by simp [b10]) hp) ex2 wf2 (fun _ _ ↦ rfl)
    (pc2.trans (congrArg Host.addrOf (by rw [Nat.add_assoc, b9_next]))) (match_bodyS hf2 _) fun st3 hm3 pc3 ↦ ?_
  obtain ⟨hm3', ea, eb3, ec, hkp3, hw3⟩ := ok_b10
  obtain ⟨hf3, so3⟩ := hf2.block h hm3 hm3' (KeepsB.mono hkp3 (by simp [six]))
  have k3 : Keep m0 st2.data st3.data 8 656 := fun h1 h2 hb ↦
    keep_block wf2 hm3 hm3' hw3 (l := 8) (r := 656) (by decide) (by decide) (.inr (by decide)) h1 h2 hb
  have hd3 := hd2.keep (fun h1 h2 hb ↦ k3 h1 (by omega) hb) (fun h1 h2 hb ↦ k3 (by omega) (by omega) hb) (block_ts h so3 (hm3.kept wf2) hd2.ts)
  have ea' : reg st3.data .rdi = off (fa m0) 200 := (hm3.regs _ _ ea).trans (eval_ptr0 200)
  have eb3' : reg st3.data .rsi = off (fa m0) 80 := (hm3.regs _ _ eb3).trans eb2
  have ec' : reg st3.data .rdx = off (fa m0) 32 := (hm3.regs _ _ ec).trans (eval_ptr0 32)
  have pre3 : EWMulPre st3.data := by
    unfold EWMulPre
    rw [ea',eb3',ec']
    exact ⟨c.stackOk (hf3.at h OT_OA) le_mul, local_ew h hf3 le_mul (by decide) (by decide),
      local_ew h hf3 le_mul (by decide) (by decide), local_ew h hf3 le_mul (by decide) (by decide)⟩
  refine call_then pc3 hmul pre3 fun st4 pc4 sp4 ⟨hprod, ch4, sv4⟩ ↦ ?_
  rw [ea',eb3',ec', NativeRustcVm.ewOf_of_ewAt (keep_ew k3 (by decide) (by decide) hDot),
    NativeRustcVm.ewOf_of_ewAt hd3.value] at hprod
  rw [ea'] at ch4
  have hf4 := local_change h hf3 le_mul (by decide) sv4 sp4 ch4
  have kk : Keep m0 st3.data st4.data 8 200 := fun h1 h2 hb ↦
    local_keep h hf3 le_mul (by decide) ch4 (l := 8) (r := 200) (by decide) (by decide) (.inl (by decide)) h1 h2 hb
  have hd4 := hd3.keep (fun h1 h2 hb ↦ kk h1 (by omega) hb) (fun h1 h2 hb ↦ kk (by omega) h2 hb) (local_ts h hf3 le_mul (by decide) sv4 ch4 hd3.ts)
  obtain ⟨d4, p4⟩ := st4
  simp only at pc4
  subst p4
  simpa only [Nat.add_assoc, b10_next] using compare_result hp h hf4 hd4 hprod hr

private theorem kernel (hp : Placed code k) (h : BytecodeSharePre a s0 m0) (hek : EqSpec) (hdot : DotSpec) (hmul : MulSpec)
    (hf : BF m0 (OT m0) 8 d) {sh cl v : EW} {sp : Array EW} (hd : Checked a m0 d s sh cl v sp)
    (eb : reg d .rbp = off (fa m0) 224)
    (hr : res s0 m0 = if cl == dot (eqKernel sp) (wts m0) * v then
      some ((sh, slice m0 (bAt m0) (reg m0 .r8) ++ sp, v), s) else none) :
    Eventually (step1 Host.exe) (Goal a s0 m0) ⟨d, Host.addrOf (k + b7Offset)⟩ := by
  let ret := (Host.addrOf (k + b7Offset + b7.length)).toBitVec
  have wf := wf_envB h hf.frame.kept ret
  have ex : exec b7 bodyS = some (after b7 bodyS, .call NativeRustcVmX64.Vm.EqKernel.entryLabel) :=
    run_b7.trans (by rw [after_eq run_b7])
  refine exec_then (infix_of b7_in_code (by simp [b7]) hp) ex wf (fun _ _ ↦ rfl)
    (match_bodyS hf ret) fun st hm pc ↦ ?_
  obtain ⟨hmid, ea, en, eo, ecap, hkp, hws⟩ := ok_b7
  obtain ⟨hf', so⟩ := hf.block h hm hmid (KeepsB.mono hkp (by simp [six]))
  have kk : Keep m0 d st.data 8 656 := fun h1 h2 hb ↦
    keep_block wf hm hmid hws (l := 8) (r := 656) (by decide) (by decide) (.inr (by decide)) h1 h2 hb
  have hd' := hd.keep (fun h1 h2 hb ↦ kk h1 (by omega) hb) (fun h1 h2 hb ↦ kk (by omega) (by omega) hb) (block_ts h so (hm.kept wf) hd.ts)
  have ea' : reg st.data .rdi = off (fa m0) 104 := (hm.regs _ _ ea).trans (eval_ptr0 104)
  have en' : reg st.data .rsi = 4#64 := hm.regs _ _ en
  have eo' : reg st.data .rdx = off (fa m0) 224 := (hm.regs _ _ eo).trans eb
  have ecap' : reg st.data .rcx = 16#64 := hm.regs _ _ ecap
  have c := ctx_of h
  have pre : EqKernelPre st.data := by
    unfold EqKernelPre
    rw [ea',en',eo',ecap']
    exact ⟨c.stackOk (hf'.at h OT_OA) le_ek, by decide, local_slice h hf' le_ek (by decide) (by decide),
      local_slice h hf' le_ek (by decide) (by decide), c.apart_local (by decide) (by decide) (by decide)⟩
  refine call_then pc hek pre fun st2 pc2 sp2 ⟨hk, ch, sv⟩ ↦ ?_
  rw [ea',en',eo',ecap', ite_eq_left (by decide)] at hk
  rw [eo',ecap'] at ch
  have hf2 := local_change h hf' le_ek (by decide) sv sp2 ch
  have kk2 : Keep m0 st.data st2.data 8 224 := fun h1 h2 hb ↦
    local_keep h hf' le_ek (by decide) ch (l := 8) (r := 224) (by decide) (by decide) (.inl (by decide)) h1 h2 hb
  have hd2 := hd'.keep (fun h1 h2 hb ↦ kk2 h1 (by omega) hb) (fun h1 h2 hb ↦ kk2 (by omega) (by omega) hb) (local_ts h hf' le_ek (by decide) sv ch hd'.ts)
  have hpt : slice st.data (off (fa m0) 104) 4#64 = sp := by
    rw [NativeRustcVmX64.Bus.slice_of_ewsAt hd'.point (by rw [Array.length_toList, hd.size]; rfl), Array.toArray_toList]
  rw [hpt] at hk
  have wf2 := wf_envB h hf2.frame.kept 0
  refine exec_at (infix_of b8_in_code (by simp [b8]) hp) exit_b8 wf2 nofun
    (pc2.trans (congrArg Host.addrOf (by rw [Nat.add_assoc, b7_next]))) (match_bodyS hf2 0) fun st3 hm3 pc3 ↦ ?_
  obtain ⟨hmid3, hmem3, hkp3⟩ := ok_test _ (by simp : after b8 bodyS ∈ _)
  obtain ⟨hf3, -⟩ := hf2.block h hm3 hmid3 (KeepsB.mono hkp3 (by simp [six]))
  have hd3 := hm3.dmem_eq wf2 hmem3
  have hfails : c8.eval (envB m0 st2.data 0) = false := by
    change CmpOp.apply .eq .W8 (BinOp.and.apply .W8 (reg st2.data .rax) 1#64) 0#64 = false
    rw [hk.1]; rfl
  simp only [PcOk, hfails, Bool.false_eq_true, ↓reduceIte] at pc3
  obtain ⟨d3, p3⟩ := st3
  simp only at pc3
  subst p3
  have hd' : Checked a m0 d3 s sh cl v sp := ⟨by rw [hd3]; exact hd2.share, by rw [hd3]; exact hd2.value,
    ⟨by rw [hd3]; exact hd2.claim.1, by rw [hd3]; exact hd2.claim.2.1, by rw [hd3]; exact hd2.claim.2.2⟩,
    by rw [hd3]; exact hd2.point, hd2.size, by rw [hd3]; exact hd2.ts⟩
  exact kernel_dot hp h hdot hmul hf3 hd' (by rw [hd3]; exact hk.2.2) hr

/-- Copy the value out of the option, clear the kernel, and run the verified check. -/
theorem check (hp : Placed code k) (h : BytecodeSharePre a s0 m0) (hek : EqSpec) (hdot : DotSpec)
    (hmul : MulSpec) (hset : SetSpec) (hf : BF m0 (OT m0) 8 d)
    {sh cl v : EW} {sp : Array EW}
    (hsh : EWAt d.dmem (off (fa m0) 8) sh) (hcl : ClaimAt m0 d cl)
    (hv : EWAt d.dmem (off (fa m0) 232) v) (hsp : EWsAt d.dmem (off (fa m0) 104) sp.toList)
    (hs : sp.size = 4) (ht : TStateAt d.dmem (tAt m0) a s)
    (hr : res s0 m0 = if cl == dot (eqKernel sp) (wts m0) * v then
      some ((sh, slice m0 (bAt m0) (reg m0 .r8) ++ sp, v), s) else none) :
    Eventually (step1 Host.exe) (Goal a s0 m0) ⟨d, Host.addrOf (k + b6Offset)⟩ := by
  let ret := (Host.addrOf (k + b6Offset + b6.length)).toBitVec
  let env := frameEnv m0 d 656 [(gotAddr "memset",8)] (fun _ ↦ 0) ret
  have hl : ("memset" : Label) ∈ ["memcpy","memset"] := by decide
  have hg := pre_got h
  have c := ctx_of h
  have wf : env.WF := NativeRustcVmX64.Bus.wf1 h.1 N_ge hf.frame.kept ⟨hg.mapped hl, (hg.1 _ hl).2.1⟩ (hg.1 _ hl).2.2.1
  have hm : Match env setS d := by
    have hb := match_ofMachine (m := d) (regions := [(fa m0,664),(gotAddr "memset",8)])
      (vars := fun _ ↦ 0) (ret := ret) (sregions := [664,8]) (known := [(.rsp,.ptr 0 8)])
      (labels := []) (bounds := []) (aliases := [(.label "memset@GOTPCREL",1,0)])
      ⟨rfl,rfl,trivial⟩ ⟨hf.frame.rsp_eval,trivial⟩ trivial trivial ⟨(BitVec.add_zero _).symm,trivial⟩
    apply hb.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label "memset")
    intro i hi
    simpa only [Env.ofMachine_mem0, Env.base_ofMachine_eq, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some, Option.getD_some, Nat.zero_add, Sym.eval]
      using (hf.got_same h OT_OA _ hl i hi).trans (hg.byte hl hi)
  have ex : exec b6 setS = some (after b6 setS, .call "memset") := run_b6.trans (by rw [after_eq run_b6])
  refine exec_then (infix_of b6_in_code (by simp [b6]) hp) ex wf (fun _ _ ↦ rfl) hm fun st hm' pc ↦ ?_
  obtain ⟨hmid, ea, eb, -, ec, hkp, hw, hws⟩ := ok_b6
  have so : NativeRustcVm.SameOutside d.dmem st.data.dmem (NativeRustcVm.InRange (fa m0) 656) :=
    fun _ hq ↦ hm'.get?_mem0 wf fun hh ↦
      hq (NativeRustcVmX64.Bus.written_low wf (fun w hw' ↦ (hws w hw').1) (NativeRustcVmX64.Bus.belowRet_of_mid hmid) hh)
  have hf' : BF m0 (OT m0) 0 st.data := ⟨Frame.of_block hf.frame wf hm' hmid slots_le,
    NativeRustcVm.SameOutside.mono (hf.same.trans so) (fun q hq ↦ hq.elim id fun e ↦ .inr (c.inRange_frame e)),
    (hm'.regs _ _ (KeepsB.reg hkp (by simp))).trans hf.rbx,
    (hm'.regs _ _ (KeepsB.reg hkp (by simp))).trans hf.r12,
    (hm'.regs _ _ (KeepsB.reg hkp (by simp))).trans hf.r13,
    (hm'.regs _ _ (KeepsB.reg hkp (by simp))).trans hf.r14,
    (hm'.regs _ _ (KeepsB.reg hkp (by simp))).trans hf.r15⟩
  rw [NativeRustcVm.Transcript.ewAt_iff, off_off, off_off] at hv
  have hv' : EWAt st.data.dmem (off (fa m0) 32) v := by
    rw [NativeRustcVm.Transcript.ewAt_iff, off_off, off_off]
    exact ⟨wordAt_written hm' (r := 0) rfl (by decide) (hw 0 (by decide)) (load_ofMachine (o := 232) rfl hv.1),
      wordAt_written hm' (r := 0) rfl (by decide) (hw 1 (by decide)) (load_ofMachine (o := 240) rfl hv.2.1),
      wordAt_written hm' (r := 0) rfl (by decide) (hw 2 (by decide)) (load_ofMachine (o := 248) rfl hv.2.2)⟩
  have kl : Keep m0 d st.data 8 32 := fun h1 h2 hb ↦
    keep_block wf hm' hmid hws (l := 8) (r := 32) (by decide) (by decide) (.inl (by decide)) h1 h2 hb
  have kr : Keep m0 d st.data 56 200 := fun h1 h2 hb ↦
    keep_block wf hm' hmid hws (l := 56) (r := 200) (by decide) (by decide) (.inr (by decide)) h1 h2 hb
  have hd : Checked a m0 st.data s sh cl v sp := ⟨keep_ew kl (by decide) (by decide) hsh, hv',
    ⟨kr (by decide) (by simp [NativeRustcVm.length_wordBytes]) hcl.1,
      kr (by decide) (by simp [NativeRustcVm.length_wordBytes]) hcl.2.1,
      kr (by decide) (by simp [NativeRustcVm.length_wordBytes]) hcl.2.2⟩,
    keep_point kr (by decide) (by decide) hs hsp, hs, block_ts h so (hm'.kept wf) ht⟩
  have ea' : reg st.data .rdi = off (fa m0) 224 := (hm'.regs _ _ ea).trans (eval_ptr0 224)
  have eb' : reg st.data .rbp = off (fa m0) 224 := (hm'.regs _ _ eb).trans (eval_ptr0 224)
  have ec' : (reg st.data .rdx).toNat = 384 := congrArg BitVec.toNat (hm'.regs _ _ ec)
  have hat := hf'.at h OT_OA
  have pre : MemsetPre st.data := by
    unfold MemsetPre
    rw [ea',ec']
    have ho := c.outOk_frame hat (Nc := 0) (by simpa using N_ge) (o := 224) (n := 384) (by decide) (by decide)
    exact ⟨c.stackOk hat (by simpa using N_ge),ho.1,ho.2.1, by simpa [stackBelow] using ho.2.2.2.2.1⟩
  refine call_then pc hset pre fun st2 pc2 sp2 ⟨_, _, ch, sv⟩ ↦ ?_
  rw [ea',ec'] at ch
  have hc : NativeRustcVm.SameOutside st.data.dmem st2.data.dmem (fun q ↦
      NativeRustcVm.InRange (off (fa m0) 224) 384 q ∨ NativeRustcVm.InRange (stackBelow st.data 0) 0 q) :=
    NativeRustcVm.SameOutside.mono ch (fun _ hq ↦ .inl hq)
  have hf2 := local_change h hf' (Nc := 0) (by simpa using N_ge) (by decide) sv sp2 hc
  have kk : Keep m0 st.data st2.data 8 224 := fun h1 h2 hb ↦
    local_keep h hf' (Nc := 0) (by simpa using N_ge) (by decide) hc (l := 8) (r := 224)
    (by decide) (by decide) (.inl (by decide)) h1 h2 hb
  have hd2 := hd.keep (fun h1 h2 hb ↦ kk h1 (by omega) hb) (fun h1 h2 hb ↦ kk (by omega) (by omega) hb) (local_ts h hf' (Nc := 0) (by simpa using N_ge) (by decide) sv hc hd.ts)
  obtain ⟨d2,p2⟩ := st2
  simp only at pc2
  subst p2
  simpa only [Nat.add_assoc, b6_next] using kernel hp h hek hdot hmul hf2 hd2 ((sv.1 .rbp rfl).trans eb') hr

end
end NativeRustcVmX64.Bus.BytecodeShare

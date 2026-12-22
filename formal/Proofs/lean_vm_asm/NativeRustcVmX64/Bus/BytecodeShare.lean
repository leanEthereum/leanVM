module

public import NativeRustcVmX64.Bus.BytecodeShare.Check
public import NativeRustcVmX64.Bus.Common

namespace NativeRustcVmX64.Bus.BytecodeShare

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.BytecodeShare NativeRustcVmX64.Transcript
open NativeRustcVmX64.Sumcheck NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVm (EWAt EWsAt WordAt)

set_option linter.concreteInstances false

variable [Host] {a : NativeRustcVm.Region} {s0 s : TState} {m0 d d' : MachineData} {k : Nat}

private theorem transport_tstate (h : BytecodeSharePre a s0 m0)
    (hc : NativeRustcVm.SameOutside d.dmem d'.dmem (NativeRustcVm.InRange (fa m0) 656))
    (hk : Kept d.dmem d'.dmem) (ht : TStateAt d.dmem (tAt m0) a s) : TStateAt d'.dmem (tAt m0) a s :=
  tstate_keep h hc hk (fun _ hq ↦ .inr (.inr ((ctx_of h).inRange_frame hq))) ht

private theorem copy_scalar {S : SState} {ret : BitVec 64} {o : Nat} {x : EW}
    (hm : Match (envB m0 d ret) S d') (hw : CopyW S 0 o 0 232 3) (ho : o + 24 ≤ 664)
    (hx : EWAt d.dmem (off (fa m0) 232) x) : EWAt d'.dmem (off (fa m0) o) x := by
  rw [NativeRustcVm.Transcript.ewAt_iff, off_off, off_off] at hx ⊢
  exact ⟨wordAt_written hm (r := 0) rfl (by omega) (hw 0 (by decide)) (load_ofMachine (o := 232) rfl hx.1),
    wordAt_written hm (r := 0) rfl (by omega) (hw 1 (by decide)) (load_ofMachine (o := 240) rfl hx.2.1),
    wordAt_written hm (r := 0) rfl (by omega) (hw 2 (by decide)) (load_ofMachine (o := 248) rfl hx.2.2)⟩

private theorem value_test (hp : Placed code k) (h : BytecodeSharePre a s0 m0)
    (hek : EqSpec) (hdot : DotSpec) (hmul : MulSpec) (hset : SetSpec)
    (hf : BF m0 (OT m0) 8 d) {sh cl : EW} {sp : Array EW}
    (hsh : EWAt d.dmem (off (fa m0) 8) sh) (hcl : ClaimAt m0 d cl)
    (hsp : EWsAt d.dmem (off (fa m0) 104) sp.toList) (hs : sp.size = 4)
    (hopt : OptEWAt d.dmem (off (fa m0) 224) ((readScalar.run s).map (·.1)))
    (ht : NextAt d.dmem (tAt m0) a (readScalar.run s))
    (hr : res s0 m0 = (readScalar.run s).bind fun z ↦
      if cl == dot (eqKernel sp) (wts m0) * z.1 then
        some ((sh, slice m0 (bAt m0) (reg m0 .r8) ++ sp, z.1), z.2) else none) :
    Eventually (step1 Host.exe) (Goal a s0 m0) ⟨d, Host.addrOf (k + b5Offset)⟩ := by
  refine tag_test hp h hf b5_in_code (by simp [b5]) (next := b6Offset) b5_next exit_b5
    (ok_test _ (by simp)) (tag_true hopt).2 ?_ ?_
  · intro hn d' hf'
    cases hh : readScalar.run s with
    | none => exact none17 hp h hf' OT_OA (hr.trans (by simp [hh]))
    | some p => simp [hh] at hn
  · intro v hv d' hf' hd _
    cases hh : readScalar.run s with
    | none => simp [hh] at hv
    | some p =>
      obtain ⟨v',s'⟩ := p
      have hc : v' = v := by simpa only [hh, Option.map_some, Option.some.injEq] using hv
      subst v'
      exact check hp h hek hdot hmul hset hf' (by rw [hd]; exact hsh)
        ⟨by rw [hd]; exact hcl.1, by rw [hd]; exact hcl.2.1, by rw [hd]; exact hcl.2.2⟩
        (by rw [hd]; exact opt_value hopt hv) (by rw [hd]; exact hsp) hs (by rw [hd]; exact ht v s' hh)
        (by simpa only [hh, Option.bind_some] using hr)

private theorem read_value (hp : Placed code k) (h : BytecodeSharePre a s0 m0) (hrs : ReadSpec a)
    (hek : EqSpec) (hdot : DotSpec) (hmul : MulSpec) (hset : SetSpec)
    (hf : BF m0 (OT m0) 8 d) (hb : reg d .rbp = tAt m0) {sh cl : EW} {sp : Array EW}
    (hsh : EWAt d.dmem (off (fa m0) 8) sh) (hcl : EWAt d.dmem (off (fa m0) 232) cl)
    (hsp : EWsAt d.dmem (off (fa m0) 104) sp.toList) (hs : sp.size = 4) (ht : TStateAt d.dmem (tAt m0) a s)
    (hr : res s0 m0 = (readScalar.run s).bind fun z ↦
      if cl == dot (eqKernel sp) (wts m0) * z.1 then
        some ((sh, slice m0 (bAt m0) (reg m0 .r8) ++ sp, z.1), z.2) else none) :
    Eventually (step1 Host.exe) (Goal a s0 m0) ⟨d, Host.addrOf (k + b4Offset)⟩ := by
  let ret := (Host.addrOf (k + b4Offset + b4.length)).toBitVec
  have wf := wf_envB h hf.frame.kept ret
  have ex : exec b4 bodyS = some (after b4 bodyS, .call NativeRustcVmX64.Vm.TStateReadScalar.entryLabel) :=
    run_b4.trans (by rw [after_eq run_b4])
  refine exec_then (infix_of b4_in_code (by simp [b4]) hp) ex wf (fun _ _ ↦ rfl)
    (match_bodyS hf ret) fun st hm pc ↦ ?_
  obtain ⟨hmid, ea, eb, hkp, hw0, hw1, hw2, hws⟩ := ok_b4
  obtain ⟨hf', so⟩ := hf.block h hm hmid (KeepsB.mono hkp (by simp [six]))
  have kl : Keep m0 d st.data 8 56 := fun h1 h2 hb ↦
    keep_block wf hm hmid hws (l := 8) (r := 56) (by decide) (by decide) (.inl (by decide)) h1 h2 hb
  have kr : Keep m0 d st.data 80 224 := fun h1 h2 hb ↦
    keep_block wf hm hmid hws (l := 80) (r := 224) (by decide) (by decide) (.inr (by decide)) h1 h2 hb
  rw [NativeRustcVm.Transcript.ewAt_iff, off_off, off_off] at hcl
  have cl' : ClaimAt m0 st.data cl :=
    ⟨wordAt_written hm (r := 0) rfl (by decide) hw0 (load_ofMachine (o := 232) rfl hcl.1),
      wordAt_written hm (r := 0) rfl (by decide) hw1 (load_ofMachine (o := 240) rfl hcl.2.1),
      wordAt_written hm (r := 0) rfl (by decide) hw2 (load_ofMachine (o := 248) rfl hcl.2.2)⟩
  refine rs_call h hrs hf' pc ((hm.regs _ _ ea).trans (eval_ptr0 224)) ((hm.regs _ _ eb).trans hb)
    (transport_tstate h so (hm.kept wf) ht) fun st' pc' hf' ho' ht' kk _ ↦ ?_
  obtain ⟨d', p'⟩ := st'
  simp only at pc'
  subst p'
  simpa only [Nat.add_assoc, b4_next] using value_test hp h hek hdot hmul hset hf'
    (keep_ew kk (by decide) (by decide) (keep_ew kl (by decide) (by decide) hsh))
    (show ClaimAt m0 d' cl from
      ⟨kk (by decide) (by simp [NativeRustcVm.length_wordBytes]) cl'.1,
        kk (by decide) (by simp [NativeRustcVm.length_wordBytes]) cl'.2.1,
        kk (by decide) (by simp [NativeRustcVm.length_wordBytes]) cl'.2.2⟩)
    (keep_point kk (by decide) (by decide) hs (keep_point kr (by decide) (by decide) hs hsp)) hs ho' ht' hr

private theorem after_sc (hp : Placed code k) (h : BytecodeSharePre a s0 m0) (hrs : ReadSpec a)
    (hek : EqSpec) (hdot : DotSpec) (hmul : MulSpec) (hset : SetSpec)
    (hf : BF m0 (OT m0) 8 d) (hb : reg d .rbp = tAt m0) {sh : EW}
    (hsh : EWAt d.dmem (off (fa m0) 8) sh) {r : Option ((Array EW × EW) × TState)}
    (hout : SumcheckOut d.dmem (tAt m0) a (off (fa m0) 224) (off (fa m0) 104) r)
    (hs : ∀ sp cl s', r = some ((sp,cl),s') → sp.size = 4)
    (hr : res s0 m0 = r.bind fun y ↦ (readScalar.run y.2).bind fun z ↦
      if y.1.2 == dot (eqKernel y.1.1) (wts m0) * z.1 then
        some ((sh, slice m0 (bAt m0) (reg m0 .r8) ++ y.1.1, z.1), z.2) else none) :
    Eventually (step1 Host.exe) (Goal a s0 m0) ⟨d, Host.addrOf (k + b3Offset)⟩ := by
  refine tag_test hp h hf b3_in_code (by simp [b3]) (next := b4Offset) b3_next exit_b3
    (ok_test _ (by simp)) (tag_true hout.1).2 ?_ ?_
  · intro hn d' hf'
    cases r with
    | none => exact none17 hp h hf' OT_OA hr
    | some p => simp at hn
  · intro cl hcl d' hf' hd hb'
    cases r with
    | none => simp at hcl
    | some p =>
      obtain ⟨⟨sp,c⟩,s'⟩ := p
      have hc : c = cl := Option.some.inj hcl
      subst c
      exact read_value hp h hrs hek hdot hmul hset hf' (hb'.trans hb) (by rw [hd]; exact hsh)
        (by rw [hd]; exact opt_value hout.1 hcl) (by rw [hd]; exact hout.2.1 sp cl s' rfl)
        (hs sp cl s' rfl) (by rw [hd]; exact hout.2.2 (sp,cl) s' rfl) (by simpa only [Option.bind_some] using hr)

private theorem run_sc (hp : Placed code k) (h : BytecodeSharePre a s0 m0)
    (hrs : ReadSpec a) (hsc : ScSpec a) (hek : EqSpec) (hdot : DotSpec) (hmul : MulSpec) (hset : SetSpec)
    (hf : BF m0 (OT m0) 8 d) (hb : reg d .rbp = tAt m0) {sh : EW}
    (hsh : EWAt d.dmem (off (fa m0) 232) sh) (ht : TStateAt d.dmem (tAt m0) a s)
    (hr : res s0 m0 = ((sumcheckPlain sh 3 4).run s).bind fun y ↦ (readScalar.run y.2).bind fun z ↦
      if y.1.2 == dot (eqKernel y.1.1) (wts m0) * z.1 then
        some ((sh, slice m0 (bAt m0) (reg m0 .r8) ++ y.1.1, z.1), z.2) else none) :
    Eventually (step1 Host.exe) (Goal a s0 m0) ⟨d, Host.addrOf (k + b2Offset)⟩ := by
  let ret := (Host.addrOf (k + b2Offset + b2.length)).toBitVec
  have wf := wf_envB h hf.frame.kept ret
  have ex : exec b2 bodyS = some (after b2 bodyS, .call NativeRustcVmX64.Vm.SumcheckOfSumcheckPlain.entryLabel) :=
    run_b2.trans (by rw [after_eq run_b2])
  refine exec_then (infix_of b2_in_code (by simp [b2]) hp) ex wf (fun _ _ ↦ rfl)
    (match_bodyS hf ret) fun st hm pc ↦ ?_
  obtain ⟨hmid, e1,e2,e3,e4,e5,e6,hkp,hsh1,hsh2, -, hws⟩ := ok_b2
  obtain ⟨hf', so⟩ := hf.block h hm hmid (KeepsB.mono hkp (by simp [six]))
  have sh1 := copy_scalar hm hsh1 (by decide) hsh
  have sh2 := copy_scalar hm hsh2 (by decide) hsh
  have eg1 : reg st.data .rdi = off (fa m0) 224 := (hm.regs _ _ e1).trans (eval_ptr0 224)
  have eg2 : reg st.data .rsi = tAt m0 := (hm.regs _ _ e2).trans hb
  have eg3 : reg st.data .rdx = off (fa m0) 80 := (hm.regs _ _ e3).trans (eval_ptr0 80)
  have eg4 : reg st.data .rcx = 3#64 := hm.regs _ _ e4
  have eg5 : reg st.data .r8 = off (fa m0) 104 := (hm.regs _ _ e5).trans (eval_ptr0 104)
  have eg6 : reg st.data .r9 = 4#64 := hm.regs _ _ e6
  have c := ctx_of h
  have hat := hf'.at h OT_OA
  have pre : SumcheckPlainPre a s sh st.data := by
    unfold SumcheckPlainPre SumcheckOk SumcheckClaimOk
    rw [eg1,eg2,eg3,eg4,eg5,eg6]
    refine ⟨⟨c.stackOk hat le_sc, c.rcAt hat le_sc, transport_tstate h so (hm.kept wf) ht,
      c.tstateOk hat le_sc, by decide, by decide, c.outOk_frame hat le_sc (by decide) (by decide),
      c.outOk_frame hat le_sc (by decide) (by decide), c.apart_local (by decide) (by decide) (by decide), ?_⟩,
      ⟨sh2, c.outOk_frame hat le_sc (by decide) (by decide), c.apart_local (by decide) (by decide) (by decide),
        c.apart_local (by decide) (by decide) (by decide)⟩⟩
    have hg := hf'.got_callee h OT_OA le_sc (areas := [(tAt m0,tstateBytes),(a.addr,a.size),
      (off (fa m0) 224,32),(off (fa m0) 104,96),(off (fa m0) 80,24),(rcAddr,192)]) (by
        intro l hl p hp
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ((pre_got h).1 l hl).2.2.2 _ (by simp)
        · exact ((pre_got h).1 l hl).2.2.2 _ (by simp)
        · exact got_apart_frame (pre_got h) h.1 hl N_ge (ob := 224) (len := 32) (by decide)
        · exact got_apart_frame (pre_got h) h.1 hl N_ge (ob := 104) (len := 96) (by decide)
        · exact got_apart_frame (pre_got h) h.1 hl N_ge (ob := 80) (len := 24) (by decide)
        · exact ((pre_got h).1 l hl).2.2.2 _ (by simp))
    exact hg.symbols (by decide)
  refine call_then pc (hsc s sh) pre fun st' pc' sp' ⟨hout,hc,hsv⟩ ↦ ?_
  rw [eg1,eg2,eg4,eg5,eg6] at hout
  rw [eg1,eg2,eg3,eg5,eg6] at hc
  let W := fun q ↦ NativeRustcVm.InRange (off (fa m0) 224) 32 q ∨
    NativeRustcVm.InRange (off (fa m0) 104) 96 q ∨ OT m0 q ∨ NativeRustcVm.InRange (off (fa m0) 80) 24 q
  have hc' : NativeRustcVm.SameOutside st.data.dmem st'.data.dmem (fun q ↦ W q ∨
      NativeRustcVm.InRange (stackBelow st.data sumcheckPlainStack) sumcheckPlainStack q) :=
    NativeRustcVm.SameOutside.mono hc fun _ hq ↦ by dsimp [W]; tauto
  have hf' := hf'.call h OT_OA le_sc hsv sp' (R := W) (fun q hq ↦ by
    rcases hq with hq | hq | hq | hq
    · exact ⟨.inr (stk_local h (by decide) hq), notHigh_local h (by decide) hq⟩
    · exact ⟨.inr (stk_local h (by decide) hq), notHigh_local h (by decide) hq⟩
    · exact ⟨.inl hq, notHigh_of_not_frame h (not_frame h (OT_OA q hq))⟩
    · exact ⟨.inr (stk_local h (by decide) hq), notHigh_local h (by decide) hq⟩) hc'
  have hsh' : EWAt st'.data.dmem (off (fa m0) 8) sh := by
    refine keep_call h hat le_sc hc' (by decide) (by rw [NativeRustcVm.length_ewBytes]; decide) (fun i hi hq ↦ ?_) sh1
    rw [NativeRustcVm.length_ewBytes] at hi
    rcases hq with hq | hq | hq | hq
    · exact not_local h (by omega) (by decide) (by omega) hq
    · exact not_local h (by omega) (by decide) (by omega) hq
    · exact t_not_local h (by omega) hq
    · exact not_local h (by omega) (by decide) (by omega) hq
  obtain ⟨d',p'⟩ := st'
  simp only at pc'
  subst p'
  simpa only [Nat.add_assoc,b2_next] using after_sc hp h hrs hek hdot hmul hset hf'
    ((hsv.1 .rbp rfl).trans ((hm.regs _ _ (KeepsB.reg hkp (by simp [six]))).trans hb)) hsh' hout
    (fun _ _ _ e ↦ sumcheckPlain_size e) hr

/-- The pinned cubic bytecode-sharing call, including all rejection paths and caller memory. -/
public theorem bytecodeShare_spec (hp : Placed code k) (hrs : ReadSpec a) (hsc : ScSpec a)
    (hek : EqSpec) (hdot : DotSpec) (hmul : MulSpec) (hset : SetSpec) :
    Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.BytecodeShare.entryLabel) (BytecodeSharePre a s0) (BytecodeSharePost a s0) := by
  intro m0 h
  let ret := (Host.addrOf (k + b0Offset + b0.length)).toBitVec
  have wf := wf_envB h (fun _ hx ↦ hx) ret
  have ex : exec b0 entryS = some (after b0 entryS, .call NativeRustcVmX64.Vm.TStateReadScalar.entryLabel) :=
    run_b0.trans (by rw [after_eq run_b0])
  unfold NativeRustcVmX64.Vm.BytecodeShare.entryLabel
  rw [hp.label NativeRustcVmX64.Vm.BytecodeShare.entry_at]
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) ex wf (fun _ _ ↦ rfl)
    (match_ofMachine ⟨rfl,trivial⟩ ⟨match_rsp,trivial⟩ trivial trivial trivial) fun st hm pc ↦ ?_
  obtain ⟨hpro, ea, et, eb, ebp, e12, e13, e14, e15, hws⟩ := ok_b0
  have hf := NativeRustcVmX64.Bus.Body.of_prologue h.1 N_ge wf hm hpro (fun w hw ↦ (hws w hw).1) slots_le slots_cs
  have hf' : BF m0 (OT m0) 0 st.data := ⟨hf.fr, fun _ hn ↦ hf.same _ fun e ↦ hn (.inr e),
    hm.regs _ _ eb, hm.regs _ _ e12, hm.regs _ _ e13, hm.regs _ _ e14, hm.regs _ _ e15⟩
  have ht := tstate_keep h hf.same hf.fr.kept (fun _ hq ↦ .inr (.inr hq)) h.2.2.1
  refine rs_call h hrs hf' pc ((hm.regs _ _ ea).trans (eval_ptr0 224)) (hm.regs _ _ et) ht
    fun st' pc' hf' hopt hnext _ hb ↦ ?_
  have hb' : reg st'.data .rbp = tAt m0 := hb.trans (hm.regs _ _ ebp)
  obtain ⟨d',p'⟩ := st'
  simp only at pc'
  subst p'
  suffices hh : Eventually (step1 Host.exe) (Goal a s0 m0) ⟨d', Host.addrOf (k + b1Offset)⟩ by
    change Eventually (step1 Host.exe) (Goal a s0 m0) ⟨d', Host.addrOf (k + b0Offset + b0.length)⟩
    simpa only [Nat.add_assoc,b0_next] using hh
  refine tag_test hp h hf' b1_in_code (by simp [b1]) (next := b2Offset) b1_next exit_b1
    (ok_test _ (by simp)) (tag_true hopt).1 ?_ ?_
  · intro hn d'' hf''
    cases hh : readScalar.run s0 with
    | none => exact none17 hp h hf'' OT_OA (by rw [res, bytecodeShare_run, hh]; rfl)
    | some p => simp [hh] at hn
  · intro sh hsh d'' hf'' hd hb''
    cases hh : readScalar.run s0 with
    | none => simp [hh] at hsh
    | some p =>
      obtain ⟨sh',s'⟩ := p
      have hEq : sh' = sh := by simpa only [hh, Option.map_some, Option.some.injEq] using hsh
      subst sh'
      exact run_sc hp h hrs hsc hek hdot hmul hset hf'' (hb''.trans hb')
        (by rw [hd]; exact opt_value hopt hsh) (by rw [hd]; exact hnext sh s' hh)
        (by rw [res, bytecodeShare_run, hh]; rfl)

end NativeRustcVmX64.Bus.BytecodeShare

module

public import NativeRustcVmArm.Ring.Target.Env

namespace NativeRustcVmArm.Ring.Target

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Ring

public section

variable {m0 m m' : MachineData}

theorem keep_slots (h : P m0) {N o n : Nat} (hf : TFr m0 m)
    (hl : 1712+N ≤ ringTargetStack) (hw : o+n ≤ 1632) {W : BitVec 64 → Prop}
    (hs : SameOutside m.dmem m'.dmem fun q ↦ InRange (stackBelow m N) N q ∨ W q)
    (hW : ∀ q, W q → InRange (atF m0 o) n q) (hc : Saved m m') : TFr m0 m' :=
  hf.callIn (outs' := fun _ ↦ False) h.hN hl (Nat.le_trans hw (by native_decide)) keep_cs
    (fun p hp ↦ ⟨slots_le p hp, .inr (hw.trans (slots_ge p hp))⟩) (fun _ hx ↦ hx.elim) (fun _ hx ↦ hx.elim)
    hc (NativeRustcVm.SameOutside.mono hs fun q hx ↦ hx.elim Or.inl (fun hq ↦ .inr (.inl (hW q hq))))

theorem avoid_range (h : P m0) {o n lo k i : Nat} (ho : o+n ≤ 1712) (hl : lo+k ≤ 1712)
    (hap : o+n ≤ lo ∨ lo+k ≤ o) (hi : i < n) : ¬InRange (atF m0 lo) k (atF m0 o + BitVec.ofNat 64 i) :=
  NativeRustcVm.Apart.not_inRange_add (apart_frame_range h ho hl hap)
    (NativeRustcVm.NoWrap.sub h.frame.2 ho) (NativeRustcVm.NoWrap.sub h.frame.2 hl) hi

theorem ctx_call (h : P m0) (b : EvalCtx m0 m) {N o n : Nat} (hN : 1712+N ≤ ringTargetStack)
    (ho : o+n ≤ 1632) {W : BitVec 64 → Prop}
    (hs : SameOutside m.dmem m'.dmem fun q ↦ InRange (stackBelow m N) N q ∨ W q)
    (hw : ∀ q, W q → InRange (atF m0 o) n q) (hk : ∀ i < 1536, ¬ W (atF m0 48 + BitVec.ofNat 64 i))
    (hc : Saved m m') : EvalCtx m0 m' :=
  ⟨keep_slots h b.fr hN ho hs hw hc, by rw [hc.1 .X19 rfl]; exact b.x19, by rw [hc.1 .X20 rfl]; exact b.x20,
    keep_call h b.fr hN b.images (n := 1536) (by rw [NativeRustcVm.length_ewsBytes, imgs_length]) (by native_decide) hs hk⟩

/-- The arithmetic blocks write only the scratch, not the ordered image array. -/
theorem eval_block [Labels] (h : P m0) (b : EvalCtx m0 m) {S : SState} (hm : Match (envT m0 m) S m')
    (hsp : S.sp = midT.sp) (h19 : S.reg .X19 = some (.reg .X19)) (h20 : S.reg .X20 = some (.reg .X20))
    (h27 : S.reg .X27 = some (.reg .X27)) (h28 : S.reg .X28 = some (.reg .X28))
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off+w.n ≤ 1632 ∧ (w.off+w.n ≤ 48 ∨ 1584 ≤ w.off)) : EvalCtx m0 m' :=
  ⟨fr_block h b.fr hm hsp h27 h28 (fun w hw' ↦ ⟨(hw w hw').1, (hw w hw').2.1⟩),
    (hm.regs .X19 _ h19).trans b.x19, (hm.regs .X20 _ h20).trans b.x20,
    keep_block h b.fr hm b.images (n := 1536) (by rw [NativeRustcVm.length_ewsBytes, imgs_length]) (by native_decide)
      (fun w hh ↦ ⟨(hw w hh).1, (hw w hh).2.2⟩)⟩

/-- A witness copied by three limb stores into the scratch area. -/
theorem copy_scratch [Labels] {S : SState} (hm : Match (envT m0 m) S m') {src dst : Nat}
    (hd : dst+24 ≤ 1712) (hw : S.mem = [⟨0,dst+16,8,.load 0 (src+16) 8⟩,
      ⟨0,dst+8,8,.load 0 (src+8) 8⟩,⟨0,dst,8,.load 0 src 8⟩])
    {v : EW} (hv : NativeRustcVm.EWAt m.dmem (atF m0 src) v) : NativeRustcVm.EWAt m'.dmem (atF m0 dst) v := by
  have hw' := KeccakGkr.Match.ewAt_write3 hm (pre := []) (ws := []) hw (by simp) (b := fb m0) (sz := 1712) rfl hd
  have hload := KeccakGkr.load_ew (env := envT m0 m) (r := 0) (o := src) hv
  simpa [Sym.eval,hload.1,hload.2.1,hload.2.2] using hw'

variable [Host]

theorem call_sq (h : P m0) (b : EvalCtx m0 m)
    (hs : Spec (Labels.label Vm.EWSqIter.entryLabel) EWSqIterPre EWSqIterPost)
    {a c lo n count : Nat} (ha : a+24 ≤ 1712) (hc : c+24 ≤ 1712) (ho : lo+n ≤ 1632)
    (hw : ∀ q, InRange (atF m0 a) 24 q ∨ InRange (atF m0 c) 24 q → InRange (atF m0 lo) n q)
    (hk : ∀ i < 1536, ¬ (InRange (atF m0 a) 24 (atF m0 48 + BitVec.ofNat 64 i) ∨
      InRange (atF m0 c) 24 (atF m0 48 + BitVec.ofNat 64 i)))
    {env : Env} {pc next : Int64} (hpc : PcOk env (.call Vm.EWSqIter.entryLabel) next ⟨m,pc⟩)
    (e0 : m.regs.X0.toBitVec = atF m0 a) (e1 : m.regs.X1.toNat = count) (e2 : m.regs.X2.toBitVec = atF m0 c)
    {x : EW} (hx : NativeRustcVm.EWAt m.dmem (atF m0 c) x) {R : MachineState → Prop}
    (cont : ∀ m', EvalCtx m0 m' → NativeRustcVm.EWAt m'.dmem (atF m0 a) (EW.sqIter count x) →
      (∀ r, calleeSaved r = true → m'.regs.getXReg r = m.regs.getXReg r) →
      SameOutside m.dmem m'.dmem (fun q ↦ InRange (stackBelow m ewSqIterStack) ewSqIterStack q ∨
        InRange (atF m0 a) 24 q ∨ InRange (atF m0 c) 24 q) →
      Eventually (step1 Host.exe) R ⟨m',next⟩) : Eventually (step1 Host.exe) R ⟨m,pc⟩ := by
  have hN : 1712 + ewSqIterStack ≤ ringTargetStack := by native_decide
  have argA := h.argF b.fr ha hN
  have argC := h.argF b.fr hc hN
  refine call_then hpc hs ⟨b.fr.stackOk h.st (by native_decide) hN, e0 ▸ argA.1, e0 ▸ argA.2, e2 ▸ argC.1, e2 ▸ argC.2⟩
    fun st hpc' hq ↦ ?_
  have he := hq.1 x (e2 ▸ hx)
  rw [e0,e1] at he
  have hd : SameOutside m.dmem st.data.dmem fun q ↦ InRange (stackBelow m ewSqIterStack) ewSqIterStack q ∨
      InRange (atF m0 a) 24 q ∨ InRange (atF m0 c) 24 q := by
    intro q hq'
    apply hq.2.1 q
    rw [e0,e2]
    rintro (hh | hh | hh)
    · exact hq' (.inr (.inl hh))
    · exact hq' (.inr (.inr hh))
    · exact hq' (.inl hh)
  have hC := ctx_call h b hN ho hd hw hk hq.2.2
  cases st with | mk d p => cases hpc'; exact cont d hC he hq.2.2.1 hd

theorem step_poly (h : P m0) (b : EvalCtx m0 m)
    (hs : Spec (Labels.label Vm.PolyEval.entryLabel) PolyEvalPre PolyEvalPost)
    {i : Nat} {ds : List Directive} {S : SState} (hk : ds.IsInfixAt Host.prog i)
    (hr : exec ds midT = some (S,.call Vm.PolyEval.entryLabel))
    (h0 : S.reg .X0 = some (.ptr 0 1608)) (h1 : S.reg .X1 = some (.ptr 0 48))
    (h2 : S.reg .X2 = some (.lit 64)) (h3 : S.reg .X3 = some (.ptr 0 24))
    (hw : S.mem = [⟨0,40,8,.load 0 1624 8⟩,⟨0,32,8,.load 0 1616 8⟩,⟨0,24,8,.load 0 1608 8⟩])
    (hsp : S.sp = midT.sp) (hrg : ∀ r, calleeSaved r = true → S.reg r = some (.reg r))
    {z : EW} (hz : NativeRustcVm.EWAt m.dmem (atF m0 1608) z) {R : MachineState → Prop}
    (cont : ∀ m', EvalCtx m0 m' → NativeRustcVm.EWAt m'.dmem (atF m0 24) z →
      NativeRustcVm.EWAt m'.dmem (atF m0 1608) (polyEval (imgs m0) z) →
      (∀ r, calleeSaved r = true → m'.regs.getXReg r = m.regs.getXReg r) →
      Eventually (step1 Host.exe) R ⟨m',Host.addrOf (i+ds.length)⟩) :
    Eventually (step1 Host.exe) R ⟨m,Host.addrOf i⟩ := by
  refine exec_then hk hr (env_wf h b.fr) (env_match h b.fr) fun st hm hpc ↦ ?_
  have hb := eval_block h b hm hsp (hrg .X19 rfl) (hrg .X20 rfl) (hrg .X27 rfl) (hrg .X28 rfl)
    (fun w hw' ↦ by
      rw [hw] at hw'
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw'
      rcases hw' with rfl | rfl | rfl <;> native_decide)
  have hzc : NativeRustcVm.EWAt st.data.dmem (atF m0 24) z := copy_scratch hm (src := 1608) (dst := 24) (by native_decide) hw hz
  have e0 : st.data.regs.X0.toBitVec = atF m0 1608 := (hm.regs .X0 (.ptr 0 1608) h0).trans (eval_ptr m0 m 1608)
  have e1 : st.data.regs.X1.toBitVec = atF m0 48 := (hm.regs .X1 (.ptr 0 48) h1).trans (eval_ptr m0 m 48)
  have e2 : st.data.regs.X2.toNat = 64 := congrArg BitVec.toNat (hm.regs .X2 _ h2)
  have e3 : st.data.regs.X3.toBitVec = atF m0 24 := (hm.regs .X3 (.ptr 0 24) h3).trans (eval_ptr m0 m 24)
  have hn : 1712 + polyEvalStack ≤ ringTargetStack := by native_decide
  have pa := h.argF hb.fr (lo := 48) (n := 1536) (by native_decide) hn
  have po := h.argF hb.fr (lo := 1608) (n := 24) (by native_decide) hn
  have pz := h.argF hb.fr (lo := 24) (n := 24) (by native_decide) hn
  have hpre : PolyEvalPre st.data := by
    unfold PolyEvalPre SliceOk
    rw [e0,e1,e2,e3]
    exact ⟨hb.fr.stackOk h.st (by native_decide) hn, by native_decide, pa, po.1,po.2,pz.1,pz.2,
      apart_frame_range h (by native_decide) (by native_decide) (.inr (by native_decide)),
      apart_frame_range h (by native_decide) (by native_decide) (.inr (by native_decide))⟩
  refine call_then hpc hs hpre fun st' hpc' hq ↦ ?_
  have hh : SameOutside st.data.dmem st'.data.dmem fun q ↦ InRange (stackBelow st.data polyEvalStack) polyEvalStack q ∨
      InRange (atF m0 1608) 24 q := by
    intro q hq'
    apply hq.2.1 q
    rw [e0]
    exact fun hh ↦ hq' (hh.elim Or.inr Or.inl)
  have hb' := ctx_call h hb hn (by decide : 1608+24 ≤ 1632) hh (fun _ h ↦ h)
    (fun j hj ↦ avoid_range h (o := 48) (n := 1536) (lo := 1608) (k := 24) (by native_decide) (by native_decide) (.inl (by native_decide)) hj) hq.2.2
  have hz' := keep_call h hb.fr hn hzc (n := 24) (NativeRustcVm.length_ewBytes _).le (by native_decide) hh
    (fun j hj ↦ avoid_range h (o := 24) (n := 24) (lo := 1608) (k := 24) (by native_decide) (by native_decide) (.inl (by native_decide)) hj)
  have hout := hq.1
  unfold slice at hout
  rw [e0,e1,e2,e3,NativeRustcVm.ewOf_of_ewAt hzc,
    ← imgs_length (m0 := m0), NativeRustcVm.ewsOf_of_ewsAt hb.images, Array.toArray_toList] at hout
  cases st' with
  | mk d pc =>
    cases hpc'
    exact cont d hb' hz' hout fun r hr ↦ (hq.2.2.1 r hr).trans ((hm.regs r _ (hrg r hr)) |> UInt64.toBitVec_inj.mp)

theorem step_sq2 (h : P m0) (b : EvalCtx m0 m)
    (hs : Spec (Labels.label Vm.EWSqIter.entryLabel) EWSqIterPre EWSqIterPost)
    {i count : Nat} (hcnt : count < 2 ^ 64) {ds : List Directive} {S : SState} (hk : ds.IsInfixAt Host.prog i)
    (hr : exec ds midT = some (S,.call Vm.EWSqIter.entryLabel))
    (h0 : S.reg .X0 = some (.ptr 0 1584)) (h1 : S.reg .X1 = some (.lit count))
    (h2 : S.reg .X2 = some (.ptr 0 1608))
    (hw : S.mem = []) (hsp : S.sp = midT.sp) (hrg : ∀ r, calleeSaved r = true → S.reg r = some (.reg r))
    {z x : EW} (hz : NativeRustcVm.EWAt m.dmem (atF m0 24) z)
    (hx : NativeRustcVm.EWAt m.dmem (atF m0 1608) x) {R : MachineState → Prop}
    (cont : ∀ m', EvalCtx m0 m' → NativeRustcVm.EWAt m'.dmem (atF m0 24) z →
      NativeRustcVm.EWAt m'.dmem (atF m0 1584) (EW.sqIter count x) →
      (∀ r, calleeSaved r = true → m'.regs.getXReg r = m.regs.getXReg r) →
      Eventually (step1 Host.exe) R ⟨m',Host.addrOf (i+ds.length)⟩) :
    Eventually (step1 Host.exe) R ⟨m,Host.addrOf i⟩ := by
  have hwf := env_wf h b.fr
  refine exec_then hk hr hwf (env_match h b.fr) fun st hm hpc ↦ ?_
  have hb := eval_block h b hm hsp (hrg .X19 rfl) (hrg .X20 rfl) (hrg .X27 rfl) (hrg .X28 rfl)
    (fun w hh ↦ by rw [hw] at hh; exact (List.not_mem_nil hh).elim)
  have hd : st.data.dmem = m.dmem := hm.dmem_eq hwf hw
  have e1 : st.data.regs.X1.toNat = count := by
    change (st.data.regs.getXReg .X1).toBitVec.toNat = _
    rw [hm.regs .X1 (.lit count) h1]
    exact Nat.mod_eq_of_lt hcnt
  refine call_sq h hb hs (a := 1584) (c := 1608) (lo := 1584) (n := 48) (by native_decide) (by native_decide)
    (by native_decide) ?_ ?_ hpc ((hm.regs .X0 (.ptr 0 1584) h0).trans (eval_ptr m0 m 1584)) e1
    ((hm.regs .X2 (.ptr 0 1608) h2).trans (eval_ptr m0 m 1608)) (by rw [hd]; exact hx)
    fun m' hC hy hc hh ↦ ?_
  · intro q hq
    rcases hq with hq | hq
    · exact range_sub h (a := 1584) (b := 0) (by native_decide) (by native_decide) hq
    · exact range_sub h (a := 1584) (b := 24) (by native_decide) (by native_decide) hq
  · intro j hj
    rintro (hh | hh)
    · exact avoid_range h (by decide : 48+1536 ≤ 1712) (by decide : 1584+24 ≤ 1712) (.inl (by native_decide)) hj hh
    · exact avoid_range h (by decide : 48+1536 ≤ 1712) (by decide : 1608+24 ≤ 1712) (.inl (by native_decide)) hj hh
  · refine cont m' hC ?_ hy fun r hr ↦ (hc r hr).trans (UInt64.toBitVec_inj.mp (hm.regs r _ (hrg r hr)))
    refine keep_call h hb.fr (by native_decide) (n := 24) (by rw [hd]; exact hz)
      (NativeRustcVm.length_ewBytes _).le (by native_decide) hh fun j hj hh' ↦ ?_
    rcases hh' with hh' | hh'
    · exact avoid_range h (by decide : 24+24 ≤ 1712) (by decide : 1584+24 ≤ 1712) (.inl (by native_decide)) hj hh'
    · exact avoid_range h (by decide : 24+24 ≤ 1712) (by decide : 1608+24 ≤ 1712) (.inl (by native_decide)) hj hh'

theorem step_mul (h : P m0) (b : EvalCtx m0 m)
    (hs : Spec (Labels.label Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {i p : Nat} (hp : p < 8) {ds : List Directive} {S : SState} (hk : ds.IsInfixAt Host.prog i)
    (hr : exec ds midT = some (S,.call Vm.EWMul.entryLabel))
    (h0 : S.reg .X0 = some (.ptr 0 0))
    (h1 : S.reg .X1 = some (.bin .add .W64 (.reg .X20) (.lit (24*p))) ∨ (p = 0 ∧ S.reg .X1 = some (.reg .X20)))
    (h2 : S.reg .X2 = some (.ptr 0 1584))
    (hw : S.mem = []) (hsp : S.sp = midT.sp) (hrg : ∀ r, calleeSaved r = true → S.reg r = some (.reg r))
    {z x : EW} (hz : NativeRustcVm.EWAt m.dmem (atF m0 24) z)
    (hx : NativeRustcVm.EWAt m.dmem (atF m0 1584) x) {R : MachineState → Prop}
    (cont : ∀ m', EvalCtx m0 m' → NativeRustcVm.EWAt m'.dmem (atF m0 24) z →
      NativeRustcVm.EWAt m'.dmem (atF m0 0) ((fl m0).getD p 0 * x) →
      (∀ r, calleeSaved r = true → m'.regs.getXReg r = m.regs.getXReg r) →
      Eventually (step1 Host.exe) R ⟨m',Host.addrOf (i+ds.length)⟩) :
    Eventually (step1 Host.exe) R ⟨m,Host.addrOf i⟩ := by
  have hwf := env_wf h b.fr
  refine exec_then hk hr hwf (env_match h b.fr) fun st hm hpc ↦ ?_
  have hb := eval_block h b hm hsp (hrg .X19 rfl) (hrg .X20 rfl) (hrg .X27 rfl) (hrg .X28 rfl)
    (fun w hh ↦ by rw [hw] at hh; exact (List.not_mem_nil hh).elim)
  have hd : st.data.dmem = m.dmem := hm.dmem_eq hwf hw
  have e0 : st.data.regs.X0.toBitVec = atF m0 0 := hm.regs .X0 _ h0
  have e1 : st.data.regs.X1.toBitVec = fA m0 + BitVec.ofNat 64 (24*p) := by
    change (st.data.regs.getXReg .X1).toBitVec = _
    rcases h1 with h1 | ⟨rfl,h1⟩
    · simpa [Sym.eval, BinOp.apply, Env.ofMachine_regs,b.x20] using hm.regs .X1 _ h1
    · simpa [Sym.eval, Env.ofMachine_regs,b.x20] using hm.regs .X1 _ h1
  have e2 : st.data.regs.X2.toBitVec = atF m0 1584 := (hm.regs .X2 (.ptr 0 1584) h2).trans (eval_ptr m0 m 1584)
  have hn : 1712+ewMulStack ≤ ringTargetStack := by native_decide
  have a0 := h.argF hb.fr (lo := 0) (n := 24) (by native_decide) hn
  have a1 := h.argExt hb.fr h.f h.fs (lo := 24*p) (n := 24) (by omega) (by native_decide) hn
  have a2 := h.argF hb.fr (lo := 1584) (n := 24) (by native_decide) hn
  refine call_then hpc hs ⟨hb.fr.stackOk h.st (by native_decide) hn,e0 ▸ a0.1,e0 ▸ a0.2,e1 ▸ a1.1,e1 ▸ a1.2,e2 ▸ a2.1,e2 ▸ a2.2⟩
    fun st' hpc' hq ↦ ?_
  have hf : NativeRustcVm.EWAt st.data.dmem st.data.regs.X1.toBitVec ((fl m0).getD p 0) := by
    rw [e1,fl_get hp]
    exact h.inputEW hb.fr h.f h.fs (by omega)
  have hy := hq.1 _ _ hf (by rw [e2,hd]; exact hx)
  rw [e0] at hy
  have hh : SameOutside st.data.dmem st'.data.dmem fun q ↦ InRange (stackBelow st.data ewMulStack) ewMulStack q ∨
      InRange (atF m0 0) 24 q := by
    intro q hq'
    apply hq.2.1 q
    rw [e0]
    exact fun hh ↦ hq' (hh.elim Or.inr Or.inl)
  have hb' := ctx_call h hb hn (by decide : 0+24 ≤ 1632) hh (fun _ h ↦ h)
    (fun j hj ↦ avoid_range h (o := 48) (n := 1536) (lo := 0) (k := 24) (by native_decide) (by native_decide) (.inr (by native_decide)) hj) hq.2.2
  have hz' := keep_call h hb.fr hn (o := 24) (n := 24) (by rw [hd]; exact hz) (NativeRustcVm.length_ewBytes _).le
    (by native_decide) hh (fun j hj ↦ avoid_range h (o := 24) (n := 24) (lo := 0) (k := 24) (by native_decide) (by native_decide) (.inr (by native_decide)) hj)
  cases st' with
  | mk d pc =>
    cases hpc'
    exact cont d hb' hz' hy fun r hr ↦ (hq.2.2.1 r hr).trans (UInt64.toBitVec_inj.mp (hm.regs r _ (hrg r hr)))

end

end NativeRustcVmArm.Ring.Target

module

public import NativeRustcVmArm.Ring.Psi.Basic

namespace NativeRustcVmArm.Ring.Psi

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Ring

public section

variable {m0 m : MachineData}

theorem reg [Labels] {env : Env} {S : SState} {m : MachineData} (h : Match env S m)
    {r : XReg} {v : Sym} (hr : S.reg r = some v) :
    m.regs.getXReg r = UInt64.ofBitVec (v.eval env) := UInt64.toBitVec_inj.mp (h.regs r v hr)

theorem rptr [Labels] {env : Env} {S : SState} {m : MachineData} (h : Match env S m)
    {r : XReg} {v : Sym} (hr : S.reg r = some v) :
    (m.regs.getXReg r).toBitVec = v.eval env := h.regs r v hr

theorem fb_wf (hp : RingPsiPre m0) (hf : PFr m0 m) : Readable m (fb m0) 112 :=
  ⟨fun i hi ↦ hf.kept _ ((fb_ok hp).1 i hi), (fb_ok hp).2⟩

theorem mid_wf (hp : RingPsiPre m0) (hf : PFr m0 m) : (envM m0 m).WF :=
  Env.wf_of ⟨fb_wf hp hf, ⟨fun i hi ↦ hf.kept _ (hp.2.2.1.1.1 i hi), hp.2.2.1.1.2⟩, trivial⟩
    (List.pairwise_pair.mpr (apart_fb hp hp.2.2.1.2).symm)

theorem mid_match [Labels] (hp : RingPsiPre m0) (hf : PFr m0 m)
    (hv : m.regs.getXReg .X20 = m0.regs.X1) :
    Match (envM m0 m) midS m :=
  match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hp.1 (by decide : 112 ≤ ringPsiStack) (by native_decide),
    rfl, fun h ↦ False.elim (by contradiction), trivial⟩
    (by simpa [Sym.eval] using hf.sp)
    ⟨by simp [Sym.eval, hv], trivial⟩ trivial trivial trivial

theorem keep_cs : ∀ r ∈ keep, calleeSaved r = true := by native_decide

theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 112 := by native_decide

theorem tmp_slots : ∀ p ∈ slots, p.1 + 8 ≤ 112 ∧ (p.1 + 8 ≤ 8 ∨ 8 + 24 ≤ p.1) := by native_decide

variable [Host]

/-- Use the return slot at offset 8 for every multiplication. -/
theorem callMul (hp : RingPsiPre m0)
    (hs : Spec (Labels.label Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {i : Int64} {st : MachineState} (hf : PFr m0 st.data)
    (hpc : st.pc = Labels.label Vm.EWMul.entryLabel ∧ retOf st.data = i)
    (hout : st.data.regs.X0.toBitVec = tmp m0)
    (hval : st.data.regs.X2.toBitVec = val m0)
    {x y : EW} (hx : NativeRustcVm.EWAt st.data.dmem st.data.regs.X1.toBitVec x)
    (hy : NativeRustcVm.EWAt st.data.dmem st.data.regs.X2.toBitVec y)
    (h1 : Readable st.data st.data.regs.X1.toBitVec 24 ∧ OffStack st.data st.data.regs.X1.toBitVec 24 ewMulStack)
    (h2 : Readable st.data st.data.regs.X2.toBitVec 24 ∧ OffStack st.data st.data.regs.X2.toBitVec 24 ewMulStack)
    {R : MachineState → Prop}
    (cont : ∀ m', PFr m0 m' → NativeRustcVm.EWAt m'.dmem (tmp m0) (x * y) →
      NativeRustcVm.EWAt m'.dmem (val m0) y →
      (∀ r, calleeSaved r = true → m'.regs.getXReg r = st.data.regs.getXReg r) →
      Eventually (step1 Host.exe) R ⟨m', i⟩) : Eventually (step1 Host.exe) R st := by
  have htmp := tmp_arg hp hf (by decide : 112 + ewMulStack ≤ ringPsiStack)
  refine Fr.leafIn hf (stack_le hp) (by decide : 112 + ewMulStack ≤ ringPsiStack)
    (by decide : 8 + 24 ≤ 112) keep_cs tmp_slots (fun _ h ↦ outs_off hp h) hs hpc
    ⟨hf.stackOk hp.1 (by native_decide) (by native_decide), hout ▸ htmp.1, hout ▸ htmp.2,
      h1.1, h1.2, h2.1, h2.2⟩ (fun _ h ↦ ?_) fun m' hf' hq hcs ↦ ?_
  · refine ⟨NativeRustcVm.SameOutside.mono h.2.1 (fun q hr ↦ ?_), h.2.2⟩
    rcases hr with hr | hr
    · rw [hout] at hr
      exact .inr (.inl hr)
    · exact .inl hr
  · refine cont m' hf' (hout ▸ hq.1 x y hx hy) ?_ hcs
    rw [hval] at hy h2
    refine NativeRustcVm.BytesAt.of_sameOutside hy hq.2.1 fun i hi hh ↦ ?_
    rw [NativeRustcVm.length_ewBytes] at hi
    have hn := NativeRustcVm.inRange_add (a := val m0) hi (by decide : 24 ≤ 2 ^ 64)
    rw [hout] at hh
    rcases hh with hh | hh
    · exact outs_off hp hn (NativeRustcVm.InRange.of_sub hh (fb_ok hp).2 (by native_decide))
    · exact NativeRustcVm.Apart.not_inRange h2.2 h2.1.2
        (noWrap_stackBelow (hf.stackOk hp.1 (by native_decide) (by native_decide))) hn hh

/-- A multiplication block reads `g_j` and the current power, and leaves the accumulator registers alone. -/
theorem stepMul (hp : RingPsiPre m0)
    (hs : Spec (Labels.label Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {i j : Nat} {ds : List Directive} {S : SState} (hk : ds.IsInfixAt Host.prog i)
    (hx : exec ds midS = some (S, .call Vm.EWMul.entryLabel))
    (ho : S.reg .X0 = some (.ptr 0 8))
    (h1 : S.reg .X1 = some (.bin .add .W64 (.reg .X21) (.lit (24*j))) ∨
      (j = 0 ∧ S.reg .X1 = some (.reg .X21)))
    (h2 : S.reg .X2 = some (.ptr 1 0))
    (hsp : S.sp = midS.sp) (hw : S.mem = [])
    (hc : ∀ r, calleeSaved r = true → S.reg r = midS.reg r)
    (hj : j < 8) (hm : Mid m0 m)
    (hv : NativeRustcVm.EWAt m.dmem (val m0) (power m0 j)) {R : MachineState → Prop}
    (cont : ∀ m', Mid m0 m' → NativeRustcVm.EWAt m'.dmem (val m0) (power m0 j) →
      NativeRustcVm.EWAt m'.dmem (tmp m0) (term m0 j) →
      (∀ r, calleeSaved r = true → m'.regs.getXReg r = m.regs.getXReg r) →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (i+ds.length)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf i⟩ := by
  have hwf := mid_wf hp hm.fr
  have hmatch := mid_match hp hm.fr hm.x20
  refine exec_then hk hx hwf hmatch fun st hst hpc ↦ ?_
  have hf : PFr m0 st.data := hm.fr.ofBlock hmatch hst hwf rfl hw hsp (fun r hr ↦ by
    rcases (show r = .X28 ∨ r = .X29 by simpa [keep] using hr) with rfl | rfl
    · exact ⟨_, rfl, hc _ rfl⟩
    · exact ⟨_, rfl, hc _ rfl⟩)
  have hdm : st.data.dmem = m.dmem := hst.dmem_eq hwf hw
  have ho' : st.data.regs.X0.toBitVec = tmp m0 := rptr hst ho
  have h1' : st.data.regs.X1.toBitVec = src m0 + BitVec.ofNat 64 (24*j) := by
    rcases h1 with h | ⟨rfl, h⟩
    · change (st.data.regs.getXReg .X1).toBitVec = _
      simpa [Sym.eval, BinOp.apply, hm.x21] using rptr hst h
    · change (st.data.regs.getXReg .X1).toBitVec = _
      simpa [Sym.eval, hm.x21] using rptr hst h
  have h2' : st.data.regs.X2.toBitVec = val m0 := by
    change (st.data.regs.getXReg .X2).toBitVec = _
    simpa [Sym.eval] using rptr hst h2
  have ga := ext_arg hp hf (M := 192) hp.2.2.2.1.1 hp.2.2.2.1.2
    (o := 24*j) (n := 24) (by omega) (by decide : 112 + ewMulStack ≤ ringPsiStack) (by native_decide)
  have va : Readable st.data (val m0) 24 ∧ OffStack st.data (val m0) 24 ewMulStack := by
    simpa using ext_arg hp hf hp.2.2.1.1 hp.2.2.1.2 (o := 0) (n := 24) (by native_decide)
      (by decide : 112 + ewMulStack ≤ ringPsiStack) (by native_decide)
  refine callMul hp hs hf hpc ho' h2' (h1' ▸ g_at hp hf hj) (by rw [h2', hdm]; exact hv)
    (h1' ▸ ga) (h2' ▸ va) fun m' hf' hq hv' hcs ↦ ?_
  have hc' (r : XReg) (hr : calleeSaved r = true) : m'.regs.getXReg r = m.regs.getXReg r := by
    rw [hcs r hr]
    have hsome : ∃ v, midS.reg r = some v := by
      cases r <;> first | contradiction | exact ⟨_, rfl⟩
    obtain ⟨v, h⟩ := hsome
    exact Match.reg_eq hmatch hst h ((hc r hr).trans h)
  exact cont m' ⟨hf', (hc' .X19 rfl).trans hm.x19, (hc' .X20 rfl).trans hm.x20,
    (hc' .X21 rfl).trans hm.x21⟩ hv' hq hc'

/-- Every square block makes the same three-word copy. Only its accumulator registers vary. -/
theorem stepSquare (hp : RingPsiPre m0)
    (hs : Spec (Labels.label Vm.EWSquare.entryLabel) EWSquarePre EWSquarePost)
    {i j : Nat} {ds : List Directive} {S : SState} (hk : ds.IsInfixAt Host.prog i)
    (hx : exec ds midS = some (S, .call Vm.EWSquare.entryLabel))
    (h0 : S.reg .X0 = some (.ptr 1 0)) (h1 : S.reg .X1 = some (.ptr 0 8))
    (hsp : S.sp = midS.sp)
    (hw : S.mem = [⟨0, 24, 8, .load 1 16 8⟩, ⟨0, 16, 8, .load 1 8 8⟩, ⟨0, 8, 8, .load 1 0 8⟩])
    (h28 : S.reg .X28 = some (.reg .X28)) (h29 : S.reg .X29 = some (.reg .X29))
    (hf : PFr m0 m) (hvreg : m.regs.getXReg .X20 = m0.regs.X1)
    (hv : NativeRustcVm.EWAt m.dmem (val m0) (power m0 j)) {R : MachineState → Prop}
    (cont : ∀ m', PFr m0 m' → NativeRustcVm.EWAt m'.dmem (val m0) (power m0 (j+1)) →
      (∀ r v, calleeSaved r = true → S.reg r = some v →
        m'.regs.getXReg r = UInt64.ofBitVec (v.eval (envM m0 m))) →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (i+ds.length)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf i⟩ := by
  have hwf := mid_wf hp hf
  have hm := mid_match hp hf hvreg
  refine exec_then hk hx hwf hm fun st hm' hpc ↦ ?_
  have hf' : PFr m0 st.data := hf.ofBlockW hm hm' hwf rfl hsp
    (fun r hr ↦ by
      rcases (show r = .X28 ∨ r = .X29 by simpa [keep] using hr) with rfl | rfl
      · exact ⟨_, rfl, h28⟩
      · exact ⟨_, rfl, h29⟩) rfl (by native_decide) (stack_le hp) slots_le (by
        rw [hw]
        intro w h
        apply Or.inl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl <;> native_decide)
  have va : Readable st.data (val m0) 24 ∧ OffStack st.data (val m0) 24 ewSquareStack := by
    simpa using ext_arg hp hf' hp.2.2.1.1 hp.2.2.1.2 (o := 0) (n := 24) (by native_decide)
      (by decide : 112 + ewSquareStack ≤ ringPsiStack) (by native_decide)
  have ta := tmp_arg hp hf' (by decide : 112 + ewSquareStack ≤ ringPsiStack)
  have e0 : st.data.regs.X0.toBitVec = val m0 := by
    change (st.data.regs.getXReg .X0).toBitVec = _
    simpa [Sym.eval] using rptr hm' h0
  have e1 : st.data.regs.X1.toBitVec = tmp m0 := rptr hm' h1
  have hcopy : NativeRustcVm.EWAt st.data.dmem (tmp m0) (power m0 j) := by
    have he := KeccakGkr.Match.ewAt_write3 hm' (pre := []) (ws := []) hw (by simp)
      (b := fb m0) (sz := 112) rfl (by native_decide)
    have hloads := KeccakGkr.load_ew (env := envM m0 m) (r := 1) (o := 0) (by simpa using hv)
    simpa [Sym.eval, hloads.1, hloads.2.1, hloads.2.2] using he
  refine Fr.leafAt hf' (stack_le hp) (by decide : 112 + ewSquareStack ≤ ringPsiStack)
    keep_cs slots_le (fun _ h ↦ outs_off hp h) hs hpc
    ⟨hf'.stackOk hp.1 (by native_decide) (by native_decide), e0 ▸ va.1, e0 ▸ va.2, e1 ▸ ta.1, e1 ▸ ta.2⟩
    (fun _ h ↦ ⟨NativeRustcVm.SameOutside.mono h.2.1 (by rw [e0]; exact fun _ hq ↦ hq.elim Or.inr Or.inl),
      h.2.2⟩) fun m' hf2 hq hcs ↦ ?_
  refine cont m' hf2 ?_ fun r v hr hrv ↦ (hcs r hr).trans (reg hm' hrv)
  rw [← e0]
  exact hq.1 _ (e1 ▸ hcopy)

end

end NativeRustcVmArm.Ring.Psi

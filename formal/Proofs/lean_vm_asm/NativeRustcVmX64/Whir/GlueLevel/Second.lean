module

public import NativeRustcVmX64.Whir.GlueLevel.First

namespace NativeRustcVmX64.Whir.GlueLevel

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Whir
open NativeRustcVm.Transcript NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.GlueLevel NativeRustcVmX64.Whir.Levels
open NativeRustcVm (EWAt BufEWAt BufWordsAt WordAt ewOf InAny Region)
open NativeRustcVm.Layout (Same)
open NativeRustcVmX64.Arrays (inRange_add not_inRange_of_apart)

public section

variable {s : WhirStateW} {p : Array EW} {qs : Array UInt64} {m0 mc d d' : MachineData}

abbrev claim1 (s : WhirStateW) (m0 : MachineData) := s.claim + prod1 m0
abbrev prod2 (m0 : MachineData) := (lam m0).square.mul (input m0 .rcx)

structure H3 (s : WhirStateW) (p : Array EW) (qs : Array UInt64) (m0 d : MachineData) : Prop where
  frame : Fr m0 8 d
  same : Changes m0 d
  work : WhirStateAt d.dmem (pOf m0) (staged s p qs m0)
  count : reg d .r12 = countW s
  ptr : reg d .r15 = pOf m0
  batch : WordAt d.dmem (loc m0 8) (.ofBitVec (reg m0 .rcx))
  c0 : reg d .r13 = (claim1 s m0).c0.toBitVec
  c1 : reg d .rbp = (claim1 s m0).c1.toBitVec
  c2 : reg d .rbx = (claim1 s m0).c2.toBitVec
  square : EWAt d.dmem (loc m0 16) (lam m0).square

structure H4 (s : WhirStateW) (p : Array EW) (qs : Array UInt64) (m0 d : MachineData) : Prop where
  frame : Fr m0 8 d
  same : Changes m0 d
  work : WhirStateAt d.dmem (pOf m0) (staged s p qs m0)
  count : reg d .r12 = countW s
  ptr : reg d .r15 = pOf m0
  c0 : reg d .r13 = (claim1 s m0).c0.toBitVec
  c1 : reg d .rbp = (claim1 s m0).c1.toBitVec
  c2 : reg d .rbx = (claim1 s m0).c2.toBitVec
  prod : EWAt d.dmem (loc m0 40) (prod2 m0)

private theorem return_block (c : Ctx s p qs m0) (h : Changes m0 d)
    (hs : SameOutside d.dmem mc.dmem (InRange (base m0) 8)) :
    Changes m0 mc ∧ Same d.dmem mc.dmem (pOf m0) stateBytes := by
  have hw : ∀ q, InRange (base m0) 8 q → InRange (stackBelow m0 glueLevelStack) glueLevelStack q := by
    rintro q hh
    obtain ⟨j,hj,rfl⟩ := NativeRustcVm.InRange.exists hh
    exact c.frame_range (by omega)
  exact ⟨fun q hq ↦ (hs _ (fun h' ↦ hq (.inr (hw _ h')))).trans (h q hq), fun j hj ↦ hs _ fun hh ↦
    c.state_stack_apart (o := 0) (by simp) hj (by rw [off_zero]; exact hw _ hh)⟩

private theorem keep_local (c : Ctx s p qs m0) {o n : Nat} (ho : 8 ≤ o) (hn : o + n ≤ 112)
    (hs : SameOutside d.dmem d'.dmem (InRange (base m0) 8)) : Same d.dmem d'.dmem (loc m0 o) n := by
  intro j hj
  apply hs
  rw [off_add]
  exact Arrays.not_inRange_above (by omega) (by
    have hp : NativeRustcVm.NoWrap (base m0) 120 :=
      noWrap_stackBelow (Arrays.stackOk_mono c.stack (by decide : 112 ≤ glueLevelStack))
    unfold NativeRustcVm.NoWrap at hp
    omega)

variable [Host] {k : Nat}

set_option linter.concreteInstances false in
/-- Accumulate the first product in the saved registers and square λ. -/
theorem second (hp : Placed code k)
    (hsq : Spec (Labels.label NativeRustcVmX64.Vm.EWSquare.entryLabel) EWSquarePre EWSquarePost)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b2Offset))
    (c : Ctx s p qs m0) (h : H2 s p qs m0 st.data) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + b3Offset) ∧ H3 s p qs m0 st.data) st := by
  let E := frameEnv m0 st.data 112 [] (fun _ ↦ 0) (Host.addrOf (k+b2Offset+b2.length)).toBitVec
  have wf : E.WF := c.frame h.frame.kept (by simp) (by simp)
  have hm : Match E t2 st.data := match_ofMachine ⟨rfl,trivial⟩ ⟨h.frame.rsp_eval,trivial⟩ trivial trivial trivial
  have hL := loads (env := E) (r := 0) (o := 16) (x := prod1 m0) h.prod
  refine exec_at (infix_of b2_in_code (by simp [b2]) hp) run_b2 wf (fun _ _ ↦ rfl) hpc hm fun mc hm hpc ↦ ?_
  have fr : Fr m0 0 mc.data := h.frame.of_block wf hm (by native_decide) slots_le
  have hs : SameOutside st.data.dmem mc.data.dmem (InRange (base m0) 8) :=
    sameOutside_low wf hm (r := 0) rfl (by native_decide) (by native_decide)
  have ⟨hc, hw⟩ := return_block c h.same hs
  have hdi : reg mc.data .rdi = loc m0 16 := hm.regs .rdi _ rfl
  have hsi : reg mc.data .rsi = reg m0 .rsi := (hm.regs .rsi _ rfl).trans h.lambda
  have hp0 : EWSquarePre mc.data := ⟨c.callee_stack fr (by native_decide),
    by rw [hdi]; exact c.local_in fr (by native_decide) (by native_decide) (by native_decide),
    by rw [hsi]; exact c.ext_in fr (by native_decide) (by simp)⟩
  refine call_then hpc hsq hp0 fun d hpc hrsp ⟨hE, hc', sv⟩ ↦ ?_
  rw [hdi, hsi, c.old_input hc (by simp : Reg64.rsi ∈ [.rsi,.rdx,.rcx])] at hE
  rw [hdi] at hc'
  obtain ⟨fr', hs', hw'⟩ := c.field_after fr hc (by native_decide) (by native_decide) (by native_decide) hrsp sv hc'
  have he0 : E.regs .r13 = s.claim.c0.toBitVec := h.c0
  have he1 : E.regs .rbp = s.claim.c1.toBitVec := h.c1
  have he2 : E.regs .rbx = s.claim.c2.toBitVec := h.c2
  have hl1 : E.load 0 24 8 = (prod1 m0).c1.toBitVec := hL.2.1
  have hl2 : E.load 0 32 8 = (prod1 m0).c2.toBitVec := hL.2.2
  refine .done _ ⟨hpc.trans (congrArg Host.addrOf (by rw [Nat.add_assoc, b2_next])), fr', hs',
    staged_same c h.work (fun j hj ↦ (hw' j hj).trans (hw j hj)),
    (sv.1 .r12 rfl).trans ((hm.regs .r12 _ rfl).trans h.count),
    (sv.1 .r15 rfl).trans ((hm.regs .r15 _ rfl).trans h.ptr), ?_, ?_, ?_, ?_, hE⟩
  · exact keep_batch c fr (by native_decide) (by native_decide) (by native_decide) hc'
      (NativeRustcVm.Layout.WordAt.of_same h.batch (keep_local c (by native_decide) (by native_decide) hs) le_rfl)
  · change d.data.regs.get64 .r13 = _
    rw [sv.1 .r13 rfl, hm.regs .r13 _ rfl]
    simp [Sym.eval, BinOp.apply, low_W64, ext_W64, hL.1, he0, claim1, ew_xor]
  · change d.data.regs.get64 .rbp = _
    rw [sv.1 .rbp rfl, hm.regs .rbp _ rfl]
    simp [Sym.eval, BinOp.apply, low_W64, ext_W64, hl1, he1, claim1, ew_xor]
  · change d.data.regs.get64 .rbx = _
    rw [sv.1 .rbx rfl, hm.regs .rbx _ rfl]
    simp [Sym.eval, BinOp.apply, low_W64, ext_W64, hl2, he2, claim1, ew_xor]

set_option linter.concreteInstances false in
/-- Compute λ² times the row batch. -/
theorem third (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b3Offset))
    (c : Ctx s p qs m0) (h : H3 s p qs m0 st.data) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + b4Offset) ∧ H4 s p qs m0 st.data) st := by
  let E := frameEnv m0 st.data 112 [] (fun _ ↦ 0) (Host.addrOf (k+b3Offset+b3.length)).toBitVec
  have wf : E.WF := c.frame h.frame.kept (by simp) (by simp)
  have hm : Match E t3 st.data := match_ofMachine ⟨rfl,trivial⟩ ⟨h.frame.rsp_eval,trivial⟩ trivial trivial trivial
  have hL : E.load 0 8 8 = reg m0 .rcx := load_ofMachine (n := 120) rfl h.batch
  refine exec_at (infix_of b3_in_code (by simp [b3]) hp) run_b3 wf (fun _ _ ↦ rfl) hpc hm fun mc hm hpc ↦ ?_
  have fr : Fr m0 0 mc.data := h.frame.of_block wf hm (by native_decide) slots_le
  have hs : SameOutside st.data.dmem mc.data.dmem (InRange (base m0) 8) :=
    sameOutside_low wf hm (r := 0) rfl (by native_decide) (by native_decide)
  have ⟨hc, hw⟩ := return_block c h.same hs
  have hdi : reg mc.data .rdi = loc m0 40 := hm.regs .rdi _ rfl
  have hsi : reg mc.data .rsi = loc m0 16 := hm.regs .rsi _ rfl
  have hdx : reg mc.data .rdx = reg m0 .rcx := (hm.regs .rdx _ rfl).trans hL
  have hsquare := NativeRustcVm.Layout.EWAt.of_same h.square (keep_local c (by native_decide) (by native_decide) hs) (n := 24) (by native_decide)
  have hp0 : EWMulPre mc.data := ⟨c.callee_stack fr (by native_decide),
    by rw [hdi]; exact c.local_in fr (by native_decide) (by native_decide) (by native_decide),
    by rw [hsi]; exact c.local_in fr (by native_decide) (by native_decide) (by native_decide),
    by rw [hdx]; exact c.ext_in fr (by native_decide) (by simp)⟩
  refine call_then hpc hmul hp0 fun d hpc hrsp ⟨hE, hc', sv⟩ ↦ ?_
  rw [hdi, hsi, hdx, NativeRustcVm.ewOf_of_ewAt hsquare, c.old_input hc (by simp : Reg64.rcx ∈ [.rsi,.rdx,.rcx])] at hE
  rw [hdi] at hc'
  obtain ⟨fr', hs', hw'⟩ := c.field_after fr hc (by native_decide) (by native_decide) (by native_decide) hrsp sv hc'
  exact .done _ ⟨hpc.trans (congrArg Host.addrOf (by rw [Nat.add_assoc, b3_next])), fr', hs',
    staged_same c h.work (fun j hj ↦ (hw' j hj).trans (hw j hj)),
    (sv.1 .r12 rfl).trans ((hm.regs .r12 _ rfl).trans h.count),
    (sv.1 .r15 rfl).trans ((hm.regs .r15 _ rfl).trans h.ptr),
    (sv.1 .r13 rfl).trans ((hm.regs .r13 _ rfl).trans h.c0),
    (sv.1 .rbp rfl).trans ((hm.regs .rbp _ rfl).trans h.c1),
    (sv.1 .rbx rfl).trans ((hm.regs .rbx _ rfl).trans h.c2), hE⟩

end
end NativeRustcVmX64.Whir.GlueLevel

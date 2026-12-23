module

public import NativeRustcVmX64.Whir.GlueLevel.Steps

namespace NativeRustcVmX64.Whir.GlueLevel

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Whir
open NativeRustcVm.Transcript NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.GlueLevel NativeRustcVmX64.Whir.Levels
open NativeRustcVm (EWAt BufEWAt BufWordsAt WordAt ewOf InAny Region)
open NativeRustcVm.Layout (Same)
open NativeRustcVmX64.Arrays (inRange_add not_inRange_of_apart)

public section

variable {s : WhirStateW} {p : Array EW} {qs : Array UInt64} {m0 : MachineData}

abbrev countW (s : WhirStateW) := BitVec.ofNat 64 s.glued.size
abbrev lam (m0 : MachineData) := input m0 .rsi
abbrev prod1 (m0 : MachineData) := (lam m0).mul (input m0 .rdx)
abbrev staged (s : WhirStateW) (p : Array EW) (qs : Array UInt64) (m0 : MachineData) : WhirStateW :=
  { s with glued := s.glued.push ⟨lam m0, s.alphas.size, p, qs⟩ }

/-- Writes that miss the occupied prefix preserve the installed metadata. -/
theorem staged_same {d d' : MachineData} (c : Ctx s p qs m0)
    (h : WhirStateAt d.dmem (pOf m0) (staged s p qs m0))
    (hs : Same d.dmem d'.dmem (pOf m0) stateBytes) : WhirStateAt d'.dmem (pOf m0) (staged s p qs m0) :=
  state_of_same_prefix h (fun j hj ↦ hs j (by
    have hb := c.pos_bound
    have he : pos (staged s p qs m0) = pos s + 2576 := by simp [pos, Nat.mul_add]; omega
    omega))

structure H1 (s : WhirStateW) (m0 d : MachineData) : Prop where
  frame : Fr m0 8 d
  same : Changes m0 d
  work : Same m0.dmem d.dmem (pOf m0) stateBytes
  args : ∀ r ∈ [Reg64.rdi, .rsi, .rdx, .rcx], reg d r = reg m0 r
  count : reg d .r12 = countW s

structure H2 (s : WhirStateW) (p : Array EW) (qs : Array UInt64) (m0 d : MachineData) : Prop where
  frame : Fr m0 8 d
  same : Changes m0 d
  work : WhirStateAt d.dmem (pOf m0) (staged s p qs m0)
  count : reg d .r12 = countW s
  ptr : reg d .r15 = pOf m0
  lambda : reg d .r14 = reg m0 .rsi
  batch : WordAt d.dmem (loc m0 8) (.ofBitVec (reg m0 .rcx))
  c0 : reg d .r13 = s.claim.c0.toBitVec
  c1 : reg d .rbp = s.claim.c1.toBitVec
  c2 : reg d .rbx = s.claim.c2.toBitVec
  prod : EWAt d.dmem (loc m0 16) (prod1 m0)

variable [Host] {k : Nat}

set_option linter.concreteInstances false in
/-- The prologue loads the count and enters the installation branch. -/
theorem head (hp : Placed code k) (c : Ctx s p qs m0) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + b1Offset) ∧ H1 s m0 st.data)
      ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  let E := frameEnv m0 m0 112 [(pOf m0, 760)]
  have wf : E.WF := c.frame (fun _ h ↦ h) (by
    intro x hx
    rw [List.mem_singleton] at hx
    subst x
    simpa [off] using WhirIn.sub (o := 0) (n := 760) c.stateIn (by native_decide)) (by simp)
  have hm : Match E t0 m0 :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨match_rsp, by simp [Sym.eval], trivial⟩ trivial trivial trivial
  have hw : E.load 1 752 8 = countW s := load_ofMachine (n := 760) rfl c.state.glued_len
  have hcount : (countW s).toNat = s.glued.size := by
    have := c.room
    simp only [gluedCap] at this
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hb : (SBool.and (SBool.cmp .ult .W64 (.load 1 752 8) (.lit 4)).not
      (SBool.cmp .eq .W64 (.load 1 752 8) (.lit 4)).not).eval E = false := by
    apply bounded_above (by native_decide)
    simp only [Sym.eval, hw, hcount]
    have := c.room
    simpa [gluedCap, Nat.lt_succ_iff] using this
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) run_b0 wf nofun hm fun st hM hpc ↦ ?_
  have fr : Fr m0 8 st.data := Transcript.Frame.entry.of_prologue wf hM (by native_decide) slots_le slots_cs
  have hs : SameOutside m0.dmem st.data.dmem (InRange (base m0) 112) :=
    sameOutside_low wf hM (r := 0) rfl (by native_decide) (by native_decide)
  have hin : ∀ q, InRange (base m0) 112 q → InRange (stackBelow m0 glueLevelStack) glueLevelStack q :=
    fun q h ↦ by
      obtain ⟨j,hj,rfl⟩ := NativeRustcVm.InRange.exists h
      exact c.frame_range hj
  refine .done _ ⟨?_, fr, fun q hq ↦ hs _ (fun h ↦ hq (.inr (hin q h))), ?_, ?_, ?_⟩
  · simp only [PcOk, hb, Bool.false_eq_true, ite_false] at hpc
    exact hpc.trans (congrArg Host.addrOf (by rw [Nat.add_assoc, b0_next]))
  · intro j hj
    exact hs _ fun hh ↦ c.state_stack_apart (o := 0) (by simp) hj
      (by rw [off_zero]; exact hin _ hh)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · simpa [E, Sym.eval] using (hM.regs .rdi _ rfl)
    · exact hM.regs .rsi _ rfl
    · exact hM.regs .rdx _ rfl
    · exact hM.regs .rcx _ rfl
  · exact (hM.regs .r12 _ rfl).trans hw

end
end NativeRustcVmX64.Whir.GlueLevel

module

public import Bridge.NativeRustcVmArm.Code.Vm.TStateReadScalar.Names
public import NativeRustcVmArm.Sumcheck.RoundPoly.SomeTail
public import NativeRustcVmArm.Sumcheck.RoundPoly.NoneRead
public import NativeRustcVmArm.Transcript.Glue

/-! Read the equality tag and dispatch to the appropriate round polynomial branch. -/
namespace NativeRustcVmArm.Sumcheck.RoundPoly

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVmArm.Vm.TStateSumcheckRoundPoly
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Sumcheck

public section

variable [Host] {a : NativeRustcVm.Region} {s : TState} {c : EW} {e : Option EW}
  {m0 : MachineData} {k : Nat}

private abbrev env0 (m0 : MachineData) := Env.ofMachine m0 [(fr m0, 144), (eqAt m0, 8)]

private theorem prologue (h : RoundPolyPre a s c e m0) {tag : UInt64}
    (htag : NativeRustcVm.WordAt m0.dmem (eqAt m0) tag) : (env0 m0).WF ∧ Match (env0 m0) entryS m0 := by
  have hwf := Bus.wf_frame2 (m := m0) h.1 (by decide : 144 ≤ roundPolyStack) (fun _ hp ↦ hp)
    ⟨htag.mapped, NativeRustcVm.NoWrap.mono (eqOk h).nowrap (by decide : 8 ≤ 32)⟩
    (NativeRustcVm.Apart.mono (eqOk h).stack (Nat.le_refl _) (Nat.add_le_add_left (by decide : 8 ≤ 32) _)
      (Nat.le_refl _) (Nat.le_refl _))
  refine ⟨hwf, match_ofMachine ⟨rfl, fun _ ↦ Bus.base_aligned h.1 (by native_decide) (by native_decide),
    rfl, nofun, trivial⟩ ?_ ?_ trivial trivial trivial⟩
  · simp [Sym.eval, Env.base, Env.ofMachine, base]
  · exact ⟨by simp [Sym.eval, Env.base, Env.ofMachine]; rfl, trivial⟩

private theorem frame (h : RoundPolyPre a s c e m0) {m : MachineData} {S : SState}
    (hwf : (env0 m0).WF) (hm : Match (env0 m0) S m) (hsp : S.sp = .ptr 0 0)
    (hslots : slotsOk S slots = true) (hmem : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ 144)
    (hk : ∀ r ∈ keep, S.reg r = some (.reg r)) : RFrame m0 m ∧ TStateAt m.dmem (tAt m0) a s := by
  have ctx := ctx_of h
  have hf : RFrame m0 m := Fr.ofPrologue ctx.spN ctx.le hm hwf hsp hslots (by native_decide) hmem hk
  exact ⟨hf, keep_t h (hm.sameOutside hwf) (hm.kept hwf) (fun _ hq ↦
    .inr (ctx.inRange_frame (Written.inRange rfl ctx.noWrap_fr hmem hq))) h.2.2.1⟩

theorem some_entry (hp : Placed code k) (hrs : ReadTailSpec) (hsum : SumSpec) (hmul : MulSpec)
    {v : EW} (h : RoundPolyPre a s c (some v) m0) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m0 ∧ RoundPolyPost a s c (some v) m0 st.data)
      ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  have htag := (optionAt h).1
  obtain ⟨hwf, hm⟩ := prologue h htag
  have hl : (env0 m0).load 1 0 4 = 1#64 :=
    NativeRustcVmArm.Transcript.load4_of_tag (Or.inr rfl) (by
      change NativeRustcVm.WordAt m0.dmem (eqAt m0 + 0#64) 1
      simpa using htag)
  refine exec_then (b0_in_code.trans hp.1 (by simp [b0])) run_b0 hwf hm fun stA hA pcA ↦ ?_
  have hbit : (SBool.not (.bit .W32 (.load 1 0 4) 0)).eval (env0 m0) = false := by
    simp only [SBool.eval, Sym.eval, hl]
    native_decide
  have pc1 : stA.pc = Host.addrOf (k + b1Offset) := by
    simpa only [PcOk, hbit, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc,
      show b0Offset + b0.length = b1Offset from rfl] using pcA
  refine exec_at (b1_in_code.trans hp.1 (by simp [b1])) run_b1 hwf pc1
    (by rw [after_eq run_b0]; exact hA) fun stB hB pcB ↦ ?_
  obtain ⟨hf, ht⟩ := frame h hwf hB rfl (by native_decide) (by native_decide) (by native_decide)
  have h23 : (stB.data.regs.getXReg .X23).toNat = cnt m0 - 1 := by
    change (stB.data.regs.getXReg .X23).toBitVec.toNat = _
    rw [hB.regs .X23 _ rfl]
    sym_simp
    exact NativeRustcVm.toNat_sub_ofNat (Nat.le_trans (by decide : 1 ≤ 2) h.2.2.2.2.1)
  have h0 : stB.data.regs.X0.toBitVec = tAt m0 := hB.regs .X0 _ rfl
  have h1 : stB.data.regs.X1.toBitVec = msgAt m0 + 24#64 := by
    rw [show stB.data.regs.X1 = stB.data.regs.getXReg .X1 from rfl, hB.regs .X1 _ rfl]
    sym_simp
    rfl
  have h2 : stB.data.regs.X2.toNat = cnt m0 - 1 := by
    change (stB.data.regs.getXReg .X2).toBitVec.toNat = _
    rw [hB.regs .X2 _ rfl, ← h23, UInt64.toNat, hB.regs .X23 _ rfl]
  have hsize : 24 + 24 * (cnt m0 - 1) ≤ 120 := by
    have := count_max h
    omega
  refine readTail h hrs pcB hf ht hsize (by native_decide) h0 h1 h2 fun stC pcC hfC hok hread _ hsv ↦ ?_
  obtain ⟨dc, pC⟩ := stC
  simp only at pcC
  subst pC
  exact afterSomeRead hp hsum hmul h hfC
    ((congrArg UInt64.toBitVec (hsv.1 .X19 rfl)).trans (hB.regs .X19 _ rfl))
    ((congrArg UInt64.toBitVec (hsv.1 .X20 rfl)).trans (hB.regs .X20 _ rfl))
    ((congrArg UInt64.toBitVec (hsv.1 .X22 rfl)).trans (valPtr hB (r := .X22) rfl))
    ((congrArg UInt64.toNat (hsv.1 .X23 rfl)).trans h23) hok hread

theorem none_entry (hp : Placed code k) (hrs : ReadScalarSpec) (hrss : ReadTailSpec) (hsum : SumSpec)
    (h : RoundPolyPre a s c none m0) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m0 ∧ RoundPolyPost a s c none m0 st.data)
      ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  have htag := optionAt h
  obtain ⟨hwf, hm⟩ := prologue h htag
  have hl : (env0 m0).load 1 0 4 = 0#64 :=
    NativeRustcVmArm.Transcript.load4_of_tag (Or.inl rfl) (by
      change NativeRustcVm.WordAt m0.dmem (eqAt m0 + 0#64) 0
      rw [BitVec.add_zero]
      exact htag)
  refine exec_then (b0_in_code.trans hp.1 (by simp [b0])) run_b0 hwf hm fun stA hA pcA ↦ ?_
  have pc6 : stA.pc = Host.addrOf (k + b6Offset) := by
    simpa [PcOk, SBool.eval, Sym.eval, hl, hp.label (j := b6Offset) label_3_at] using pcA
  refine exec_at (b6_in_code.trans hp.1 (by simp [b6])) run_b6 hwf pc6
    (by rw [after_eq run_b0]; exact hA) fun stB hB pcB ↦ ?_
  obtain ⟨hf, ht⟩ := frame h hwf hB rfl (by native_decide) (by native_decide) (by native_decide)
  have h0 : stB.data.regs.X0.toBitVec = fr m0 := valPtr hB (r := .X0) rfl
  have h1 : stB.data.regs.X1.toBitVec = tAt m0 := hB.regs .X1 _ rfl
  exact readFirst hp h hrs hrss hsum pcB hf ht h0 h1
    (hB.regs .X19 _ rfl) (hB.regs .X20 _ rfl) (hB.regs .X21 _ rfl) (hB.regs .X23 _ rfl)

end
end NativeRustcVmArm.Sumcheck.RoundPoly

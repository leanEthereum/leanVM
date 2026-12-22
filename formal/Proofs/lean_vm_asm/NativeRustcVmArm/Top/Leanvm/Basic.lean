module

public import NativeRustcVmArm.Spec.Top
public import NativeRustcVmArm.Top.Leanvm.Exec
public import NativeRustcVm.WordView

/-! Addresses and context loads for the AArch64 entry wrapper. -/

namespace NativeRustcVmArm.Top.Leanvm

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.LeanvmVerify
open NativeRustcVm (WordAt Region)
open NativeRustcVm.Top (ApartFrom usedRegions)
open NativeVm.Transcript (wd)

@[expose] public section

/-- The wrapper frame's base, also the address passed for the public input. -/
def frameOf (m : MachineData) : BitVec 64 := m.regs.SP.toBitVec - BitVec.ofNat 64 48

end

public section

theorem stack_size : leanvmVerifyStack = 19248 := rfl

theorem frame_nat {m : MachineData} (h : StackOk m leanvmVerifyStack) :
    (frameOf m).toNat = m.regs.SP.toBitVec.toNat - 48 :=
  toNat_subAddr (by
    have hs : leanvmVerifyStack ≤ m.regs.SP.toBitVec.toNat := h.2.1
    rw [stack_size] at hs
    omega)

theorem stack_nat {m : MachineData} (h : StackOk m leanvmVerifyStack) :
    (stackBelow m leanvmVerifyStack).toNat = m.regs.SP.toBitVec.toNat - leanvmVerifyStack :=
  toNat_subAddr h.2.1

/-- The wrapper's own 48-byte frame is the top of the mapped stack. -/
theorem frame_mapped {m : MachineData} (h : StackOk m leanvmVerifyStack) :
    Mapped m.dmem (frameOf m) 48 := by
  have hs : leanvmVerifyStack ≤ m.regs.SP.toBitVec.toNat := h.2.1
  have hF := frame_nat h
  have hb : (m.regs.SP.toBitVec - BitVec.ofNat 64 leanvmVerifyStack).toNat =
      m.regs.SP.toBitVec.toNat - leanvmVerifyStack := stack_nat h
  have hsize := stack_size
  exact Mapped.within h.2.2 (by omega) (by omega) (by omega)

/-- A context load at byte offset `8 * i` reads the word in `ContextAt`. -/
theorem ctxLoad [Kraken.Labels] {m : MachineData} {ctx v : UInt64} {i : Nat}
    (h : NativeRustcVm.wordView m.dmem (wd ctx i) = some v) :
    (Env.ofMachine m [(ctx.toBitVec, 80)]).load 0 (8 * i) 8 = v.toBitVec := by
  have hw : WordAt m.dmem (ctx.toBitVec + BitVec.ofNat 64 (8 * i)) v := by
    have := NativeRustcVm.wordAt_of_wordView h
    rwa [NativeRustcVm.toBitVec_wd] at this
  exact load_wordAt hw

/-- All context loads are valid in the read-only symbolic region. -/
theorem ctxWF [Kraken.Labels] {m : MachineData} {ctx : UInt64} {a : NativeVm.Entry.Areas}
    {bytes : List UInt8} {words : List UInt64} {pub : Vector UInt64 4}
    (h : NativeVm.Entry.ContextAt m.dmem ctx a bytes words pub) :
    (Env.ofMachine m [(ctx.toBitVec, 80)]).WF :=
  Env.wf_of ⟨⟨NativeRustcVm.mapped_of_wordView h.ctxSome, h.fitCtx⟩, trivial⟩ (by simp)

variable [Host] {k : Nat}

theorem hb (hp : Placed code k) {ds : List Directive} {i : Nat} (h : ds.IsInfixAt code i)
    (hne : ds ≠ []) : ds.IsInfixAt Host.prog (k + i) :=
  h.trans hp.1 hne

theorem lbl_entry (hp : Placed code k) : Kraken.Labels.label! entryLabel = Host.addrOf (k + b0Offset) :=
  hp.label (j := entryOffset) entry_at

end

end NativeRustcVmArm.Top.Leanvm

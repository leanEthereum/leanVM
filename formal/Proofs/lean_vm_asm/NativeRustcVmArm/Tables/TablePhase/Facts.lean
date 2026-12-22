module

public import NativeRustcVmArm.Tables.TablePhase.Exec
public import NativeRustcVmArm.Tables.Frame
public import NativeRustcVmArm.Tables.Common

/-!
# `table_phase`: what its blocks do

The frame's slots and kept registers, and each block's result as the proofs read it (`ok_b<k>`,
checked on the executor's literal results).
-/

namespace NativeRustcVmArm.Tables.TablePhase

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TablePhase
open NativeRustcVmArm.Ring

@[expose] public section

/-- The frame's saved registers. -/
abbrev slots : List (Nat × XReg) :=
  [(128, .X30), (144, .X22), (152, .X21), (160, .X20), (168, .X19)]

/-- The callee-saved registers the prologue does not save. -/
abbrev keep : List XReg := [.X23, .X24, .X25, .X26, .X27, .X28, .X29]

/-- The registers the blocks between the calls keep. -/
abbrev mids : List XReg := [.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29]

end

public section

theorem keep_callee : ∀ r ∈ keep, calleeSaved r = true := by native_decide
theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 176 := by native_decide
theorem slots_hi : ∀ p ∈ slots, 128 ≤ p.1 ∧ p.1 + 8 ≤ 176 := by native_decide

theorem reg_keep {S : SState} {L : List XReg}
    (h : L.all (fun r ↦ S.reg r == some (.reg r)) = true) {r : XReg} (hr : r ∈ L) :
    S.reg r = some (.reg r) :=
  beq_iff_eq.mp (List.all_eq_true.mp h r hr)

theorem reg_ptr [Labels] {m m' : MachineData} {b : BitVec 64} {F : Nat}
    {S : SState} {r : XReg} {o : Int}
    (hm : Match (Env.ofMachine m [(b, F)]) S m') (h : S.reg r = some (.ptr 0 o)) :
    (m'.regs.getXReg r).toBitVec = b + BitVec.ofInt 64 o := by
  rw [hm.regs r _ h, eval_ptr0]

theorem reg_add [Labels] {m m' : MachineData} {b : BitVec 64} {F : Nat}
    {S : SState} {r r' : XReg} {o : Nat}
    (hm : Match (Env.ofMachine m [(b, F)]) S m')
    (h : S.reg r = some (.bin .add .W64 (.reg r') (.lit o))) :
    (m'.regs.getXReg r).toBitVec = (m.regs.getXReg r').toBitVec + BitVec.ofNat 64 o := by
  rw [hm.regs r _ h]
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]

theorem ok_b0 : (Bus.after b0 entryS).sp = .ptr 0 0 ∧ slotsOk (Bus.after b0 entryS) slots = true ∧
    (∀ w ∈ (Bus.after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 176) ∧
    (∀ r ∈ keep, (Bus.after b0 entryS).reg r = some (.reg r)) ∧
    (Bus.after b0 entryS).reg .X0 = some (.ptr 0 8) ∧
    (Bus.after b0 entryS).reg .X1 = some (.reg .X0) ∧
    (Bus.after b0 entryS).reg .X19 = some (.reg .X3) ∧
    (Bus.after b0 entryS).reg .X20 = some (.reg .X2) ∧
    (Bus.after b0 entryS).reg .X21 = some (.reg .X1) ∧
    (Bus.after b0 entryS).reg .X22 = some (.reg .X0) := by
  rw [Bus.after_eq run_b0]; native_decide

theorem ok_b1 : mids.all (fun r ↦ (Bus.after b1 sF).reg r == some (.reg r)) = true ∧
    (Bus.after b1 sF).reg .X0 = some (.ptr 0 32) ∧
    (Bus.after b1 sF).reg .X2 = some (.lit 72) := by
  rw [Bus.after_eq run_b1]; native_decide

theorem ok_b2 : mids.all (fun r ↦ (Bus.after b2 sF).reg r == some (.reg r)) = true ∧
    (Bus.after b2 sF).reg .X0 = some (.ptr 0 8) ∧
    (Bus.after b2 sF).reg .X1 = some (.ptr 0 32) ∧
    (Bus.after b2 sF).reg .X2 = some (.lit 3) := by
  rw [Bus.after_eq run_b2]; native_decide

theorem ok_b3 : mids.all (fun r ↦ (Bus.after b3 sF).reg r == some (.reg r)) = true ∧
    (Bus.after b3 sF).reg .X0 = some (.ptr 0 104) ∧
    (Bus.after b3 sF).reg .X1 = some (.ptr 0 32) ∧
    (Bus.after b3 sF).reg .X2 = some (.lit 3) ∧
    (Bus.after b3 sF).reg .X3 = some (.bin .add .W64 (.reg .X20) (.lit 143936)) ∧
    (Bus.after b3 sF).reg .X4 = some (.lit 3) := by
  rw [Bus.after_eq run_b3]; native_decide

theorem ok_b4 : (Bus.after b4 sF).reg .X0 = some (.reg .X22) ∧
    (Bus.after b4 sF).reg .X1 = some (.bin .add .W64 (.reg .X21) (.lit 32)) ∧
    (Bus.after b4 sF).reg .X2 = some (.reg .X20) ∧ (Bus.after b4 sF).reg .X3 = some (.ptr 0 32) ∧
    (Bus.after b4 sF).reg .X4 = some (.ptr 0 104) ∧
    (Bus.after b4 sF).reg .X5 = some (.reg .X19) := by
  rw [Bus.after_eq run_b4]; native_decide

theorem ok_b5 : exitOk (Bus.after b5 sF) 176 slots keep = true ∧ (Bus.after b5 sF).mem = [] ∧
    (Bus.after b5 sF).reg .X0 = some (.reg .X0) := by
  rw [Bus.after_eq run_b5]; native_decide

end

end NativeRustcVmArm.Tables.TablePhase

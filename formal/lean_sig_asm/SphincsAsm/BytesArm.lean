module

public import SphincsAsm.Arm
public import SphincsAsm.Statement.BytesArm
public import Elf.Arm.ByteMachine.Loaded

/-!
# The contract of AArch64 `sphincs_verify` on the byte machine

Proves `SphincsAsm.Statement.BytesArm.LoadedVerifyConfined` from `VerifyConfined`
(`SphincsAsm.Arm.theorems_hold`) and the simulation of the host by the byte machine
(`NativeRustcArm.ByteMachine.run_of_loaded`), and pins its axioms.
-/

public section

namespace SphincsAsm.BytesArm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustcArm.ByteMachine
open SphincsAsm.Statement SphincsAsm.Statement.Arm SphincsAsm.Statement.BinaryArm
open SphincsAsm.Statement.BytesArm

/-- No PC-relative instruction of the nine functions has a literal operand. -/
theorem closedSpec_symbolic : ∀ fn ∈ closedSpec.codeFns, symbolicTargets fn.2 = true := by
  decide +kernel

/-- **The contract of `sphincs_verify` on the byte machine**: `LoadedVerifyConfined`. -/
theorem loadedVerifyConfined : LoadedVerifyConfined := by
  intro lay hst code hload
  have ⟨hPlaced, hRodata⟩ := ArmElfLayout.structuralOk_layout closedSpec lay hst
  let _ : NativeRustcArm.Host := mkArmHost closedSpec lay hst
  have hlen : closedSpec.codeFns.length = 9 := by decide
  obtain ⟨_, hVerify⟩   := hPlaced 0 (by omega)
  obtain ⟨_, hMemcpy⟩   := hPlaced 1 (by omega)
  obtain ⟨_, hMemset⟩   := hPlaced 2 (by omega)
  obtain ⟨_, hKeccakF⟩  := hPlaced 3 (by omega)
  obtain ⟨_, hUpdate⟩   := hPlaced 4 (by omega)
  obtain ⟨_, hFinalize⟩ := hPlaced 5 (by omega)
  obtain ⟨_, hHash⟩     := hPlaced 6 (by omega)
  obtain ⟨_, hWots⟩     := hPlaced 7 (by omega)
  obtain ⟨_, hTree⟩     := hPlaced 8 (by omega)
  have hRc := congrArg Int64.toBitVec (hRodata 0 (show 0 < 9 by decide))
  have hOb := congrArg Int64.toBitVec (hRodata 1 (show 1 < 9 by decide))
  have hFr := congrArg Int64.toBitVec (hRodata 2 (show 2 < 9 by decide))
  have hconf := SphincsAsm.Arm.theorems_hold.verifyConfined hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize
    hHash hWots hTree
  refine ⟨hRc, hOb, hFr, ?_, ?_⟩
  · have hst' := hst
    simp only [ArmElfLayout.structuralOk, Bool.and_eq_true, decide_eq_true_eq] at hst'
    have hlenC : lay.codeAddrs.length = 9 := hst'.1.1.1.trans hlen
    obtain ⟨a0, rest, hca⟩ : ∃ a0 rest, lay.codeAddrs = a0 :: rest := by
      cases hc : lay.codeAddrs with
      | nil => simp [hc] at hlenC
      | cons a0 rest => exact ⟨a0, rest, rfl⟩
    have hmem : ((Sphincs.SphincsVerify.entryLabel, Sphincs.SphincsVerify.code), a0) ∈
        closedSpec.codeFns.zip lay.codeAddrs := by
      rw [hca]
      exact List.mem_cons_self
    obtain ⟨k0, hpl, haddr, _⟩ := placed_at closedSpec lay hst hmem
    have h0 : Sphincs.SphincsVerify.code[0]? = some (.label Sphincs.SphincsVerify.entryLabel) := by
      rfl
    rw [Placed.label hpl h0, Nat.add_zero, haddr, hca]
    rfl
  · intro pk msg sig init h1 h2 ⟨h3, h4, h5⟩ h6 h7 h8
    obtain ⟨hmem, hev⟩ := hconf pk msg sig init h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨hmem, run_of_loaded closedSpec lay hst closedSpec_symbolic hload hev⟩

end SphincsAsm.BytesArm

/-- info: 'SphincsAsm.BytesArm.loadedVerifyConfined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.BytesArm.loadedVerifyConfined

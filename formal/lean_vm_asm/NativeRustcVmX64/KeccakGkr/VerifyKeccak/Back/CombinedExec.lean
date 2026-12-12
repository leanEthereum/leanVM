module

public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.FrontExec
public import NativeRustcVmX64.Code.Vm.KeccakOpen.Names
public meta import NativeRustcVmX64.KeccakGkr.VerifyKeccak.FrontExec
public meta import NativeRustcVmX64.Code.Vm.VerifyKeccak

/-! The direct call of the combined opening and its return to the verifier's epilogue. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyKeccak.V6

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyKeccak NativeRustcVmX64.Transcript

@[expose] public section

abbrev openRetS : SState := init [2600] [(.rsp, .ptr 0 8)]

end

set_option Elab.async false

sym_block combined_b44 := exec b44 argsS
sym_block combined_b45 := exec b45 openRetS

public section

theorem combined_b44_mem : (∀ w ∈ (after b44 argsS).mem, w.r = 0 ∧ w.off + w.n ≤ 48) := by
  decide +kernel

theorem combined_b44_frame : MidOk frameSize 0 frontSlots (after b44 argsS) = true := by
  decide +kernel

@[expose] def combinedArgs : List (Nat × Sym) :=
  [(8, .load 0 88 8), (16, .load 0 96 8), (24, .reg .rbp), (32, .reg .rbx), (40, .load 1 16 8)]

theorem combined_b44_args : ∀ p ∈ combinedArgs, ∀ j < 8,
    findWrite 0 (p.1 + j) (after b44 argsS).mem = some (p.2, j) := by
  decide +kernel

theorem combined_b44_regs :
    (after b44 argsS).reg .rdi = some (.reg .r12) ∧
    (after b44 argsS).reg .rsi = some (.load 0 80 8) ∧
    (after b44 argsS).reg .rdx = some (.load 0 64 8) ∧
    (after b44 argsS).reg .rcx = some (.ptr 0 1008) ∧
    (after b44 argsS).reg .r8 = some (.ptr 0 232) ∧
    (after b44 argsS).reg .r9 = some (.load 0 72 8) := by
  decide +kernel

theorem combined_b45_frame : MidOk frameSize bodyOff frontSlots (after b45 openRetS) = true := by
  decide +kernel

end

end NativeRustcVmX64.KeccakGkr.VerifyKeccak.V6

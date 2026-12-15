module

public import NativeRustcVmArm.Top.Frame
public meta import NativeRustcVmArm.Top.Frame
public import Bridge.NativeRustcVmArm.Code.Vm.LeanvmVerify
public meta import Bridge.NativeRustcVmArm.Code.Vm.LeanvmVerify

/-! Symbolic block certificates for `leanvm_verify`: it reads the ten context words before
allocating a 48-byte frame for the public input and the saved return address. -/

namespace NativeRustcVmArm.Top.Leanvm

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.LeanvmVerify

@[expose] public section

/-- The context is in X0 until `b2` copies it to X8. -/
def entryS : SState := init [(80, false)] .sp [(.X0, .ptr 0 0)]

/-- The successful path starts immediately above the frame it allocates. -/
def allocS : SState := init [(48, true)] (.ptr 0 48)

/-- After the call, SP points at the public input. -/
def frameS : SState := init [(48, true)] (.ptr 0 0)

/-- The only saved register the wrapper spills. -/
def slots : List (Nat × XReg) := [(32, .X30)]

/-- The four public words in the frame are initially in X9 through X12. -/
def pubWords : List (Nat × XReg) := [(0, .X9), (8, .X10), (16, .X11), (24, .X12)]

abbrev afterCounts := after b0 entryS
abbrev afterWorkPtr := after b2 afterCounts
abbrev afterWorkAlign := after b3 afterWorkPtr
abbrev afterProgramPtr := after b4 afterWorkAlign
abbrev afterProgramAlign := after b5 afterProgramPtr
abbrev afterPublic := after b6 afterProgramAlign
abbrev afterProof := after b7 afterPublic
abbrev afterEmpty := after b9 afterPublic
abbrev afterHeader := after b10 afterProof
abbrev afterEmptyHeader := after b10 afterEmpty

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 afterCounts
sym_block run_b2 := exec b2 afterCounts
sym_block run_b3 := exec b3 afterWorkPtr
sym_block run_b4 := exec b4 afterWorkAlign
sym_block run_b5 := exec b5 afterProgramPtr
sym_block run_b6 := exec b6 afterProgramAlign
sym_block run_b7 := exec b7 afterPublic
sym_block run_b8 := exec b8 afterProof
sym_block run_b9 := exec b9 afterPublic
sym_block run_b10 := exec b10 afterProof
sym_block run_b10_empty := exec b10 afterEmpty
sym_block run_b11 := exec b11 afterHeader
sym_block run_b11_empty := exec b11 afterEmptyHeader
sym_block run_b12 := exec b12 allocS
sym_block run_b13 := exec b13 frameS
sym_block run_b14 := exec b14 (after b13 frameS)
sym_block run_b14_workPtr := exec b14 afterWorkPtr
sym_block run_b14_workAlign := exec b14 afterWorkAlign
sym_block run_b14_programPtr := exec b14 afterProgramPtr
sym_block run_b14_programAlign := exec b14 afterProgramAlign

public theorem b12_slots : ∀ p ∈ slots, ∀ i < 8,
    findWrite 0 (p.1 + i) (after b12 allocS).mem = some (.reg p.2, i) := by
  decide +kernel

public theorem b12_pub : ∀ p ∈ pubWords, ∀ i < 8,
    findWrite 0 (p.1 + i) (after b12 allocS).mem = some (.reg p.2, i) := by
  decide +kernel

public theorem b12_mem : ∀ w ∈ (after b12 allocS).mem, w.r = 0 ∧ w.off + w.n ≤ 48 := by
  decide +kernel

public theorem b14_restores : restores slots 48 (after b14 (after b13 frameS)) = true ∧
    (after b14 (after b13 frameS)).mem = [] := by
  decide +kernel

end NativeRustcVmArm.Top.Leanvm

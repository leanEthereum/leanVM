module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Defs
public import NativeRustcVmX64.Code.Vm.KeccakOpen
public meta import NativeRustcVmX64.KeccakGkr.KeccakOpen.Defs
public meta import NativeRustcVmX64.Code.Vm.KeccakOpen

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Vm.KeccakOpen

@[expose] public section

abbrev entryS : SState := init [280] [(.rsp, .ptr 0 272)]
abbrev midS : SState := init [280] [(.rsp, .ptr 0 8)]

/-- The caller's five stack arguments are just above our return address. -/
def argsS (rest : List Nat) (aliases : List (Sym × Nat × Int)) : SState :=
  init (280 :: 40 :: rest) [(.rsp, .ptr 0 8)] [] []
    ((List.range 5).map (fun i ↦ (Sym.ptr 0 ((280 + 8 * i : Nat) : Int), 1, ((8 * i : Nat) : Int))) ++ aliases)

abbrev inputMulS : SState := { argsS [16] [(.reg .rbp, 2, 0)] with roRegions := [1, 2] }

abbrev outS : SState := init [280, 1608] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]

/-- Only frame writes, all below the return address. -/
def FrameOnly (S : SState) : Prop := ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ F

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 midS
sym_block run_b2 := exec b2 midS
sym_block run_b3 := exec b3 (argsS [] [])
sym_block run_b4 := exec b4 inputMulS
sym_block run_b5 := exec b5 (argsS [] [])
sym_block run_b6 := exec b6 outS
sym_block run_b7 := exec b7 midS
sym_block run_b8 := exec b8 midS
sym_block run_b9 := exec b9 midS
sym_block run_b20 := exec b20 midS
sym_block run_b21 := exec b21 midS

public theorem b0_ok : ProOk F 0 slots (after b0 entryS) = true ∧ FrameOnly (after b0 entryS) := by
  unfold FrameOnly
  decide +kernel

public theorem b21_ok : EpiOk F slots (after b21 midS) = true ∧ (after b21 midS).mem = [] ∧
    (after b21 midS).reg .rax = some (.un .trunc .W32 (.reg .r12)) := by
  decide +kernel

end NativeRustcVmX64.KeccakGkr.KeccakOpen

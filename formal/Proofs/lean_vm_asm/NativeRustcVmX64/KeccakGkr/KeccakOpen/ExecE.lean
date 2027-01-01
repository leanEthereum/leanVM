module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Defs
public import Bridge.NativeRustcVmX64.Code.Vm.KeccakOpen
public meta import NativeRustcVmX64.KeccakGkr.KeccakOpen.Defs
public meta import Bridge.NativeRustcVmX64.Code.Vm.KeccakOpen

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Vm.KeccakOpen

@[expose] public section

abbrev entryS : SState := init [456] [(.rsp, .ptr 0 448)]
abbrev midS : SState := init [456] [(.rsp, .ptr 0 8)]

/-- The caller's stack arguments are just above our return address. -/
def argsS (rest : List Nat) (aliases : List (Sym × Nat × Int)) : SState :=
  init (456 :: 24 :: rest) [(.rsp, .ptr 0 8)] [] []
    ((List.range 3).map (fun i ↦ (Sym.ptr 0 ((456 + 8 * i : Nat) : Int), 1, ((8 * i : Nat) : Int))) ++ aliases)

abbrev inputMulS : SState :=
  { argsS [24, 24] [(.reg .rbx, 2, 0), (.reg .rbp, 3, 0)] with roRegions := [1, 2, 3] }

abbrev outS : SState := argsS [2408] [(.reg .rbx, 2, 0)]

/-- Only frame writes, all below the return address. -/
def FrameOnly (S : SState) : Prop := ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ F

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 inputMulS
sym_block run_b2 := exec b2 (argsS [] [])
sym_block run_b3 := exec b3 outS
sym_block run_b4 := exec b4 midS
sym_block run_b5 := exec b5 midS
sym_block run_b6 := exec b6 midS
sym_block run_b37 := exec b37 midS
sym_block run_b38 := exec b38 midS

public theorem b0_ok : ProOk F 0 slots (after b0 entryS) = true ∧ FrameOnly (after b0 entryS) := by
  unfold FrameOnly
  decide +kernel

public theorem b38_ok : EpiOk F slots (after b38 midS) = true ∧ (after b38 midS).mem = [] ∧
    (after b38 midS).reg .rax = some (.reg .rax) := by
  decide +kernel

end NativeRustcVmX64.KeccakGkr.KeccakOpen

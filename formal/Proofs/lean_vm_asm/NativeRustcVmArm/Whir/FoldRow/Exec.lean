module

public import NativeRustcVmArm.Whir.MathFrame
public import Bridge.NativeRustcVmArm.Code.Vm.FoldRow
public meta import Bridge.NativeRustcVmArm.Code.Vm.FoldRow
public meta import NativeRustcVmArm.Whir.Common
public meta import NativeRustcVmArm.Whir.MathFrame

namespace NativeRustcVmArm.Whir.FoldRow

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.FoldRow

@[expose] public section

def entryS : SState := init [(144, true)] (.ptr 0 144)
def regsS : SState := init [] .sp
def loadS : SState := init [(144, true), (48, false)] (.ptr 0 0) [(.X25, .ptr 1 24)]
def writeS : SState := init [(144, true), (24, false)] (.ptr 0 0) [(.X26, .ptr 1 16)]
def laneS : SState := init [(24, false)] .sp [(.X20, .ptr 0 0)]
def resultS : SState := init [(24, false)] .sp [(.X19, .ptr 0 0)]
def retS : SState := init [(144, true)] (.ptr 0 0)

/-- Read lane zero before writing the result: the ABI allows the result to alias the lanes. -/
def loadResult := b10.take 2
def writeResult := b10.drop 2

def slots : List (Nat × XReg) :=
  [(48, .X29), (56, .X30), (64, .X28), (72, .X27), (80, .X26), (88, .X25),
    (96, .X24), (104, .X23), (112, .X22), (120, .X21), (128, .X20), (136, .X19)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 regsS
sym_block run_b2 := exec b2 regsS
sym_block run_b3 := exec b3 regsS
sym_block run_b4 := exec b4 regsS
sym_block run_b5 := exec b5 regsS
sym_block run_b6 := exec b6 regsS
sym_block run_b7 := exec b7 loadS
sym_block run_b8 := exec b8 writeS
sym_block run_b9 := exec b9 regsS
sym_block run_loadResult := exec loadResult laneS
sym_block run_writeResult := exec writeResult resultS
sym_block run_b11 := exec b11 resultS
sym_block run_b12 := exec b12 retS

public theorem b0_frame : (∀ p ∈ slots, p.1 + 8 ≤ 144 ∧
      ∀ i < 8, findWrite 0 (p.1 + i) (after b0 entryS).mem = some (.reg p.2, i)) ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 144) ∧
    (∀ r ∈ freeRegs slots, (after b0 entryS).reg r = some (.reg r)) := by native_decide

public theorem b12_restores : restores slots 144 (after b12 retS) = true ∧
    (after b12 retS).mem = [] := by native_decide

public theorem loadResult_in : loadResult.IsInfixAt code b10Offset :=
  (List.take_prefix 2 b10).trans b10_in_code

public theorem writeResult_in : writeResult.IsInfixAt code (b10Offset + 2) := by
  obtain ⟨t, ht⟩ := b10_in_code
  refine ⟨t, ?_⟩
  rw [show code.drop (b10Offset + 2) = (code.drop b10Offset).drop 2 by rw [List.drop_drop]]
  rw [← ht, List.drop_append_of_le_length (by native_decide)]
  rfl

end NativeRustcVmArm.Whir.FoldRow

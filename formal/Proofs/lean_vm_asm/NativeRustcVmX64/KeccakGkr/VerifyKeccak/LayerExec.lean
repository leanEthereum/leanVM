module

public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.FrontExec
public import Bridge.NativeRustcVmX64.Code.Vm.VerifyLayer.Names
public meta import NativeRustcVmX64.KeccakGkr.VerifyKeccak.FrontExec
public meta import Bridge.NativeRustcVmX64.Code.Vm.VerifyKeccak

/-! Certificates for the twelve unrolled layer call and verdict pairs. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyKeccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.VerifyKeccak NativeRustcVmX64.Layout.BuildFrame

@[expose] public section

abbrev layerS : SState := init [3816] [(.rsp, .ptr 0 40), (.r15, .ptr 0 152)]

abbrev layerBlock (j : Fin 12) : List Directive :=
  #[b17, b19, b21, b23, b25, b27, b29, b31, b33, b35, b37, b39][j.val]

abbrev layerVerdict (j : Fin 12) : List Directive :=
  #[b18, b20, b22, b24, b26, b28, b30, b32, b34, b36, b38, b40][j.val]

abbrev layerOffset (j : Nat) : Nat :=
  #[b17Offset, b19Offset, b21Offset, b23Offset, b25Offset, b27Offset, b29Offset, b31Offset, b33Offset, b35Offset, b37Offset, b39Offset, b41Offset].getD j b41Offset

abbrev verdictOffset (j : Fin 12) : Nat :=
  #[b18Offset, b20Offset, b22Offset, b24Offset, b26Offset, b28Offset, b30Offset, b32Offset, b34Offset, b36Offset, b38Offset, b40Offset][j.val]

abbrev layerFailure : Exit :=
  .cond (.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.reg .rax)) (.lit 0))
    NativeRustcVmX64.Vm.VerifyKeccak.label_1

structure LayerCertificate (j : Fin 12) where
  callState : SState
  testState : SState
  callPlace : (layerBlock j).IsInfixAt code (layerOffset j)
  callNonempty : layerBlock j ≠ []
  callRun : exec (layerBlock j) layerS =
    some (callState, .call NativeRustcVmX64.Vm.VerifyLayer.entryLabel)
  testPlace : (layerVerdict j).IsInfixAt code (verdictOffset j)
  testNonempty : layerVerdict j ≠ []
  testRun : exec (layerVerdict j) bodyS = some (testState, layerFailure)
  callNext : layerOffset j + (layerBlock j).length = verdictOffset j
  testNext : verdictOffset j + (layerVerdict j).length = layerOffset (j + 1)
  callFrame : MidOk frameSize callOff frontSlots callState = true
  callWrites : callState.mem = [⟨0, callOff, 8, .retAddr⟩]
  callRdi : callState.reg .rdi = some (.reg .rbx)
  callRsi : callState.reg .rsi = some (.load 0 40 8)
  callRdx : callState.reg .rdx = some (.lit j.val)
  callRcx : callState.reg .rcx = some (.ptr 0 152)
  callR8 : callState.reg .r8 = some (.reg .r14)
  callR15 : callState.reg .r15 = some (.ptr 0 152)
  testFrame : MidOk frameSize bodyOff frontSlots testState = true
  testWrites : testState.mem = []
  preserved : Keeps callState [.rbx, .r13, .r14] = true ∧
    Keeps testState [.rbx, .r13, .r14, .r15] = true

end

set_option Elab.async false

sym_block layer_b17 := exec b17 layerS
sym_block layer_b18 := exec b18 bodyS
sym_block layer_b19 := exec b19 layerS
sym_block layer_b20 := exec b20 bodyS
sym_block layer_b21 := exec b21 layerS
sym_block layer_b22 := exec b22 bodyS
sym_block layer_b23 := exec b23 layerS
sym_block layer_b24 := exec b24 bodyS
sym_block layer_b25 := exec b25 layerS
sym_block layer_b26 := exec b26 bodyS
sym_block layer_b27 := exec b27 layerS
sym_block layer_b28 := exec b28 bodyS
sym_block layer_b29 := exec b29 layerS
sym_block layer_b30 := exec b30 bodyS
sym_block layer_b31 := exec b31 layerS
sym_block layer_b32 := exec b32 bodyS
sym_block layer_b33 := exec b33 layerS
sym_block layer_b34 := exec b34 bodyS
sym_block layer_b35 := exec b35 layerS
sym_block layer_b36 := exec b36 bodyS
sym_block layer_b37 := exec b37 layerS
sym_block layer_b38 := exec b38 bodyS
sym_block layer_b39 := exec b39 layerS
sym_block layer_b40 := exec b40 bodyS

public theorem layerCertificate (j : Fin 12) : Nonempty (LayerCertificate j) := by
  obtain ⟨j, hj⟩ := j
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨
      j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨⟨_, _, b17_in_code, by simp [b17], layer_b17, b18_in_code, by simp [b18],
      layer_b18, b17_next, b18_next, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      first | rfl | decide +kernel
  · refine ⟨⟨_, _, b19_in_code, by simp [b19], layer_b19, b20_in_code, by simp [b20],
      layer_b20, b19_next, b20_next, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      first | rfl | decide +kernel
  · refine ⟨⟨_, _, b21_in_code, by simp [b21], layer_b21, b22_in_code, by simp [b22],
      layer_b22, b21_next, b22_next, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      first | rfl | decide +kernel
  · refine ⟨⟨_, _, b23_in_code, by simp [b23], layer_b23, b24_in_code, by simp [b24],
      layer_b24, b23_next, b24_next, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      first | rfl | decide +kernel
  · refine ⟨⟨_, _, b25_in_code, by simp [b25], layer_b25, b26_in_code, by simp [b26],
      layer_b26, b25_next, b26_next, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      first | rfl | decide +kernel
  · refine ⟨⟨_, _, b27_in_code, by simp [b27], layer_b27, b28_in_code, by simp [b28],
      layer_b28, b27_next, b28_next, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      first | rfl | decide +kernel
  · refine ⟨⟨_, _, b29_in_code, by simp [b29], layer_b29, b30_in_code, by simp [b30],
      layer_b30, b29_next, b30_next, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      first | rfl | decide +kernel
  · refine ⟨⟨_, _, b31_in_code, by simp [b31], layer_b31, b32_in_code, by simp [b32],
      layer_b32, b31_next, b32_next, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      first | rfl | decide +kernel
  · refine ⟨⟨_, _, b33_in_code, by simp [b33], layer_b33, b34_in_code, by simp [b34],
      layer_b34, b33_next, b34_next, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      first | rfl | decide +kernel
  · refine ⟨⟨_, _, b35_in_code, by simp [b35], layer_b35, b36_in_code, by simp [b36],
      layer_b36, b35_next, b36_next, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      first | rfl | decide +kernel
  · refine ⟨⟨_, _, b37_in_code, by simp [b37], layer_b37, b38_in_code, by simp [b38],
      layer_b38, b37_next, b38_next, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      first | rfl | decide +kernel
  · refine ⟨⟨_, _, b39_in_code, by simp [b39], layer_b39, b40_in_code, by simp [b40],
      layer_b40, b39_next, b40_next, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      first | rfl | decide +kernel

end NativeRustcVmX64.KeccakGkr.VerifyKeccak

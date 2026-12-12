module

public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.FrontExec
public import NativeRustcVmX64.Code.Vm.VerifyLayer.Names
public meta import NativeRustcVmX64.KeccakGkr.VerifyKeccak.FrontExec

/-! Certificates for the twelve unrolled layer call and verdict pairs. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyKeccak.V6

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.VerifyKeccak NativeRustcVmX64.Layout.BuildFrame

@[expose] public section

abbrev layerBlock (j : Fin 12) : List Directive :=
  #[b20, b22, b24, b26, b28, b30, b32, b34, b36, b38, b40, b42][j.val]

abbrev layerVerdict (j : Fin 12) : List Directive :=
  #[b21, b23, b25, b27, b29, b31, b33, b35, b37, b39, b41, b43][j.val]

abbrev layerOffset (j : Nat) : Nat :=
  #[b20Offset, b22Offset, b24Offset, b26Offset, b28Offset, b30Offset, b32Offset, b34Offset, b36Offset, b38Offset, b40Offset, b42Offset, b44Offset].getD j b44Offset

abbrev verdictOffset (j : Fin 12) : Nat :=
  #[b21Offset, b23Offset, b25Offset, b27Offset, b29Offset, b31Offset, b33Offset, b35Offset, b37Offset, b39Offset, b41Offset, b43Offset][j.val]

abbrev layerFailure : Exit :=
  .cond (.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.reg .rax)) (.lit 0))
    NativeRustcVmX64.Vm.VerifyKeccak.label_2

structure LayerCertificate (j : Fin 12) where
  callState : SState
  testState : SState
  callPlace : (layerBlock j).IsInfixAt code (layerOffset j)
  callNonempty : layerBlock j ≠ []
  callRun : exec (layerBlock j) argsS =
    some (callState, .call NativeRustcVmX64.Vm.VerifyLayer.entryLabel)
  testPlace : (layerVerdict j).IsInfixAt code (verdictOffset j)
  testNonempty : layerVerdict j ≠ []
  testRun : exec (layerVerdict j) bodyS = some (testState, layerFailure)
  callNext : layerOffset j + (layerBlock j).length = verdictOffset j
  testNext : verdictOffset j + (layerVerdict j).length = layerOffset (j + 1)
  callFrame : MidOk frameSize 48 frontSlots callState = true
  callWrites : callState.mem = [⟨0, 48, 8, .retAddr⟩]
  callRdi : callState.reg .rdi = some (.reg .r12)
  callRsi : callState.reg .rsi = some (.load 0 64 8)
  callRdx : callState.reg .rdx = some (.lit j.val)
  callRcx : callState.reg .rcx = some (if j.val = 0 then .reg .r14 else .ptr 0 232)
  callRbx : callState.reg .rbx = some (if j.val = 0 then .load 1 0 8 else .reg .rbx)
  callR8 : callState.reg .r8 = callState.reg .rbx
  callR9 : callState.reg .r9 = some (.reg .r15)
  testFrame : MidOk frameSize bodyOff frontSlots testState = true
  testWrites : testState.mem = []
  preserved : Keeps callState [.rbp, .r12, .r14, .r15] = true ∧
    Keeps testState [.rbp, .r12, .r14, .r15, .rbx] = true

end

set_option Elab.async false

sym_block layer_b20 := exec b20 argsS
sym_block layer_b21 := exec b21 bodyS
sym_block layer_b22 := exec b22 argsS
sym_block layer_b23 := exec b23 bodyS
sym_block layer_b24 := exec b24 argsS
sym_block layer_b25 := exec b25 bodyS
sym_block layer_b26 := exec b26 argsS
sym_block layer_b27 := exec b27 bodyS
sym_block layer_b28 := exec b28 argsS
sym_block layer_b29 := exec b29 bodyS
sym_block layer_b30 := exec b30 argsS
sym_block layer_b31 := exec b31 bodyS
sym_block layer_b32 := exec b32 argsS
sym_block layer_b33 := exec b33 bodyS
sym_block layer_b34 := exec b34 argsS
sym_block layer_b35 := exec b35 bodyS
sym_block layer_b36 := exec b36 argsS
sym_block layer_b37 := exec b37 bodyS
sym_block layer_b38 := exec b38 argsS
sym_block layer_b39 := exec b39 bodyS
sym_block layer_b40 := exec b40 argsS
sym_block layer_b41 := exec b41 bodyS
sym_block layer_b42 := exec b42 argsS
sym_block layer_b43 := exec b43 bodyS

public theorem layerCertificate (j : Fin 12) : Nonempty (LayerCertificate j) := by
  obtain ⟨j, hj⟩ := j
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨
      j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨⟨_, _, b20_in_code, by simp [b20], layer_b20, b21_in_code, by simp [b21],
      layer_b21, b20_next, b21_next, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      first | rfl | decide +kernel
  · refine ⟨⟨_, _, b22_in_code, by simp [b22], layer_b22, b23_in_code, by simp [b23],
      layer_b23, b22_next, b23_next, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      first | rfl | decide +kernel
  · refine ⟨⟨_, _, b24_in_code, by simp [b24], layer_b24, b25_in_code, by simp [b25],
      layer_b25, b24_next, b25_next, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      first | rfl | decide +kernel
  · refine ⟨⟨_, _, b26_in_code, by simp [b26], layer_b26, b27_in_code, by simp [b27],
      layer_b27, b26_next, b27_next, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      first | rfl | decide +kernel
  · refine ⟨⟨_, _, b28_in_code, by simp [b28], layer_b28, b29_in_code, by simp [b29],
      layer_b29, b28_next, b29_next, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      first | rfl | decide +kernel
  · refine ⟨⟨_, _, b30_in_code, by simp [b30], layer_b30, b31_in_code, by simp [b31],
      layer_b31, b30_next, b31_next, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      first | rfl | decide +kernel
  · refine ⟨⟨_, _, b32_in_code, by simp [b32], layer_b32, b33_in_code, by simp [b33],
      layer_b33, b32_next, b33_next, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      first | rfl | decide +kernel
  · refine ⟨⟨_, _, b34_in_code, by simp [b34], layer_b34, b35_in_code, by simp [b35],
      layer_b35, b34_next, b35_next, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      first | rfl | decide +kernel
  · refine ⟨⟨_, _, b36_in_code, by simp [b36], layer_b36, b37_in_code, by simp [b37],
      layer_b37, b36_next, b37_next, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      first | rfl | decide +kernel
  · refine ⟨⟨_, _, b38_in_code, by simp [b38], layer_b38, b39_in_code, by simp [b39],
      layer_b39, b38_next, b39_next, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      first | rfl | decide +kernel
  · refine ⟨⟨_, _, b40_in_code, by simp [b40], layer_b40, b41_in_code, by simp [b41],
      layer_b41, b40_next, b41_next, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      first | rfl | decide +kernel
  · refine ⟨⟨_, _, b42_in_code, by simp [b42], layer_b42, b43_in_code, by simp [b43],
      layer_b43, b42_next, b43_next, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      first | rfl | decide +kernel

end NativeRustcVmX64.KeccakGkr.VerifyKeccak.V6

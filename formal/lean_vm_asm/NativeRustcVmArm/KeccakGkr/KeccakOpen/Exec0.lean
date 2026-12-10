module

public import NativeRustcVmArm.KeccakGkr.KeccakOpen.States
public meta import NativeRustcVmArm.KeccakGkr.KeccakOpen.States
public import NativeRustcVmArm.Code.Vm.KeccakOpen
public meta import NativeRustcVmArm.Code.Vm.KeccakOpen

/-!
# `keccak_open`'s blocks, run by the symbolic executor (the entry, the exit)
-/

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.KeccakOpen

set_option Elab.async false

sym_block run_b0a := exec (b0.take 8) frS
sym_block run_b0b := exec (b0.drop 8) argS
sym_block run_b1 := exec b1 argS
sym_block run_b2 := exec b2 argS
sym_block run_b3 := exec b3 regsS
sym_block run_b4 := exec b4 (pS kF)
sym_block run_b99 := exec b99 outS
sym_block run_b100 := exec b100 regsS
sym_block run_b101a := exec (b101.take 2) resS
sym_block run_b101b := exec (b101.drop 2) epiS

end NativeRustcVmArm.KeccakGkr.KeccakOpen

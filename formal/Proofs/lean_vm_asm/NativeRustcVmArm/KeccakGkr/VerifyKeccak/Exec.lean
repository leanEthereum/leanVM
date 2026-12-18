module

public import Elf.Arm.Sym
public import Bridge.NativeRustcVmArm.Code.Vm.VerifyKeccak
public meta import Bridge.NativeRustcVmArm.Code.Vm.VerifyKeccak

/-! Symbolic blocks for `verify_keccak`, from the word batching through the unrolled layers. -/

namespace NativeRustcVmArm.KeccakGkr.VerifyKeccak

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.VerifyKeccak

@[expose] public section

/-- The guarded entry, with the frame below SP. -/
def entryS : SState := init [(3792, true)] (.ptr 0 3792)

/-- At the body's SP: the frame, including the outgoing stack argument of `keccak_open`. -/
def bodyS : SState := init [(3792, true)] (.ptr 0 0)
def regsS : SState := init [] .sp

end

set_option Elab.async false

sym_block e0 := exec b0 entryS
sym_block e2 := exec b2 bodyS
sym_block e3 := exec b3 bodyS
sym_block e4 := exec b4 regsS
sym_block e5 := exec b5 regsS
sym_block e6 := exec b6 bodyS
sym_block e7 := exec b7 regsS
sym_block e8 := exec b8 bodyS
sym_block e9 := exec b9 bodyS
sym_block e10 := exec b10 bodyS
sym_block e11 := exec b11 bodyS
sym_block e12 := exec b12 bodyS
sym_block e13 := exec b13 bodyS
sym_block e14 := exec b14 bodyS
sym_block e15 := exec b15 bodyS
sym_block e16 := exec b16 bodyS
sym_block e17 := exec b17 bodyS
sym_block e18 := exec b18 regsS
sym_block e19 := exec b19 bodyS
sym_block e20 := exec b20 regsS
sym_block e21 := exec b21 bodyS
sym_block e22 := exec b22 regsS
sym_block e23 := exec b23 bodyS
sym_block e24 := exec b24 regsS
sym_block e25 := exec b25 bodyS
sym_block e26 := exec b26 regsS
sym_block e27 := exec b27 bodyS
sym_block e28 := exec b28 regsS
sym_block e29 := exec b29 bodyS
sym_block e30 := exec b30 regsS
sym_block e31 := exec b31 bodyS
sym_block e32 := exec b32 regsS
sym_block e33 := exec b33 bodyS
sym_block e34 := exec b34 regsS
sym_block e35 := exec b35 bodyS
sym_block e36 := exec b36 regsS
sym_block e37 := exec b37 bodyS
sym_block e38 := exec b38 regsS
sym_block e39 := exec b39 bodyS
sym_block e40 := exec b40 regsS
sym_block e41 := exec b41 bodyS
sym_block e42 := exec b42 regsS
sym_block e44 := exec b44 regsS
sym_block e45 := exec b45 bodyS

end NativeRustcVmArm.KeccakGkr.VerifyKeccak

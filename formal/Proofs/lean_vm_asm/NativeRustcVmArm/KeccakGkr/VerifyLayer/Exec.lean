module

public import Bridge.NativeRustcVmArm.Code.Vm.Names
public import Elf.Arm.Sym
public import Bridge.NativeRustcVmArm.Code.Vm.VerifyLayer
public meta import Bridge.NativeRustcVmArm.Code.Vm.VerifyLayer

/-! Symbolic certificates for the pinned cubic Keccak layer. -/
namespace NativeRustcVmArm.KeccakGkr.VerifyLayer

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.VerifyLayer

@[expose] public section

abbrev frameBytes : Nat := 3904
abbrev localBytes : Nat := 3808

def entryS : SState := init [(frameBytes, true)] (.ptr 0 frameBytes)
def frS : SState := init [(frameBytes, true)] (.ptr 0 0)
def claim19S : SState := init [(frameBytes, true), (1144, false)] (.ptr 0 0) [(.X19, .ptr 1 0)]
def claim22S : SState := init [(frameBytes, true), (1144, false)] (.ptr 0 0) [(.X22, .ptr 1 0)]
def claimS : SState :=
  init [(frameBytes, true), (1144, false)] (.ptr 0 0) [] [] [] [(.load 0 88 8, (1, 0))]
def valueS : SState := init [(frameBytes, true), (24, false)] (.ptr 0 0) [(.X10, .ptr 1 0)]

/-- The mask loop reads two 8-byte masks and two contiguous 24-byte values. -/
def pairsS : SState := init [(16, false), (48, false)] .sp [(.X17, .ptr 0 8), (.X16, .ptr 1 24)]
def oddS : SState := init [(8, false), (24, false)] .sp [(.X14, .ptr 0 0), (.X13, .ptr 1 16)]
def bitsS : SState := init [(48, false)] .sp [(.X16, .ptr 0 24)]
def rcL : Label := NativeRustcVmArm.Vm.Symbols.rodata5Label

def rc1S : SState :=
  init [(frameBytes, true), (192, false)] (.ptr 0 0) [] [(rcL, 1)]
    [(.bin .sub .W64 (.lit 11) (.load 0 64 8), 12)]
def rc2S : SState :=
  init [(frameBytes, true), (192, false)] (.ptr 0 0) [(.X19, .ptr 1 0)] []
    [(.bin .sub .W64 (.lit 23) (.reg .X22), 24)]

def yInvS : SState := frS

def storeS : SState := init [(frameBytes, true), (24, false)] (.ptr 0 0) [(.X23, .ptr 1 0)]

/-- The weight loop has already computed the current and shifted lane addresses. -/
def laneS : SState :=
  init [(24, false), (24, false)] .sp [(.X10, .ptr 0 0), (.X9, .ptr 1 0)]

end

set_option Elab.async false

sym_block e0 := exec b0 entryS
sym_block e1 := exec b1 frS
sym_block e2 := exec b2 frS
sym_block e3 := exec b3 claim19S
sym_block e4 := exec b4 frS
sym_block e5 := exec b5 frS
sym_block e6 := exec b6 frS
sym_block e7 := exec b7 frS
sym_block e8 := exec b8 frS
sym_block e9 := exec b9 frS
sym_block e10 := exec b10 frS
sym_block e11 := exec b11 pairsS
sym_block e12 := exec b12 frS
sym_block e13 := exec b13 frS
sym_block e14 := exec b14 oddS
sym_block e15 := exec b15 frS
sym_block e16 := exec b16 frS
sym_block e17 := exec b17 claim22S
sym_block e18 := exec b18 frS
sym_block e19 := exec b19 rc1S
sym_block e20 := exec b20 bitsS
sym_block e21 := exec b21 frS
sym_block e22 := exec b22 rc2S
sym_block e23 := exec b23 bitsS
sym_block e24 := exec b24 frS
sym_block e25 := exec b25 frS
sym_block e26 := exec b26 claimS
sym_block e27 := exec b27 claimS
sym_block e28 := exec b28 valueS
sym_block e29 := exec b29 valueS
sym_block e30 := exec b30 frS
sym_block e31 := exec b31 frS
sym_block e32 := exec b32 yInvS
sym_block e33 := exec b33 frS
sym_block e34 := exec b34 frS
sym_block e35 := exec b35 frS
sym_block e36 := exec b36 frS
sym_block e37 := exec b37 frS
sym_block e38 := exec b38 frS
sym_block e39 := exec b39 frS
sym_block e40 := exec b40 frS
sym_block e41 := exec b41 frS
sym_block e42 := exec b42 frS
sym_block e43 := exec b43 frS
sym_block e44 := exec b44 frS
sym_block e45 := exec b45 frS
sym_block e46 := exec b46 frS
sym_block e47 := exec b47 frS
sym_block e48 := exec b48 frS
sym_block e49 := exec b49 frS
sym_block e50 := exec b50 frS
sym_block e51 := exec b51 frS
sym_block e52 := exec b52 frS
sym_block e53 := exec b53 frS
sym_block e54 := exec b54 frS
sym_block e55 := exec b55 frS
sym_block e56 := exec b56 frS
sym_block e57 := exec b57 frS
sym_block e58 := exec b58 frS
sym_block e59 := exec b59 frS
sym_block e60 := exec b60 frS
sym_block e61 := exec b61 frS
sym_block e62a := exec (b62.take 19) frS
sym_block e62b := exec (b62.drop 19) laneS
sym_block e63 := exec b63 frS
sym_block e64 := exec b64 frS
sym_block e65 := exec b65 frS
sym_block e66 := exec b66 storeS
sym_block e67 := exec b67 frS
sym_block e68 := exec b68 frS
sym_block e69 := exec b69 frS
sym_block e70 := exec b70 frS
sym_block e71 := exec b71 claimS
sym_block e72 := exec b72 claim19S
sym_block e73 := exec b73 frS
sym_block e74 := exec b74 frS
sym_block e75 := exec b75 frS
sym_block e76 := exec b76 frS

end NativeRustcVmArm.KeccakGkr.VerifyLayer

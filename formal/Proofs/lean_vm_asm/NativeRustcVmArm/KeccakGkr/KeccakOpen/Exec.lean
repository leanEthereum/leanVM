module

public import Elf.Arm.Sym
public import Bridge.NativeRustcVmArm.Code.Vm.KeccakOpen
public meta import Bridge.NativeRustcVmArm.Code.Vm.KeccakOpen

/-! Symbolic blocks for the entry and final check of `keccak_open`. -/

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.KeccakOpen

@[expose] public section

def entryS : SState := init [(456, true)] (.ptr 0 448)
def bodyS : SState := init [(448, true)] (.ptr 0 0)
def regsS : SState := init [] .sp

def limbS (r : XReg) : SState := init [(448, true), (24, false)] (.ptr 0 0) [(r, .ptr 1 0)]

def loadClaimPair := b1.take 2
def loadCommittedPair := (b1.drop 2).take 1
def loadClaimLast := (b1.drop 3).take 4
def loadCommittedLast := b1.drop 7

def outS : SState := init [(448, true), (8, false)] (.ptr 0 0) [(.X23, .ptr 1 0)]

def claimS (o : Nat) : SState :=
  init [(448, true), (1144, false)] (.ptr 0 0) [] [] [] [(.load 0 o 8, (1, 0))]

end

set_option Elab.async false

sym_block e0 := exec b0 entryS
sym_block e1c := exec loadClaimPair (limbS .X21)
sym_block e1m := exec loadCommittedPair (limbS .X25)
sym_block e1c' := exec loadClaimLast (limbS .X21)
sym_block e1m' := exec loadCommittedLast (limbS .X25)
sym_block e2 := exec b2 bodyS
sym_block e3 := exec b3 outS
sym_block e4 := exec b4 bodyS
sym_block e5 := exec b5 bodyS
sym_block e6 := exec b6 regsS
sym_block e7 := exec b7 regsS
sym_block e8 := exec b8 (claimS 136)
sym_block e9 := exec b9 (claimS 144)
sym_block e10 := exec b10 bodyS
sym_block e11 := exec b11 regsS
sym_block e12 := exec b12 bodyS
sym_block e13 := exec b13 regsS
sym_block e14 := exec b14 bodyS
sym_block e15 := exec b15 regsS
sym_block e16 := exec b16 bodyS
sym_block e35 := exec b35 regsS
sym_block e36 := exec b36 bodyS
sym_block e37 := exec b37 (claimS 136)
sym_block e38 := exec b38 bodyS
sym_block e39 := exec b39 bodyS
sym_block e40 := exec b40 bodyS
sym_block e41 := exec b41 bodyS
sym_block e42 := exec b42 bodyS
sym_block e43 := exec b43 bodyS
sym_block e44 := exec b44 bodyS
sym_block e45 := exec b45 bodyS
sym_block e46 := exec b46 bodyS

end NativeRustcVmArm.KeccakGkr.KeccakOpen

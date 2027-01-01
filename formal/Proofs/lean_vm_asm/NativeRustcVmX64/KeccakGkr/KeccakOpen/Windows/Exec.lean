module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Defs
public import Bridge.NativeRustcVmX64.Code.Vm.KeccakOpen
public import Bridge.NativeRustcVmX64.Code.Vm.EWMul.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Kmul.Names
public meta import NativeRustcVmX64.Transcript.Frame
public meta import Bridge.NativeRustcVmX64.Code.Vm.KeccakOpen

/-! Symbolic blocks of the cubic Keccak opening's input-window loops. -/

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.KeccakOpen
open NativeRustcVmX64.Transcript

@[expose] public section

abbrev spReg : Reg64 × Sym := (.rsp, .ptr 0 8)
def frameS : SState := init [456] [spReg]
def tableLabel : String := ".Lanon.a75d6d9e6a8990b4224ef13f18552af8.3"
def table19 : SState := init [456, 64] [spReg] [] [] [(.bin .add .W64 (.reg .r15) (.label tableLabel), 1, 0)]
def table21 : SState := init [456, 64] [spReg] [] [] [(.bin .add .W64 (.label tableLabel) (.reg .r15), 1, 0)]
def table27 : SState := init [456, 64] [spReg] [] [] [(.load 0 224 8, 1, 0)]
def table28 : SState := init [456, 64] [spReg, (.rdx, .ptr 1 0)]
def cellS : SState := init [456, 24] [spReg, (.r14, .ptr 1 0)]

abbrev mid (o : Nat) (S : SState) : Prop := MidOk F o slots S = true
abbrev frameWrites (S : SState) : Prop := ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ F
abbrev writesOnly (S : SState) (os : List Nat) : Prop :=
  ∀ w ∈ S.mem, w.r = 0 ∧ w.n = 8 ∧ w.off ∈ os
abbrev winWord (S : SState) (r o : Nat) (x : Sym) : Prop :=
  ∀ i < 8, findWrite r (o + i) S.mem = some (x, i)

abbrev MulSpec [Host] := Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost
abbrev KmulSpec [Host] := Spec (Labels.label NativeRustcVmX64.Vm.Kmul.entryLabel) KmulPre KmulPost

end

set_option Elab.async false

sym_block e17 := exec b17 frameS
sym_block e18 := exec b18 frameS
sym_block e19 := exec b19 table19
sym_block e20 := exec b20 frameS
sym_block e21 := exec b21 table21
sym_block e22 := exec b22 frameS
sym_block e23 := exec b23 cellS
sym_block e24 := exec b24 frameS
sym_block e25 := exec b25 frameS
sym_block e26 := exec b26 cellS
sym_block e27 := exec b27 table27
sym_block e28 := exec b28 table28
sym_block e29 := exec b29 frameS
sym_block e30 := exec b30 table28
sym_block e31 := exec b31 frameS
sym_block e32 := exec b32 cellS
sym_block e33 := exec b33 frameS
sym_block e34 := exec b34 frameS
sym_block e35 := exec b35 cellS
sym_block e36 := exec b36 frameS

end NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows

module

public import NativeRustcVmX64.Bus.AccumulateSide.Vals
public import Bridge.NativeRustcVmX64.Code.Vm.EWMul.Names
public import Bridge.NativeRustcVmX64.Code.Vm.EqEvalFnOfProgramEvaluate.Names

namespace NativeRustcVmX64.Bus.AccumulateSide

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.AccumulateSide

@[expose] public section

abbrev eqLabel := NativeRustcVmX64.Vm.EqEvalFnOfProgramEvaluate.entryLabel
abbrev mulLabel := NativeRustcVmX64.Vm.EWMul.entryLabel

abbrev bits (r o : Nat) := Sym.load r o 8
abbrev num (n : Nat) := Sym.lit n
abbrev plus (a b : Sym) := Sym.bin .add .W64 a b
abbrev times (a b : Sym) := Sym.bin .mul .W64 a b
abbrev shl (a : Sym) := Sym.bin .shl .W64 a (.lit 4)
abbrev bxor (a b : Sym) := Sym.bin .xor .W64 a b
abbrev ult (a b : Sym) := SBool.cmp .ult .W64 a b
abbrev eqw (a b : Sym) := SBool.cmp .eq .W64 a b
abbrev zeroQ (a : Sym) := eqw (.bin .and .W64 a a) (.lit 0)

abbrev fwRaw := bits 2 8
abbrev fwOk := (ult fwRaw (.lit 4)).not
abbrev fwS := Sym.ite fwOk (.lit 0) fwRaw
abbrev baseS := Sym.ite fwOk (.lit 8) (plus (bits 1 8) (.lit 16))
abbrev minS := Sym.ite (ult (bits 1 24) fwS).not fwS (bits 1 24)

abbrev satS (z : Sym) := Sym.ite (ult (bits 1 64) (bits 2 0)) z
  (.bin .sub .W64 (bits 1 64) (bits 2 0))
abbrev shrS (z : Sym) := Sym.ite (ult (bits 2 0) (.lit 64)).not z
  (.bin .shr .W64 (bits 2 8) (bits 2 0))
abbrev sufS (e : Sym) := Sym.ite (ult (bits 1 64) (bits 2 0)) e
  (plus (Rg .r11) (times (plus (bits 2 0) (times (bits 2 0) (.lit 2))) (.lit 8)))

abbrev cKnown := (eqw (Lw 8) (plus (.lit 16) (Rg .r13))).not
abbrev cOnes := (eqw (plus (.lit 16) (Rg .r15)) (Rg .r14)).not

abbrev KPart := knownFixed ++ knownCursor ++ knownSpill
abbrev KLocals := [(Rg .r12, 26), (Rg .rbx, 27), (Rg .rbp, 28)]
abbrev KAfterMul := KPart
abbrev OFollow := onesFixed ++ onesSum ++ [(Rg .r15, 25)]

end
end NativeRustcVmX64.Bus.AccumulateSide

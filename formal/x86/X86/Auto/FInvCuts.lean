module

public import X86.Auto.Cuts
public import X86.Code.F.Inv_26c87f07
public meta import X86.Code.F.Inv_26c87f07
public meta import X86.Sym
public meta import X86.Auto.Cuts

/-!
# `gf2_64x2::F128::inv` (`Inv_26c87f07`): the skeleton

Named values: `c0` (18), `c1` (19), the norm (20, `mul`'s low half), its inverse (21, `F64::inv`'s result). The
frame: two pushes, 88 bytes, `mul`'s return address and `F64::inv`'s 72-byte red zone with its return address (184
bytes below the return address, the contract's window). No loop head is a cut: both loops turn twice and unroll.
-/

namespace X86.Auto.FInv

open X86 X86.Sym X86.Cfg X86.Code.F.Inv_26c87f07

@[expose] public section

def named : List (Nat × Sym) := [(18, .var 5), (19, .var 4)]

def cE : Cut2H := { toCut2 := Cut2.entry 184 [] [] [] (retOf code jumps (heads code jumps)
  { toCut2 := Cut2.entry 184 [] [] [] }) }

/-- Back from `mul` (the norm), back from `F64::inv` (its inverse). -/
def sk : Skel where
  code := code
  jumps := jumps
  fsz := 184
  entry := cE
  named := named
  cuts := [.call 0 [(.rax, 20)], .call 1 [(.rax, 21)]]

auto_cuts [cN, cI] := sk

end

end X86.Auto.FInv

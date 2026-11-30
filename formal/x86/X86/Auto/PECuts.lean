module

public import X86.Auto.CarveOff
public import X86.Code.F.Multilinear_poly_eval_b6010970
public import X86.Code.Loc.Multilinear_poly_eval_b6010970
public meta import X86.Code.F.Multilinear_poly_eval_b6010970
public meta import X86.Code.Loc.Multilinear_poly_eval_b6010970
public meta import X86.Sym
public meta import X86.Auto.CarveOff

/-!
# `multilinear::poly_eval` (`Multilinear_poly_eval_b6010970`): the skeleton

Named values: the coefficients' base (18) and count `n` (19), the point's halves (20 low, 21 high), the
coefficients' bytes `16 n` (22), the coefficients still to read `j` (23, born at the loop's head as `n`), coefficient
`j - 1`'s address (24), `mul`'s result (25 low, 26 high). Heap range: the coefficients. The frame: the seven pushes
and `mul`'s return address (64 bytes below the return address).
-/

namespace X86.Auto.PE

open X86 X86.Sym X86.Cfg X86.Code.F.Multilinear_poly_eval_b6010970

@[expose] public section

def named : List (Nat × Sym) := [(18, .var 5), (19, .var 4), (20, .var 3), (21, .var 2),
  (22, .bin .mul .W64 (.var 4) (.lit 16))]

/-- The coefficients. -/
def coefH : Sym × Sym := (.var 18, .var 22)

/-- `16 j`, where the loop keeps `j`. -/
def jX : Sym := .bin .mul .W64 (.var 23) (.lit 16)

/-- Coefficient `j - 1`, `base + 16 j - 16`. -/
def elemX : Sym := .bin .sub .W64 (.bin .add .W64 (.var 18) jX) (.lit 16)

def cE : Cut2H := { toCut2 := Cut2.entry 64 [] [] [] }

/-- The loop's head (`multilinear.rs:78`, Horner's step), coefficient `j - 1` carved, back from `mul`. -/
def sk : Skel where
  code := code
  jumps := jumps
  fsz := 64
  entry := cE
  named := named
  cuts := [.head (headAt code jumps locFiles locs "primitives/src/multilinear.rs" 78) (some [coefH])
      [(23, .var 4)] [] [jX],
    .carve 1 24 elemX 16 0, .call 2 [(.rax, 25), (.rdx, 26)]]

auto_cutsO [cH, cS, cC] := sk

end

end X86.Auto.PE

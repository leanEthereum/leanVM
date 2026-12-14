/-
  LeanVM.Guest.B1.Sig.SpNameToExpr

  `LName` and `SphName` as numbers and as expressions, for the links.
-/

module

public import LeanVM.Guest.B1.Sig.SphNames
public import LeanVM.Guest.Ref.Link
public meta import LeanVM.Guest.B1.Sig.SphNames
public meta import Lean.ToExpr

/-!
# leanSPHINCS's names as numbers and expressions

The links of `sp_layer` and `verify_lean_sphincs` (`SpLayerLinks`, `SphincsLinks`) keep the names
their maps' owners own as a bit set of the names' numbers (`Coded`), and write their maps and
reference commands over `LName` and `SphName` as literals at elaboration (`Lean.ToExpr`).

`sp_layer`'s names are numbered in the order their owners occur in its body, so that its owners'
numbers ascend (`LeanVM.Guest.Ref.ascending`): the digits, the chains' starts, the digits' range
checks, then per digit `i`, chain `i`'s slot cells in arm `0`, then the encoding's cell and the
product every arm writes, then the other arms' slot cells. A chain's start is `start (2 i)`,
`start (2 i + 1)`: the numbers of `cv i v 0` and `cv i v 1` are unused.
`verify_lean_sphincs`'s are distinct numbers, family by family.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Guest.Ref

@[expose] public section

/-- Where digit `i`'s names start in `sp_layer`'s numbering. -/
def lDigitBase (i : ℕ) : ℕ := 1000 + 1024 * i

instance : Coded LName where
  code
    | .c0 => 0
    | .t => 1
    | .kp => 2
    | .m j => 3 + j
    | .bb => 5
    | .lo => 6
    | .lw => 7
    | .ctr j => 8 + j
    | .rcc j k => 20 + 10 * j + k
    | .cbyte j => 25 + 10 * j
    | .enc j => 100 + j
    | .st k => 110 + k
    | .dig i => 200 + i
    | .start k => 300 + k
    | .rc i k => 400 + 3 * i + k
    | .cv i v u => lDigitBase i + 64 * v + u
    | .vals j => lDigitBase (j / 2) + 30 + j % 2
    | .encd i => lDigitBase i + 32
    | .prod i => lDigitBase i + 33
    | .state j => 100000 + j
    | .leaf j => 200000 + j
    | .tmp k => 300000 + k

end

public meta section

deriving instance Lean.ToExpr for LName
deriving instance Lean.ToExpr for SphName

end
end LeanVM.Guest.B1.Sig

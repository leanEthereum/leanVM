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
numbers ascend (`LeanVM.Guest.Ref.ascending`): the encoding, the key's stream, the digits, the
chains' starts, the digits' range checks and products, then per digit `i`, the values chain `i`
reaches in arm `0`, then the encoding's word every arm writes, then the other arms' values.
`verify_lean_sphincs`'s are distinct numbers, family by family.

The cuts of `sp_layer`'s link and the names `verify_lean_sphincs`'s starts from are here too: the links read them both
as a proof's data and at elaboration.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Core LeanVM.Guest.Ref

@[expose] public section

/-- Where digit `i`'s names start in `sp_layer`'s numbering. -/
def lDigitBase (i : ℕ) : ℕ := 1000 + 256 * i

instance : Coded LName where
  code
    | .c0 => 0
    | .t => 1
    | .m => 2
    | .ctr => 3
    | .enc => 4
    | .st k => 10 + k
    | .dig i => 60 + i
    | .start i => 100 + i
    | .rc i k => 200 + 4 * i + k
    | .prod i => 203 + 4 * i
    | .cv i v u => lDigitBase i + 16 * v + u
    | .encd i => lDigitBase i + 15
    | .state j => 20000 + j
    | .leaf => 30000

instance : Coded SphName where
  code
    | .bb => 0
    | .signer => 1
    | .h k => 10 + k
    | .rnd j => 30 + j
    | .junk j => 40 + j
    | .ctr l => 50 + l
    | .spare r => 60 + r
    | .rcj i k => 70 + 3 * i + k
    | .d j => 90 + j
    | .hx j => 100 + j
    | .win j => 120 + j
    | .rcw j k => 130 + 3 * j + k
    | .fw i => 160 + i
    | .rcf i k => 200 + 3 * i + k
    | .roots k => 400 + k
    | .fsec ch => 1000 + 100 * ch
    | .fsib ch k => 1000 + 100 * ch + 2 + k
    | .fq ch k => 1000 + 100 * ch + 22 + k
    | .fcur ch k => 1000 + 100 * ch + 30 + k
    | .acc q s => if s < 34 then 1000 + 100 * (s / 2) + 60 + 2 * (s % 2) + q else 4000 + 2 * (s - 34) + q
    | .rst j => 3100 + j
    | .signed l => 3200 + l
    | .leaf l => 3300 + l
    | .sib l k => 3400 + 100 * l + k
    | .cur l k => 3700 + 100 * l + k
    | .q k => 4100 + k
    | .tmp k => 5000 + k

/-- The body's pieces: the encoding, the hints and the digits' range checks with the first four digits;
four digits a piece, the constant the compiler leaves unread before digit `32` with the four after it;
the rest, the encoding's word and the key's blocks. -/
def slCuts : List ℕ := 141 :: List.replicate 7 4 ++ [5, 4]

/-- The commands' pieces, cut as the body. -/
def slRefCuts : List ℕ := 85 :: List.replicate 7 4 ++ [4, 4]

/-- The names `verify_lean_sphincs`'s check starts from (`SphincsLinks.sphPre`): the claim's
pointer, the window table, the index's parts, the top windows' `q` cells and each FORS tree's `fq`
cells, which the arms' address cells read before any command names them. -/
def spPreNames : List SphName :=
  [.signer, .bb] ++ (List.range 14).map .hx ++ (List.range 21).map .q ++
    ((List.range 17).flatMap fun ch => (List.range 6).map (.fq ch))

end

public meta section

deriving instance Lean.ToExpr for LName
deriving instance Lean.ToExpr for SphName

end
end LeanVM.Guest.B1.Sig

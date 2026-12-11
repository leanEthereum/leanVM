/-
  LeanVM.Guest.B1.Sig.SpNameToExpr

  `LName` and `SphName` as numbers and as expressions, for the links.
-/

module

public import LeanVM.Guest.B1.Sig.Names
public import LeanVM.Guest.Ref.Link
public meta import LeanVM.Guest.B1.Sig.Names
public meta import Lean.ToExpr

/-!
# leanSPHINCS's names as numbers and expressions

The links of `sp_layer` and `verify_lean_sphincs` (`SpLayerLinks`, `SphincsLinks`) keep the names
their maps' owners own as a bit set of the names' numbers (`Coded`), and write their maps and
reference commands over `LName` and `SphName` as literals at elaboration (`Lean.ToExpr`).

`sp_layer`'s names are numbered in the order their owners occur in its body, so that its owners'
numbers ascend (`LeanVM.Guest.Ref.ascending`): per digit `i`, chain `i`'s slot cells in arm `0`,
then the encoding's cell and the product every arm writes, then the other arms' slot cells.
`verify_lean_sphincs`'s are distinct numbers, family by family.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Guest.Ref

@[expose] public section

/-- Where digit `i`'s names start in `sp_layer`'s numbering. -/
def lDigitBase (i : ℕ) : ℕ := 213 + 512 * i

instance : Coded LName where
  code
    | .c0 => 0
    | .ep1 => 1
    | .key => 2
    | .m j => 3 + j
    | .bb => 5
    | .ctr j => 6 + j
    | .rcc j k => 10 + 4 * j + k
    | .cbyte j => 13 + 4 * j
    | .enc j => 26 + j
    | .st k => 27 + k
    | .lane => 68
    | .dig i => 69 + i
    | .rc i k => 105 + 3 * i + k
    | .cv i v u => lDigitBase i + 32 * v + u
    | .encd i => lDigitBase i + 30
    | .prod i => lDigitBase i + 31
    | .state j => 18645 + j
    | .leaf j => 18901 + j
    | .tenc => 18903
    | .tc => 18904
    | .tpk => 18905
    | .counter => 18906
    | .cs j => 18907 + j
    | .xs j => 18909 + j
    | .tmp k => 19165 + k

instance : Coded SphName where
  code
    | .signer => 0
    | .bb => 1
    | .sk j => 2 + j
    | .c i => 4 + i
    | .hx j => 12 + j
    | .win j => 17 + j
    | .rcw j k => 22 + 3 * j + k
    | .rand j => 37 + j
    | .rcr j k => 40 + 3 * j + k
    | .rbyte j => 46 + j
    | .d1 => 48
    | .d j => 49 + j
    | .g j => 51 + j
    | .tree0 => 54
    | .top => 55
    | .key l => 56 + l
    | .tf => 59
    | .tr => 60
    | .t l => 61 + l
    | .ep l => 64 + l
    | .fw i => 67 + i
    | .rcf i k => 99 + 3 * i + k
    | .roots k => 195 + k
    | .re j => 215 + j
    | .fsec ch j => 217 + 2 * ch + j
    | .fsib ch k => 249 + 20 * ch + k
    | .fq ch k => 569 + 8 * ch + k
    | .fcur ch k => 697 + 24 * ch + k
    | .acc q s => 1081 + 40 * q + s
    | .fk j => 1161 + j
    | .fx j => 1193 + j
    | .signed l j => 1225 + 2 * l + j
    | .sib l k => 1231 + 40 * l + k
    | .cur l k => 1351 + 40 * l + k
    | .leaf l j => 1471 + 2 * l + j
    | .qt k => 1477 + k
    | .pa z => 1493 + z
    | .junk => 1496
    | .kn j => 1497 + j
    | .tmp k => 1501 + k

/-- The names `verify_lean_sphincs`'s check starts from (`SphincsLinks.sphPre`): the claim's
pointer, the window table, the index's pieces, the top windows' parts, each FORS tree's `fq` cells,
the top layer's `qt` cells. -/
def spPreNames : List SphName :=
  [.signer, .bb] ++ (List.range 5).map .hx ++ (List.range 3).map .g ++
    ((List.range 16).flatMap fun ch => (List.range 6).map (.fq ch)) ++ (List.range 14).map .qt

end

public meta section

deriving instance Lean.ToExpr for LName
deriving instance Lean.ToExpr for SphName

end
end LeanVM.Guest.B1.Sig

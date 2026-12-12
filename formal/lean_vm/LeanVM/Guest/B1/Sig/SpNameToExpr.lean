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
def lDigitBase (i : ℕ) : ℕ := 285 + 512 * i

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
    | .start k => 105 + k
    | .rc i k => 177 + 3 * i + k
    | .cv i v u => lDigitBase i + 32 * v + u
    | .encd i => lDigitBase i + 30
    | .prod i => lDigitBase i + 31
    | .state j => 18717 + j
    | .leaf j => 18973 + j
    | .tenc => 18975
    | .tc => 18976
    | .tpk => 18977
    | .counter => 18978
    | .cs j => 18979 + j
    | .xs j => 18981 + j
    | .tmp k => 19237 + k

instance : Coded SphName where
  code
    | .signer => 0
    | .bb => 1
    | .c i => 4 + i
    | .hx j => 22 + j
    | .win j => 27 + j
    | .rcw j k => 32 + 3 * j + k
    | .rand j => 47 + j
    | .rcr j k => 50 + 3 * j + k
    | .rbyte j => 56 + j
    | .d1 => 58
    | .d j => 59 + j
    | .g j => 61 + j
    | .tree0 => 64
    | .top => 65
    | .key l => 66 + l
    | .tf => 69
    | .tr => 70
    | .t l => 71 + l
    | .ep l => 74 + l
    | .fw i => 77 + i
    | .rcf i k => 109 + 3 * i + k
    | .roots k => 205 + k
    | .re j => 225 + j
    | .fsec ch j => 227 + 2 * ch + j
    | .fsib ch k => 259 + 20 * ch + k
    | .fq ch k => 579 + 8 * ch + k
    | .fcur ch k => 707 + 24 * ch + k
    | .acc q s => 1091 + 40 * q + s
    | .fk j => 1171 + j
    | .fx j => 1203 + j
    | .signed l j => 1235 + 2 * l + j
    | .sib l k => 1241 + 40 * l + k
    | .cur l k => 1361 + 40 * l + k
    | .leaf l j => 1481 + 2 * l + j
    | .qt k => 1487 + k
    | .pa z => 1503 + z
    | .junk => 1506
    | .kn j => 1507 + j
    | .tmp k => 1511 + k

/-- The names `verify_lean_sphincs`'s check starts from (`SphincsLinks.sphPre`): the claim's
pointer, the window table, the index's pieces, the top windows' parts, each FORS tree's `fq` cells,
the top layer's `qt` cells, the claim's hinted `c[12]`. -/
def spPreNames : List SphName :=
  [.signer, .bb] ++ (List.range 5).map .hx ++ (List.range 3).map .g ++
    ((List.range 16).flatMap fun ch => (List.range 6).map (.fq ch)) ++ (List.range 14).map .qt ++ [.c 12]

end

public meta section

deriving instance Lean.ToExpr for LName
deriving instance Lean.ToExpr for SphName

end
end LeanVM.Guest.B1.Sig

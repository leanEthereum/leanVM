/-
  LeanVM.Guest.CoreMode.Fn.merge_lean_pcs_statements.Fam

  `merge_lean_pcs_statements`' own residual family (`CoreMode/FnReg.lean`): the second statement's
  lanes, `5 a` cells past `hl`, inside those its loop writes.
-/

module

import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«merge_lean_pcs_statements»
public import LeanVM.Guest.CoreMode.Defs
public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings

namespace LeanVM.Guest.CoreMode.Own.merge_lean_pcs_statements

open LeanVM.Guest LeanVM.Core

@[expose] public section

/-- `m[0] · g`, the word `g^a` of the first statement's `a` claims. -/
def countA : CCell := ⟨[(val% «merge_lean_pcs_statements» "m[0]", 1)], 1⟩

/-- `m[1] · g`, the word `g^b` of the second statement's `b` claims. -/
def countB : CCell := ⟨[(val% «merge_lean_pcs_statements» "m[1]", 1)], 1⟩

/-- `m[0] · m[1] · g²`, the word `g^(a + b)` of the claims of both. -/
def countAB : CCell :=
  ⟨[(val% «merge_lean_pcs_statements» "m[0]", 1), (val% «merge_lean_pcs_statements» "m[1]", 1)], 2⟩

/-- **The first statement's claims are fewer than both's**: `a < a + b`. -/
def countLt : CRes := .lt (.mono countA) (.mono countAB)

/-- **The second statement's lanes of strand `d` inside the loop's**: the run
`hl · m[0]^5 · g^(5 + d) · g^(5 j)`, `j < b`, which the second `lean_pcs_statement` reads, inside the
run `hl · g^d · g^(5 j)`, `j < a + b`, which the loop over the claims writes. -/
def laneSub (d : ℕ) : CRes :=
  .subR ⟨⟨[(val% «merge_lean_pcs_statements» "m[0]", 5), (val% «merge_lean_pcs_statements» "hl", 1)], 5 + d⟩,
      5, .num 0, .mono countB⟩
    ⟨⟨[(val% «merge_lean_pcs_statements» "hl", 1)], d⟩, 5, .num 0, .mono countAB⟩

/-- Its residuals: `countLt` and the five strands' `laneSub`. -/
def mergeRes : List CRes := countLt :: (List.range 5).map laneSub

/-- **One of its residuals** (`mergeRes`), under any branch conditions or none. -/
def mergeFam : CRes → Bool
  | .under _ r => decide (r ∈ mergeRes)
  | r => decide (r ∈ mergeRes)

/-- **Its family** (`mergeFam`). -/
def fams : List (FnId × (Fn → CRes → Bool)) := [(fn_idx% «merge_lean_pcs_statements», fun _ ↦ mergeFam)]

end

end LeanVM.Guest.CoreMode.Own.merge_lean_pcs_statements

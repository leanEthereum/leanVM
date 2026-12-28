/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_statement.Data

  `lean_pcs_statement`'s own routing data (`CoreMode/FnReg.lean`). It calls `lean_pcs_pack` and `lean_pcs_shake`,
  which have semantic contracts, so its obligations are proved by hand.
-/

module

public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Core
public import LeanVM.Guest.CoreMode.Fam.HashSemDefs
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«lean_pcs_statement»

namespace LeanVM.Guest.CoreMode.Own.lean_pcs_statement

open LeanVM.Guest LeanVM.Core

@[expose] public section

/-- **`lean_pcs_pack`'s run**, over its slots `lanes, cells, n_g`: the cells `cells·g^j`, `j` below
`n_g`'s exponent. -/
def packRun : CRun := ⟨⟨[(1, 1)], 0⟩, 1, .num 0, .val 2⟩

/-- **Its obligations are proved by hand** (`CoreMode.semB`): it has no contract and no run exempt.
-/
def semFns : List (FnId × (CRun → Bool) × (CRun → Bool)) :=
  [(fn_idx% «lean_pcs_statement», fun _ ↦ false, fun _ ↦ false)]

/-- **The runs its obligations take as written at entry** (`FnReg.semReqOf`): the five strands of
the lanes at `hl`, the runs of its static contract. -/
def semReqs : List (FnId × List CRun) := [(fn_idx% «lean_pcs_statement», (List.range 5).map stmtStrand)]

/-- **What its obligations take as written by a callee** (`FnReg.semPostOf`): the cells `lean_pcs_pack`
writes, the run of its static contract. -/
def semPosts : List (FnId × List (FnId × List CCell × List CRun × List (CRun × List ℕ))) :=
  [(fn_idx% «lean_pcs_statement», [(fn_idx% «lean_pcs_pack», [], [packRun], [])])]

/-- **Its divisor, nonzero** (`CoreMode.coreNzs`): `ksel = rsel · periods^LEAN_PCS_PERIOD` back-solves the arm `rsel`,
`ksel` range checked first. -/
def nzs : List (FnId × V) := [(fn_idx% «lean_pcs_statement», .n (val% «lean_pcs_statement» "ksel"))]

end

end LeanVM.Guest.CoreMode.Own.lean_pcs_statement

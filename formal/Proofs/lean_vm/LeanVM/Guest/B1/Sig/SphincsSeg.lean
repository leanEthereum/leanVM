/-
  LeanVM.Guest.B1.Sig.SphincsSeg

  Where `verify_lean_sphincs`'s statements lie in `main_loop4`, the values they start from, and the cuts of their link.
-/

module

public import LeanVM.Core.Renumber
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop4

/-!
# `verify_lean_sphincs`'s segment

What the link (`SphincsLinks`) reads both as a proof's data and, at elaboration, to infer the map.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Core

@[expose] public section

/-- Where the check starts: the claim's cells' hint. -/
def sphPP : ℕ := pos% «main_loop4» "s3.i4:verify_lean_sphincs.s0#0"

/-- Where it ends: the counter's step. -/
def sphEndPos : ℕ := pos% «main_loop4» "s5#0"

/-- The claim's pointer, a slot of the claim table. -/
abbrev sphSigner : V := .n (val% «main_loop4» "slot")

/-- The window table `tabs`, `main`'s. -/
abbrev sphBb : V := .n (val% «main_loop4» "tabs")

/-- Each FORS tree's first `fq` value. -/
def sphFq0 : List ℕ :=
  [val% «main_loop4» "fq[0]@1",
    val% «main_loop4» "fq[0]@2",
    val% «main_loop4» "fq[0]@3",
    val% «main_loop4» "fq[0]@4",
    val% «main_loop4» "fq[0]@5",
    val% «main_loop4» "fq[0]@6",
    val% «main_loop4» "fq[0]@7",
    val% «main_loop4» "fq[0]@8",
    val% «main_loop4» "fq[0]@9",
    val% «main_loop4» "fq[0]@10",
    val% «main_loop4» "fq[0]@11",
    val% «main_loop4» "fq[0]@12",
    val% «main_loop4» "fq[0]@13",
    val% «main_loop4» "fq[0]@14",
    val% «main_loop4» "fq[0]@15",
    val% «main_loop4» "fq[0]@16",
    val% «main_loop4» "fq[0]@17"]

/-- The values the check starts from: the pointer, the window table, and the hints a definition
reads before any command names them: the index's pieces, the top windows' parts and each FORS tree's
`fq` cells. -/
def sphPre : List V :=
  [sphSigner, sphBb] ++ (List.range 14).map (fun j => .n (val% «main_loop4» "hx[0]" + j)) ++
    (List.range 21).map (fun k => .n (val% «main_loop4» "q[0]" + k)) ++
    ((List.range 17).flatMap fun ch => (List.range 6).map fun z => .n (sphFq0.getD ch 0 + z))

/-- The statements' pieces: the prologue with the first FORS tree, three trees a piece, the last tree
with the FORS key, the bottom layer, the middle layer, the top layer's call with its first window, its second
window, its third with the digest's cells. -/
def sphCuts : List ℕ := 234 :: List.replicate 5 21 ++ [30, 5, 5, 10, 2]

/-- The commands' pieces, likewise. -/
def sphRefCuts : List ℕ := 62 :: List.replicate 5 6 ++ [5, 2, 2, 2, 1]

end
end LeanVM.Guest.B1.Sig

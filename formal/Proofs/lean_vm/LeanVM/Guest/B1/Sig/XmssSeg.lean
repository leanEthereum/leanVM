/-
  LeanVM.Guest.B1.Sig.XmssSeg

  Where `verify_lean_xmss`'s statements lie in `main_loop3`, the values they start from, and the cuts of their link.
-/

module

public import LeanVM.Core.Renumber
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop3

/-!
# `verify_lean_xmss`'s segment

What the link (`XmssLinks`) reads both as a proof's data and, at elaboration, to infer the map.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Core

@[expose] public section

/-- Where the check starts: the claim's cells' hint. -/
def xPP : ℕ := pos% «main_loop3» "s3.i4:verify_lean_xmss.s0#0"

/-- Where it ends: the counter's step. -/
def xEndPos : ℕ := pos% «main_loop3» "s5#0"

/-- The claim's pointer, a slot of the claim table. -/
abbrev xSigner : V := .n (val% «main_loop3» "slot")

/-- The values the check starts from: the pointer, and the hints a definition reads before any
command names them, the index's (the hashes' words `1` and the digest's cell `7`) and the windows' `q` cells
(the nodes' address words). -/
def xPre : List V :=
  [xSigner] ++ (List.range 4).map (fun w => .n (val% «main_loop3» "his[0]" + w)) ++
    (List.range 48).map (fun k => .n (val% «main_loop3» "q[0]" + k))

/-- The statements' pieces: the claim's prologue and the digest, the groups' range checks, each
digit group's dispatch (the seventeenth with the constant before it, the last with the pins of the
digest and the digit sum), the one-time key's blocks, each window. -/
def xCuts : List ℕ := [131, 57] ++ List.replicate 16 1 ++ [2, 1, 1, 4, 104, 6, 4, 4]

/-- The commands' pieces, likewise. -/
def xRefCuts : List ℕ := [14, 20] ++ List.replicate 16 1 ++ [1, 1, 1, 3, 13, 2, 2, 2]

end
end LeanVM.Guest.B1.Sig

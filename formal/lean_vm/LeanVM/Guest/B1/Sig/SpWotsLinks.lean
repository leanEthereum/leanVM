/-
  LeanVM.Guest.B1.Sig.SpWotsLinks

  `sp_wots`'s link, in pieces: the map, the cuts and each piece's check.
-/

module

public import LeanVM.Guest.B1.Sig.SpWotsRef
public import LeanVM.Guest.Pack.sp_wots.Core
public import LeanVM.Guest.Fast.SpWotsTables
public import LeanVM.Guest.Fast.Numbers
meta import LeanVM.Guest.Ref.Elab
meta import LeanVM.Guest.B1.Sig.SpWotsRef

/-!
# `sp_wots`, linked in pieces

The link check (`LeanVM.Guest.Ref.Link`) of `sp_wots` against `spWotsRef`, too large for one kernel
evaluation, in pieces (`Map.Pieces`): the body cut after the first group's `match` and after each
other group's (`spCuts`), the commands likewise (`spRefCuts`), all against one map, `spMap`. The
map is computed when this module is elaborated (`sp_wots_map%`: the inference `infer` run on the
core function read off its definition, `LeanVM.Guest.Ref.Elab`), unverified: a wrong entry can only
make a piece's check fail. The first piece is what precedes the dispatches (the copies, the powers,
the 22 digit words' hints and range checks, the padding run and the hoisted constant) and the first
`match`; each piece but the first starts from the values every `match` reads known (`spKc`: all set
before the first `match`). A piece's check (`spPiece`, the last one's `spPieceLast`) first reads
the map in order up to where the piece starts (`Map.warm`), which only keeps the kernel's recursion
shallow.

`spPositions` are the values the decoder reads (each group's digit word at `spDg + p`, each arm's
chains' starts at the group's base `spBase` plus `spOff`, as `Guest/Fast/` reads them), which own
the names of the reference function's hints there. `SpWotsLinks0` to `SpWotsLinks2` check the
pieces, one declaration each, and the owners; `SpWotsLinksAll` assembles them.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Guest.Ref
open LeanVM.Guest.Fast

meta section

deriving instance Lean.ToExpr for SpName

/-- `sp_wots_map%`: `infer` of `sp_wots`'s core function and `spWotsRef`, as a literal map. -/
syntax (name := spWotsMapStx) "sp_wots_map%" : term

open Lean Elab Term in
def elabSpWotsMap : TermElab := fun _ _ => do
  return Ref.Elab.mapE (infer (← Ref.Elab.decFn ``Fn.«sp_wots».core) spWotsRef)

end

attribute [local term_elab spWotsMapStx] elabSpWotsMap

@[expose] public section

/-- `sp_wots`'s map, computed at elaboration. -/
noncomputable def spMap : Map SpName := sp_wots_map%

/-- The body's pieces: what precedes the dispatches with the first group's, each other group's,
the rest: the copies (`2`), the powers (`10`), the hints (`22`), the range checks (`2` each), the
padding run (`5`), the hoisted constant and the first `match`. -/
def spCuts : List ℕ := 85 :: List.replicate 21 1

/-- The commands' pieces, as the body's: the powers, the range checks and the first `match`. -/
def spRefCuts : List ℕ := 33 :: List.replicate 21 1

/-- The values every `match` reads known: those set before the first, `n0 ..< n132`. -/
def spKc : ℕ := 2 ^ 132 - 1

/-- The known values after the parameters. -/
noncomputable def spK0 : ℕ := (spMap.uses 0 Fn.«sp_wots».core.params).getD 0

/-- Piece `i` of the body. -/
noncomputable def spP (i : ℕ) : List Stmt := (cutAt spCuts Fn.«sp_wots».core.body).getD i []

/-- Piece `i` of the commands. -/
def spQ (i : ℕ) : List (Cmd SpName) := (cutAt spRefCuts spWotsRef.body).getD i []

/-- Piece `i`'s check, `i < 22`. -/
noncomputable def spPiece (i : ℕ) : Bool :=
  spMap.warm (spBase.getD i 0) && spMap.segOk (if i = 0 then spK0 else spKc) spKc (spP i) (spQ i)

/-- The last piece's check: the codeword's checks and the leaf. -/
noncomputable def spPieceLast : Bool :=
  spMap.warm (spBase.getD 21 0) && spMap.body spKc (spP 22) (spQ 22) spWotsRef.rets

/-- The values the signature's decoder reads and the names they own: group `p`'s digit word, and
in each of its `64` arms `k` each chain's start. -/
def spPositions : List (ℕ × SpName) :=
  (List.range 22).flatMap fun p => (spDg + p, .group p) ::
    (List.range 64).flatMap fun k => (List.range (spN p)).map fun r =>
      (spBase.getD p 0 + spOff p r k, spStartN (3 * p + r) k)

end
end LeanVM.Guest.B1.Sig

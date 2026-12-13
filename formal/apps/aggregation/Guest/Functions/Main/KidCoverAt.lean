/-
  Guest.Functions.Main.KidCoverAt

  A child's statement digest in the uniform placed form: the pure `statement_digest`.
-/

module

public import Guest.Functions.Digest.Statement
public import Guest.Statement.LeanVmGuest
public import Guest.Data.NameStrings
public import Guest.Memory.Placed
import Guest.Memory.Uniform

/-!
# A child's statement digest, placed

* `sd_pure`: `statement_digest` is pure;
* `statementDigest_of_parts`: a statement's digest from its header cells and deferred cells.
-/

namespace LeanVM.Guest.Functions.Main

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Guest.Functions.Digest
open LeanVM.Guest.Functions (CompleteAtD Returns completeAt_of_rel_pureD)
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Node Common
open LeanVM.Guest.Value.Keccak (cellsBytes)

@[expose] public section

variable (fs : FnId → ℕ) (cert : FnId → V → ℕ)

/-! ## The pure digests -/

theorem sd_pure : coreProgram.PureIn [fn_idx% «statement_digest»] := by
  intro g hg fn hf
  rw [List.mem_singleton] at hg
  subst hg
  rw [find_statement_digest, Option.some.injEq] at hf
  subst hf
  decide +kernel

/-- **A statement's digest from its parts**: the header cells' bytes and the 24 deferred cells. -/
theorem statementDigest_of_parts {iv : Digest256} {s : NodeStatement}
    {s0 s1 x0 x1 y0 y1 d0 d1 : E} {defer : List E} (hiv : digestBytes iv = cellsBytes [s0, s1])
    (hx : digestBytes (claimListDigest LeanXmssClaim.bytes s.claims.xmss) =
      cellsBytes [x0, x1])
    (hs : digestBytes (claimListDigest LeanSphincsClaim.bytes s.claims.sphincs) =
      cellsBytes [y0, y1])
    (hda : digestBytes s.claims.daDigest = cellsBytes [d0, d1])
    (hdef : s.deferredClaim.toWords = defer) :
    statementDigest iv s = keccak256 (stmtBytes [s0, s1, x0, x1, y0, y1, d0, d1] defer) := by
  unfold statementDigest statementPreimage stmtBytes
  rw [hiv, hx, hs, hda, hdef,
    show cellsBytes [s0, s1, x0, x1, y0, y1, d0, d1] = cellsBytes [s0, s1] ++ cellsBytes [x0, x1] ++
      cellsBytes [y0, y1] ++ cellsBytes [d0, d1] by simp [cellsBytes]]

end
end LeanVM.Guest.Functions.Main

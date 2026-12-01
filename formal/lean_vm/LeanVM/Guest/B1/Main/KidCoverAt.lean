/-
  LeanVM.Guest.B1.Main.KidCoverAt

  A child's statement digest in the uniform placed form: the pure `statement_digest`.
-/

module

public import LeanVM.Guest.Memory.Uniform
public import LeanVM.Guest.B1.Digest.Statement
public import Statement.LeanVmGuest
public import LeanVM.Guest.Data.NameStrings

open EthLib.Cryptography.Hash.Keccak (Lanes4 keccak256ToLanes)

/-!
# A child's statement digest, placed

* `sd_pure`: `statement_digest` is pure;
* `statementDigest_of_parts`: a statement's digest from its header cells and deferred cells.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1.Digest
open LeanVM.Guest.B1 (CompleteAtD Returns completeAt_of_rel_pureD)
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Node
open LeanVM.Guest.Value.Keccak (cellsBytes)

@[expose] public section

variable (fs : FnId → ℕ) (cert : FnId → V → ℕ)

/-! ## The pure digests -/

set_option maxRecDepth 100000 in
theorem sd_pure : coreProgram.PureIn [fn_idx% «statement_digest»] := by
  intro g hg fn hf
  rw [List.mem_singleton] at hg
  subst hg
  rw [find_statement_digest, Option.some.injEq] at hf
  subst hf
  decide +kernel

/-- **A statement's digest from its parts**: the header cells' bytes and the 24 deferred cells. -/
theorem statementDigest_of_parts {seed : Lanes4} {s : NodeStatement}
    {s0 s1 x0 x1 y0 y1 d0 d1 : E} {defer : List E} (hseed : seed.bytes.toList = cellsBytes [s0, s1])
    (hx : (claimListDigest xmssPublicKeyBytes s.claims.xmss).bytes.toList = cellsBytes [x0, x1])
    (hs : (claimListDigest sphincsPublicKeyBytes s.claims.sphincs).bytes.toList = cellsBytes [y0, y1])
    (hda : s.claims.daDigest.bytes.toList = cellsBytes [d0, d1])
    (hdef : s.deferredClaim.cells = defer) :
    statementDigest seed s = keccak256ToLanes
      ⟨(stmtBytes [s0, s1, x0, x1, y0, y1, d0, d1] defer).toArray⟩ := by
  unfold statementDigest statementPreimage stmtBytes
  rw [hseed, hx, hs, hda, hdef,
    show cellsBytes [s0, s1, x0, x1, y0, y1, d0, d1] = cellsBytes [s0, s1] ++ cellsBytes [x0, x1] ++
      cellsBytes [y0, y1] ++ cellsBytes [d0, d1] by simp [cellsBytes]]

end
end LeanVM.Guest.B1.Main

/-
  LeanVM.Facts.NodeRelation

  `NodeRelation`'s conditions, each by name, and `PcsStatementsHeld`'s parts.
-/

module

public import Security.GuestSoundness

/-!
# `NodeRelation`'s conditions

`NodeRelation` (`Security/GuestSoundness.lean`) is a conjunction of five conditions. The proofs
read each through its lemma here, and build the relation with `NodeRelation.intro`, so no proof
depends on a condition's position. Likewise `PcsStatementsHeld`'s parts: a raw statement is its
claims' (`raw_statement`), of `1` to `LeanPcs.maxClaimsPerStatement` claims (`raw_length`), each
opening accepted (`raw_verify`), and the declared statements are a sub-multiset of those held
(`isSubMultiset`).
-/

namespace LeanVM.Node

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

public section

variable {bytecode : List K} {iv : Digest256} {statement : NodeStatement} {witness : NodeWitness}

theorem NodeRelation.intro (hSignatures : SignatureClaimsHeld statement witness)
    (hPcs : PcsStatementsHeld statement witness) (hDa : DaDigestHeld statement witness)
    (hChildren : ChildrenProven bytecode iv witness)
    (hBatched : DeferredClaimBatched bytecode iv statement witness) :
    NodeRelation bytecode iv statement witness :=
  ⟨hSignatures, hPcs, hDa, hChildren, hBatched⟩

theorem NodeRelation.signatureClaimsHeld (h : NodeRelation bytecode iv statement witness) :
    SignatureClaimsHeld statement witness :=
  h.1

theorem NodeRelation.pcsStatementsHeld (h : NodeRelation bytecode iv statement witness) :
    PcsStatementsHeld statement witness :=
  h.2.1

theorem NodeRelation.daDigestHeld (h : NodeRelation bytecode iv statement witness) :
    DaDigestHeld statement witness :=
  h.2.2.1

theorem NodeRelation.childrenProven (h : NodeRelation bytecode iv statement witness) :
    ChildrenProven bytecode iv witness :=
  h.2.2.2.1

theorem NodeRelation.deferredClaimBatched (h : NodeRelation bytecode iv statement witness) :
    DeferredClaimBatched bytecode iv statement witness :=
  h.2.2.2.2

/-! ## The leanPCS statements held -/

/-- A list of claims with a statement has `1` to `LeanPcs.maxClaimsPerStatement` claims. -/
theorem _root_.LeanVM.LeanPcs.length_of_statement_eq_some {claims : List Bytes}
    {s : LeanPcs.Statement} (h : LeanPcs.statement claims = some s) :
    1 ≤ claims.length ∧ claims.length ≤ LeanPcs.maxClaimsPerStatement := by
  unfold LeanPcs.statement LeanPcs.statementWith at h
  split at h
  · assumption
  · cases h

theorem PcsStatementsHeld.raw_statement (h : PcsStatementsHeld statement witness)
    {raw : LeanPcs.Statement × List (Bytes × Proof)} (hraw : raw ∈ witness.pcsStatements) :
    LeanPcs.statement (raw.2.map (·.1)) = some raw.1 :=
  (h.1 raw hraw).1

theorem PcsStatementsHeld.raw_verify (h : PcsStatementsHeld statement witness)
    {raw : LeanPcs.Statement × List (Bytes × Proof)} (hraw : raw ∈ witness.pcsStatements) :
    ∀ opening ∈ raw.2, LeanPcs.verify opening.1 opening.2 = true :=
  (h.1 raw hraw).2

/-- A raw leanPCS statement has `1` to `LeanPcs.maxClaimsPerStatement` openings. -/
theorem PcsStatementsHeld.raw_length (h : PcsStatementsHeld statement witness)
    {raw : LeanPcs.Statement × List (Bytes × Proof)} (hraw : raw ∈ witness.pcsStatements) :
    1 ≤ raw.2.length ∧ raw.2.length ≤ LeanPcs.maxClaimsPerStatement := by
  have hl := LeanPcs.length_of_statement_eq_some (h.raw_statement hraw)
  rwa [List.length_map] at hl

theorem PcsStatementsHeld.isSubMultiset (h : PcsStatementsHeld statement witness) :
    IsSubMultiset statement.claims.pcs (witness.pcsStatements.map (·.1) ++
      (witness.children.map (·.statement.claims.pcs)).flatten) :=
  h.2

end

end LeanVM.Node

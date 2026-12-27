/-
  LeanVM.Facts.NodeRelation

  `NodeRelation`'s conditions, each by name, a witness's raw leanPCS statement and
  `PcsStatementsHeld`'s parts.
-/

module

public import Security.GuestSoundness

/-!
# `NodeRelation`'s conditions

`NodeRelation` (`Security/GuestSoundness.lean`) is a conjunction of five conditions. The proofs
read each through its lemma here, and build the relation with `NodeRelation.intro`, so no proof
depends on a condition's position. A witness's raw leanPCS statement with its claims is
`NodeWitness.rawPcs`, a list of one entry at most: it is its claims' (`rawPcs_statement`), of `1` to
`LeanPcs.maxClaimsPerStatement` claims (`rawPcs_length`). `PcsStatementsHeld`'s parts read it: each
opening proof accepted (`raw_verify`), and the declared statements a sub-multiset of those held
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

/-- No claims have no statement. -/
theorem _root_.LeanVM.LeanPcs.statement_nil : LeanPcs.statement [] = none := by
  unfold LeanPcs.statement LeanPcs.statementWith
  rfl

/-- **A witness's raw leanPCS statement, with its claims**: the statement of the witness's claims'
bytes, if there is one. A list of one entry at most, read as the raw signatures' lists are. -/
@[expose] def NodeWitness.rawPcs (witness : NodeWitness) : List (LeanPcs.Statement × List OpenedPcsClaim) :=
  ((LeanPcs.statement (witness.pcsClaims.map (·.claim))).map (·, witness.pcsClaims)).toList

theorem NodeWitness.rawPcs_map_fst (witness : NodeWitness) :
    witness.rawPcs.map (·.1) = (LeanPcs.statement (witness.pcsClaims.map (·.claim))).toList := by
  unfold NodeWitness.rawPcs
  cases LeanPcs.statement (witness.pcsClaims.map (·.claim)) <;> rfl

theorem NodeWitness.length_rawPcs_le (witness : NodeWitness) : witness.rawPcs.length ≤ 1 := by
  unfold NodeWitness.rawPcs
  cases LeanPcs.statement (witness.pcsClaims.map (·.claim)) <;> simp

/-- The raw statement's claims are the witness's. -/
theorem NodeWitness.snd_of_mem_rawPcs {raw : LeanPcs.Statement × List OpenedPcsClaim}
    (hraw : raw ∈ witness.rawPcs) : raw.2 = witness.pcsClaims := by
  unfold NodeWitness.rawPcs at hraw
  cases h : LeanPcs.statement (witness.pcsClaims.map (·.claim)) <;> rw [h] at hraw
  · simp at hraw
  · obtain rfl : raw = (_, witness.pcsClaims) := by simpa using hraw
    rfl

/-- The raw statement is the statement of its claims' bytes. -/
theorem NodeWitness.rawPcs_statement {raw : LeanPcs.Statement × List OpenedPcsClaim}
    (hraw : raw ∈ witness.rawPcs) : LeanPcs.statement (raw.2.map (·.claim)) = some raw.1 := by
  unfold NodeWitness.rawPcs at hraw
  cases h : LeanPcs.statement (witness.pcsClaims.map (·.claim)) <;> rw [h] at hraw
  · simp at hraw
  · obtain rfl : raw = (_, witness.pcsClaims) := by simpa using hraw
    exact h

/-- The raw statement has `1` to `LeanPcs.maxClaimsPerStatement` claims. -/
theorem NodeWitness.rawPcs_length {raw : LeanPcs.Statement × List OpenedPcsClaim}
    (hraw : raw ∈ witness.rawPcs) :
    1 ≤ raw.2.length ∧ raw.2.length ≤ LeanPcs.maxClaimsPerStatement := by
  have hl := LeanPcs.length_of_statement_eq_some (NodeWitness.rawPcs_statement hraw)
  rwa [List.length_map] at hl

/-- The raw statement's claims are at most the witness's. -/
theorem NodeWitness.rawPcs_openings_le (witness : NodeWitness) :
    (witness.rawPcs.map (·.2.length)).sum ≤ witness.pcsClaims.length := by
  unfold NodeWitness.rawPcs
  cases LeanPcs.statement (witness.pcsClaims.map (·.claim)) <;> simp

theorem PcsStatementsHeld.raw_verify (h : PcsStatementsHeld statement witness)
    {raw : LeanPcs.Statement × List OpenedPcsClaim} (hraw : raw ∈ witness.rawPcs) :
    ∀ opened ∈ raw.2, LeanPcs.verify opened.claim opened.opening = true := by
  rw [NodeWitness.snd_of_mem_rawPcs hraw]
  exact h.1

theorem PcsStatementsHeld.isSubMultiset (h : PcsStatementsHeld statement witness) :
    IsSubMultiset statement.claims.pcs (witness.rawPcs.map (·.1) ++
      (witness.children.map (·.statement.claims.pcs)).flatten) := by
  rw [NodeWitness.rawPcs_map_fst]
  exact h.2

end

end LeanVM.Node

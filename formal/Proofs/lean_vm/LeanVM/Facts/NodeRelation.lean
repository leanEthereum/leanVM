/-
  LeanVM.Facts.NodeRelation

  `NodeRelation`'s conditions, each by name, a witness's raw leanPCS statement and
  `LeanPcsStatementsHeld`'s parts.
-/

module

public import Security.GuestSoundness

/-!
# `NodeRelation`'s conditions

`NodeRelation` (`Security/GuestSoundness.lean`) is a conjunction of five conditions. The proofs
read each through its lemma here, and build the relation with `NodeRelation.intro`, so no proof
depends on a condition's position. A witness's raw leanPCS statement with its claims is
`NodeWitness.rawLeanPcs`, a list of one entry at most: it is its claims' (`rawLeanPcs_statement`), of `1` to
`LeanPcs.maxClaimsPerStatement` claims (`rawLeanPcs_length`). `LeanPcsStatementsHeld`'s parts read it: each
opening proof accepted (`raw_verify`), and the declared statements a sub-multiset of those held
(`isSubMultiset`).
-/

namespace LeanVM.Node

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

public section

variable {bytecode : List K} {iv : Digest256} {statement : NodeStatement} {witness : NodeWitness}

theorem NodeRelation.intro (hSignatures : SignatureClaimsHeld statement witness)
    (hLeanPcs : LeanPcsStatementsHeld statement witness) (hDa : DaDigestHeld statement witness)
    (hChildren : ChildrenProven bytecode iv witness)
    (hBatched : DeferredClaimBatched bytecode iv statement witness) :
    NodeRelation bytecode iv statement witness :=
  ⟨hSignatures, hLeanPcs, hDa, hChildren, hBatched⟩

theorem NodeRelation.signatureClaimsHeld (h : NodeRelation bytecode iv statement witness) :
    SignatureClaimsHeld statement witness :=
  h.1

theorem NodeRelation.leanPcsStatementsHeld (h : NodeRelation bytecode iv statement witness) :
    LeanPcsStatementsHeld statement witness :=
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
@[expose] def NodeWitness.rawLeanPcs (witness : NodeWitness) : List (LeanPcs.Statement × List OpenedLeanPcsClaim) :=
  ((LeanPcs.statement (witness.leanPcsClaims.map (·.claim))).map (·, witness.leanPcsClaims)).toList

theorem NodeWitness.rawLeanPcs_map_fst (witness : NodeWitness) :
    witness.rawLeanPcs.map (·.1) = (LeanPcs.statement (witness.leanPcsClaims.map (·.claim))).toList := by
  unfold NodeWitness.rawLeanPcs
  cases LeanPcs.statement (witness.leanPcsClaims.map (·.claim)) <;> rfl

theorem NodeWitness.length_rawLeanPcs_le (witness : NodeWitness) : witness.rawLeanPcs.length ≤ 1 := by
  unfold NodeWitness.rawLeanPcs
  cases LeanPcs.statement (witness.leanPcsClaims.map (·.claim)) <;> simp

/-- The raw statement's claims are the witness's. -/
theorem NodeWitness.snd_of_mem_rawLeanPcs {raw : LeanPcs.Statement × List OpenedLeanPcsClaim}
    (hraw : raw ∈ witness.rawLeanPcs) : raw.2 = witness.leanPcsClaims := by
  unfold NodeWitness.rawLeanPcs at hraw
  cases h : LeanPcs.statement (witness.leanPcsClaims.map (·.claim)) <;> rw [h] at hraw
  · simp at hraw
  · obtain rfl : raw = (_, witness.leanPcsClaims) := by simpa using hraw
    rfl

/-- The raw statement is the statement of its claims' bytes. -/
theorem NodeWitness.rawLeanPcs_statement {raw : LeanPcs.Statement × List OpenedLeanPcsClaim}
    (hraw : raw ∈ witness.rawLeanPcs) : LeanPcs.statement (raw.2.map (·.claim)) = some raw.1 := by
  unfold NodeWitness.rawLeanPcs at hraw
  cases h : LeanPcs.statement (witness.leanPcsClaims.map (·.claim)) <;> rw [h] at hraw
  · simp at hraw
  · obtain rfl : raw = (_, witness.leanPcsClaims) := by simpa using hraw
    exact h

/-- The raw statement has `1` to `LeanPcs.maxClaimsPerStatement` claims. -/
theorem NodeWitness.rawLeanPcs_length {raw : LeanPcs.Statement × List OpenedLeanPcsClaim}
    (hraw : raw ∈ witness.rawLeanPcs) :
    1 ≤ raw.2.length ∧ raw.2.length ≤ LeanPcs.maxClaimsPerStatement := by
  have hl := LeanPcs.length_of_statement_eq_some (NodeWitness.rawLeanPcs_statement hraw)
  rwa [List.length_map] at hl

/-- The raw statement's claims are at most the witness's. -/
theorem NodeWitness.rawLeanPcs_opening_proofs_le (witness : NodeWitness) :
    (witness.rawLeanPcs.map (·.2.length)).sum ≤ witness.leanPcsClaims.length := by
  unfold NodeWitness.rawLeanPcs
  cases LeanPcs.statement (witness.leanPcsClaims.map (·.claim)) <;> simp

theorem LeanPcsStatementsHeld.raw_verify (h : LeanPcsStatementsHeld statement witness)
    {raw : LeanPcs.Statement × List OpenedLeanPcsClaim} (hraw : raw ∈ witness.rawLeanPcs) :
    ∀ opened ∈ raw.2, LeanPcs.verify opened.claim opened.openingProof = true := by
  rw [NodeWitness.snd_of_mem_rawLeanPcs hraw]
  exact h.1

theorem LeanPcsStatementsHeld.isSubMultiset (h : LeanPcsStatementsHeld statement witness) :
    IsSubMultiset statement.claims.leanPcs (witness.rawLeanPcs.map (·.1) ++
      (witness.children.map (·.statement.claims.leanPcs)).flatten) := by
  rw [NodeWitness.rawLeanPcs_map_fst]
  exact h.2

end

end LeanVM.Node

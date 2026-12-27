/-
  LeanVM.Guest.Limits

  Where `NodeRelation` admits witnesses the deployed guest cannot run: the deployed limits and the
  children's openings agreeing. The hypotheses of the guest's
  completeness.
-/

module

import LeanVM.Guest.Batch.Def
public import LeanVM.Facts.NodeRelation
public import Security.GuestSoundness
public import Security.GuestCompleteness
public import LeanVM.Guest.AcceptableChild
public import LeanVM.Guest.Coverage
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat

/-!
# The limits of the guest's completeness

`NodeRelation bytecode iv s w` (`Security/GuestSoundness.lean`) admits witnesses on which the
deployed guest (`LeanVM/Guest/Program/`) does not run to completion.
Completeness assumes two hypotheses beside `NodeRelation`, each a precise predicate on the witness:

* **`DeployedLimits s w`, the deployed limits** of the node: its size budget (`nodeWeight`), which
  `aggregate` enforces and the guest does not. The guest's proofs take it with `NodeRelation`'s
  at most `32` children, its signature claims and leanPCS statements held and the coverage slots
  below `2^20` (`GuestLimits`), which the budget gives.
* **`ChildrenOk bytecode iv w`, every child one the guest accepts** (`AcceptableChild`,
  `LeanVM/Guest/AcceptableChild.lean`): besides `NodeRelation`'s conditions, a child's stack log at
  least `20` and its proof sending at most `4096` scalars, both of which `NodeRelation`'s acceptance
  gives (`Child/Accepted.lean`); its openings agree (the guest writes each level's Merkle cap once,
  opens every query in position order and ties its path to the one before it, so two openings of one
  query step meeting at a node of the tree must give it one digest, and two at one position must be
  one), which the verifier's walk gives: it rebuilds an opening's paths from one partial tree
  (`Child/Agree.lean`). So with `NodeRelation`, `ChildrenOk` holds (`Child.acceptableChildren`).

The number of coverage slots (`coverageSlots`) is the number of claims made; an honest run lays it out
by `Coverage.coveragePlan` (`planSlots`, equal to it under `SignatureClaimsHeld` and
`LeanPcsStatementsHeld`: `B1/Main/Plan.lean`'s `planSlots_eq`). The guest's proofs take it below `2^20` (`GuestLimits`, every count of `meta` and
of a child's lists at most it), so the slots' `SLOT_CELLS` cells each below the guest's memory, which is
at least `2^23` words (`Memory.logMem`); the deployed limits give it (`GuestLimits.of_limits`: the slots are at
most the node's weight, `coverageSlots_le_nodeWeight`, whatever a raw leanPCS opening proof weighs,
as long as it weighs one at least, `rawLeanPcsWeight_pos`).
-/

namespace LeanVM.Guest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node

@[expose] public section

open Limits

/-! ## The deployed limits and the coverage slots -/

/-- **The deployed limits with what `NodeRelation` adds**: at most `maxRecursions` children
(`batch`'s check) and a blob matrix of at most `LeanDa.maxRows` rows (`MatrixWitness.Opens`). -/
structure DeployedLimitsB (statement : NodeStatement) (witness : NodeWitness) : Prop
    extends DeployedLimits statement witness where
  /-- At most `maxRecursions` children. -/
  atMostMaxRecursions : witness.children.length ≤ Batch.maxRecursions
  /-- At most `LeanDa.maxRows` rows in the blob matrix checked directly. -/
  atMostMaxRows : ∀ p ∈ witness.daMatrix, p.2.rows.length ≤ LeanDa.maxRows

/-- The deployed limits of a node `NodeRelation` admits. -/
theorem DeployedLimits.toB {bytecode : List K} {iv : Digest256} {statement : NodeStatement}
    {witness : NodeWitness} (hl : DeployedLimits statement witness)
    (hN : NodeRelation bytecode iv statement witness) : DeployedLimitsB statement witness where
  toDeployedLimits := hl
  atMostMaxRecursions := by
    have hb := hN.deferredClaimBatched
    unfold DeferredClaimBatched at hb
    split at hb
    · simp [*]
    · simpa [NodeWitness.childClaims] using (Batch.batch_eq_some_iff.mp hb).1.1
  atMostMaxRows := by
    rintro ⟨c, mx⟩ hp
    have hd := hN.daDigestHeld
    simp only [DaDigestHeld, Option.mem_def.mp hp] at hd
    exact hd.2.2.1

/-- The child count's cap, at `maxRecursions = 32`. -/
theorem DeployedLimitsB.children_le {statement : NodeStatement} {witness : NodeWitness}
    (hl : DeployedLimitsB statement witness) : witness.children.length ≤ 32 :=
  hl.atMostMaxRecursions

/-- **The deployed limits, the signature claims and the leanPCS statements held, the coverage slots
below `2^20`**: the multiplicities of the declared claims (`SignatureClaimsHeld` and
`LeanPcsStatementsHeld`, of `NodeRelation`) and the bound on `coverageSlots` the guest's proofs use
(every count of `meta` and of a child's lists is at most it), their `SLOT_CELLS` cells each below the
guest's memory of at least `2^23` words. -/
structure GuestLimits (statement : NodeStatement) (witness : NodeWitness) : Prop
    extends DeployedLimitsB statement witness where
  /-- The signature claims held, with their multiplicities. -/
  signatureClaimsHeld : SignatureClaimsHeld statement witness
  /-- The leanPCS statements held, with their multiplicities. -/
  leanPcsStatementsHeld : LeanPcsStatementsHeld statement witness
  /-- The coverage slots below `2^20`. -/
  coverageSlotsBelow2Pow20 : coverageSlots witness < 2 ^ 20

/-- The coverage slots below `2^23`. -/
theorem GuestLimits.coverageSlotsBelow2Pow23 {statement : NodeStatement} {witness : NodeWitness}
    (limits : GuestLimits statement witness) : coverageSlots witness < 2 ^ 23 :=
  limits.coverageSlotsBelow2Pow20.trans (by decide)

/-- Every child's three lists below `2^23`: each at most the coverage slots. -/
theorem GuestLimits.childClaimListsBelow2Pow23 {statement : NodeStatement} {witness : NodeWitness}
    (limits : GuestLimits statement witness) :
    ∀ child ∈ witness.children,
      child.statement.claims.xmss.length < 2 ^ 23 ∧ child.statement.claims.sphincs.length < 2 ^ 23 ∧
        child.statement.claims.leanPcs.length < 2 ^ 23 := by
  intro child hchild
  have h1 := List.le_sum_of_mem (List.mem_map_of_mem (f := fun child : Child ↦
    child.statement.claims.xmss.length + child.statement.claims.sphincs.length +
      child.statement.claims.leanPcs.length) hchild)
  have h2 := limits.coverageSlotsBelow2Pow23
  unfold coverageSlots at h2
  omega

/-! ## The coverage slots within the budget -/

section Budget

variable {statement : NodeStatement} {witness : NodeWitness}

/-- A raw leanPCS opening proof weighs at least one coverage slot. -/
theorem rawLeanPcsWeight_pos : 0 < rawLeanPcsWeight := by decide

/-- The raw leanPCS statement has one opening proof at least. -/
theorem _root_.LeanVM.Node.NodeWitness.length_rawLeanPcs_le_opening_proofs (witness : NodeWitness) :
    witness.rawLeanPcs.length ≤ (witness.rawLeanPcs.map (·.2.length)).sum := by
  have h := List.length_le_sum_of_one_le (witness.rawLeanPcs.map (·.2.length)) fun n hn ↦ by
    obtain ⟨raw, hraw, rfl⟩ := List.mem_map.mp hn
    exact (NodeWitness.rawLeanPcs_length hraw).1
  rwa [List.length_map] at h

/-- **The declared claims are at most the coverage slots**: the sub-multisets of
`SignatureClaimsHeld` and `LeanPcsStatementsHeld`. -/
theorem declared_le_coverageSlots (held : SignatureClaimsHeld statement witness)
    (heldLeanPcs : LeanPcsStatementsHeld statement witness) :
    statement.claims.xmss.length + statement.claims.sphincs.length + statement.claims.leanPcs.length ≤
      coverageSlots witness := by
  have h1 := List.Subperm.length_le held.2.2.1
  have h2 := List.Subperm.length_le held.2.2.2
  have h3 := List.Subperm.length_le heldLeanPcs.isSubMultiset
  simp only [List.length_append, List.length_map, List.length_flatten, List.map_map,
    Function.comp_def] at h1 h2 h3
  simp only [coverageSlots, List.sum_map_add]
  omega

/-- **The coverage slots are at most the node's weight**: a raw signature, a raw leanPCS
opening proof and an entry of a child's lists each weigh one at least, and the raw leanPCS statement has
an opening proof. -/
theorem coverageSlots_le_nodeWeight (witness : NodeWitness) :
    coverageSlots witness ≤
      nodeWeight witness.children.length ((witness.daMatrix.map fun p ↦ p.2.rows.length).getD 0)
        witness.xmssSignatures.length witness.sphincsSignatures.length
        witness.leanPcsClaims.length
        (witness.children.map fun child ↦
          child.statement.claims.xmss.length + child.statement.claims.sphincs.length +
            child.statement.claims.leanPcs.length).sum := by
  have h1 := witness.length_rawLeanPcs_le_opening_proofs
  have h2 := witness.rawLeanPcs_opening_proofs_le
  have h3 := Nat.le_mul_of_pos_left witness.leanPcsClaims.length rawLeanPcsWeight_pos
  unfold coverageSlots nodeWeight
  omega

/-- **A node within the deployed limits has its coverage slots below `2^20`.** -/
theorem GuestLimits.of_limits (hlim : DeployedLimitsB statement witness)
    (held : SignatureClaimsHeld statement witness) (heldLeanPcs : LeanPcsStatementsHeld statement witness) :
    GuestLimits statement witness :=
  ⟨hlim, held, heldLeanPcs, by
    have h := (coverageSlots_le_nodeWeight witness).trans hlim.withinBudget
    unfold nodeBudget at h
    omega⟩

end Budget

/-! ## The children's hypotheses -/

/-- **Every child is one the guest accepts.** -/
abbrev ChildrenOk (bytecode : List K) (iv : Digest256) (w : NodeWitness) : Prop :=
  ∀ c ∈ w.children, AcceptableChild bytecode iv c

end
end LeanVM.Guest

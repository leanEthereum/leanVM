/-
  LeanVM.Guest.Aggregate

  The root of an aggregation passes every check of the aggregate verifier but the VM proof's own.
-/

module

public import LeanVM.Guest.Batch.Prove
public import Spec.Aggregate
import LeanVM.Protocol.Verifier.DeferredShape
import LeanVM.Protocol.WithHashBridge
import LeanVM.Protocol.EndToEnd.Front.LayoutInstance

/-!
# An aggregation's root passes the aggregate verifier

`AggregateProof.verify` (`Spec/Aggregate.lean`) checks that the claims are sorted, that the VM proof
verifies on the statement's digest, and that the deferred claim holds of the guest's bytecode. The
first and the last hold of the node `aggregate` proves, for children that carry claims at points of
the bytecode's coordinates (`verify_root`): the published lists are strictly sorted
(`strictlySorted_published`), and the deferred claim is the bytecode's value at the all-zero point,
or what the batching's honest prover defers (`batch_prove`), its children's claims being the
bytecode's own values (`child_claims_hold`). So such a root is accepted exactly where its VM proof
is. For a node that meets `NodeRelation`, `GuestProverComplete` (`Security/Corollaries.lean`) bounds
the probability that it is not, in the random-permutation model.
-/

namespace LeanVM.Aggregate

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node

@[expose] public section

/-! ## The published claims are sorted -/

theorem strictlySorted_of_pairwise {α : Type} {key : α → List UInt8} : ∀ {l : List α},
    l.Pairwise (fun a b ↦ key a < key b) → StrictlySorted key l = true
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, h => by
    rw [StrictlySorted, Bool.and_eq_true, decide_eq_true_iff]
    exact ⟨List.rel_of_pairwise_cons h List.mem_cons_self,
      strictlySorted_of_pairwise (List.Pairwise.of_cons h)⟩

theorem dedup_spec {α : Type} (key : α → List UInt8) (l : List α)
    (h : l.Pairwise fun a b ↦ key a ≤ key b) :
    (sortDedup.dedup key l).Pairwise (fun a b ↦ key a < key b) ∧
      ∀ x ∈ sortDedup.dedup key l, x ∈ l := by
  induction l using sortDedup.dedup.induct key with
  | case1 a b rest hk ih =>
    rw [sortDedup.dedup, ite_eq_left hk]
    have ih := ih (h.sublist ((List.sublist_cons_self b rest).cons_cons a))
    exact ⟨ih.1, fun x hx ↦ (List.mem_cons.mp (ih.2 x hx)).elim (fun e ↦ e ▸ List.mem_cons_self)
      fun hx ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)⟩
  | case2 a b rest hk ih =>
    rw [sortDedup.dedup, ite_eq_right hk]
    have ih := ih (List.Pairwise.of_cons h)
    refine ⟨List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, ih.1⟩, fun x hx ↦ ?_⟩
    · have hab : key a < key b :=
        Std.lt_of_le_of_ne (List.rel_of_pairwise_cons h List.mem_cons_self) hk
      rcases List.mem_cons.mp (ih.2 x hx) with rfl | hx
      · exact hab
      · exact Std.lt_of_lt_of_le hab (List.rel_of_pairwise_cons (List.Pairwise.of_cons h) hx)
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih.2 x hx)
  | case3 l hl =>
    rw [sortDedup.dedup.eq_def]
    rcases l with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp
    · simp
    · exact absurd rfl (hl a b rest)

theorem pairwise_sortDedup {α : Type} (key : α → List UInt8) (l : List α) :
    (sortDedup key l).Pairwise fun a b ↦ key a < key b := by
  refine (dedup_spec key _ ?_).1
  have h := List.pairwise_mergeSort (le := fun a b ↦ decide (key a ≤ key b))
    (fun a b c hab hbc ↦ by simp only [decide_eq_true_iff] at *; exact Std.le_trans hab hbc)
    (fun a b ↦ by simpa using Std.le_total (a := key a) (b := key b)) l
  exact h.imp fun hab ↦ by simpa using hab

/-- **The claims a node publishes of one scheme are strictly sorted.** -/
theorem strictlySorted_published {α : Type} [DecidableEq α] {key : α → List UInt8} {raw : List α}
    {children : List (List α)} {requested : Option (List α)} {claims : List α}
    (h : published key raw children requested = .ok claims) : StrictlySorted key claims = true := by
  refine strictlySorted_of_pairwise ?_
  unfold published at h
  cases requested with
  | none => cases h; exact pairwise_sortDedup _ _
  | some wanted =>
    dsimp only at h
    split at h
    · cases h; exact (pairwise_sortDedup _ _).filter _
    · cases h

/-! ## The children's claims hold -/

theorem two_pow_bytecodeVars : guestBytecode.length = 2 ^ bytecodeVars := by
  rw [bytecodeVars, guestBytecode, EndToEnd.Front.length_bytecodeWords, Nat.log2_two_pow]

/-- The honest claim at a point of the bytecode's coordinates holds. -/
theorem honestClaim_holds {point : List E} (h : point.length = bytecodeVars) :
    (honestClaim point).Holds guestBytecode :=
  ⟨by rw [two_pow_bytecodeVars, ← h]; rfl, rfl⟩

/-- **The point a child's proof leaves on the bytecode has the bytecode's coordinates.** -/
theorem length_freshPoint {iv publicInput : Digest256} {proof : Proof} {point : List E}
    (h : freshPoint iv publicInput proof = some point) : point.length = bytecodeVars := by
  unfold freshPoint at h
  obtain ⟨⟨p, s⟩, hrun, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [run_eq_withHash] at hrun
  have hr := VerifierProgram.returns_of_run _ _ hrun
  obtain ⟨⟨layout, r⟩, hl, hr⟩ := VerifierProgram.returns_bind hr
  iterate 2 obtain ⟨_, -, hr⟩ := VerifierProgram.returns_bind hr
  obtain ⟨bus, hb, hr⟩ := VerifierProgram.returns_bind hr
  rw [VerifierProgram.returns_ret hr, verifyBusBalance_bytecodePoint hb, bytecodeVars,
    ← (readSizes_shape hl).1]

/-- **A child's two claims, as the node reads them, hold**, where it carries a claim at a point of
the bytecode's coordinates. -/
theorem child_claims_hold {iv : Digest256} {claims : AggregateClaims} {proof : AggregateProof}
    {c : Child} (h : child iv claims proof = some c)
    (hp : proof.deferredClaim.bytecodePoint.length = bytecodeVars) :
    c.freshClaim.Holds guestBytecode ∧ c.statement.deferredClaim.Holds guestBytecode := by
  unfold child at h
  obtain ⟨point, hf, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact ⟨honestClaim_holds (length_freshPoint hf), honestClaim_holds hp⟩

/-! ## The node -/

/-- The node's part of `assemble` that batches: the hints and the claim it defers. -/
def batched (iv : Digest256) (read : List Child) : BatchingHints × BytecodeClaim :=
  if read = [] then (⟨[], 0⟩, honestClaim (List.replicate bytecodeVars 0))
  else Guest.Batch.prove bytecodeVars (guestBytecode.map ofK)
    (read.map fun c ↦ ⟨statementDigest iv c.statement, c.freshClaim, c.statement.deferredClaim⟩)

/-- **The node defers a claim that holds, and batches its children's as the guest checks it.** -/
theorem batched_spec {iv : Digest256} {read : List Child}
    (hn : read.length ≤ Guest.Batch.maxRecursions)
    (hold : ∀ c ∈ read, c.freshClaim.Holds guestBytecode ∧
      c.statement.deferredClaim.Holds guestBytecode)
    {statement : NodeStatement} {witness : NodeWitness} (hw : witness.children = read)
    (hh : witness.batchingHints = (batched iv read).1)
    (hs : statement.deferredClaim = (batched iv read).2) :
    statement.deferredClaim.Holds guestBytecode ∧
      DeferredClaimBatched guestBytecode iv statement witness := by
  unfold DeferredClaimBatched
  rw [hs, hh, hw]
  unfold batched
  by_cases hr : read = []
  · rw [ite_eq_left hr, ite_eq_left hr]
    exact ⟨honestClaim_holds List.length_replicate, by
      rw [BytecodeClaim.HasZeroPoint, honestClaim, bytecodeVars]⟩
  · rw [ite_eq_right hr, ite_eq_right hr]
    have h := Guest.Batch.batch_prove two_pow_bytecodeVars
      (cs := read.map fun c ↦ ⟨statementDigest iv c.statement, c.freshClaim,
        c.statement.deferredClaim⟩) (by rwa [List.length_map]) (fun _ hc ↦ by
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
        exact hold d hd)
    refine ⟨h.2, ?_⟩
    rw [NodeWitness.childClaims, hw]
    exact h.1

/-! ## The aggregation -/

/-- The children `assemble` reads, one per child proof. -/
theorem mapM_child {iv : Digest256} : ∀ {children : List (AggregateClaims × AggregateProof)}
    {read : List Child}, (children.mapM fun (claims, proof) ↦ child iv claims proof) = some read →
      read.length = children.length ∧
        ∀ c ∈ read, ∃ p ∈ children, child iv p.1 p.2 = some c
  | [], read, h => by
    cases h
    exact ⟨rfl, fun _ h ↦ absurd h List.not_mem_nil⟩
  | p :: children, read, h => by
    rw [List.mapM_cons] at h
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨cs, hcs, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨hl, hm⟩ := mapM_child hcs
    refine ⟨by rw [List.length_cons, List.length_cons, hl], fun d hd ↦ ?_⟩
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ⟨p, List.mem_cons_self, hc⟩
    · obtain ⟨q, hq, h⟩ := hm d hd
      exact ⟨q, List.mem_cons_of_mem _ hq, h⟩

/-- Every child carries a claim at a point of the bytecode's coordinates, as every proof of its bytes
(`length_point_ofBytes`) does. -/
def CarriedShaped (children : List (AggregateClaims × AggregateProof)) : Prop :=
  ∀ p ∈ children, p.2.deferredClaim.bytecodePoint.length = bytecodeVars

private theorem length_take_words (n : ℕ) (word : ℕ → E) :
    (((List.range (n + 1)).map word).take n).length = n := by
  rw [List.length_take, List.length_map, List.length_range]
  exact Nat.min_eq_left (Nat.le_succ _)

-- Sealed, or the check evaluates the length of the guest's bytecode.
seal bytecodeVars in
/-- A proof decoded from bytes carries a claim at a point of the bytecode's coordinates. -/
theorem length_point_ofBytes {bytes : List UInt8} {proof : AggregateProof}
    (h : AggregateProof.ofBytes bytes = some proof) :
    proof.deferredClaim.bytecodePoint.length = bytecodeVars := by
  unfold AggregateProof.ofBytes at h
  cases ht : takeBytes (24 * (bytecodeVars + 1)) bytes with
  | none => rw [ht] at h; cases h
  | some x =>
    rw [ht] at h
    rw [← Option.some.inj h]
    exact length_take_words bytecodeVars _

theorem ok_bind {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem ok_guard {ε β : Type} {c : Prop} [Decidable c] {e : ε} {f : PUnit → Except ε β} {b : β}
    (h : (if c then f ⟨⟩ else throw e >>= f) = .ok b) : c ∧ f ⟨⟩ = .ok b := by
  split at h
  · exact ⟨‹c›, h⟩
  · cases h

theorem ok_guard_not {ε β : Type} {c : Prop} [Decidable c] {e : ε}
    {f : PUnit → Except ε β} {b : β}
    (h : (if c then throw e >>= f else f ⟨⟩) = .ok b) : ¬ c ∧ f ⟨⟩ = .ok b := by
  split at h
  · cases h
  · exact ⟨‹¬ c›, h⟩

/-- **What `assemble` builds**: strictly sorted claims, their statement, and a deferred claim that
holds and batches the children's. -/
theorem assemble_spec {children : List (AggregateClaims × AggregateProof)}
    {rawXmss : List (LeanXmss.PublicKey × HashSig.Message × LeanXmss.Signature)}
    {rawSphincs : List (Sphincs.PublicKey × HashSig.Message × Sphincs.Signature)}
    {rawLeanPcs : List OpenedLeanPcsClaim}
    {blobs : Option BlobMatrix} {output : OutputClaims} {logInvRate : Nat}
    {claims : AggregateClaims} {statement : NodeStatement} {witness : NodeWitness}
    (hc : CarriedShaped children)
    (h : assemble children rawXmss rawSphincs rawLeanPcs blobs output logInvRate =
      .ok (claims, statement, witness)) :
    claims.Sorted = true ∧ statement = ⟨claims.nodeClaims, statement.deferredClaim⟩ ∧
      statement.deferredClaim.Holds guestBytecode ∧
      DeferredClaimBatched guestBytecode (deployedIv Guest.guestProgram) statement witness := by
  unfold assemble at h
  obtain ⟨-, h⟩ := ok_guard h
  obtain ⟨hn, h⟩ := ok_guard h
  obtain ⟨daRoot, -, h⟩ := ok_bind h
  iterate 4 obtain ⟨-, h⟩ := ok_guard h
  obtain ⟨xmss, hx, h⟩ := ok_bind h
  obtain ⟨sphincs, hs, h⟩ := ok_bind h
  obtain ⟨leanPcs, hp, h⟩ := ok_bind h
  obtain ⟨-, h⟩ := ok_guard_not h
  iterate 3 obtain ⟨-, h⟩ := ok_guard h
  cases hm : children.mapM fun (claims, proof) ↦
      child (deployedIv Guest.guestProgram) claims proof with
  | none => simp only [hm] at h; cases h
  | some read =>
    simp only [hm] at h
    obtain ⟨hl, hr⟩ := mapM_child hm
    have hold : ∀ c ∈ read, c.freshClaim.Holds guestBytecode ∧
        c.statement.deferredClaim.Holds guestBytecode := fun c hcr ↦ by
      obtain ⟨p, hp, hcp⟩ := hr c hcr
      exact child_claims_hold hcp (hc p hp)
    cases h
    refine ⟨?_, rfl, batched_spec (iv := deployedIv Guest.guestProgram) (read := read)
      (hl ▸ hn) hold rfl rfl rfl⟩
    rw [AggregateClaims.Sorted, strictlySorted_published hx, strictlySorted_published hs,
      strictlySorted_published hp]
    rfl

/-- **A root passes the aggregate verifier exactly where its VM proof verifies**: for the node
`assemble` builds of children that carry claims at points of the bytecode's coordinates, and any
bytes as its VM proof, the verifier's other checks hold of the root `aggregate` makes of them. -/
theorem verify_root {children : List (AggregateClaims × AggregateProof)}
    {rawXmss : List (LeanXmss.PublicKey × HashSig.Message × LeanXmss.Signature)}
    {rawSphincs : List (Sphincs.PublicKey × HashSig.Message × Sphincs.Signature)}
    {rawLeanPcs : List OpenedLeanPcsClaim}
    {blobs : Option BlobMatrix} {output : OutputClaims} {logInvRate : Nat}
    {claims : AggregateClaims} {node : NodeStatement} {witness : NodeWitness}
    (hc : CarriedShaped children)
    (h : assemble children rawXmss rawSphincs rawLeanPcs blobs output logInvRate =
      .ok (claims, node, witness))
    (proof : Proof) :
    AggregateProof.verify ⟨node.deferredClaim, proof⟩ claims =
      Id.run (verifyWith (m := Id) keccakF1600 guestBytecode
        (statementDigest (deployedIv Guest.guestProgram) node) proof) := by
  obtain ⟨hsorted, hnode, hholds, -⟩ := assemble_spec hc h
  rw [AggregateProof.verify, hsorted, decide_eq_true hholds.1, decide_eq_true hholds.2,
    show statement claims ⟨node.deferredClaim, proof⟩ = node from hnode.symm]
  simp only [Bool.true_and, Bool.and_true]

end
end LeanVM.Aggregate

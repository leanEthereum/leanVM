/-
  LeanVM.Guest.Batch.Node

  A node's batching as the statement states it (`NodeRelation`: the program `nodeBatchingProgram` run on the stream
  of the children's claims and the hints) is the guest program's transcript `batch`.
-/

module

public import LeanVM.Guest.Batch.Prog
public import LeanVM.Guest.WithHash
import LeanVM.Guest.AcceptableChild
public import LeanVM.Facts.BytecodeShape

/-!
# A node's batching

For a deferred claim `d` of the bytecode's shape, the batching program `nodeBatchingProgram (· = d)` accepts the stream of the children's claims and the
hints exactly where `batch` defers `d`. The program reads the sumcheck's `log₂ |bytecode|`
rounds, and `batch` defers a claim at a point of as many coordinates as the hints have rounds
(`batch_point_length`).
-/

namespace LeanVM.Guest.Batch

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node

@[expose] public section

theorem rsRun_length : ∀ (rounds : List (E × E)) (claim : E) (sp : Sponge),
    (rsRun rounds claim sp).1.1.length = rounds.length
  | [], _, _ => rfl
  | _ :: rest, _, _ => by simp [rsRun, rsRun_length rest]

/-- The stream of the batching, its parts. -/
theorem batchStream_eq (cs : List ChildClaims) (h : BatchingHints) :
    batchingStream cs h = cellsBeforeChallenge cs ++
      (h.sumcheckMessages.flatMap (fun g ↦ [g.1, g.2]) ++ [h.finalBytecodeValue]) := by
  simp only [batchingStream, sumcheckRoundCells_eq, List.append_assoc]

/-- `batch` defers a claim at a point of as many coordinates as the hints have rounds. -/
theorem batch_point_length {cs : List ChildClaims} {h : BatchingHints} {d : BytecodeClaim}
    (hb : batchCore cs h = some d) : d.bytecodePoint.length = h.sumcheckMessages.length := by
  have e := hb
  rw [batch_eq'] at e
  split_ifs at e
  have := congrArg (fun c : BytecodeClaim ↦ c.bytecodePoint.length) (Option.some.inj e)
  simp only [rsRun_length] at this
  exact this.symm

/-! ## `NodeRelation` with the guest program's transcript -/

/-- `NodeRelation` with the batching as its checks and the guest program's transcript
(`batchCore`), and the deferred claim's shape. -/
def _root_.LeanVM.Node.NodeRelB (bytecode : List K) (iv : Digest256) (s : NodeStatement)
    (w : NodeWitness) : Prop :=
  s.deferredClaim.HasBytecodeShape bytecode ∧
  ChildrenProven bytecode iv w ∧
  SignatureClaimsHeld s w ∧
  (match w.daMatrix with
    | some (c, m) => s.claims.daDigest = daClaimDigest c ∧ m.Opens c.daRoot c.membershipChallenge
    | none => s.claims.daDigest = zeroDigest ∨ ∃ c ∈ w.children, c.statement.claims.daDigest = s.claims.daDigest) ∧
  if w.children = [] then s.deferredClaim.HasZeroPoint bytecode
  else BatchChecks (Nat.log2 bytecode.length) (w.childClaims iv) w.batchingHints ∧
    batchCore (w.childClaims iv) w.batchingHints = some s.deferredClaim

/-- `DeferredClaimBatched` with `batch`'s checks and transcript apart. -/
theorem _root_.LeanVM.Node.deferredClaimBatched_iff {bytecode : List K} {iv : Digest256}
    {s : NodeStatement} {w : NodeWitness} :
    DeferredClaimBatched bytecode iv s w ↔
      if w.children = [] then s.deferredClaim.HasZeroPoint bytecode
      else BatchChecks (Nat.log2 bytecode.length) (w.childClaims iv) w.batchingHints ∧
        batchCore (w.childClaims iv) w.batchingHints = some s.deferredClaim := by
  unfold DeferredClaimBatched
  split
  · exact Iff.rfl
  · exact batch_eq_some_iff

/-- **The batched deferred claim has the bytecode's shape**: the zero point's, or the batching
sumcheck's `log₂ |bytecode|` challenges. -/
theorem _root_.LeanVM.Node.DeferredClaimBatched.hasBytecodeShape {bytecode : List K}
    {iv : Digest256} {s : NodeStatement} {w : NodeWitness}
    (hb : DeferredClaimBatched bytecode iv s w) : s.deferredClaim.HasBytecodeShape bytecode := by
  rw [deferredClaimBatched_iff] at hb
  split at hb
  · rw [BytecodeClaim.HasBytecodeShape, hb, List.length_replicate]
  · rw [BytecodeClaim.HasBytecodeShape, batch_point_length hb.2, hb.1.2.1]

/-- **A node's deferred claim has the bytecode's shape**, under `NodeRelation`. -/
theorem _root_.LeanVM.Node.NodeRelation.hasBytecodeShape {bytecode : List K} {iv : Digest256}
    {s : NodeStatement} {w : NodeWitness} (h : NodeRelation bytecode iv s w) :
    s.deferredClaim.HasBytecodeShape bytecode :=
  DeferredClaimBatched.hasBytecodeShape h.2.2.2

/-- A deferred claim that holds of the bytecode has its shape. -/
theorem _root_.LeanVM.Protocol.Verifier.BytecodeClaim.Holds.hasBytecodeShape
    {bytecode : List K} {claim : BytecodeClaim} (h : claim.Holds bytecode) :
    claim.HasBytecodeShape bytecode := by
  rw [BytecodeClaim.HasBytecodeShape, ← h.1, Nat.log2_two_pow]

/-- **`NodeRelation` is `NodeRelB`**, its conditions reordered. -/
theorem _root_.LeanVM.Node.nodeRel_iff {bytecode : List K} {iv : Digest256} {s : NodeStatement}
    {w : NodeWitness} : NodeRelation bytecode iv s w ↔ NodeRelB bytecode iv s w := by
  constructor
  · intro h
    have h1 := h.hasBytecodeShape
    obtain ⟨hsig, hda, h2, hb⟩ := h
    unfold DaDigestHeld at hda
    exact ⟨h1, h2, hsig, hda, deferredClaimBatched_iff.mp hb⟩
  · rintro ⟨-, h2, hsig, hda, hb⟩
    exact ⟨hsig, hda, h2, deferredClaimBatched_iff.mpr hb⟩

end
end LeanVM.Guest.Batch

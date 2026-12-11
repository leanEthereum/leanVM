module

public import XmssSecurity.Proof.VerifierWitness
public import VCVio.OracleComp.QueryTracking.RandomOracle.FreshQuery
import Common.SequenceFin

/-!
# Verifier queries at submitted chain openings

For every digit below three of a decoded message, verification queries the addressed chain
on the submitted value. The input and full raw reply occur in the verifier's query log,
including when an earlier oracle call already cached the answer.
-/

public section
namespace LeanXmss.VerifierWitness
open OracleComp OracleSpec HashSig HashSig.OverPermutation Verification

/-- The physical input and its full reply occur in the recorded hash execution. -/
@[expose] def Read {α : Type} (h : Hash) (t : HashSig.HashInput) (x : OracleComp HashSpec α) : Prop :=
  ⟨t,h t⟩ ∈ tableQueryLog x h

/-- A bind reads an input in the first computation or in the selected continuation. -/
theorem read_bind {α β : Type} (h : Hash) (t : HashSig.HashInput) (x : OracleComp HashSpec α)
    (k : α → OracleComp HashSpec β) :
    Read h t (x >>= k) ↔ Read h t x ∨ Read h t (k (simulateQ h x)) := by
  simp only [Read, tableQueryLog_bind, List.mem_append]
  rfl

/-- Reading a truncated hash reply observes only the input to that query. -/
theorem digest_read (h : Hash) (x t : HashInput) (read : Read h t (do return (← HashSpec.query x).extractLsb' 0 144 : OracleComp HashSpec Digest)) : t = x := by
  obtain first | last := (read_bind ..).mp read
  · rw [Read,tableQueryLog_query,List.mem_singleton] at first
    exact congrArg Sigma.fst first
  · simp [Read] at last

private theorem read_hash (h : Hash) (p : PublicParameter) (d : HashDomain) (payload : HashSig.HashInput) :
    Read h (hasherInput p (hashDomainAddress d) payload) (tweakableHashWithHash p d payload) := by
  apply (read_bind ..).2
  left
  change _ ∈ tableQueryLog (liftM (HashSpec.query _) : OracleComp HashSpec HashSig.HashOutput) _
  rw [tableQueryLog_query]
  exact List.mem_singleton_self _

private theorem chain_read (h : Hash) (p : PublicParameter) (k : LeafIndex) (i : ChainIndex)
    (a n : Nat) (v : Digest) (first : a < 3) :
    Read h (chainInput p k i ⟨a,first⟩ v) (chainWalkWithHash p k i a (n+1) v) := by
  induction n with
  | zero =>
    unfold chainWalkWithHash
    rw [walkChain]
    apply (read_bind ..).2
    right
    simpa only [chainInput, show (pure v : Id Digest) = v by rfl, walkChain, simulateQ_pure, Nat.add_zero, show a < HashSig.chainLength - 1 from first, dite_true]
      using read_hash h p (.chain k i ⟨a,first⟩) (littleEndianBytes 18 v)
  | succ n ih =>
    unfold chainWalkWithHash at ih ⊢
    rw [walkChain]
    exact (read_bind ..).2 (Or.inl ih)

private theorem sequence_read {α : Type} (h : Hash) (t : HashSig.HashInput) {n : Nat}
    (xs : Fin n → OracleComp HashSpec α) (i : Fin n) (ht : Read h t (xs i)) :
    Read h t (sequenceFin xs) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [Common.sequenceFin_succ]
    refine (read_bind ..).2 ?_
    refine Fin.cases (motive := fun j ↦ Read h t (xs j) → _) (fun hz ↦ Or.inl hz) ?_ i ht
    intro j hj
    exact Or.inr ((read_bind ..).2 (Or.inl (ih (fun z ↦ xs z.succ) j hj)))

/-- A valid message digest forces the verifier to read every opening whose chain has a
remaining step. This holds even when the submitted signature eventually fails its root check. -/
theorem verifier_reads_opening (h : Hash) (pk : PublicKeyFields) (m : HashSig.Message) (s : SignatureFields)
    (d : Encoding) (dec : Codeword.decode (output h (messageInput pk.parameter pk.root s.leafIndex m s.randomizer)) = some d)
    (i : ChainIndex) (short : (d i).val < 3) :
    Read h (chainInput pk.parameter s.leafIndex i ⟨(d i).val,short⟩ (s.chainValues i))
      (verifyWithHash pk m s) := by
  unfold verifyWithHash
  apply (read_bind ..).2
  left
  unfold otsLeafWithHash
  apply (read_bind ..).2
  right
  rw [eval_message h pk.parameter pk.root s.leafIndex m s.randomizer, dec]
  apply (read_bind ..).2
  left
  apply sequence_read _ _ _ i
  unfold recoverChainWithHash
  rw [show HashSig.chainLength - 1 - (d i).val = (2-(d i).val)+1 by change 3-_ = _; omega]
  apply chain_read

end LeanXmss.VerifierWitness
end

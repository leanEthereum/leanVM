module

public import XmssSecurity.Proof.DisclosureGame
import all XmssSecurity.Proof.DisclosureGame
import Common.XmssCost
import Common.SequenceFin

/-!
# Hidden probes by the packed verifier

Only the chain hashes can name concealed predecessors. The packed message hash, leaf
and Merkle nodes carry different input lengths or address types.
-/

public section
namespace LeanXmss.Verification
open HashSig HashSig.OverPermutation Common ProgrammedChains VerifierWitness OracleComp

/-- A valid digest leaves exactly 69 WOTS chain steps for verification. -/
theorem verificationChainSteps (d : Digest) (w : Encoding) (hd : Codeword.decode d = some w) :
    (∑ i, (3 - (w i).val)) = 69 := by
  unfold Codeword.decode at hd
  split at hd
  next hv =>
    cases hd
    change digitSum _ = 147 at hv
    rw [Common.digitSum_eq_sum] at hv
    have tot : (∑ i : ChainIndex, (3 - (HashSig.digestDigits d i).val)) + (∑ i : ChainIndex, (HashSig.digestDigits d i).val) =
        ∑ _i : ChainIndex, 3 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (Nat.le_of_lt_succ (HashSig.digestDigits d i).isLt)
    have hc : (∑ _i : ChainIndex, 3) = 216 := by decide
    rw [hc] at tot
    change (∑ i : ChainIndex, (HashSig.digestDigits d i).val) = 147 at hv
    rw [hv] at tot
    omega
  next => cases hd

private theorem sequenceCost (weight : HashSig.HashInput → Nat) {α : Type} {n : Nat} (c : Fin n → OracleComp HashSpec α)
    (b : Fin n → Nat) (h : ∀ i, QueryCostAtMost (spec := HashSpec) (c i) weight (b i)) :
    QueryCostAtMost (spec := HashSpec) (sequenceFin c) weight (∑ i, b i) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [Common.sequenceFin_succ, Fin.sum_univ_succ]
    exact (h 0).bind fun _ ↦ (ih (fun i ↦ c i.succ) (fun i ↦ b i.succ)
      (fun i ↦ h i.succ)).bind fun _ ↦ isWeightBound_pure _ _ 0

private theorem ordinary (p : PublicParameter) (x : HashInput)
    (h : ∀ a : Position, ∀ v, chainInput p a.1 a.2.1 a.2.2 v ≠ x) : chainFee p x = 0 := by
  unfold chainFee
  cases he : decodeProbe p x with
  | none => rfl
  | some pair =>
    obtain ⟨a,v⟩ := pair
    exact (h a v ((decodeProbe_eq_some ..).1 he)).elim

private theorem message_cost (p root : PublicParameter) (k : LeafIndex) (m : Message) (r : Randomizer) :
    QueryCostAtMost (messageDigestWithHash (m := OracleComp HashSpec) p root k m r) (chainFee p) 0 := by
  have hz := ordinary p (digestInput r p root m k) (by
    intro a v eq
    have len := congrArg List.length eq
    simp [chainInput,hasherInput,hashDomainAddress,address,littleEndianBytes,bigEndian,digestInput,framedMessage,context] at len)
  unfold messageDigestWithHash
  exact ((isWeightBound_query (spec := HashSpec) (chainFee p) _).bind (b := 0)
    (fun _ => isWeightBound_pure _ _ 0)).mono (by rw [hz])

private theorem tweak_cost (p : PublicParameter) (d : HashDomain) (payload : HashInput) :
    QueryCostAtMost (spec := HashSpec) (tweakableHashWithHash p d payload) (chainFee p)
      (match d with | .chain .. => 1 | _ => 0) := by
  apply ((isWeightBound_query (spec := HashSpec) (chainFee p) _).bind (b := 0)
    fun _ => isWeightBound_pure _ _ 0).mono
  have free (h : (domainWords d).type ≠ 0) :
      chainFee p (hasherInput p (hashDomainAddress d) payload) = 0 :=
    ordinary p _ fun _ _ => chainInput_ne_other_domain _ _ _ _ _ d payload h
  cases d with
  | chain => exact chainFee_le ..
  | leaf k => exact (free (by decide : (1 : BitVec 8) ≠ 0)).le
  | node n j => exact (free (by decide : (2 : BitVec 8) ≠ 0)).le

attribute [local irreducible] chainWalkWithHash treeFoldWithHash otsLeafWithHash leafHashWithHash

/-- Verification weights one message, 69 chain steps, one leaf and 32 internal nodes. -/
theorem verify_by_role (pk : PublicKeyFields) (m : Message) (sig : SignatureFields)
    (weight : HashInput → Nat) (msg chain leaf node : Nat)
    (hm : QueryCostAtMost (messageDigestWithHash (m := OracleComp HashSpec) pk.parameter pk.root
      sig.leafIndex m sig.randomizer) weight msg)
    (hc : ∀ i s (v : Digest), QueryCostAtMost (spec := HashSpec)
      (tweakableHashWithHash pk.parameter (.chain sig.leafIndex i s) (littleEndianBytes 18 v)) weight chain)
    (hl : ∀ ends, QueryCostAtMost (spec := HashSpec)
      (leafHashWithHash pk.parameter sig.leafIndex ends) weight leaf)
    (hn : ∀ l j left right, QueryCostAtMost (spec := HashSpec)
      (tweakableHashWithHash pk.parameter (.node l j) (nodePayload left right)) weight node) :
    QueryCostAtMost (spec := HashSpec) (verifyWithHash pk m sig) weight
      ((msg + (69 * chain + leaf)) + 32 * node) := by
  have walk i start n v : QueryCostAtMost (spec := HashSpec)
      (chainWalkWithHash pk.parameter sig.leafIndex i start n v) weight (n * chain) := by
    induction n with
    | zero => unfold chainWalkWithHash; trivial
    | succ n ih =>
      unfold chainWalkWithHash at ih ⊢
      rw [walkChain, Nat.succ_mul]
      apply ih.bind
      intro _
      split
      · exact hc ..
      · trivial
  have ots : QueryCostAtMost (spec := HashSpec)
      (otsLeafWithHash pk.parameter pk.root sig.leafIndex m sig.randomizer sig.chainValues)
      weight (msg + (69 * chain + leaf)) := by
    unfold otsLeafWithHash
    apply hm.bind
    intro d
    cases hd : Codeword.decode d with
    | none => trivial
    | some w =>
      apply QueryCostAtMost.bind (a := 69 * chain) (b := leaf)
      · rw [← verificationChainSteps d w hd, Finset.sum_mul]
        exact sequenceCost _ _ _ fun i => walk i (w i).val (3 - (w i).val) _
      · intro ends
        exact (hl ends).bind (b := 0) fun _ => isWeightBound_pure _ _ 0
  have path h v : QueryCostAtMost (spec := HashSpec)
      (treeFoldWithHash pk.parameter sig.leafIndex sig.authenticationPath h v) weight (h * node) := by
    induction h with
    | zero => unfold treeFoldWithHash; trivial
    | succ h ih =>
      unfold treeFoldWithHash at ih ⊢
      rw [foldPath, Nat.succ_mul]
      apply ih.bind
      intro _
      split <;> exact hn ..
  unfold verifyWithHash
  apply ots.bind
  rintro (_ | v)
  · trivial
  · exact (path logLifetime v).bind (b := 0) fun _ => isWeightBound_pure _ _ 0

/-- Every verifier path issues at most 69 physical chain probes. -/
theorem verify_chain_cost (pk : PublicKeyFields) (m : Message) (s : SignatureFields) :
    QueryCostAtMost (spec := HashSpec) (verifyWithHash pk m s) (chainFee pk.parameter) 69 :=
  verify_by_role pk m s _ 0 1 0 0 (message_cost ..) (fun _ _ _ => tweak_cost ..)
    (fun _ => by unfold leafHashWithHash; exact tweak_cost ..) (fun _ _ _ _ => tweak_cost ..)

/-- The packed chain and message formats can cost two risk units. All other widths cost one. -/
def packedQueryWeight (x : HashInput) : Nat :=
  if x.length = 58 ∨ x.length = 122 then 2 else 1

theorem packedQueryWeight_le (x : HashInput) : packedQueryWeight x ≤ 2 := by
  unfold packedQueryWeight
  split <;> decide

/-- A verification spends at most 173 risk units, including the message digest on a rejection. -/
theorem verify_packed_weight (pk : PublicKeyFields) (m : Message) (s : SignatureFields) :
    QueryCostAtMost (spec := HashSpec) (verifyWithHash pk m s) packedQueryWeight 173 := by
  have tweak d payload (n : Nat) (h : packedQueryWeight (hasherInput pk.parameter (hashDomainAddress d) payload) ≤ n) :
      QueryCostAtMost (spec := HashSpec) (tweakableHashWithHash pk.parameter d payload) packedQueryWeight n :=
    ((isWeightBound_query (spec := HashSpec) packedQueryWeight _).bind (b := 0)
        fun _ => isWeightBound_pure _ _ 0).mono h
  apply verify_by_role pk m s _ 2 2 1 1
  · exact ((isWeightBound_query (spec := HashSpec) packedQueryWeight _).bind (b := 0)
      fun _ => isWeightBound_pure _ _ 0).mono (packedQueryWeight_le _)
  · exact fun _ _ _ => tweak _ _ 2 (packedQueryWeight_le _)
  · intro ends
    unfold leafHashWithHash
    apply tweak
    unfold packedQueryWeight
    rw [Common.XmssCost.hashDomainInput_length, digestsPayload_length]
    decide
  · intro l j left right
    apply tweak
    simp [packedQueryWeight, Common.XmssCost.hashDomainInput_length, nodePayload, littleEndianBytes]

end LeanXmss.Verification
end

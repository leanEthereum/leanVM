module

public import XmssSecurity.Proof.DisclosureGame
import all XmssSecurity.Proof.DisclosureGame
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
    simp [chainInput,thInput,hasherInput,addressBytes,littleEndianBytes,bigEndianBytes,digestInput,framedMessage,context] at len)
  unfold messageDigestWithHash
  exact ((isWeightBound_query (spec := HashSpec) (chainFee p) _).bind (b := 0)
    (fun _ => isWeightBound_pure _ _ 0)).mono (by rw [hz])

private theorem tweak_cost (p : PublicParameter) (d : HashDomain) (payload : HashInput) :
    QueryCostAtMost (spec := HashSpec) (tweakableHashWithHash p d payload) (chainFee p)
      (match d with | .chain .. => 1 | _ => 0) := by
  apply ((isWeightBound_query (spec := HashSpec) (chainFee p) _).bind (b := 0)
    fun _ => isWeightBound_pure _ _ 0).mono
  have free (h : (hashDomainFields d).type ≠ 0) :
      chainFee p (thInput p (hashDomainFields d) payload) = 0 :=
    ordinary p _ fun _ _ => chainInput_ne_other_domain _ _ _ _ _ d payload h
  cases d with
  | chain => exact chainFee_le ..
  | leaf k => exact (free (by decide : (1 : BitVec 8) ≠ 0)).le
  | node n j => exact (free (by decide : (2 : BitVec 8) ≠ 0)).le

private theorem chain_cost (p : PublicParameter) (k : LeafIndex) (i : ChainIndex)
    (start n : Nat) (v : Digest) :
    QueryCostAtMost (spec := HashSpec) (chainWalkWithHash p k i start n v) (chainFee p) n := by
  induction n with
  | zero => trivial
  | succ n ih =>
    unfold chainWalkWithHash at ih ⊢
    rw [walkChain]
    apply ih.bind
    intro _
    split
    · exact tweak_cost p (.chain k i _) _
    · trivial

attribute [local irreducible] chainWalkWithHash leafHashWithHash

private theorem ots_cost (p root : PublicParameter) (k : LeafIndex) (m : Message) (r : Randomizer)
    (vs : ChainIndex → Digest) :
    QueryCostAtMost (spec := HashSpec) (otsLeafWithHash p root k m r vs) (chainFee p) 69 := by
  unfold otsLeafWithHash
  apply (message_cost p root k m r).bind (b := 69)
  intro d
  cases hd : Codeword.decode d with
  | none => trivial
  | some w =>
    apply QueryCostAtMost.bind (a := 69) (b := 0)
    · rw [← verificationChainSteps d w hd]
      exact sequenceCost _ _ _ fun i => chain_cost p k i (w i).val (3-(w i).val) (vs i)
    · intro ends
      unfold leafHashWithHash
      exact (tweak_cost p (.leaf k) _).bind (b := 0) fun _ => isWeightBound_pure _ _ 0

private theorem path_cost (p : PublicParameter) (k : LeafIndex) (path : Fin logLifetime → Digest)
    (h : Nat) (leaf : Digest) :
    QueryCostAtMost (spec := HashSpec) (treeFoldWithHash p k path h leaf) (chainFee p) 0 := by
  induction h with
  | zero => trivial
  | succ h ih =>
    unfold treeFoldWithHash at ih ⊢
    rw [foldPath]
    exact ih.bind (b := 0) fun _ => tweak_cost p (.node _ _) _

attribute [local irreducible] treeFoldWithHash otsLeafWithHash

/-- Every verifier path issues at most 69 physical chain probes. Both rejecting
and accepting paths are included. -/
theorem verify_chain_cost (pk : PublicKeyFields) (m : Message) (s : SignatureFields) :
    QueryCostAtMost (spec := HashSpec) (verifyWithHash pk m s) (chainFee pk.parameter) 69 := by
  unfold verifyWithHash
  apply (ots_cost pk.parameter pk.root s.leafIndex m s.randomizer s.chainValues).bind (b := 0)
  rintro (_ | v)
  · trivial
  · exact (path_cost pk.parameter s.leafIndex s.authenticationPath logLifetime v).bind (b := 0)
      fun _ => isWeightBound_pure _ _ 0

end LeanXmss.Verification
end

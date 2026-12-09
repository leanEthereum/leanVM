module

public import Common.WithHash
public import Common.QueryCost
import XmssSecurity.Proof.HonestWork
import Common.SequenceFin
import all XmssSecurity.Proof.LeafHeaderCost

/-!
# Verification work in the hash-oracle game

The leaf compression takes one hash query. Its input spans eighteen Keccak blocks
when the hash is implemented over the permutation.
-/

public section

namespace LeanXmss.Verification

open HashSig HashSig.OverPermutation Common RandomizerSelection DerivationTable

/-- Price a physical hash query by whether its header is a message header for
the current public parameter. All leaf indices share this accounting. -/
noncomputable def verifierFee (p : PublicParameter) (msg other : Nat) (x : HashInput) : Nat := by
  classical
  exact if ∃ k, header x = leafHeader p k then msg else other

theorem verifierFee_le (p : PublicParameter) (msg other : Nat) (x : HashInput) (limit : Nat)
    (hm : msg ≤ limit) (ho : other ≤ limit) : verifierFee p msg other x ≤ limit := by
  unfold verifierFee
  split <;> assumption

private def domainFee (msg other : Nat) : HashDomain → Nat
  | .message _ => msg
  | _ => other

private theorem fee_at_domain (p : PublicParameter) (d : HashDomain) (v : HashInput) (msg other : Nat) :
    verifierFee p msg other (thInput p (hashDomainFields d) v) = domainFee msg other d := by
  unfold verifierFee
  split
  · rename_i has
    obtain ⟨k,h⟩ := has
    rw [domain_of_header p k d v h]
    rfl
  · rename_i miss
    cases d with
    | message k => exact (miss ⟨k,header_thInput ..⟩).elim
    | _ => rfl

private theorem sequenceCost (weight : HashSig.HashInput → Nat) {α : Type} {n : Nat} (c : Fin n → OracleComp HashSpec α)
    (b : Fin n → Nat) (h : ∀ i, QueryCostAtMost (spec := HashSpec) (c i) weight (b i)) :
    QueryCostAtMost (spec := HashSpec) (sequenceFin c) weight (∑ i, b i) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [Common.sequenceFin_succ, Fin.sum_univ_succ]
    exact (h 0).bind fun _ ↦ (ih (fun i ↦ c i.succ) (fun i ↦ b i.succ)
      (fun i ↦ h i.succ)).bind fun _ ↦ isWeightBound_pure _ _ 0

section
variable (fee : HashInput → Nat) (message chain leaf node : Nat)
/-- Price of one hash at each verifier domain. -/
@[expose] def domainPrice (message chain leaf node : Nat) : HashDomain → Nat
  | .message _ => message
  | .chain _ _ => chain
  | .leaf _ => leaf
  | .node _ _ => node

variable {p : PublicParameter}
variable (priced : ∀ d xs, fee (thInput p (hashDomainFields d) xs) ≤ domainPrice message chain leaf node d)

include priced

private theorem pricedTweak (d : HashDomain) (xs : HashInput) :
    QueryCostAtMost (spec := HashSpec) (tweakableHashWithHash p d xs) fee (domainPrice message chain leaf node d) :=
  ((isWeightBound_query (spec := HashSpec) fee _).bind fun _ ↦ isWeightBound_pure _ _ 0).mono (priced d xs)

private theorem chainCost (k : LeafIndex) (i : ChainIndex)
    (start n : Nat) (v : Digest) :
    QueryCostAtMost (spec := HashSpec) (chainWalkWithHash p k i start n v) fee (n*chain) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    unfold chainWalkWithHash at ih ⊢
    rw [walkChain, Nat.succ_mul]
    apply ih.bind
    intro u
    split
    · exact pricedTweak fee message chain leaf node priced (.chain k _) _
    · trivial

private theorem otsCost (k : LeafIndex) (m : Message)
    (r : Randomizer) (vs : ChainIndex → Digest) :
    QueryCostAtMost (spec := HashSpec) (otsLeafWithHash p k m r vs) fee (message + (69*chain + leaf)) := by
  unfold otsLeafWithHash
  apply (pricedTweak fee message chain leaf node priced (.message k) _).bind (b := 69*chain + leaf)
  intro d
  cases hd : Codeword.decode d with
  | none => trivial
  | some w =>
    apply Common.QueryCostAtMost.bind
    · rw [← HonestWork.verificationChainSteps d w hd, Finset.sum_mul]
      exact sequenceCost _ _ _ fun i ↦ chainCost fee message chain leaf node priced k i (w i).val (3-(w i).val) (vs i)
    · intro ends
      exact (pricedTweak fee message chain leaf node priced (.leaf k) _).bind fun _ ↦ isWeightBound_pure _ _ 0

private theorem pathCost (k : LeafIndex) (siblings : Fin logLifetime → Digest)
    (n : Nat) (v : Digest) :
    QueryCostAtMost (spec := HashSpec) (treeFoldWithHash p k siblings n v) fee (n*node) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    unfold treeFoldWithHash at ih ⊢
    rw [foldPathWith,Nat.succ_mul]
    apply ih.bind
    intro _
    split <;> exact pricedTweak fee message chain leaf node priced (.node _ _) _

omit priced

attribute [local irreducible] treeFoldWithHash

/-- Verification has one message call, at most 69 chain steps, one leaf hash
and at most 32 Merkle nodes. The input weights may use any of these four prices. -/
theorem verifyWithHash_prices (pk : PublicKeyFields) (m : Message) (sig : SignatureFields)
    (prices : ∀ d xs, fee (thInput pk.parameter (hashDomainFields d) xs) ≤ domainPrice message chain leaf node d) :
    QueryCostAtMost (spec := HashSpec) (verifyWithHash (m := OracleComp HashSpec) pk m sig) fee
      ((message + (69*chain + leaf)) + 32*node) := by
  unfold verifyWithHash
  apply (otsCost fee message chain leaf node prices sig.leafIndex m sig.randomizer sig.chainValues).bind
  intro opt
  cases opt with
  | none => trivial
  | some v =>
    exact (pathCost fee message chain leaf node prices sig.leafIndex sig.authenticationPath logLifetime v).bind
      fun _ ↦ isWeightBound_pure _ _ 0

end
/-- Verification charges one message hash and at most 102 other hashes. This
weighted bound includes paths rejected by the codeword check. -/
theorem verifyWithHash_weighted (pk : PublicKeyFields) (m : Message) (sig : SignatureFields) (msg other : Nat) :
    QueryCostAtMost (spec := HashSpec) (verifyWithHash (m := OracleComp HashSpec) pk m sig)
      (verifierFee pk.parameter msg other) (msg + 102*other) := by
  have bound := verifyWithHash_prices (verifierFee pk.parameter msg other) msg other other other pk m sig (by
    intro d xs
    have cost := fee_at_domain pk.parameter d xs msg other
    cases d <;> simpa only [domainFee, domainPrice] using cost.le)
  exact bound.mono (by omega)

/-- On every path, verification makes at most 103 direct hash queries. -/
theorem verifyWithHash_cost (pk : PublicKeyFields) (m : HashSig.Message) (sig : SignatureFields) :
    Common.QueryCostAtMost (spec := HashSpec) (verifyWithHash (m := OracleComp HashSpec) pk m sig) (fun _ ↦ 1) 103 := by
  have eq : verifierFee pk.parameter 1 1 = fun _ ↦ 1 := by funext x; simp only [verifierFee, ite_self]
  rw [← eq]
  exact verifyWithHash_weighted pk m sig 1 1

end LeanXmss.Verification

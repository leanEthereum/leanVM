module

public import XmssSecurity.Proof.ChainSampling
import Common.SequenceFin
import Common.XmssCost
import Common.Codec
import XmssSecurity.SigningFailure.Window

/-!
# Honest operations with installed chain replies

Chain edges return their installed full hash outputs. All other physical hash queries go
to the shared backing oracle. The installed oracle opens a chain at its signed digit and preserves each packed message, leaf and node hash.
-/

public section
namespace LeanXmss.ProgrammedChains
open HashSig HashSig.OverPermutation Verification VerifierWitness OracleSpec OracleComp

abbrev Position := LeafIndex × ChainIndex × ChainStep
abbrev Ends := LeafIndex → ChainIndex → Digest

/-- The value at a codeword digit, including the public endpoint at digit three. -/
@[expose] def opening (u : Position → Digest) (ends : Ends) (k : LeafIndex) (i : ChainIndex)
    (depth : Fin 4) : Digest :=
  if h : depth.val < 3 then u (k,i,⟨_,h⟩) else ends k i

private def key (p : PublicParameter) (u : Position → Digest) (j : Position) : HashInput :=
  chainInput p j.1 j.2.1 j.2.2 (u j)

private theorem uniqueKey (p : PublicParameter) (u : Position → Digest) : Function.Injective (key p u) := by
  rintro ⟨k,i,s⟩ ⟨l,j,t⟩ eq
  obtain ⟨rfl,rfl,rfl,_⟩ := chainInput_inj p eq
  rfl

private def next (u : Position → Digest) (ends : Ends) (a : Position) : Digest :=
  opening u ends a.1 a.2.1 a.2.2.succ

/-- Interpret honest chain addresses from an installed table while forwarding all misses.
Forwarding preserves caching and the full raw replies supplied by the backing oracle. -/
noncomputable def installed (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) : QueryImpl HashSpec (OracleComp HashSpec) := fun x ↦
  match Function.partialInv (key p u) x with
  | some j => pure (SigningFailure.splitOutput.symm (next u ends j,high j))
  | none => oracleHashWithHash x

/-- A query missing all installed inputs goes to the same backing oracle as any other
ordinary hash query. Repeated guesses therefore receive the cached raw answer. -/
theorem installed_miss (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (x : HashInput)
    (miss : ∀ a : Position, chainInput p a.1 a.2.1 a.2.2 (u a) ≠ x) :
    installed p u ends high x = oracleHashWithHash x := by
  have none : ¬ ∃ a, key p u a = x := fun ⟨a,h⟩ ↦ miss a h
  simp [installed, Function.partialInv, none]

/-- At a chain address a wrong predecessor misses every installed chain in the tree. -/
theorem wrong_predecessor (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (k : LeafIndex) (i : ChainIndex) (s : ChainStep)
    (v : Digest) (wrong : u (k,i,s) ≠ v) :
    installed p u ends high (chainInput p k i s v) = oracleHashWithHash (chainInput p k i s v) := by
  apply installed_miss
  rintro ⟨l,j,t⟩ eq
  obtain ⟨rfl,rfl,rfl,hit⟩ := chainInput_inj p eq
  exact wrong hit

/-- Full raw answer on an installed edge, including the high bits omitted by the signer. -/
theorem installed_hit (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (a : Position) :
    installed p u ends high (chainInput p a.1 a.2.1 a.2.2 (u a)) =
      pure (high a ++ opening u ends a.1 a.2.1 a.2.2.succ) := by
  change installed p u ends high (key p u a) = _
  simp only [installed, Function.partialInv_left (uniqueKey p u)]
  rfl

private theorem step (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (k : LeafIndex) (i : ChainIndex) (s : ChainStep) :
    simulateQ (installed p u ends high)
        (tweakableHashWithHash p (.chain k i s) (littleEndianBytes 18 (u (k,i,s)))) =
      pure (next u ends (k,i,s)) := by
  unfold tweakableHashWithHash thWithHash oracleHashWithHash
  rw [simulateQ_bind, simulateQ_HasQuery_query]
  change (installed p u ends high (key p u (k,i,s)) >>= _) = _
  simp only [installed, Function.partialInv_left (uniqueKey p u), pure_bind, simulateQ_pure]
  exact congrArg pure (congrArg Prod.fst (SigningFailure.splitOutput.apply_symm_apply _))

/-- Evaluating a concrete signing chain from its start reads out the value at its digit. -/
theorem chain_opening (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (k : LeafIndex) (i : ChainIndex) (d : Fin 4) :
    simulateQ (installed p u ends high) (chainWalkWithHash p k i 0 d.val (u (k,i,⟨0,by decide⟩))) =
      pure (opening u ends k i d) := by
  have go (n : Nat) (h : n < 4) :
      simulateQ (installed p u ends high) (chainWalkWithHash p k i 0 n (u (k,i,⟨0,by decide⟩))) =
        pure (opening u ends k i ⟨n,h⟩) := by
    induction n with
    | zero => exact simulateQ_pure ..
    | succ n ih =>
      have lt : n < 3 := by omega
      change simulateQ _ (walkChain _ 0 n _ >>= _) = _
      rw [simulateQ_bind]
      change (simulateQ _ (chainWalkWithHash p k i 0 n _) >>= _) = _
      rw [ih (by omega), pure_bind]
      simp only [Nat.zero_add, show n < chainLength - 1 from lt, dite_true]
      rw [show opening u ends k i ⟨n, by omega⟩ = u (k,i,⟨n,lt⟩) by simp [opening, lt]]
      exact step p u ends high k i ⟨n,lt⟩
  exact go d.val d.isLt

/-- The tag in an addressed hash separates each ordinary signer hash from every
physical chain predecessor, independently of its payload. -/
theorem chainInput_ne_other_domain (p : PublicParameter) (k : LeafIndex) (i : ChainIndex)
    (s : ChainStep) (v : Digest) (dom : HashDomain) (xs : HashInput)
    (outside : (domainWords dom).type ≠ 0) :
    chainInput p k i s v ≠ hasherInput p (hashDomainAddress dom) xs := by
  intro eq
  simp only [chainInput, hasherInput, List.append_assoc, List.append_cancel_left_eq] at eq
  have addr := (List.append_inj eq (by simp [Common.XmssCost.hashDomainAddress_length])).1
  exact outside (congrArg XmssSecurity.TweakFields.type (domainWords_eq_of_address_eq addr)).symm

theorem installed_structural (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (dom : HashDomain) (xs : HashInput)
    (outside : (domainWords dom).type ≠ 0) :
    simulateQ (installed p u ends high) (tweakableHashWithHash p dom xs) =
      (tweakableHashWithHash p dom xs : OracleComp HashSpec Digest) := by
  have miss : ¬ ∃ pos, key p u pos = hasherInput p (hashDomainAddress dom) xs := by
    rintro ⟨⟨k,i,s⟩, eq⟩
    exact chainInput_ne_other_domain p k i s _ dom xs outside eq
  unfold tweakableHashWithHash thWithHash oracleHashWithHash
  rw [simulateQ_bind, simulateQ_HasQuery_query]
  simp only [installed, Function.partialInv, miss, dite_false, simulateQ_pure]
  rfl

/-- The packed message digest uses 122 bytes, whereas a chain step uses 58. -/
theorem installed_message (p root : Digest) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (k : LeafIndex) (m : Message) (rho : Randomizer) :
    simulateQ (installed p u ends high) (messageDigestWithHash p root k m rho) =
      (messageDigestWithHash p root k m rho : OracleComp HashSpec Digest) := by
  have miss (a : Position) : chainInput p a.1 a.2.1 a.2.2 (u a) ≠ digestInput rho p root m k := by
    intro eq
    have hlen := congrArg List.length eq
    simp [chainInput, hasherInput, hashDomainAddress, address, littleEndianBytes, bigEndian,
      digestInput, framedMessage, context] at hlen
  simp only [messageDigestWithHash, oracleHashWithHash, simulateQ_bind, simulateQ_HasQuery_query,
    simulateQ_pure, installed_miss p u ends high _ miss]

end LeanXmss.ProgrammedChains
end

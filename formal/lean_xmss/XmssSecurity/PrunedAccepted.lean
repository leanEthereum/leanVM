module

public import XmssSecurity.PrunedSigningCache
import XmssSecurity.PrunedOracle
import XmssSecurity.PrunedSetup
import XmssSecurity.Proof.VerifierWitness
import XmssSecurity.Proof.Bridge.Seed
import XmssSecurity.Proof.PackedCollisionWitness

/-! # Noncanonical submissions in the packed range signing game

An accepted submission with an altered opening or sibling identifies an eligible site in the final
cache.
-/

public section
namespace LeanXmss.Pruned
open HashSig HashSig.OverPermutation Verification VerifierWitness OracleComp OracleSpec Common
open DeterministicSigning
open scoped ENNReal

/-- The submitted leaf is real, the sibling path is authentic, and every WOTS
opening is the setup chain value at the digit selected by the submitted digest. -/
@[expose] def canonicalSubmission (r : LeafRange) (p : PublicParameter) (ref : RangeReference)
    (h : Hash) (f : Forgery) : Prop :=
  let s := f.signature.fields
  ∃ d, Codeword.decode (output h
      (messageInput p (ref.nodes logLifetime 0) s.leafIndex f.message s.randomizer)) = some d ∧
    (r.Contains s.leafIndex) ∧
    (∀ l : Fin logLifetime,
        s.authenticationPath l = ref.nodes l.val (s.leafIndex.val / 2^l.val ^^^ 1)) ∧
    ∀ i, s.chainValues i = ref.chains s.leafIndex i (d i).val

/-- Keep all leaf and parent sites and the chain selected by the submitted digest. -/
@[expose] def selectedInput (ref : RangeReference) (r : LeafRange) (p : PublicParameter)
    (s : SignatureFields) (w : HashOutput) (site : StructuralSite) (x : HashInput) : Prop :=
  ref.eligibleInput r p site x ∧
      XmssSecurity.Bridge.selectedSite (ref.selectedChain s (truncateHash w)) site

-- Identify byte fields and the corresponding cached values through the signing handler.
set_option backward.isDefEq.respectTransparency false in
private theorem cached_witness (r : LeafRange) (p root : Digest)
    (starts : LeafIndex → ChainIndex → Digest) (missing : NodeTable)
    (c before last : HashSpec.QueryCache) (f : Forgery)
    (resolved : Resolves c (setupNode r p starts missing logLifetime 0) root)
    (older : c ≤ before)
    (verified : (true,last) ∈ support ((simulateQ HashSpec.romImpl
      (liftM (verifyWithHash (m := OracleComp HashSpec) ⟨root,p⟩ f.message f.signature.fields) :
       OracleComp (unifSpec + HashSpec) Bool)).run before)) :
    let ref := setupReference r p starts missing (fun x => (c x).getD 0)
    canonicalSubmission r p ref (fun x => (last x).getD 0) f ∨
      SiteMatch p (selectedInput ref r p f.signature.fields
          ((last (messageInput p (ref.nodes logLifetime 0)
        f.signature.fields.leafIndex f.message f.signature.fields.randomizer)).getD 0)) ref.digest
            last := by
  intro ref
  let h : Hash := fun x => (last x).getD 0
  have grows : c ≤ last := older.trans (le_of_mem_support_run _ _ verified)
  have rootEq : ref.nodes logLifetime 0 = root :=
    resolved.eval (fun x => (c x).getD 0) (fun x w hw => by simp [hw])
  obtain ⟨accept,seen⟩ := replay_reads h _ before verified
      (fun x w hw => by change last x = some w at hw; simp [h,hw])
  rw [← rootEq] at accept seen
  apply (ref.accepted_or_match r p h f.message f.signature.fields ?_ accept).imp_right
  · rintro ⟨x,read,s,addr,eligible,eq⟩
    exact ⟨x,s,h x,addr,eligible,seen x read,eq⟩
  · intro k inside i n hn
    have known := setup_resolves_openings r p starts missing c root resolved k inside (fun _ => n)
        (fun _ => hn)
    rw [XmssSecurity.Bridge.sequenceFin_eq] at known
    have replay := (known.of_sequenceFin i).eval h (fun x w hw => by simp [h,grows hw])
    change simulateQ h (chainWalkWithHash p k i 0 n (starts k i)) = _ at replay
    rw [eval_walk] at replay
    exact replay

/-- A noncanonical accepted submission produces a cached match at a selected site. -/
theorem noncanonical_selected (r : LeafRange) (p : PublicParameter) (key : List UInt8)
    (starts : LeafIndex → ChainIndex → Digest) (missing : NodeTable) (a : PublicKey → RangeClient)
    (z : RangeReference × (Forgery × Bool) × HashSpec.QueryCache)
    (support : z ∈ support (observedSubmission r p key starts missing a))
    (won : z.2.1.2 = true ∧ ¬canonicalSubmission r p z.1 (fun x => (z.2.2 x).getD 0) z.2.1.1) :
    let f := z.2.1.1
    let word := (z.2.2 (messageInput p (z.1.nodes logLifetime 0) f.signature.fields.leafIndex
      f.message f.signature.fields.randomizer)).getD 0
    SiteMatch p (selectedInput z.1 r p f.signature.fields word) z.1.digest z.2.2 := by
  obtain ⟨accepted,noncanonical⟩ := won
  rw [observedSubmission, mem_support_structuralExperiment] at support
  obtain ⟨⟨root,c⟩,setup,⟨⟨f,ok⟩,last⟩,run,rfl⟩ := support
  dsimp only at accepted noncanonical ⊢
  subst ok
  simp only [bind_pure_comp] at run
  simp only [simulateQ_bind,StateT.run_bind,mem_support_bind_iff] at run
  obtain ⟨⟨submitted,before⟩,client,rest⟩ := run
  simp only [simulateQ_map, StateT.run_map, support_map,Set.mem_image] at rest
  obtain ⟨⟨ok,last'⟩,verified,matchResult⟩ := rest
  change ((submitted,ok),last') = ((f,true),last) at matchResult
  cases matchResult
  rw [PublicKeyFields.toPublicKey_fields] at verified
  have resolved : Resolves c (setupNode r p starts missing logLifetime 0) root :=
    resolves_of_hash_run _ ∅ setup
  exact (cached_witness r p root starts missing c before last f resolved
    (le_of_mem_support_run _ _ client) verified).resolve_left noncanonical

end LeanXmss.Pruned
end

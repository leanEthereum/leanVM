module

public import XmssSecurity.Proof.PackedStructural
public import XmssSecurity.Proof.PackedOpenings
import all Common.WithHash
import all XmssSecurity.Proof.PackedStructural
import all XmssSecurity.Proof.PackedOpenings
public import XmssSecurity.Proof.OpeningRead
import all XmssSecurity.Proof.VerifierWitness
import all XmssSecurity.Proof.ConsistentQueryBound

/-!
# Canonical inputs in the packed tree's setup cache

Key generation computes leaves from the chain endpoints. Replaying the supported
setup fixes the two child digests at every parent. Every stored byte string is
therefore the canonical input at its site, including when two digest values coincide.
-/

public section
namespace XmssSecurity.Bridge
set_option backward.isDefEq.respectTransparency false
open OracleComp OracleSpec Common LeanXmss.VerifierWitness LeanXmss.ProgrammedChains

/-- A newly cached entry arose from a read on the supported execution. -/
theorem read_of_insert {α : Type} (h : Hash) (x : OracleComp HashSpec α)
    (c : HashSpec.QueryCache) {z : α × HashSpec.QueryCache}
    (run : z ∈ support ((simulateQ HashSpec.romImpl (liftM x : OracleComp OracleWorld α)).run c))
    (ext : ∀ t w, z.2 t = some w → h t = w) (t : HashInput) (w : HashOutput)
    (cold : c t = none) (stored : z.2 t = some w) : Read h t x := by
  induction x using OracleComp.inductionOn generalizing c z with
  | pure a =>
    have eq : z = (a,c) := by simpa using run
    subst z
    cases cold.symm.trans stored
  | query_bind s k ih =>
    rw [liftM_bind,simulateQ_bind,StateT.run_bind,mem_support_bind_iff] at run
    obtain ⟨mid,step,tail⟩ := run
    change mid ∈ support ((simulateQ HashSpec.romImpl (hq (hs := HashSpec) s)).run c) at step
    rw [run_hq] at step
    rw [Read,tableQueryLog_query_bind,List.mem_cons]
    by_cases same : t = s
    · subst t; exact Or.inl rfl
    · right
      have chosen := ext s mid.1 ((le_of_mem_support_run _ _ tail) (le_of_mem_support_roStep s c step).2)
      rw [chosen]
      apply ih mid.1 mid.2 tail ext _ stored
      have hstep : mid ∈ support ((HashSpec.romImpl (.inr s)).run c) := by rwa [romImpl_inr_run]
      rcases romImpl_step _ _ hstep with eq | ⟨t',v,addr,_,eq⟩
      · simpa only [eq] using cold
      · cases addr
        simpa [eq,same] using cold

/-- The chain precursor comes from its uniform table. Leaf and parent payloads come
from the endpoint tree, evaluated at the fixed completion of the setup cache. -/
noncomputable def canonicalInput (h : Hash) (p : PublicParameter) (u : Position → Digest)
    (ends : Ends) : StructuralSite → HashInput
  | .chain k i s => chainInput p k i s (u (k,i,s))
  | .leaf k => leafInput p k (ends k)
  | .node l j => tweakableHashInput p (.merkle l j) (Concrete.nodePayload
      (simulateQ h (endpointNode p ends l.val (Concrete.childNode j false)))
      (simulateQ h (endpointNode p ends l.val (Concrete.childNode j true))))

theorem canonicalInput_atSite (h : Hash) (p : PublicParameter) (u : Position → Digest)
    (ends : Ends) (s : StructuralSite) : AtSite p s (canonicalInput h p u ends s) := by
  cases s with
  | chain => exact chain_atSite ..
  | leaf => exact leaf_atSite ..
  | node level parent =>
    simp only [canonicalInput, ← node_input, ← LeanXmss.hasherInput_hashDomainAddress]
    exact node_atSite ..

private theorem only_tweak (h : Hash) (p : PublicParameter) (d : HashDomain) (xs x : HashInput)
    (read : Read h x (Concrete.tweakableHash (m := OracleComp HashSpec) p d xs)) : x = tweakableHashInput p d xs :=
  digest_read h _ x read

private theorem canonical_of_read (h : Hash) (p : PublicParameter) (u : Position → Digest)
    (ends : Ends) (n : Nat) (j : MerkleNode) (x : HashInput)
    (read : Read h x (endpointNode p ends n j)) :
    ∃ s, x = canonicalInput h p u ends s := by
  induction n generalizing j with
  | zero =>
    refine ⟨.leaf j, ?_⟩
    rw [canonicalInput, leafInput, LeanXmss.hasherInput_hashDomainAddress, leaf_input]
    exact only_tweak h p (.leaf j) _ x read
  | succ n ih =>
    rw [endpointNode,read_bind] at read
    obtain left | right := read
    · exact ih _ left
    obtain right | atNode := (read_bind ..).mp right
    · exact ih _ right
    split at atNode
    · next lt => exact ⟨.node ⟨n,lt⟩ j,only_tweak h p (.merkle ⟨n,lt⟩ j) _ x atNode⟩
    · simp [Read] at atNode

/-- Every entry in a supported setup cache came from evaluating the canonical tree. -/
theorem canonical_of_entry (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (root : Digest) (c : QueryCache HashSpec)
    (run : (root,c) ∈ support ((simulateQ randomOracle (endpointNode p ends treeHeight Concrete.rootNode)).run ∅))
    (x : HashInput) (w : HashOutput) (stored : c x = some w) :
    ∃ s, x = canonicalInput (Concrete.replayHash c) p u ends s := by
  have world : (root,c) ∈ support ((simulateQ HashSpec.romImpl
      (liftM (endpointNode p ends treeHeight Concrete.rootNode) : OracleComp OracleWorld Digest)).run ∅) := by
    rw [show HashSpec.romImpl = romImpl from rfl, simulate_lift_hash]
    exact run
  have read := read_of_insert (Concrete.replayHash c) _ ∅ world
    (fun y v entry => by change c y = some v at entry; simp [Concrete.replayHash,entry]) x w rfl stored
  exact canonical_of_read _ p u ends _ _ x read

/-- At the start of the packed adversary's run, setup has inserted no noncanonical
input at any structural site. This holds for every assignment of target digests. -/
theorem packed_setup_clean (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (root : Digest) (c : QueryCache HashSpec)
    (run : (root,c) ∈ support ((simulateQ randomOracle (endpointNode p ends treeHeight Concrete.rootNode)).run ∅))
    (targets : StructuralSite → Digest) :
    ¬ CacheHit p (canonicalInput (Concrete.replayHash c) p u ends) targets c := by
  rintro ⟨x,s,w,site,ne,stored,_⟩
  obtain ⟨s',eq⟩ := canonical_of_entry p u ends root c run x w stored
  have loc := canonicalInput_atSite (Concrete.replayHash c) p u ends s'
  rw [← eq] at loc
  exact ne (eq.trans (congrArg _ (structuralSite_unique loc site)))

end XmssSecurity.Bridge
end

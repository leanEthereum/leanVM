module

public import XmssSecurity.Proof.PackedSignedPartner
public import XmssSecurity.Proof.PackedCanonicalEntries
public import XmssSecurity.Proof.PackedStructureReads
public import XmssSecurity.Proof.PackedTreeTargets
import all XmssSecurity.Proof.PackedObservedForgery
import all XmssSecurity.Proof.PackedTreeTargets
import all XmssSecurity.Proof.PackedForgeryWitness
import all XmssSecurity.Proof.PackedSetupCache
import all XmssSecurity.Proof.PackedReplay
import all XmssSecurity.Proof.PackedOpenings
import all XmssSecurity.Proof.ProgrammedChains
import all XmssSecurity.Proof.VerifierWitness
import all XmssSecurity.Proof.ConsistentQueryBound

/-! # A structural witness creates a physical cache hit against a fixed setup target -/

public section
namespace XmssSecurity.Bridge
open Seeded OracleComp OracleSpec Common LeanXmss.ProgrammedChains LeanXmss.VerifierWitness
set_option backward.isDefEq.respectTransparency false

/-- Each target is evaluated once from the setup cache and the independently installed chain. -/
noncomputable def packedCollisionTarget (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (c : HashSpec.QueryCache) (s : StructuralSite) : Digest :=
  let h := Concrete.replayHash c
  output (h.compose (installed p u ends high)) (canonicalInput h p u ends s)

private theorem raw_miss (back : Hash) (p : PublicParameter) (u : Position → Digest)
    (ends : Ends) (high : Position → BitVec 112) (x : HashInput)
    (miss : ∀ a : Position, chainInput p a.1 a.2.1 a.2.2 (u a) ≠ x) :
    (back.compose (installed p u ends high)) x = back x := by
  change simulateQ back (installed p u ends high x) = back x
  rw [installed_miss p u ends high x miss]
  exact simulateQ_HasQuery_query back x

private theorem stored_same (back : Hash) (p : PublicParameter) (u : Position → Digest)
    (ends : Ends) (high : Position → BitVec 112) (c : HashSpec.QueryCache) (x : HashInput)
    (agrees : c.AgreesWithFn back) (stored : ∃ w, c x = some w) :
    (back.compose (installed p u ends high)) x = ((Concrete.replayHash c).compose (installed p u ends high)) x := by
  by_cases known : ∃ a : Position, chainInput p a.1 a.2.1 a.2.2 (u a) = x
  · obtain ⟨a,rfl⟩ := known
    change simulateQ back _ = simulateQ (Concrete.replayHash c) _
    rw [installed_hit p u ends high a,simulateQ_pure,simulateQ_pure]
  · have miss := not_exists.mp known
    rw [raw_miss _ _ _ _ _ x miss,raw_miss _ _ _ _ _ x miss]
    obtain ⟨w,hw⟩ := stored
    simp [agrees hw,Concrete.replayHash,hw]

private def Located (s : StructuralSite) : Prop :=
  match s with
  | .chain .. | .leaf .. => True
  | .node l j => j.val < 2^(32-(l.val+1))

private theorem target_fixed (back : Hash) (p : PublicParameter) (u : Position → Digest)
    (ends : Ends) (high : Position → BitVec 112) (root : Digest) (c : HashSpec.QueryCache)
    (setup : (root,c) ∈ support ((simulateQ randomOracle (endpointNode p ends treeHeight Concrete.rootNode)).run ∅))
    (agrees : c.AgreesWithFn back) (s : StructuralSite) (whereAt : Located s) :
    output (back.compose (installed p u ends high)) (canonicalInput (Concrete.replayHash c) p u ends s) =
      packedCollisionTarget p u ends high c s := by
  apply congrArg (fun w : HashOutput => w.extractLsb' 0 144)
  cases s with
  | chain k i t =>
    change simulateQ back (installed p u ends high (chainInput p k i t (u (k,i,t)))) =
      simulateQ (Concrete.replayHash c) (installed p u ends high (chainInput p k i t (u (k,i,t))))
    rw [installed_hit p u ends high (k,i,t),simulateQ_pure,simulateQ_pure]
  | leaf k => exact stored_same _ _ _ _ _ c _ agrees (packed_recorded_leaf p u ends root c setup k)
  | node l j => exact stored_same _ _ _ _ _ c _ agrees (packed_recorded_parent p u ends root c setup l j whereAt)

/-- The checker charges chain collisions only at the preselected opening.
Leaf and tree collisions remain eligible at all sites. -/
@[expose] def selectedSite (i : ChainIndex) : StructuralSite → Prop
  | .chain _ j _ => j = i
  | _ => True

private theorem addressed (p : PublicParameter) (root : Digest) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (c : HashSpec.QueryCache) (back : Hash)
    (setup : (root,c) ∈ support ((simulateQ randomOracle (endpointNode p ends treeHeight Concrete.rootNode)).run ∅))
    (agrees : c.AgreesWithFn back) (m : Message) (sig : LeanXmss.SignatureFields) (d : Encoding) :
    let k := sig.leafIndex
    let h := back.compose (installed p u ends high)
    let path := fun l : MerkleLevel => evalWithAnswerFn (Concrete.replayHash c) (endpointNode p ends l.val (Concrete.authenticationPathNode k l))
    LeanXmss.Codeword.decode (output h (messageInput p root k m sig.randomizer)) = some d →
    StructuralHit h p sig d (fun i => u (k,i,⟨0,by decide⟩)) path →
    ∃ x site, selectedSite (mismatchIndex sig.chainValues (fun i ↦ opening u ends k i (d i))) site ∧
      Located site ∧ AtSite p site x ∧ Hit h x (canonicalInput (Concrete.replayHash c) p u ends site) ∧
      Read h x (LeanXmss.Verification.verifyWithHash ⟨root,p⟩ m sig) := by
  intro k h path dec hit
  obtain ⟨leaf,chain,node⟩ := packed_verify_reads h ⟨root,p⟩ m sig d dec
  have full : (fun i => walk h p k i 0 3 (u (k,i,⟨0,by decide⟩))) = ends k :=
    funext fun i => walk_table back p u ends high k i (⟨3,by decide⟩ : Digit)
  rcases hit with ⟨l,lt,coll⟩ | coll | ⟨i,chosen,j,short,coll⟩
  · let level : MerkleLevel := ⟨l,lt⟩
    rw [full,packed_path_target p u ends high root c back setup agrees k level] at coll
    refine ⟨_,.node level (packedParent k level),trivial,reachable k _ (by have := level.isLt; change level.val < 32 at this; omega),?_,coll,node l lt⟩
    unfold pathInput
    split <;> exact node_atSite p level (packedParent k level) _ _
  · rw [full] at coll
    exact ⟨_,.leaf k,trivial,trivial,leaf_atSite ..,coll,leaf⟩
  · let t : ChainStep := ⟨(d i).val+j.val,short⟩
    have op := walk_table back p u ends high k i (⟨t.val,Nat.lt_trans short (by decide : 3 < 4)⟩ : Digit)
    change walk h p k i 0 ((d i).val+j.val) (u (k,i,⟨0,by decide⟩)) = _ at op
    simp only [opening,short,dite_true,t] at op
    rw [op] at coll
    refine ⟨_,.chain k i t,?_,trivial,chain_atSite ..,coll,chain i j j.isLt short⟩
    apply chosen.trans
    apply congrArg (mismatchIndex sig.chainValues)
    exact funext fun idx => walk_table back p u ends high k idx (d idx)

/-- A collision exhibited by a surviving verifier run uses an actual backing entry;
the target digest is the one fixed at setup for that unique site. -/
theorem packed_structural_witness_selected (p : PublicParameter) (root : Digest) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (c last : HashSpec.QueryCache)
    (setup : (root,c) ∈ support ((simulateQ randomOracle (endpointNode p ends treeHeight Concrete.rootNode)).run ∅))
    (ext : c ≤ last) (m : Message) (sig : LeanXmss.SignatureFields) (d : Encoding) :
    let k := sig.leafIndex
    let back := Concrete.replayHash last
    let h := back.compose (installed p u ends high)
    let path := fun l : MerkleLevel => evalWithAnswerFn (Concrete.replayHash c) (endpointNode p ends l.val (Concrete.authenticationPathNode k l))
    LeanXmss.Codeword.decode (output h (messageInput p root k m sig.randomizer)) = some d →
    StructuralHit h p sig d (fun i => u (k,i,⟨0,by decide⟩)) path →
    (∀ t, Read h t (LeanXmss.Verification.verifyWithHash ⟨root,p⟩ m sig) →
      (∀ j : Position, chainInput p j.1 j.2.1 j.2.2 (u j) ≠ t) → last t = some (back t)) →
    ∃ x site w, selectedSite (mismatchIndex sig.chainValues (fun i ↦ opening u ends k i (d i))) site ∧
      AtSite p site x ∧ x ≠ canonicalInput (Concrete.replayHash c) p u ends site ∧
      last x = some w ∧ w.extractLsb' 0 144 = packedCollisionTarget p u ends high c site := by
  intro k back h path dec hit reads
  have agrees : c.AgreesWithFn back := by
    intro t w hw
    simp [back,Concrete.replayHash,ext hw]
  obtain ⟨x,s,chosen,whereAt,loc,⟨ne,same⟩,seen⟩ := addressed p root u ends high c back setup agrees m sig d dec hit
  have miss : ∀ j : Position, chainInput p j.1 j.2.1 j.2.2 (u j) ≠ x := by
    intro j eq
    have addr := chain_atSite p j.1 j.2.1 j.2.2 (u j)
    rw [eq] at addr
    cases structuralSite_unique loc addr
    exact ne eq.symm
  refine ⟨x,s,back x,chosen,loc,ne,reads x seen miss,?_⟩
  exact (congrArg (fun w : HashOutput => w.extractLsb' 0 144) (raw_miss back p u ends high x miss)).symm.trans
    (same.trans (target_fixed back p u ends high root c setup agrees s whereAt))

/-- Forgetting the selected index yields a collision in the whole backing cache. -/
theorem packed_structural_witness_cached (p : PublicParameter) (root : Digest) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (c last : HashSpec.QueryCache)
    (setup : (root,c) ∈ support ((simulateQ randomOracle (endpointNode p ends treeHeight Concrete.rootNode)).run ∅))
    (ext : c ≤ last) (m : Message) (sig : LeanXmss.SignatureFields) (d : Encoding) :
    let k := sig.leafIndex
    let back := Concrete.replayHash last
    let h := back.compose (installed p u ends high)
    let path := fun l : MerkleLevel => evalWithAnswerFn (Concrete.replayHash c) (endpointNode p ends l.val (Concrete.authenticationPathNode k l))
    LeanXmss.Codeword.decode (output h (messageInput p root k m sig.randomizer)) = some d →
    StructuralHit h p sig d (fun i => u (k,i,⟨0,by decide⟩)) path →
    (∀ t, Read h t (LeanXmss.Verification.verifyWithHash ⟨root,p⟩ m sig) →
      (∀ j : Position, chainInput p j.1 j.2.1 j.2.2 (u j) ≠ t) → last t = some (back t)) →
    CacheHit p (canonicalInput (Concrete.replayHash c) p u ends) (packedCollisionTarget p u ends high c) last := by
  intro k back h path dec hit reads
  obtain ⟨x,site,w,_,rest⟩ := packed_structural_witness_selected p root u ends high c last setup ext m sig d dec hit reads
  exact ⟨x,site,w,rest⟩

/-- The two recorded cache events cover every win with a surviving verification.
Both concern the same final oracle cache and signing log. -/
theorem packed_win_cache_cases (pk : PublicKey) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (rnd : RandomizerOutputs) (a : Adversary)
    (c last : HashSpec.QueryCache) (f : Forgery) (ok : Bool) (st : DisclosureState)
    (setup : (pk.root,c) ∈ support ((simulateQ randomOracle (endpointNode pk.parameter ends treeHeight Concrete.rootNode)).run ∅))
    (hz : (some ((f,ok),st),last) ∈ support ((simulateQ HashSpec.romImpl
      (observePacked pk.parameter u ends high (signingContext pk.parameter pk.root ends rnd c) a)).run c))
    (won : transcriptWin (f,ok) st.log = true) :
    SigningTranscript.Valid st.log ∧ (CacheHit pk.parameter (canonicalInput (Concrete.replayHash c) pk.parameter u ends)
      (packedCollisionTarget pk.parameter u ends high c) last ∨ PackedSignedPartner pk.parameter pk.root st.log last) := by
  obtain ⟨valid,witness⟩ := packed_observed_witness pk u ends high rnd a c last f ok st setup hz won
  refine ⟨valid,?_⟩
  obtain ⟨d,dec,hit⟩ | pair := packedWitness_cases _ _ _ _ _ _ _ _ _ witness
  · have reads := (packed_supported_history _ _ _ _ _ _ _ _ _ _ _ hz).2.2.2
    exact Or.inl (packed_structural_witness_cached _ _ _ _ _ _ _ setup (le_of_mem_support_run _ _ hz)
      _ (toRealSig f.leafIndex f.signature) d dec hit (fun t ht => (reads t ht).2))
  · exact Or.inr pair

end XmssSecurity.Bridge
end

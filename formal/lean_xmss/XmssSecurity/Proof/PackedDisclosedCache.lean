module

public import XmssSecurity.Proof.PackedSigningTransition
public import XmssSecurity.Proof.PackedTranscriptRisk
import all XmssSecurity.Proof.PackedSigningTransition
import all XmssSecurity.Proof.PackedFirstCredit
import all XmssSecurity.Proof.PackedSelection
import all XmssSecurity.Proof.PackedProbeMean
import all XmssSecurity.Proof.PackedTranscriptRisk
import all XmssSecurity.Proof.VisibleChains
import all XmssSecurity.Proof.SigningDisclosure
import all XmssSecurity.Proof.PackedDigest

/-! # Disclosed chain depths for accepted packed message entries -/

public section
namespace XmssSecurity.Bridge.PackedAccounting
open OracleComp OracleSpec Common PackedSelection LeanXmss.ProgrammedChains
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Every accepted message word in the backing cache can be verified using disclosed suffixes. -/
def Covered (p root : Digest) (d : Depths) (c : HashSpec.QueryCache) : Prop :=
  ∀ k m r w, c (Concrete.encodingHashInput p root k m r) = some w → w ∈ accepted →
    ∀ i, d k i ≤ TargetSum.digestEncoding (w.extractLsb' 0 144) i

/-- Endpoint key generation stores only structural inputs. -/
theorem covered_setup (pk : PublicKey) (ends : Ends) (c : HashSpec.QueryCache)
    (setup : (pk.root,c) ∈ support
      ((simulateQ randomOracle (endpointNode pk.parameter ends treeHeight Concrete.rootNode)).run ∅)) :
    Covered pk.parameter pk.root initialDepths c := by
  intro k m r w entry acceptedWord
  have empty := setup_accepted_empty pk.parameter (fun _ => 0) ends pk.root c setup k
  have mem : Concrete.encodingHashInput pk.parameter pk.root k m r ∈
      acceptedAddresses (leafHeader pk.parameter pk.root k) c := ⟨header_input ..,w,entry,acceptedWord⟩
  rw [empty] at mem
  exact False.elim mem

/-- Every successful scan discloses the only accepted entry it can add. A failed
or repeated request also preserves coverage of the cache at its new depths. -/
theorem covered_sign (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (ctx : SigningContext) (r : SignRequest) (d : Depths) (c : HashSpec.QueryCache)
    (ok : Covered p ctx.root d c) (z : (Option Signature × Depths) × HashSpec.QueryCache)
    (run : z ∈ support ((simulateQ HashSpec.romImpl (signerStep p u ends ctx r d)).run c)) :
    Covered p ctx.root z.1.2 z.2 := by
  rw [sign_map,simulateQ_map,StateT.run_map,replay_backing] at run
  rw [eq_scan p ctx.root r.leafIndex r.message _ _ _,simulateQ_map,StateT.run_map] at run
  simp only [support_map,Set.mem_image] at run
  obtain ⟨_,⟨step,scan,rfl⟩,rfl⟩ := run
  have lookup := (randomOracle.Partners.stopped_cache _ _ _ _ scan).2.2
  intro k m rho w entry valid i
  rcases lookup _ w entry valid with old | ⟨base,chosen,same⟩
  · have was := ok k m rho w old valid i
    cases eq : step.1 with
    | none => simpa [decode,reply,eq] using was
    | some v =>
      obtain ⟨r',word⟩ := v
      exact (disclose_le d r.leafIndex _ k i).trans was
  · obtain ⟨_,_,leaf,_,_⟩ := Concrete.encodingHashInput_inj same
    subst k
    simp [chosen,decode,reply,disclose]

private theorem covered_insert_rejected (p root : Digest) (depth : Depths) (c : HashSpec.QueryCache)
    (ok : Covered p root depth c) (x : HashInput) (w : HashOutput) (reject : w ∉ accepted) :
    Covered p root depth (c.cacheQuery x w) := by
  intro k m r value found valid
  by_cases same : Concrete.encodingHashInput p root k m r = x
  · rw [same, QueryCache.cacheQuery_self, Option.some_inj] at found
    exact False.elim (reject (found ▸ valid))
  · rw [QueryCache.cacheQuery_of_ne _ _ same] at found
    exact ok k m r value found valid

private theorem visible_cases (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (depth : Depths) (x : HashInput) :
    visibleReply p u ends high depth x = LeanXmss.Verification.oracleHashWithHash x ∨
      ∃ w, visibleReply p u ends high depth x = pure w := by
  unfold visibleReply
  split
  · exact Or.inl rfl
  · split
    · split
      · exact Or.inr ⟨_,rfl⟩
      · exact Or.inl rfl
    · exact Or.inl rfl

/-- One visible hash call from a covered cache can lose coverage only on a fresh
accepted word. The estimate includes inputs chosen at exposed chain positions. -/
theorem pr_uncovered_hash (p root : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (depth : Depths) (x : HashInput) (c : HashSpec.QueryCache)
    (ok : Covered p root depth c) :
    Pr{let z ← backed (simulateQ (atTable u) (maskedHash p ends high depth x)) c}[
      ¬ Covered p root depth z.2] ≤ Pr{let w ← $ᵗ HashOutput}[w ∈ accepted] := by
  have reply : simulateQ (atTable u) (maskedHash p ends high depth x) =
      simulateQ backing (visibleReply p u ends high depth x) := by
    unfold maskedHash
    rw [simulateQ_bind,run_cells,pure_bind,ordinary_atTable]
    exact congrArg (simulateQ backing) (physicalProbe_reply ..)
  rw [reply]
  rcases visible_cases p u ends high depth x with qry | ⟨w,pureReply⟩
  · rw [qry]
    unfold backed
    rw [replay_backing]
    change Pr{let z ← (simulateQ randomOracle (liftM (HashSpec.query x))).run c}[¬ Covered p root depth z.2] ≤ _
    rw [simulateQ_spec_query]
    cases hx : c x with
    | some w =>
      rw [QueryImpl.withCaching_run_some _ hx]
      rw [prEvent_eq_zero_of_forall_mem_support _ _ (by intro z hz; rw [support_pure, Set.mem_singleton_iff] at hz; subst z; exact not_not_intro ok)]
      exact bot_le
    | none =>
      rw [QueryImpl.withCaching_run_none _ hx,prEvent_map]
      apply prEvent_mono _ _ _
      intro w bad
      by_contra reject
      exact bad (covered_insert_rejected p root depth c ok x w reject)
  · rw [pureReply,simulateQ_pure]
    change Pr{let z ← (pure (w,c) : ProbComp _)}[¬ Covered p root depth z.2] ≤ _
    rw [prEvent_eq_zero_of_forall_mem_support _ _ (by intro z hz; rw [support_pure, Set.mem_singleton_iff] at hz; subst z; exact not_not_intro ok)]
    exact bot_le

end XmssSecurity.Bridge.PackedAccounting
end

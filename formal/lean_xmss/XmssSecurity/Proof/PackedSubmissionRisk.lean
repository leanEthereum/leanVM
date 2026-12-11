module

public import XmssSecurity.Proof.PackedSelectedVerifier
public import XmssSecurity.Proof.PackedSelectedWitness
public import XmssSecurity.Proof.PackedTranscriptRisk
import all XmssSecurity.Proof.PackedSelectedVerifier
import all XmssSecurity.Proof.PackedSelectedCache
import all XmssSecurity.Proof.PackedSelectedWitness
import all XmssSecurity.Proof.PackedTranscriptRisk
import all XmssSecurity.Proof.PackedProbeMean
import all XmssSecurity.Proof.PackedClient
import all XmssSecurity.Proof.PackedHistory
import all XmssSecurity.Proof.PackedReplay
import all XmssSecurity.Proof.PackedRecordedHit
import all XmssSecurity.Proof.PackedObservedForgery
import all XmssSecurity.Proof.PackedMaskedRisk

/-! # Probability of a selected collision after forgery submission -/

public section
namespace XmssSecurity.Bridge.PackedAccounting
open OracleComp OracleSpec Common Common.SufCma Seeded LeanXmss.ProgrammedChains LeanXmss.VerifierWitness
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

private theorem live_mono {p root : PublicParameter} {honest : StructuralSite → HashInput}
    {target : StructuralSite → Digest} {log : PackedLog} {c d : HashSpec.QueryCache} (le : c ≤ d)
    (hit : liveHit p root honest target log c) : liveHit p root honest target log d := by
  obtain ⟨valid,struct | partner⟩ := hit
  · obtain ⟨x,site,w,addr,ne,hw,eq⟩ := struct
    exact ⟨valid,Or.inl ⟨x,site,w,addr,ne,le hw,eq⟩⟩
  · obtain ⟨r,s,mem,w,hw,b,code,x,ne,head,v,hv,eq⟩ := partner
    exact ⟨valid,Or.inr ⟨r,s,mem,w,le hw,b,code,x,ne,head,v,le hv,eq⟩⟩

private theorem digest_stored (x : HashInput) (c : HashSpec.QueryCache) (z : HashOutput × HashSpec.QueryCache)
    (hz : z ∈ support ((HashSpec.romImpl (.inr x)).run c)) : z.2 x = some z.1 := by
  rw [romImpl_inr_run] at hz
  exact (le_of_mem_support_roStep x c hz).2

attribute [local irreducible] stoppedHashes LeanXmss.Verification.verifyWithHash
  LeanXmss.Verification.afterDigest Concrete.verify keptFee

private theorem after_submission (pk : PublicKey) (f : Forgery) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (ctx : SigningContext)
    (honest : StructuralSite → HashInput) (target : StructuralSite → Digest)
    (st : DisclosureState) (c : HashSpec.QueryCache) (reg : Registered pk.parameter pk.root st.log c)
    (clean : ¬ liveHit pk.parameter pk.root honest target st.log c) :
    let sig := toRealSig f.leafIndex f.signature
    let v := LeanXmss.Verification.verifyWithHash (m := OracleComp LeanXmss.HashSpec) (toRealPk pk) f.message sig
    let obs := selectedObservation pk.parameter pk.root u ends honest target
    Pr{let z ← backed (installedUntilWith none pk.parameter u ends high ctx true (simulateQ hashLift v) st
      (fun ok s => pure (some ((f,ok),s)))) c}[obs z] ≤ 37/2^144 := by
  classical
  intro sig v obs
  let p := pk.parameter
  let addr := Concrete.encodingHashInput p pk.root f.leafIndex f.message f.signature.randomness
  let tail (w : HashOutput) := LeanXmss.Verification.afterDigest (toRealPk pk) sig w
  let draw (w : HashOutput) := stoppedHashes p u ends high st.depths (tail w)
  let finish := fun v : Option Bool => (pure (v.map fun ok => ((f,ok),st)) : OracleComp World _)
  have resume (w : HashOutput) :
      installedUntilWith none p u ends high ctx true (simulateQ hashLift (tail w)) st (fun ok s => pure (some ((f,ok),s))) =
      draw w >>= finish := by
    rw [until_hashes]
    apply bind_congr
    intro o; cases o <;> rfl
  have off : ∀ a : Position, chainInput p a.1 a.2.1 a.2.2 (u a) ≠ addr := by
    rw [show addr = _ from (message_input p pk.root f.leafIndex f.message f.signature.randomness).symm]
    exact fun a => atSite_ne_digest (chain_atSite p a.1 a.2.1 a.2.2 (u a)) _ _ _ _ _
  have action : hashAction p u ends high addr = hq (hs := HashSpec) addr := by
    dsimp only [hashAction]
    rw [installed_miss _ _ _ _ _ off]
    rfl
  dsimp only [v]
  rw [LeanXmss.Verification.verify_eq_afterDigest, message_input, simulateQ_bind,until_bind,simulateQ_spec_query]
  change Pr{let z ← backed (if true && contactAt p u st.depths addr then pure none else
    hashAction p u ends high addr >>= fun w => installedUntilWith none p u ends high ctx true
      (simulateQ hashLift (tail w)) st (fun ok s => pure (some ((f,ok),s)))) c}[obs z] ≤ _
  split
  · simp [backed,obs,selectedObservation]
  · simp only [resume,action,backed,simulateQ_bind,StateT.run_bind,run_hq,← romImpl_inr_run]
    let step := (HashSpec.romImpl (.inr addr)).run c
    have paid := hash_live_step p pk.root honest target st.log c reg clean (.inr addr)
    have unit : (recordedFee p pk.root honest st.log (.inr addr):ℝ≥0∞) ≤ 1 := by
      have h : recordedFee p pk.root honest st.log (.inr addr) ≤ 1 := by
        simp only [recordedFee]
        split <;> decide
      exact_mod_cast h
    refine (step_tail step _ (fun z => liveHit p pk.root honest target st.log z.2) obs
      (1/2^144) (fun _ => 36/2^144) (paid.trans (ENNReal.div_le_div unit le_rfl)) ?_).trans ?_
    · rintro ⟨w,last⟩ hz safe
      let i := selectedIndex u ends f w
      have inc : c ≤ last := le_of_mem_support_run (liftM (OracleWorld.query (.inr addr))) c (by simpa only [simulateQ_spec_query] using hz)
      have seen := digest_stored addr c (w,last) hz
      have price := kept_run_le p pk.root i honest target st.log (draw w) last (registered_mono reg inc)
        (fun h => safe (live_mono (QueryCache.filter_le ..) h)) 36
        (selected_remainder_cost (toRealPk pk) sig w u ends high st.depths i)
      change Pr{let z ← (simulateQ HashSpec.romImpl (draw w)).run last >>= fun v =>
        (simulateQ HashSpec.romImpl (finish v.1)).run v.2}[obs z] ≤ _
      have final (z : Option Bool × HashSpec.QueryCache) : (simulateQ HashSpec.romImpl (finish z.1)).run z.2 =
          pure (z.1.map (fun ok => ((f,ok),st)),z.2) := by simp [finish]
      simp only [final,bind_pure_comp,prEvent_map]
      apply (prEvent_mono_of_support _ _ _ ?_).trans price
      rintro ⟨(_|ok),cache⟩ h supp
      · exact False.elim supp
      · have has : cache addr = some w := (le_of_mem_support_run (draw w) last h) seen
        change liveHit p pk.root honest target st.log
          (keptCache p (selectedIndex u ends f (Concrete.replayHash cache addr)) cache) at supp
        have val : Concrete.replayHash cache addr = w := by change (cache addr).getD 0 = w; rw [has]; rfl
        rwa [val] at supp
    · exact (add_le_add le_rfl (mean_le_const step _ _ (fun _ => le_rfl))).trans (by rw [← ENNReal.add_div]; norm_num)

/-- Before submission every structural site is eligible. Once the forgery is fixed
only the digest, one chain, the leaf and the 32 parents need to be charged. -/
theorem maskedRunAt_le_prefix_risk (a : Adversary1) (pk : PublicKey)
    (ends : Ends) (high : Position → BitVec 112) (rnd : RandomizerOutputs) (c : HashSpec.QueryCache)
    (u : Position → Digest) (setup : (pk.root,c) ∈ support
      ((simulateQ randomOracle (endpointNode pk.parameter ends treeHeight Concrete.rootNode)).run ∅)) :
    let ctx := signingContext pk.parameter pk.root ends rnd c
    Pr{let w ← maskedRunAt a pk ends high rnd c u}[w = true] ≤ 37/2^144 +
      transcriptRisk pk.parameter u ends high ctx (canonicalInput (Concrete.replayHash c) pk.parameter u ends)
        ((toModelAdversary a).main pk) ⟨initialDepths,[]⟩ c := by
  intro ctx
  let honest := canonicalInput (Concrete.replayHash c) pk.parameter u ends
  let target := packedCollisionTarget pk.parameter u ends high c
  let st : DisclosureState := ⟨initialDepths,[]⟩
  let event := selectedObservation pk.parameter pk.root u ends honest target
  have reg : Registered pk.parameter pk.root (entries st) c := by simp [Registered,st,entries]
  have clean : ¬ liveHit pk.parameter pk.root honest target (entries st) c := by
    unfold liveHit
    rintro ⟨_,hit|partner⟩
    · exact packed_setup_clean _ u ends _ c setup target hit
    · simp [PackedSignedPartner,st,entries] at partner
  rw [maskedRunAt_observe,StateT.run'_eq]
  simp only [prEvent_map]
  refine (prEvent_mono_of_support _ _ event ?_).trans ?_
  · rintro ⟨(_|⟨⟨f,ok⟩,s⟩),last⟩ hz hw
    · exact Bool.noConfusion (show false = true from hw)
    · exact win_selected pk u ends high rnd (toModelAdversary a) c last f ok s setup hz hw
  · unfold observePacked checkedClient
    rw [until_bind]
    apply prefix_with_allowance pk.parameter u ends high ctx honest target _ st c _ event (fun last => by simp [event,selectedObservation]) _ _ reg clean
    intro f s last registered safe
    rw [until_bind]
    let v := LeanXmss.Verification.verifyWithHash (m := OracleComp LeanXmss.HashSpec) (toRealPk pk) f.message (toRealSig f.leafIndex f.signature)
    have ver : simulateQ forwardQuery (Concrete.scheme.verify pk f.leafIndex f.message f.signature) = simulateQ hashLift v := by
      change simulateQ forwardQuery (liftM (Concrete.verify _ _ _ _ : OracleComp HashSpec _) : OracleComp OracleWorld _) = _
      rw [liftedVerifier,← verify_eq]
    change Pr{let z ← backed (installedUntilWith none pk.parameter u ends high ctx true
      (simulateQ forwardQuery (Concrete.scheme.verify pk f.leafIndex f.message f.signature)) s
      (fun ok st => pure (some ((f,ok),st)))) last}[event z] ≤ _
    rw [ver]
    exact after_submission pk f u ends high ctx honest target s last registered safe

end XmssSecurity.Bridge.PackedAccounting
end

module

public import XmssSecurity.Proof.PackedTranscriptRisk
import all XmssSecurity.Proof.PackedTranscriptRisk
import all XmssSecurity.Proof.PackedContactBound
import all XmssSecurity.Proof.PackedObservedForgery
import all XmssSecurity.Proof.PackedHistory
import all XmssSecurity.Proof.PackedSetupCache
import all XmssSecurity.Proof.PackedCollisionWitness
import all XmssSecurity.Proof.PackedRecordedHit
import all XmssSecurity.Proof.PackedSignedPartner
import all XmssSecurity.Proof.PackedReplay

/-! # Transcript charges for the packed forgery game after setup -/

public section
namespace XmssSecurity.Bridge.PackedAccounting
open Seeded Common OracleComp OracleSpec LeanXmss.ProgrammedChains LeanXmss.VerifierWitness
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Every surviving forgery is covered by the expected direct and signing charges on
the same cache and transcript, conditioned on the root and cache produced by setup. -/
theorem maskedRunAt_le_transcriptRisk (a : Adversary1) (pk : PublicKey)
    (ends : Ends) (high : Position → BitVec 112) (rnd : RandomizerOutputs) (c : HashSpec.QueryCache)
    (u : Position → Digest) (setup : (pk.root,c) ∈ support
      ((simulateQ randomOracle (endpointNode pk.parameter ends treeHeight Concrete.rootNode)).run ∅)) :
    let ctx := signingContext pk.parameter pk.root ends rnd c
    Pr{let w ← maskedRunAt a pk ends high rnd c u}[w = true] ≤
      transcriptRisk pk.parameter u ends high ctx (canonicalInput (Concrete.replayHash c) pk.parameter u ends)
        (checkedClient (toModelAdversary a) pk) ⟨initialDepths,[]⟩ c := by
  intro ctx
  let honest := canonicalInput (Concrete.replayHash c) pk.parameter u ends
  let target := packedCollisionTarget pk.parameter u ends high c
  let st : DisclosureState := ⟨initialDepths,[]⟩
  have reg : Registered pk.parameter ctx.root (entries st) c := by simp [Registered,st,entries]
  have clean : ¬ liveHit pk.parameter ctx.root honest target (entries st) c := by
    unfold liveHit
    rintro ⟨_,hit|partner⟩
    · exact packed_setup_clean _ u ends _ c setup target hit
    · simp [PackedSignedPartner,st,entries] at partner
  rw [maskedRunAt_observe,StateT.run'_eq]
  simp only [prEvent_map]
  refine (prEvent_mono_of_support _ _ (observedHit pk.parameter ctx.root honest target) ?_).trans
    (observed_until_le_risk _ u ends high ctx honest target _ st c reg clean)
  rintro ⟨(_|⟨⟨f,ok⟩,s⟩),last⟩ hz hw
  · exact Bool.noConfusion (show false = true from hw)
  · simp only [observedHit,liveHit,entries]
    exact packed_win_cache_cases pk u ends high rnd (toModelAdversary a) c last f ok s setup hz hw

end XmssSecurity.Bridge.PackedAccounting
end

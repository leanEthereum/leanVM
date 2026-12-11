module

public import XmssSecurity.Proof.PackedCollisionWitness
public import XmssSecurity.Proof.PackedCollisionCost
import all XmssSecurity.Proof.PackedContactBound
import all XmssSecurity.Proof.PackedObservedForgery
import all XmssSecurity.Proof.PackedHistory
import all XmssSecurity.Proof.PackedReplay
import all XmssSecurity.Proof.FirstChainContact
import all XmssSecurity.Proof.DisclosureGame

/-! # The remaining signed-partner probability on the packed forgery transcript -/

public section
namespace XmssSecurity.Bridge
open Seeded Common OracleComp OracleSpec LeanXmss.ProgrammedChains LeanXmss.VerifierWitness
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false


/-- A complete observation registers a matched signature at a distinct signing leaf.
A stopped run or repeated signing leaf contributes no success. -/
def observedPartner (pk : PublicKey) (z : Option ((Forgery × Bool) × DisclosureState) × HashSpec.QueryCache) : Prop :=
  match z.1 with
  | none => False
  | some (_,st) => SigningTranscript.Valid st.log ∧ PackedSignedPartner pk.parameter pk.root st.log z.2

/-- Conditioned on any supported setup and hidden-chain table, the masked win is
bounded by the actual observed signed-partner event and the structural query fees. -/
theorem maskedRunAt_le_signed (a : Adversary1) (pk : PublicKey) (q : Nat) (budget : OwnBound1 a q)
    (ends : Ends) (high : Position → BitVec 112) (rnd : RandomizerOutputs) (c : HashSpec.QueryCache)
    (u : Position → Digest) (setup : (pk.root,c) ∈ support
      ((simulateQ randomOracle (endpointNode pk.parameter ends treeHeight Concrete.rootNode)).run ∅)) :
    let obs := observePacked pk.parameter u ends high (signingContext pk.parameter pk.root ends rnd c) (toModelAdversary a)
    Pr{let w ← maskedRunAt a pk ends high rnd c u}[w = true] ≤
      Pr{let z ← (simulateQ HashSpec.romImpl obs).run c}[observedPartner pk z] + ((q+102 : Nat) : ℝ≥0∞)/2^144 := by
  intro obs
  let p := pk.parameter
  let ctx := signingContext p pk.root ends rnd c
  let x := checkedClient (toModelAdversary a) pk
  let st : DisclosureState := ⟨initialDepths,[]⟩
  let game := disclosureRun p ends high ctx x
  let target := packedCollisionTarget p u ends high c
  let event := CacheHit p (canonicalInput (Concrete.replayHash c) p u ends) target
  let run := (simulateQ HashSpec.romImpl obs).run c
  have flag : stopOnMatch false u game (fun z => pure (transcriptWin z.1 z.2.log)) = observedWin <$> obs := by
    change stopOnMatch false u ((simulateQ (disclosureOracle p ends high ctx) x).run st) _ = _
    rw [stop_run (onHit := false) p u ends high ctx x st (fun z s => pure (transcriptWin z s.log))]
    dsimp only [obs,observePacked]
    rw [until_map]
    rfl
  have joint : Pr{let w ← maskedRunAt a pk ends high rnd c u}[w = true] ≤
      Pr{let z ← run}[observedPartner pk z ∨ event z.2] := by
    rw [maskedRunAt_observe,StateT.run'_eq]
    simp only [prEvent_map]
    apply prEvent_mono_of_support
    rintro ⟨(_|⟨⟨f,ok⟩,s⟩),last⟩ hz hw
    · contradiction
    · obtain ⟨unique,collision|partner⟩ := packed_win_cache_cases pk u ends high rnd (toModelAdversary a)
        c last f ok s setup hz hw
      · exact Or.inr collision
      · exact Or.inl ⟨unique,partner⟩
  refine joint.trans ((prEvent_or_le run (observedPartner pk) (fun z => event z.2)).trans (add_le_add le_rfl ?_))
  have cap := packed_structural_cache_le a q budget p pk.root u ends high rnd c setup target
  change Pr{let z ← (simulateQ HashSpec.romImpl (stopOnMatch false u game (fun z => pure (transcriptWin z.1 z.2.log)))).run c}[event z.2] ≤ _ at cap
  rw [flag,simulateQ_map,StateT.run_map,prEvent_map] at cap
  exact cap

end XmssSecurity.Bridge
end

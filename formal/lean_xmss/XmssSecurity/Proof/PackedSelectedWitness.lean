module

public import XmssSecurity.Proof.PackedSelectedCache
import all XmssSecurity.Proof.PackedCollisionWitness
import all XmssSecurity.Proof.PackedMaskedRisk
import all XmssSecurity.Proof.PackedObservedForgery
import all XmssSecurity.Proof.PackedHistory
import all XmssSecurity.Proof.PackedSignedPartner
import all XmssSecurity.Proof.PackedReplay

/-! # Selected cache entries witnessing a surviving verification -/

public section
namespace XmssSecurity.Bridge.PackedAccounting
open OracleComp OracleSpec Common Seeded LeanXmss.VerifierWitness LeanXmss.ProgrammedChains PackedSelection
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

noncomputable def selectedIndex (u : Position → Digest) (ends : Ends) (f : Forgery) (word : HashOutput) : ChainIndex :=
  match LeanXmss.Codeword.decode (word.extractLsb' 0 144) with
  | none => ⟨0,by decide⟩
  | some d => mismatchIndex f.signature.chainValue (fun i => opening u ends f.leafIndex i (d i))

noncomputable def selectedObservation (p root : PublicParameter) (u : Position → Digest) (ends : Ends)
    (honest : StructuralSite → HashInput) (target : StructuralSite → Digest)
    (z : Option ((Forgery × Bool) × DisclosureState) × HashSpec.QueryCache) : Prop :=
  match z.1 with
  | none => False
  | some ((f,_),st) =>
    let x := Concrete.encodingHashInput p root f.leafIndex f.message f.signature.randomness
    liveHit p root honest target st.log (keptCache p (selectedIndex u ends f (Concrete.replayHash z.2 x)) z.2)

/-- A surviving forgery leaves a witness in the selected part of the final cache. -/
theorem win_selected (pk : PublicKey) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (rnd : RandomizerOutputs) (a : Adversary)
    (c last : HashSpec.QueryCache) (f : Forgery) (ok : Bool) (st : DisclosureState)
    (setup : (pk.root,c) ∈ support ((simulateQ randomOracle (endpointNode pk.parameter ends treeHeight Concrete.rootNode)).run ∅))
    (hz : (some ((f,ok),st),last) ∈ support ((simulateQ HashSpec.romImpl
      (observePacked pk.parameter u ends high (signingContext pk.parameter pk.root ends rnd c) a)).run c))
    (won : transcriptWin (f,ok) st.log = true) :
    selectedObservation pk.parameter pk.root u ends (canonicalInput (Concrete.replayHash c) pk.parameter u ends)
      (packedCollisionTarget pk.parameter u ends high c) (some ((f,ok),st),last) := by
  classical
  obtain ⟨valid,witness⟩ := packed_observed_witness pk u ends high rnd a c last f ok st setup hz won
  refine ⟨valid,?_⟩
  obtain ⟨d,dec,hit⟩ | pair := packedWitness_cases _ _ _ _ _ _ _ _ _ witness
  · have reads := (packed_supported_history _ _ _ _ _ _ _ _ _ _ _ hz).2.2.2
    obtain ⟨x,site,w,sel,addr,ne,seen,same⟩ := packed_structural_witness_selected _ _ _ _ _ _ _ setup
      (le_of_mem_support_run _ _ hz) _ (toRealSig f.leafIndex f.signature) d dec hit (fun t ht => (reads t ht).2)
    have msg := installed_message_output (Concrete.replayHash last) pk.parameter pk.root u ends high f.leafIndex f.message (toRealSig f.leafIndex f.signature).randomizer
    rw [msg, messageInput, message_input] at dec
    let xmsg := Concrete.encodingHashInput pk.parameter pk.root f.leafIndex f.message f.signature.randomness
    let i := selectedIndex u ends f (Concrete.replayHash last xmsg)
    have decoded : LeanXmss.Codeword.decode ((Concrete.replayHash last xmsg).extractLsb' 0 144) = some d := dec
    have chosen : selectedSite i site := by
      dsimp only [i,selectedIndex]
      rw [decoded]
      exact sel
    have keep := (kept_site (i := i) addr).2 chosen
    refine Or.inl ⟨x,site,w,addr,ne,?_,same⟩
    change keptCache pk.parameter i last x = some w
    rw [QueryCache.filter_apply,ite_eq_left keep]
    exact seen
  · exact Or.inr (kept_partner _ pair)

end XmssSecurity.Bridge.PackedAccounting
end

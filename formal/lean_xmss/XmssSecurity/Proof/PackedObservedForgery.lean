module

public import XmssSecurity.Proof.PackedHistory
public import XmssSecurity.Proof.PackedContactBound
import all XmssSecurity.Proof.PackedReplay
import all XmssSecurity.Proof.PackedClient
import all XmssSecurity.Proof.PackedForgeryWitness
import all XmssSecurity.Proof.PackedContactBound
import all XmssSecurity.Proof.PackedHistory
import all XmssSecurity.Proof.FirstChainContact
import all XmssSecurity.Proof.DisclosureGame
import all XmssSecurity.Proof.ConsistentQueryBound

/-!
# Structural collisions and digest matches in a supported packed forgery

A surviving forgery uses the authentication root generated in setup. Its signing
history, submitted signature and verifier reads are evaluated at one completion
of the final cache.
-/

public section
namespace XmssSecurity.Bridge
open Seeded Common Common.SufCma OracleComp OracleSpec LeanXmss.ProgrammedChains LeanXmss.VerifierWitness
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- The two possible forms of a successful forgery after hidden-chain contacts
have been removed. The second input of a digest match belongs to a returned signature. -/
def PackedWitness (h : Hash) (p root : Digest) (u : Position → Digest)
    (path : LeafIndex → MerkleLevel → Digest) (f : Forgery) (log : PackedLog) : Prop :=
  let k := f.leafIndex
  let sig := toRealSig k f.signature
  ∃ d : Encoding, LeanXmss.Codeword.decode (output h (messageInput p root k f.message sig.randomizer)) = some d ∧
    (StructuralHit h p sig d (fun i => u (k,i,⟨0,by decide⟩)) (path k) ∨
      ∃ r s, (⟨r,some s⟩ : (t : SignRequest) × SigningSpec.Range t) ∈ log ∧ r.leafIndex = k ∧
        Hit h (messageInput p root k f.message sig.randomizer) (messageInput p root k r.message s.randomness))

/-- Every surviving, winning observation in a supported setup has a witness. -/
theorem packed_observed_witness (pk : PublicKey) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (rnd : RandomizerOutputs) (a : Adversary)
    (c last : HashSpec.QueryCache) (f : Forgery) (ok : Bool) (st : DisclosureState)
    (setup : (pk.root,c) ∈ support ((simulateQ randomOracle (endpointNode pk.parameter ends treeHeight Concrete.rootNode)).run ∅))
    (hz : (some ((f,ok),st),last) ∈ support ((simulateQ HashSpec.romImpl
      (observePacked pk.parameter u ends high (signingContext pk.parameter pk.root ends rnd c) a)).run c))
    (won : transcriptWin (f,ok) st.log = true) :
    SigningTranscript.Valid st.log ∧ PackedWitness ((Concrete.replayHash last).compose (installed pk.parameter u ends high))
      pk.parameter pk.root u (signingContext pk.parameter pk.root ends rnd c).path f st.log := by
  let ctx := signingContext pk.parameter pk.root ends rnd c
  have ext : c ≤ last := le_of_mem_support_run _ _ hz
  have agrees : c.AgreesWithFn (Concrete.replayHash last) := by
    intro t w stored
    simp [Concrete.replayHash,ext stored]
  obtain ⟨responses,depths,test,reads⟩ := packed_supported_history pk.parameter u ends high ctx a c last f ok st hz
  obtain ⟨logged,accepted⟩ := Bool.and_eq_true_iff.mp won
  obtain ⟨valid,fresh⟩ := of_decide_eq_true logged
  exact ⟨valid,packed_clean_witness (Concrete.replayHash last) pk.parameter pk.root u ends high ctx.path f st.log st.depths
    (supported_reference_root pk.parameter u ends high pk.root c _ setup agrees _) responses depths valid fresh
    (test.trans accepted) (fun t ht => (reads t ht).1)⟩

private theorem until_map {α β γ : Type} (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (ctx : SigningContext) (b : β) (g : β → γ)
    (x : OracleComp (World + SigningSpec) α) (st : DisclosureState) (f : α → DisclosureState → OracleComp World β) :
    g <$> installedUntilWith b p u ends high ctx true x st f =
      installedUntilWith (g b) p u ends high ctx true x st (fun a s => g <$> f a s) := by
  induction x using OracleComp.inductionOn generalizing st with
  | pure => rfl
  | query_bind t k ih =>
    rcases t with (n | t) | r
    · exact congrArg (OracleComp.queryBind (.inl n)) (funext fun v => ih v st)
    · change _ <$> (if _ then _ else _) = (if _ then _ else _)
      split
      · exact map_pure ..
      · rw [map_bind]
        exact bind_congr fun v => ih v st
    · change g <$> (_ >>= _) = (_ >>= _)
      rw [map_bind]
      exact bind_congr fun z => ih z.1 _

def observedWin : Option ((Forgery × Bool) × DisclosureState) → Bool
  | some (f,s) => transcriptWin f s.log
  | none => false

/-- The success flag of the stopped game is recovered from its detailed observation. -/
theorem maskedRunAt_observe (a : Adversary1) (pk : PublicKey) (ends : Ends)
    (high : Position → BitVec 112) (rnd : RandomizerOutputs) (c : HashSpec.QueryCache)
    (u : Position → Digest) :
    maskedRunAt a pk ends high rnd c u = observedWin <$> (simulateQ HashSpec.romImpl
      (observePacked pk.parameter u ends high (signingContext pk.parameter pk.root ends rnd c) (toModelAdversary a))).run' c := by
  let p := pk.parameter
  let ctx := signingContext p pk.root ends rnd c
  let x := checkedClient (toModelAdversary a) pk
  let st : DisclosureState := ⟨initialDepths,[]⟩
  let game := disclosureRun p ends high ctx x
  have same : stopOnMatch false u game (fun z => pure (transcriptWin z.1 z.2.log)) =
      observedWin <$> observePacked p u ends high ctx (toModelAdversary a) := by
    change stopOnMatch false u ((simulateQ (disclosureOracle p ends high ctx) x).run st) _ = _
    rw [stop_run (onHit := false) p u ends high ctx x st (fun z s => pure (transcriptWin z s.log))]
    unfold observePacked
    rw [until_map]
    rfl
  change (simulateQ HashSpec.romImpl (stopOnMatch false u game _)).run' c = _
  rw [same,simulateQ_map,StateT.run'_eq,StateT.run_map,StateT.run'_eq]
  simp only [Functor.map_map]
  rfl

end XmssSecurity.Bridge
end

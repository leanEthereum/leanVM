module

public import XmssSecurity.Proof.PackedReplay
import all XmssSecurity.Proof.FirstChainContact
import all XmssSecurity.Proof.PackedReplay
import all XmssSecurity.Proof.PresampledChains
import all XmssSecurity.Proof.DisclosureGame
import all XmssSecurity.Proof.SigningDisclosure

/-!
# Comparing forgery outcomes across the first hidden chain read

The installed and masked games use the same key, signing log and verifier. Their
success probabilities differ by at most the probability of a hidden chain contact.
-/

public section
namespace LeanXmss.ProgrammedChains
set_option backward.isDefEq.respectTransparency false
open HashSig HashSig.OverPermutation Verification VerifierWitness OracleComp OracleSpec
open Common Common.SufCma
open XmssSecurity.Bridge
open scoped ENNReal BigOperators

abbrev Log := QueryLog XmssSecurity.SigningSpec

private theorem installed_erase {α : Type} (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (ctx : SigningContext)
    (x : OracleComp (World + XmssSecurity.SigningSpec) α) (st : DisclosureState)
    (f : α → Log → OracleComp World Bool) :
    installedUntil p u ends high ctx false x st (fun v s ↦ f v s.log) =
      ((simulateQ (openingOracle p u ends high ctx) x).run >>= fun (v,log) ↦ f v (st.log ++ log)) := by
  induction x using OracleComp.inductionOn generalizing st with
  | pure v =>
    change f v st.log = f v (st.log ++ [])
    rw [List.append_nil]
  | query_bind t k ih =>
    let impl : QueryImpl (World + XmssSecurity.SigningSpec) (WriterT Log (OracleComp World)) := openingOracle p u ends high ctx
    have step : (simulateQ impl (liftM ((World + XmssSecurity.SigningSpec).query t) >>= k)).run =
        (impl t).run >>= fun z ↦ Prod.map id (z.2 ++ ·) <$> (simulateQ impl (k z.1)).run := by
      rw [simulateQ_query_bind,WriterT.run_bind']
      rfl
    rw [step,bind_assoc]
    simp only [bind_map_left,Prod.map,id]
    rcases t with (n | x) | req
    · exact congrArg (OracleComp.queryBind (.inl n)) (funext fun v ↦ ih v st)
    · let act := simulateQ (fun t ↦ hq t : QueryImpl HashSpec (OracleComp World)) (installed p u ends high x)
      have stepHash : (impl (.inl (.inr x))).run = (fun v ↦ (v,([] : Log))) <$> act := rfl
      rw [stepHash,bind_map_left]
      exact bind_congr fun v ↦ ih v st
    · let act := simulateQ (fun t ↦ hq t : QueryImpl HashSpec (OracleComp World)) (openingSign p u ends ctx req)
      have stepSign : (impl (.inr req)).run = (act >>= fun v ↦ pure (v,([⟨req,v⟩] : Log))) := by
        exact QueryImpl.run_withLogging_apply _ req
      rw [stepSign,bind_assoc]
      simp only [pure_bind]
      unfold act
      rw [← signing_reply p u ends ctx req st.depths, bind_map_left]
      apply bind_congr
      rintro ⟨v,d⟩
      refine (ih v (DisclosureState.mk d (st.log ++ [⟨req,v⟩]))).trans ?_
      apply bind_congr
      rintro ⟨w,log⟩
      exact congrArg (f w) (List.append_assoc st.log [⟨req,v⟩] log)

noncomputable def worldPr (c : HashSpec.QueryCache) (x : OracleComp World Bool) :=
  Pr{let b ← (simulateQ HashSpec.romImpl x).run' c}[b = true]

private theorem run_bind {α : Type} (c : HashSpec.QueryCache) (x : OracleComp World α)
    (f : α → OracleComp World Bool) :
    (simulateQ HashSpec.romImpl (x >>= f)).run' c =
      ((simulateQ HashSpec.romImpl x).run c >>= fun z ↦ (simulateQ HashSpec.romImpl (f z.1)).run' z.2) := by
  simp only [simulateQ_bind,StateT.run'_eq,StateT.run_bind,map_bind]

private theorem bind_mono {α : Type} (c : HashSpec.QueryCache) (x : OracleComp World α)
    (f g : α → OracleComp World Bool) (h : ∀ v c', worldPr c' (f v) ≤ worldPr c' (g v)) :
    worldPr c (x >>= f) ≤ worldPr c (x >>= g) := by
  simp only [worldPr,run_bind]
  exact prEvent_bind_mono_of_forall_le _ _ _ _ _ fun z ↦ h z.1 z.2

private theorem pr_true (c : HashSpec.QueryCache) : worldPr c (pure true) = 1 := by
  simp [worldPr, StateT.run'_eq]

private theorem pr_le_one (c : HashSpec.QueryCache) (x : OracleComp World Bool) : worldPr c x ≤ 1 :=
  prEvent_le_one _

attribute [local irreducible] worldPr

private theorem halt_ge {α : Type} (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (ctx : SigningContext)
    (x : OracleComp (World + XmssSecurity.SigningSpec) α) (st : DisclosureState)
    (f : α → DisclosureState → OracleComp World Bool) (c : HashSpec.QueryCache) :
    worldPr c (installedUntil p u ends high ctx false x st f) ≤
      worldPr c (installedFirst p u ends high ctx x st f) := by
  induction x using OracleComp.inductionOn generalizing st c with
  | pure => exact le_rfl
  | query_bind t k ih =>
    rcases t with (n | x) | req
    · exact bind_mono c (liftM (World.query (.inl n)))
        (fun v ↦ installedUntil p u ends high ctx false (k v) st f)
        (fun v ↦ installedFirst p u ends high ctx (k v) st f) fun v c' ↦ ih v st c'
    · by_cases hit : contactAt p u st.depths x = true
      · change _ ≤ worldPr c (if contactAt p u st.depths x then pure true else _)
        rw [ite_eq_left hit]
        rw [pr_true]
        exact pr_le_one ..
      · change worldPr c (_ >>= _) ≤ worldPr c (if contactAt p u st.depths x then pure true else _)
        rw [ite_eq_right hit]
        exact bind_mono _ _ _ _ fun v c' ↦ ih v st c'
    · exact bind_mono _ (simulateQ (atTable u) (disclosureSign p ctx.root ends req.leafIndex req.message (ctx.bases req.leafIndex req.message) XmssSecurity.signingAttemptLimit 0 (ctx.path req.leafIndex) st.depths))
        (fun z ↦ installedUntil p u ends high ctx false (k z.1) ⟨z.2,st.log ++ [⟨req,z.1⟩]⟩ f)
        (fun z ↦ installedFirst p u ends high ctx (k z.1) ⟨z.2,st.log ++ [⟨req,z.1⟩]⟩ f)
        fun z c' ↦ ih z.1 _ c'

private theorem stop_le {α : Type} (u : Position → Digest) (x : OracleComp DisclosureSpec α)
    (f : α → OracleComp World Bool) (c : HashSpec.QueryCache) :
    worldPr c (stop u x f) ≤ worldPr c (stopOnMatch false u x f) +
      worldPr c (stop u x (fun _ ↦ pure false)) := by
  induction x using OracleComp.inductionOn generalizing c with
  | pure => exact le_self_add
  | query_bind t k ih =>
    rcases t with t | (i | ⟨i,v⟩)
    · let act : OracleComp World (World.Range t) := liftM (World.query t)
      change worldPr c (act >>= fun v ↦ stop u (k v) f) ≤
        worldPr c (act >>= fun v ↦ stopOnMatch false u (k v) f) +
        worldPr c (act >>= fun v ↦ stop u (k v) (fun _ ↦ pure false))
      simp only [worldPr,run_bind]
      exact prEvent_bind_le_add_of_forall_le _ _ _ _ _ _ _ fun z ↦ by simpa only [worldPr] using ih z.1 z.2
    · exact ih (u i) c
    · change worldPr c (if u i = v then pure true else _) ≤
        worldPr c (if u i = v then pure false else stopOnMatch false u (k ()) f) + worldPr c (if u i = v then pure true else _)
      split
      · exact le_add_self
      · exact ih () c

/-- For each fixed hidden table, accepting with an installed chain oracle costs at most
the probability of a clean win plus the probability of the first concealed read. -/
theorem installed_win_le_clean_add_contact {α : Type} (p : PublicParameter) (u : Position → Digest)
    (ends : Ends) (high : Position → BitVec 112) (ctx : SigningContext)
    (x : OracleComp (World + XmssSecurity.SigningSpec) α) (c : HashSpec.QueryCache)
    (win : α → Log → Bool) :
    worldPr c ((simulateQ (openingOracle p u ends high ctx) x).run >>= fun z => pure (win z.1 z.2)) ≤
      worldPr c (stopOnMatch false u (disclosureRun p ends high ctx x) (fun z => pure (win z.1 z.2.log))) +
      worldPr c (installedFirstContact p u ends high ctx x) := by
  have erase := installed_erase p u ends high ctx x ⟨initialDepths,[]⟩ (fun v log => pure (win v log))
  simp only [List.nil_append] at erase
  rw [← erase]
  refine (halt_ge p u ends high ctx x _ _ c).trans ?_
  have stopEq := stop_run (onHit := true) p u ends high ctx x ⟨initialDepths,[]⟩ (fun v st => pure (win v st.log))
  change worldPr c (installedUntilWith true p u ends high ctx true x ⟨initialDepths,[]⟩ (fun v st => pure (win v st.log))) ≤ _
  rw [← stopEq, ← stop_disclosureRun]
  exact stop_le u (disclosureRun p ends high ctx x) _ c

end LeanXmss.ProgrammedChains
end

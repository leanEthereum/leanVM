module

public import XmssSecurity.Proof.PackedReferenceRoot
public import XmssSecurity.Proof.PackedClient
import all XmssSecurity.Proof.PackedClient
import all XmssSecurity.Proof.PackedReplay
import all XmssSecurity.Proof.PackedSelection
import all XmssSecurity.Proof.PackedDigest
import all XmssSecurity.Proof.SigningDisclosure
import all XmssSecurity.Proof.FirstChainContact
import all Common.WithHash
import all XmssSecurity.Proof.OpeningRead
import all XmssSecurity.Proof.PackedForgeryWitness
import all XmssSecurity.Proof.ConsistentQueryBound
import all XmssSecurity.Proof.VerifierWitness

/-!
# Replaying signing requests from the final packed cache

Private coins can choose any supported continuation. Each backing hash answer agrees
with the final cache, so the stopped execution can be replayed against a fixed
completion. Only successful signatures change the chain-disclosure depths.
-/

public section
namespace XmssSecurity.Bridge
open OracleComp OracleSpec Common Common.SufCma LeanXmss.VerifierWitness LeanXmss.ProgrammedChains
set_option backward.isDefEq.respectTransparency false
/-- Paths compatible with a fixed backing hash, allowing every outcome of each
private coin query. -/
private def Follows {α : Type} (h : Hash) (present : HashInput → Prop) : OracleComp World α → α → Prop
  | .pure a, b => a = b
  | .queryBind (.inl _) k, b => ∃ v, Follows h present (k v) b
  | .queryBind (.inr x) k, b => present x ∧ Follows h present (k (h x)) b

variable {present : HashInput → Prop}

private theorem follows_bind {α β : Type} (h : Hash) (x : OracleComp World α)
    (f : α → OracleComp World β) (b : β) :
    Follows h present (x >>= f) b ↔ ∃ a, Follows h present x a ∧ Follows h present (f a) b := by
  induction x using OracleComp.inductionOn with
  | pure v => change _ ↔ ∃ a, v = a ∧ _; simp
  | query_bind t k ih =>
    cases t with
    | inl n =>
      change (∃ v, Follows h present (k v >>= f) b) ↔ ∃ a, (∃ v, Follows h present (k v) a) ∧ _
      simp only [ih]
      constructor
      · rintro ⟨v,a,hv,ha⟩; exact ⟨a,⟨v,hv⟩,ha⟩
      · rintro ⟨a,⟨v,hv⟩,ha⟩; exact ⟨v,a,hv,ha⟩
    | inr x =>
      change (present x ∧ Follows h present (k (h x) >>= f) b) ↔ _
      rw [ih]
      constructor
      · rintro ⟨hx,a,ha,hb⟩; exact ⟨a,⟨hx,ha⟩,hb⟩
      · rintro ⟨a,⟨hx,ha⟩,hb⟩; exact ⟨hx,a,ha,hb⟩


private theorem follows_hash {α : Type} (h : Hash) (x : OracleComp HashSpec α) (a : α) :
    Follows h present (simulateQ backing x) a → simulateQ h x = a := by
  induction x using OracleComp.inductionOn with
  | pure => rw [simulateQ_pure,simulateQ_pure]; exact id
  | query_bind t k ih =>
    rw [simulateQ_query_bind,simulateQ_query_bind]
    exact fun z ↦ ih (h t) z.2

private theorem follows_cache {α : Type} (h : Hash) (x : OracleComp World α)
    (c : HashSpec.QueryCache) {z : α × HashSpec.QueryCache}
    (hz : z ∈ support ((simulateQ HashSpec.romImpl x).run c))
    (ext : ∀ t v, z.2 t = some v → h t = v) : Follows h (fun t ↦ z.2 t = some (h t)) x z.1 := by
  induction x using OracleComp.inductionOn generalizing c with
  | pure v =>
    exact congrArg Prod.fst ((show z = (v,c) by simpa using hz).symm)
  | query_bind t k ih =>
    rw [simulateQ_query_bind,StateT.run_bind,mem_support_bind_iff] at hz
    obtain ⟨w,hw,tail⟩ := hz
    cases t with
    | inl n => exact ⟨w.1,ih w.1 w.2 tail⟩
    | inr x =>
      change w ∈ support ((HashSpec.romImpl (.inr x)).run c) at hw
      rw [romImpl_inr_run] at hw
      have stored := (le_of_mem_support_run _ _ tail) (le_of_mem_support_roStep x c hw).2
      have qt := ext x w.1 stored
      refine ⟨stored.trans (congrArg some qt.symm),?_⟩
      rw [qt]
      exact ih w.1 w.2 tail

private def GoodState (h : Hash) (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (ctx : SigningContext) (st : DisclosureState) : Prop :=
  PackedReplies h p ctx.root u ends ctx.path st.log ∧ PackedDepths h p ctx.root st.log st.depths

attribute [local irreducible] LeanXmss.Codeword.decode TargetSum.decodeDigest output Concrete.trialRandomness

private theorem chosen_decodes (h : Hash) (p root : Digest) (k : LeafIndex) (m : Message)
    (base : Randomness) (n t : Nat) (rho : Randomness) (d : Encoding)
    (chosen : simulateQ h (packedSelection p root k m base n t) = some (rho,d)) :
    LeanXmss.Codeword.decode (output h (messageInput p root k m rho)) = some d := by
  induction n generalizing t with
  | zero => cases chosen
  | succ n ih =>
    rw [packedSelection,simulateQ_bind,Common.bind_id] at chosen
    rw [← messageDigest_eq,eval_message,← decode_eq] at chosen
    split at chosen
    · next e hdr =>
        change some (_,e) = some (rho,d) at chosen
        have pair := Option.some.inj chosen
        obtain rfl := congrArg Prod.fst pair
        obtain rfl := congrArg Prod.snd pair
        exact hdr
    · exact ih _ chosen

private theorem installed_message_output (back : Hash) (p root : Digest) (u : Position → Digest)
    (ends : Ends) (high : Position → BitVec 112) (k : LeafIndex) (m : Message) (rho : Randomness) :
    let h := back.compose (installed p u ends high)
    output h (messageInput p root k m rho) = output back (messageInput p root k m rho) := by
  intro h
  rw [← eval_message,← eval_message]
  change simulateQ (back.compose (installed p u ends high)) _ = _
  rw [QueryImpl.simulateQ_compose,installed_message]

private theorem sign_action (p : Digest) (u : Position → Digest) (ends : Ends) (ctx : SigningContext)
    (r : SignRequest) (depth : Depths) :
    simulateQ (atTable u) (disclosureSign p ctx.root ends r.leafIndex r.message (ctx.bases r.leafIndex r.message)
      signingAttemptLimit 0 (ctx.path r.leafIndex) depth) =
      simulateQ backing (packedSelection p ctx.root r.leafIndex r.message (ctx.bases r.leafIndex r.message)
        signingAttemptLimit 0) >>= fun z => match z with
          | none => pure (none,depth)
          | some (rho,d) => pure (some ⟨rho,fun i => opening u ends r.leafIndex i (d i),ctx.path r.leafIndex⟩,
              disclose depth r.leafIndex d) := by
  simp only [disclosureSign,simulateQ_bind,ordinary_atTable]
  apply bind_congr
  rintro (_|⟨rho,d⟩)
  · rfl
  · simp only [simulateQ_bind,LeanXmss.simulateQ_sequenceFin,readOpening_atTable,sequence_pure,pure_bind,simulateQ_pure]
    rfl

private theorem good_sign (back : Hash) (p : PublicParameter) (u : Position → Digest)
    (ends : Ends) (high : Position → BitVec 112) (ctx : SigningContext) (r : SignRequest)
    (st : DisclosureState) (z : Option Signature × Depths) :
    let h := back.compose (installed p u ends high)
    GoodState h p u ends ctx st →
    Follows back present (simulateQ (atTable u) (disclosureSign p ctx.root ends r.leafIndex r.message
      (ctx.bases r.leafIndex r.message) signingAttemptLimit 0 (ctx.path r.leafIndex) st.depths)) z →
    GoodState h p u ends ctx ⟨z.2,st.log ++ [⟨r,z.1⟩]⟩ := by
  intro h good run
  rw [sign_action,follows_bind] at run
  obtain ⟨ans,steps,out⟩ := run
  have choice := follows_hash _ _ _ steps
  obtain ⟨responses,depths⟩ := good
  cases ans with
  | none =>
    change (none,st.depths) = z at out
    subst z
    constructor
    · intro t s mem
      rcases List.mem_append.mp mem with old | last
      · exact responses _ _ old
      · simp at last
    · intro j below
      apply depths j
      intro t s old
      exact below t s (List.mem_append_left _ old)
  | some pair =>
    obtain ⟨rho,d⟩ := pair
    let sig : Signature := ⟨rho,fun i => opening u ends r.leafIndex i (d i),ctx.path r.leafIndex⟩
    change (some sig,disclose st.depths r.leafIndex d) = z at out
    subst z
    have hd : LeanXmss.Codeword.decode (output h (messageInput p ctx.root r.leafIndex r.message rho)) = some d := by
      rw [installed_message_output]
      exact chosen_decodes _ _ _ _ _ _ _ _ _ _ choice
    constructor
    · intro t s mem
      rcases List.mem_append.mp mem with old | last
      · exact responses _ _ old
      · obtain ⟨⟩ := List.mem_singleton.mp last
        exact ⟨d,hd,rfl,rfl⟩
    · intro j below
      apply (hidden_after_disclose ..).mpr
      refine ⟨depths j (fun t s mem => below t s (List.mem_append_left _ mem)),?_⟩
      intro eq
      apply below r sig (List.mem_append_right _ (List.mem_singleton_self _)) eq.symm d
      rw [eq]
      exact hd

private abbrev Calls := World + SigningSpec
private abbrev Obs := (Forgery × Bool) × DisclosureState

private theorem until_bind {α β γ : Type} (p : PublicParameter) (u : Position → Digest)
    (ends : Ends) (high : Position → BitVec 112) (ctx : SigningContext)
    (hit : γ) (x : OracleComp Calls α) (g : α → OracleComp Calls β) (st : DisclosureState)
    (f : β → DisclosureState → OracleComp World γ) :
    installedUntilWith hit p u ends high ctx true (x >>= g) st f =
      installedUntilWith hit p u ends high ctx true x st
        (fun a st' ↦ installedUntilWith hit p u ends high ctx true (g a) st' f) := by
  induction x using OracleComp.inductionOn generalizing st with
  | pure => rfl
  | query_bind t k ih =>
    rcases t with (n | t) | r
    · exact congrArg (OracleComp.queryBind (.inl n)) (funext fun a ↦ ih a st)
    · change (if _ then _ else _) = (if _ then _ else _)
      split
      · rfl
      · exact bind_congr fun a ↦ ih a st
    · exact bind_congr fun z ↦ ih z.1 _

private theorem until_history {α : Type} (back : Hash) (p : PublicParameter) (u : Position → Digest)
    (ends : Ends) (high : Position → BitVec 112) (ctx : SigningContext)
    (x : OracleComp Calls α) (st : DisclosureState) (f : α → DisclosureState → OracleComp World (Option Obs))
    (o : Obs) (good : GoodState (back.compose (installed p u ends high)) p u ends ctx st)
    (survived : Follows back present (installedUntilWith none p u ends high ctx true x st f) (some o)) :
    ∃ a st', GoodState (back.compose (installed p u ends high)) p u ends ctx st' ∧
      Follows back present (f a st') (some o) := by
  induction x using OracleComp.inductionOn generalizing st with
  | pure a => exact ⟨a,st,good,survived⟩
  | query_bind t k ih =>
    rcases t with (n | t) | r
    · obtain ⟨v,rest⟩ := survived
      exact ih v st good rest
    · change Follows back present (if contactAt p u st.depths t then _ else _) (some o) at survived
      split at survived
      · contradiction
      · obtain ⟨v,_,rest⟩ := (follows_bind ..).1 survived
        exact ih v st good rest
    · obtain ⟨z,step,rest⟩ := (follows_bind ..).1 survived
      exact ih z.1 _ (good_sign back p u ends high ctx r st z good step) rest

private theorem until_verifier {α : Type} (back : Hash) (p : PublicParameter) (u : Position → Digest)
    (ends : Ends) (high : Position → BitVec 112) (ctx : SigningContext)
    (x : OracleComp HashSpec α) (st : DisclosureState) (f : α → DisclosureState → OracleComp World (Option Obs))
    (o : Obs) (survived : Follows back present (installedUntilWith none p u ends high ctx true
      (simulateQ (fun t => liftM (Calls.query (.inl (.inr t)))) x) st f) (some o)) :
    let h := back.compose (installed p u ends high)
    Follows back present (f (simulateQ h x) st) (some o) ∧
      ∀ t, Read h t x → contactAt p u st.depths t = false ∧
        ((∀ a : Position, chainInput p a.1 a.2.1 a.2.2 (u a) ≠ t) → present t) := by
  intro h
  induction x using OracleComp.inductionOn with
  | pure v =>
    refine ⟨survived,?_⟩
    simp [Read]
  | query_bind t k ih =>
    rw [simulateQ_query_bind] at survived
    change Follows back present (if contactAt p u st.depths t then pure none else
      simulateQ backing (installed p u ends high t) >>= _) (some o) at survived
    split at survived
    · contradiction
    · rename_i miss
      obtain ⟨w,step,rest⟩ := (follows_bind ..).1 survived
      have eq := follows_hash _ _ _ step
      change h t = w at eq
      subst w
      obtain ⟨result,tail⟩ := ih (h t) rest
      refine ⟨result,?_⟩
      intro b hb
      rw [Read,tableQueryLog_query_bind,List.mem_cons] at hb
      rcases hb with he | he
      · cases he
        refine ⟨Bool.eq_false_iff.mpr miss,?_⟩
        intro ordinary
        rw [installed_miss p u ends high t ordinary] at step
        exact step.1
      · exact tail b he


private theorem liftedVerifier {α : Type} (x : OracleComp HashSpec α) :
    simulateQ forwardQuery (liftM x : OracleComp OracleWorld α) =
      simulateQ (fun t => liftM ((OracleWorld + SigningSpec).query (.inl (.inr t)))) x := by
  induction x using OracleComp.inductionOn with
  | pure v => simp only [liftM_pure,simulateQ_pure]
  | query_bind t k ih =>
    rw [liftM_bind,simulateQ_bind,simulateQ_query_bind]
    have step : simulateQ forwardQuery (liftM (liftM (HashSpec.query t) : OracleComp HashSpec _)) =
        liftM ((OracleWorld + SigningSpec).query (.inl (.inr t))) := by
      change simulateQ forwardQuery (liftM (OracleWorld.query (.inr t))) = _
      exact simulateQ_spec_query ..
    rw [step]
    exact bind_congr ih

/-- The stopped client records the verifier outcome and the signing state at submission. -/
noncomputable def observePacked (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (ctx : SigningContext) (a : Adversary) :
    OracleComp World (Option ((Forgery × Bool) × DisclosureState)) :=
  installedUntilWith none p u ends high ctx true (checkedClient a ⟨ctx.root,p⟩)
    ⟨initialDepths,[]⟩ (fun result st => pure (some (result,st)))

/-- On every surviving execution, non-installed verifier reads have actual entries in
the final backing cache. Successful signing replies and the final disclosure depths are
consistent with the same completion of that cache. -/
theorem packed_supported_history (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (ctx : SigningContext) (a : Adversary)
    (c last : HashSpec.QueryCache) (f : Forgery) (ok : Bool) (st : DisclosureState)
    (hz : (some ((f,ok),st),last) ∈ support ((simulateQ HashSpec.romImpl
      (observePacked p u ends high ctx a)).run c)) :
    let back := Concrete.replayHash last
    let h := back.compose (installed p u ends high)
    let v := LeanXmss.Verification.verifyWithHash (toRealPk ⟨ctx.root,p⟩) f.message (toRealSig f.leafIndex f.signature)
    PackedReplies h p ctx.root u ends ctx.path st.log ∧ PackedDepths h p ctx.root st.log st.depths ∧
      simulateQ h v = ok ∧ ∀ t, Read h t v → contactAt p u st.depths t = false ∧
        ((∀ j : Position, chainInput p j.1 j.2.1 j.2.2 (u j) ≠ t) → last t = some (back t)) := by
  intro back h v
  have survived := follows_cache back _ _ hz (fun t w hw => by change last t = some w at hw; simp [back,Concrete.replayHash,hw])
  change Follows back (fun t => last t = some (back t)) (installedUntilWith none p u ends high ctx true
    (checkedClient a ⟨ctx.root,p⟩) ⟨initialDepths,[]⟩ _) (some ((f,ok),st)) at survived
  have start : GoodState h p u ends ctx ⟨initialDepths,[]⟩ := by
    constructor
    · intro r s mem; cases mem
    · intro j _; exact j.2.2.isLt
  rw [checkedClient,until_bind] at survived
  obtain ⟨g,s,great,phase⟩ := until_history back p u ends high ctx _ _ _ _ start survived
  rw [until_bind] at phase
  let gv : OracleComp LeanXmss.HashSpec Bool := LeanXmss.Verification.verifyWithHash (toRealPk ⟨ctx.root,p⟩) g.message (toRealSig g.leafIndex g.signature)
  have ver : simulateQ forwardQuery (Concrete.scheme.verify ⟨ctx.root,p⟩ g.leafIndex g.message g.signature) =
      simulateQ (fun t => liftM ((OracleWorld + SigningSpec).query (.inl (.inr t)))) gv := by
    change simulateQ forwardQuery (liftM (Concrete.verify _ _ _ _ : OracleComp HashSpec _) : OracleComp OracleWorld _) = _
    rw [liftedVerifier,← verify_eq]
  rw [ver] at phase
  obtain ⟨result,reads⟩ := until_verifier back p u ends high ctx gv s _ _ phase
  change some ((g,simulateQ h gv),s) = some ((f,ok),st) at result
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := Option.some.inj result
  exact ⟨great.1,great.2,rfl,reads⟩

end XmssSecurity.Bridge
end

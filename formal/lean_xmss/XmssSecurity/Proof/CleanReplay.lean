module

public import XmssSecurity.Proof.CleanWitness
public import XmssSecurity.Proof.ChainComparison
import all XmssSecurity.Proof.ChainComparison
import all XmssSecurity.Proof.RomWitness
public import XmssSecurity.Proof.RomWitness
import all XmssSecurity.Proof.FirstChainContact
import all XmssSecurity.Proof.SigningDisclosure
import all XmssSecurity.Proof.ProgrammedChains
import all XmssSecurity.Proof.VerifiedQueries
import all XmssSecurity.Proof.OpeningRead
import all XmssSecurity.Proof.TableWitness
import all XmssSecurity.Proof.CleanWitness
import LeanXmss.Codec

/-!
# Replaying a contact-free signing transcript

A completion of the final backing cache fixes every physical reply along the
run. Private coins remain arbitrary. Successful replies determine the thresholds
at which the verifier can read installed predecessors.
-/

public section
namespace LeanXmss.ProgrammedChains
open HashSig HashSig.OverPermutation Verification VerifierWitness DerivationTable OracleComp OracleSpec
open Common Common.SufCma
open scoped ENNReal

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

private abbrev backing : QueryImpl HashSpec (OracleComp World) := fun t ↦ hq t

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

private def GoodState (h : Hash) (v : Values) (st : DisclosureState) : Prop :=
  let log := st.log.map Rpm.SufCma.logEntry
  DepthsAgree h v.parameter log st.depths ∧
    ∀ z ∈ log, simulateQ h ((hashScheme v).sign () z.1) = z.2

private noncomputable abbrev installedHash (h : Hash) (p : PublicParameter) (u : Position → Digest)
    (ends : Ends) (high : Position → BitVec 112) : Hash := h.compose (installed p u ends high)

attribute [local irreducible] KeyGenerationAndSigning.searchRandomizers randomizerAttemptLimit Codeword.decode endpointTree

private theorem selected_digits (h : Hash) (p : PublicParameter) (ends : Ends)
    (bases : LeafIndex → Message → Randomizer) (req : SigningRequest) (rho : Randomizer)
    (digits : Encoding) (path : Fin logLifetime → Digest)
    (ok : simulateQ h (signingData p ends bases req) = some (rho,digits,path)) :
    Codeword.decode (output h (messageInput p req.leafIndex req.message rho)) = some digits := by
  let test := fun r ↦ Codeword.decode (output h (messageInput p req.leafIndex req.message r))
  let scan := KeyGenerationAndSigning.searchRandomizers (m := Id) test
    (bases req.leafIndex req.message) randomizerAttemptLimit 0
  have run : simulateQ h (KeyGenerationAndSigning.searchRandomizers (m := OracleComp HashSpec)
      (fun x ↦ Codeword.decode <$> messageDigestWithHash p req.leafIndex req.message x)
      (bases req.leafIndex req.message) randomizerAttemptLimit 0) = scan := by
    rw [KeyGenerationAndSigning.searchRandomizers_natural (fun z ↦ simulateQ h z)
      (fun _ ↦ simulateQ_pure ..) (fun _ _ ↦ simulateQ_bind ..)]
    simp only [simulateQ_map, messageDigestWithHash, eval_hash]
    rfl
  rw [signingData, simulateQ_bind, run, Common.bind_id] at ok
  cases eq : scan with
  | none => simp only [eq, simulateQ_pure, Common.pure_id] at ok; contradiction
  | some pair =>
    obtain ⟨r,d⟩ := pair
    simp only [eq,simulateQ_bind,Common.bind_id,simulateQ_pure,Common.pure_id] at ok
    obtain ⟨rfl,rfl,_⟩ := ok
    exact Correctness.search_sound test _ _ _ _ _ eq

private abbrev SignData := Option (Randomizer × Encoding × (Fin logLifetime → Digest))

private def signResult (picks : SignData) (u : Position → Digest) (ends : Ends)
    (r : SigningRequest) (depth : Depths) : Option Signature × Depths :=
  match picks with
  | none => (none,depth)
  | some (rho,d,path) =>
    (some (SignatureFields.toSignature ⟨r.leafIndex,rho,fun i ↦ opening u ends r.leafIndex i (d i),path⟩),
      disclose depth r.leafIndex d)

private theorem sign_result_run (u : Position → Digest) (p : PublicParameter) (ends : Ends)
    (bases : LeafIndex → Message → Randomizer) (r : SigningRequest) (depth : Depths) :
    simulateQ (atTable u) (disclosureSign p ends bases r depth) =
      simulateQ backing (signingData p ends bases r) >>= fun data ↦ pure (signResult data u ends r depth) := by
  rw [disclosureSign, simulateQ_bind,ordinary_atTable]
  apply bind_congr
  rintro (_ | ⟨rho,d,path⟩)
  · exact simulateQ_pure ..
  · simp only [simulateQ_bind,simulateQ_sequenceFin]
    rw [show (fun i ↦ simulateQ (atTable u) (readOpening ends r.leafIndex i (d i))) =
      (fun i ↦ pure (opening u ends r.leafIndex i (d i))) from
        funext fun i ↦ readOpening_atTable .., sequence_pure,pure_bind,simulateQ_pure]
    rfl

private theorem good_sign (back : Hash) (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer)
    (r : SigningRequest) (st : DisclosureState) (z : Option Signature × Depths)
    (good : GoodState (installedHash back p u ends high) (derivations p u bases) st)
    (step : Follows back present (simulateQ (atTable u) (disclosureSign p ends bases r st.depths)) z) :
    GoodState (installedHash back p u ends high) (derivations p u bases)
      ⟨z.2,st.log ++ [⟨r,z.1⟩]⟩ := by
  rw [sign_result_run,follows_bind] at step
  obtain ⟨data, hd, rz⟩ := step
  have hd := follows_hash _ _ _ hd
  change signResult data u ends r st.depths = z at rz
  subst z
  let h := installedHash back p u ends high
  let v := derivations p u bases
  have reply : simulateQ h ((hashScheme v).sign () r) = (signResult data u ends r st.depths).1 := by
    change simulateQ (back.compose _) _ = _
    rw [QueryImpl.simulateQ_compose,signing_eq,signFromOpenings_data,simulateQ_map,hd]
    cases data <;> rfl
  obtain ⟨old,replies⟩ := good
  constructor
  · simp only [List.map_append,List.map_cons,List.map_nil,Rpm.SufCma.logEntry]
    cases data with
    | none => exact depthsAgree_none old r
    | some tuple =>
      obtain ⟨rho,d,path⟩ := tuple
      apply depthsAgree_some old
      rw [SignatureFields.toSignature_fields]
      have answer : output h (messageInput p r.leafIndex r.message rho) =
          output back (messageInput p r.leafIndex r.message rho) := by
        have same := ordinary p u ends high (.message r.leafIndex)
          (r.message.bytes.toList ++ paddedDigest rho) (by decide : (12 : BitVec 5) ≠ 1)
        have eq := congrArg (simulateQ back) same
        rw [← QueryImpl.simulateQ_compose,eval_hash,eval_hash] at eq
        exact eq
      change Codeword.decode (output h (messageInput p r.leafIndex r.message rho)) = some d
      rw [answer]
      exact selected_digits back p ends bases r rho d path hd
  · simp only [List.map_append,List.map_cons,List.map_nil,List.mem_append,List.mem_singleton]
    rintro e (mem | rfl)
    · exact replies e mem
    · exact reply

private abbrev Calls := World + (SigningRequest →ₒ Option Signature)
private abbrev Obs := (Forgery × Bool) × DisclosureState

private theorem until_bind {α β γ : Type} (p : PublicParameter) (u : Position → Digest)
    (ends : Ends) (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer)
    (hit : γ) (x : OracleComp Calls α) (g : α → OracleComp Calls β) (st : DisclosureState)
    (f : β → DisclosureState → OracleComp World γ) :
    installedUntilWith hit p u ends high bases true (x >>= g) st f =
      installedUntilWith hit p u ends high bases true x st
        (fun a st' ↦ installedUntilWith hit p u ends high bases true (g a) st' f) := by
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
    (ends : Ends) (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer)
    (x : OracleComp Calls α) (st : DisclosureState) (f : α → DisclosureState → OracleComp World (Option Obs))
    (o : Obs) (good : GoodState (installedHash back p u ends high) (derivations p u bases) st)
    (survived : Follows back present (installedUntilWith none p u ends high bases true x st f) (some o)) :
    ∃ a st', GoodState (installedHash back p u ends high) (derivations p u bases) st' ∧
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
      exact ih z.1 _ (good_sign back p u ends high bases r st z good step) rest

private theorem until_verifier {α : Type} (back : Hash) (p : PublicParameter) (u : Position → Digest)
    (ends : Ends) (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer)
    (x : OracleComp HashSpec α) (st : DisclosureState) (f : α → DisclosureState → OracleComp World (Option Obs))
    (o : Obs) (survived : Follows back present (installedUntilWith none p u ends high bases true
      (simulateQ forwardHash x) st f) (some o)) :
    let h := installedHash back p u ends high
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

/-- The forgery, verifier bit and signing history when the installed game
finishes without a hidden read. A stopped path returns no observation. -/
noncomputable def observeClean (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer) (a : HashAdversary) :
    OracleComp World (Option ((Forgery × Bool) × DisclosureState)) := do
  let root ← simulateQ backing (endpointTree p ends logLifetime 0)
  installedUntilWith none p u ends high bases true (submitAndVerify a (PublicKeyFields.toPublicKey ⟨root,p⟩))
    ⟨initialDepths,[]⟩ fun result st ↦ pure (some (result,st))

private def wins : Option Obs → Bool
  | none => false
  | some ((f,ok),st) => RandomPermutationModel.sufCmaScheme.winningCondition
      (st.log.map Rpm.SufCma.logEntry) f && ok

private theorem map_until {α β γ : Type} (p : PublicParameter) (u : Position → Digest)
    (ends : Ends) (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer)
    (g : β → γ) (hit : β) (x : OracleComp Calls α) (st : DisclosureState)
    (f : α → DisclosureState → OracleComp World β) :
    g <$> installedUntilWith hit p u ends high bases true x st f =
      installedUntilWith (g hit) p u ends high bases true x st (fun a st' ↦ g <$> f a st') := by
  induction x using OracleComp.inductionOn generalizing st with
  | pure => rfl
  | query_bind t k ih =>
    rcases t with (n | t) | r
    · exact congrArg (OracleComp.queryBind (.inl n)) (funext fun v ↦ ih v st)
    · change g <$> (if _ then _ else _) = (if _ then _ else _)
      split
      · exact map_pure ..
      · rw [map_bind]; exact bind_congr fun v ↦ ih v st
    · change g <$> (_ >>= _) = (_ >>= _)
      rw [map_bind]; exact bind_congr fun z ↦ ih z.1 _

private theorem installedClean_observe (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer) (a : HashAdversary) :
    installedCleanGame p u ends high bases a = wins <$> observeClean p u ends high bases a := by
  unfold installedCleanGame observeClean
  rw [map_bind]
  apply bind_congr
  intro root
  rw [map_until]
  rfl

/-- Every supported winning observation has a structural or same-leaf digest
witness in the physical hash obtained from its own final cache and installed
chains. This includes verifier reads answered entirely by the installation. -/
private theorem supported_clean_run (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer) (a : HashAdversary)
    (f : Forgery) (ok : Bool) (st : DisclosureState) (c : HashSpec.QueryCache)
    (run : (some ((f,ok),st),c) ∈ support
      ((simulateQ HashSpec.romImpl (observeClean p u ends high bases a)).run ∅))
    :
    let back := completed c
    let h := back.compose (installed p u ends high)
    ∃ pk : PublicKeyFields, pk.parameter = p ∧
      (∀ t, Read h t (verifyWithHash pk f.message f.signature.fields) →
        (∀ a : Position, chainInput p a.1 a.2.1 a.2.2 (u a) ≠ t) → c t = some (back t)) ∧
      ((RandomPermutationModel.sufCmaScheme.winningCondition (st.log.map Rpm.SufCma.logEntry) f && ok) = true →
        CleanWitness ((completed c).compose (installed p u ends high)) (derivations p u bases)
      (st.log.map Rpm.SufCma.logEntry) f) := by
  dsimp only
  let back := completed c
  let h := installedHash back p u ends high
  let v := derivations p u bases
  have path := follows_cache back _ _ run (fun t w eq ↦ by change c t = some w at eq; simp [back,completed,eq])
  rw [observeClean,follows_bind] at path
  obtain ⟨root,rootRun,survived⟩ := path
  have rootEq := follows_hash _ _ _ rootRun
  let pk := PublicKeyFields.toPublicKey ⟨root,p⟩
  have pkEq : simulateQ h ((hashScheme v).keygen ()) = (pk,()) := by
    change simulateQ (back.compose _) _ = _
    rw [QueryImpl.simulateQ_compose,keygen_eq,simulateQ_bind,Common.bind_id,rootEq,simulateQ_pure]
    rfl
  have start : GoodState h v ⟨initialDepths,[]⟩ :=
    ⟨depthsAgree_nil h p,fun z hz ↦ by simp at hz⟩
  rw [submitAndVerify,until_bind] at survived
  obtain ⟨g,s,good,verification⟩ := until_history back p u ends high bases _ _ _ _ start survived
  rw [until_bind] at verification
  obtain ⟨outcome,reads⟩ := until_verifier back p u ends high bases
    (verifyWithHash pk.fields g.message g.signature.fields) _ _ _ verification
  change some ((g,simulateQ h (verifyWithHash pk.fields g.message g.signature.fields)),s) = some ((f,ok),st) at outcome
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := Option.some.inj outcome
  refine ⟨pk.fields, congrArg PublicKeyFields.parameter (PublicKeyFields.toPublicKey_fields _),
    fun t ht ↦ (reads t ht).2, ?_⟩
  intro won
  obtain ⟨won,valid⟩ := Bool.and_eq_true_iff.mp won
  have accepted : simulateQ h ((hashScheme v).verify (simulateQ h ((hashScheme v).keygen ())).1 f) = true := by
    rw [pkEq,hashScheme_verify]
    exact valid
  have key := (keygen_reference h v f.signature.fields.leafIndex).symm.trans pkEq
  have pub := congrArg (fun z : PublicKey × Unit ↦ z.1.fields) key
  rw [PublicKeyFields.toPublicKey_fields] at pub
  apply clean_witness back p u ends high bases _ st.depths _ good.1
  · rw [← (show (PublicKeyFields.mk _ p) = pk.fields from pub)] at reads
    exact fun t ht ↦ (reads t ht).1
  · exact win_witness h v _ f good.2 won accepted

/-- Every verifier read on a surviving run comes from an installed honest
edge or from an actual entry of the final backing cache. -/
theorem verifier_reads_cached (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer) (a : HashAdversary)
    (f : Forgery) (ok : Bool) (st : DisclosureState) (c : HashSpec.QueryCache)
    (run : (some ((f,ok),st),c) ∈ support
      ((simulateQ HashSpec.romImpl (observeClean p u ends high bases a)).run ∅)) :
    ∃ pk : PublicKeyFields, pk.parameter = p ∧
      ∀ t, Read ((completed c).compose (installed p u ends high)) t
          (verifyWithHash pk f.message f.signature.fields) →
        (∀ j : Position, chainInput p j.1 j.2.1 j.2.2 (u j) ≠ t) → c t = some (completed c t) := by
  obtain ⟨pk,hp,reads,_⟩ := supported_clean_run p u ends high bases a f ok st c run
  exact ⟨pk,hp,reads⟩

/-- A winning supported observation has a structural or same-leaf digest
witness in the hash supplied by its final cache and the installed edges. -/
theorem supported_clean_witness (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer) (a : HashAdversary)
    (f : Forgery) (ok : Bool) (st : DisclosureState) (c : HashSpec.QueryCache)
    (run : (some ((f,ok),st),c) ∈ support
      ((simulateQ HashSpec.romImpl (observeClean p u ends high bases a)).run ∅))
    (won : RandomPermutationModel.sufCmaScheme.winningCondition (st.log.map Rpm.SufCma.logEntry) f && ok) :
    CleanWitness ((completed c).compose (installed p u ends high)) (derivations p u bases)
      (st.log.map Rpm.SufCma.logEntry) f := by
  obtain ⟨_,_,_,legit⟩ := supported_clean_run p u ends high bases a f ok st c run
  exact legit won

/-- Probability of the two remaining witnesses at a leaf on a contact-free
transcript. Every request, including a failed one, is retained for the
no-reuse test. -/
noncomputable def cleanWitnessPr (p : PublicParameter) (ends : Ends) (high : Position → BitVec 112)
    (bases : LeafIndex → Message → Randomizer) (a : HashAdversary) : ℝ≥0∞ :=
    Pr{let pair ← ($ᵗ (Position → Digest)) >>= fun u ↦
      (u,·) <$> (simulateQ HashSpec.romImpl (observeClean p u ends high bases a)).run ∅}[
      match pair.2.1 with
      | none => False
      | some ((f,_),st) => SigningTranscript.NoLeafIndexReused (st.log.map Rpm.SufCma.logEntry) ∧
        CleanWitness ((completed pair.2.2).compose (installed p pair.1 ends high))
          (derivations p pair.1 bases) (st.log.map Rpm.SufCma.logEntry) f]

/-- The two witnesses on the observed transcript cover every masked clean win. -/
theorem maskedCleanWin_le_witness (p : PublicParameter) (ends : Ends) (high : Position → BitVec 112)
    (bases : LeafIndex → Message → Randomizer) (a : HashAdversary) :
    maskedCleanWin p ends high bases a ≤ cleanWitnessPr p ends high bases a := by
  unfold maskedCleanWin cleanWitnessPr
  apply prEvent_bind_mono_of_forall_le
  intro u
  rw [masked_eq_installed_clean,installedClean_observe,simulateQ_map,StateT.run'_eq,StateT.run_map]
  simp only [prEvent_map]
  exact prEvent_mono_of_support _ _ _ fun z hz yes ↦ by
    obtain ⟨(_ | ⟨⟨f,ok⟩,st⟩),c⟩ := z
    · contradiction
    · have win := (Bool.and_eq_true_iff.mp yes).1
      exact ⟨(of_decide_eq_true win).1, supported_clean_witness p u ends high bases a f ok st c hz yes⟩

open scoped ENNReal BigOperators in
/-- Both witness probabilities use the same sampled table, signing history,
forgery, and physical query budget. -/
noncomputable def averageCleanWitness (a : HashAdversary) : ℝ :=
  𝔼 p : Digest, 𝔼 base : LeafIndex × Message → Digest, 𝔼 r : Chain → ChainRest,
    (cleanWitnessPr p (chainEndpoints r) (chainHigh r) (fun k m ↦ base (k,m)) a).toReal

theorem averageMaskedCleanWin_le_cleanWitness (a : HashAdversary) :
    averageMaskedCleanWin a ≤ averageCleanWitness a := by
  unfold averageMaskedCleanWin averageCleanWitness
  apply Finset.expect_le_expect
  intro p _
  apply Finset.expect_le_expect
  intro base _
  apply Finset.expect_le_expect
  intro r _
  apply ENNReal.toReal_mono _ (maskedCleanWin_le_witness ..)
  exact ((prEvent_le_one _).trans_lt ENNReal.one_lt_top).ne

end LeanXmss.ProgrammedChains
end

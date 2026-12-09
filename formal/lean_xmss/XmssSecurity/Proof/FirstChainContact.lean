module

public import XmssSecurity.Proof.DisclosureOrder
import all XmssSecurity.Proof.DisclosureContact
import all XmssSecurity.Proof.DisclosureGame
import all XmssSecurity.Proof.SigningDisclosure
import all XmssSecurity.Proof.VisibleChains

/-!
# First contact in the installed chain game

A stopped execution returns its designated result on a physical read of a concealed predecessor.
Up to this stopping point all installed replies, including cached replies and
the full high bits, are the ones produced by the disclosure caller.
-/

public section
namespace LeanXmss.ProgrammedChains
open HashSig HashSig.OverPermutation Verification VerifierWitness OracleComp OracleSpec
open Common Common.SufCma DerivationTable

/-- Execute the caller up to its first matching blind probe. A hit returns
the specified result immediately. Otherwise the terminal continuation sees the
same value and the same backing hash and coin transcript as the masked caller. -/
def stopOnMatch {α : Type} (onHit : Bool) (u : Position → Digest) :
    OracleComp DisclosureSpec α → (α → OracleComp World Bool) → OracleComp World Bool
  | .pure v, f => f v
  | .queryBind (.inl t) k, f => .queryBind t fun v ↦ stopOnMatch onHit u (k v) f
  | .queryBind (.inr (.inl i)) k, f => stopOnMatch onHit u (k (u i)) f
  | .queryBind (.inr (.inr (i,v))) k, f => if u i = v then pure onHit else stopOnMatch onHit u (k ()) f

private abbrev stop {α : Type} := stopOnMatch (α := α) true

private theorem stop_bind {onHit : Bool} {α β : Type} (u : Position → Digest) (x : OracleComp DisclosureSpec α)
    (g : α → OracleComp DisclosureSpec β) (f : β → OracleComp World Bool) :
    stopOnMatch onHit u (x >>= g) f = stopOnMatch onHit u x (fun v ↦ stopOnMatch onHit u (g v) f) := by
  induction x using OracleComp.inductionOn with
  | pure => rfl
  | query_bind t k ih =>
    rcases t with t | (i | ⟨i,v⟩)
    · exact congrArg (OracleComp.queryBind t) (funext ih)
    · exact ih (u i)
    · change (if u i = v then _ else _) = (if u i = v then _ else _)
      split <;> first | rfl | exact ih ()

private theorem stop_map {onHit : Bool} {α β : Type} (u : Position → Digest) (x : OracleComp DisclosureSpec α)
    (g : α → β) (f : β → OracleComp World Bool) :
    stopOnMatch onHit u (g <$> x) f = stopOnMatch onHit u x (fun v ↦ f (g v)) := by
  rw [← bind_pure_comp, stop_bind]
  rfl

private theorem stop_zero {onHit : Bool} {α : Type} (u : Position → Digest) (x : OracleComp DisclosureSpec α)
    (h : QueryCostAtMost x disclosureCost 0) (f : α → OracleComp World Bool) :
    stopOnMatch onHit u x f = (simulateQ (atTable u) x >>= f) := by
  induction x using OracleComp.inductionOn with
  | pure => rw [simulateQ_pure,pure_bind]; rfl
  | query_bind t k ih =>
    obtain ⟨fee,tail⟩ := (isWeightBound_query_bind_iff ..).mp h
    rw [simulateQ_query_bind,bind_assoc]
    rcases t with t | (i | ⟨i,v⟩)
    · exact congrArg (OracleComp.queryBind t) (funext fun v ↦ ih v (tail v))
    · exact ih (u i) (tail _)
    · exact False.elim (by change 1 ≤ 0 at fee; omega)

private abbrev forwardCell : QueryImpl (CellAccess Position) (OracleComp DisclosureSpec) :=
  fun t ↦ liftM (DisclosureSpec.query (.inr t))

private def stopCell {onHit : Bool} {α : Type} (u : Position → Digest) :
    OracleComp (CellAccess Position) α → (α → OracleComp World Bool) → OracleComp World Bool
  | .pure v, f => f v
  | .queryBind (.inl i) k,f => stopCell (onHit := onHit) u (k (u i)) f
  | .queryBind (.inr (i,v)) k,f => if u i = v then pure onHit else stopCell (onHit := onHit) u (k ()) f

private theorem stop_lift {onHit : Bool} {α : Type} (u : Position → Digest) (x : OracleComp (CellAccess Position) α)
    (f : α → OracleComp World Bool) : stopOnMatch onHit u (simulateQ forwardCell x) f = stopCell (onHit := onHit) u x f := by
  induction x using OracleComp.inductionOn with
  | pure => rfl
  | query_bind t k ih =>
    rcases t with i | ⟨i,v⟩
    · exact ih (u i)
    · change (if u i = v then _ else _) = (if u i = v then _ else _)
      split <;> first | rfl | exact ih ()

/-- The input of a physical hash call contains the correct predecessor at a depth
strictly below every opening disclosed so far. -/
noncomputable def contactAt (p : PublicParameter) (u : Position → Digest) (d : Depths) (x : HashInput) : Bool :=
  match decodeProbe p x with
  | none => false
  | some (a,v) => decide (a.2.2.val < (d a.1 a.2.1).val ∧ u a = v)

private theorem stop_hash {onHit : Bool} (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (d : Depths) (x : HashInput) (f : HashOutput → OracleComp World Bool) :
    stopOnMatch onHit u (maskedHash p ends high d x) f =
      if contactAt p u d x then pure onHit else simulateQ (fun t ↦ hq t : QueryImpl HashSpec (OracleComp World))
        (installed p u ends high x) >>= f := by
  unfold maskedHash
  rw [stop_bind, stop_lift]
  have back (act : OracleComp HashSpec HashOutput) :
      stopOnMatch onHit u (simulateQ backingHash act) f = simulateQ (fun t ↦ hq t : QueryImpl HashSpec (OracleComp World)) act >>= f := by
    rw [stop_zero _ _ (backingHash_zero _), ordinary_atTable]
  unfold physicalProbe contactAt
  cases dec : decodeProbe p x with
  | none =>
    have miss := installed_miss p u ends high x (fun a eq ↦ by
      have h := (decodeProbe_eq_some p x a (u a)).2 eq
      simp [dec] at h)
    simp only [miss, Bool.false_eq_true, ite_false]
    exact back (oracleHashWithHash x)
  | some pair =>
    obtain ⟨a,v⟩ := pair
    have addr := (decodeProbe_eq_some p x a v).1 dec
    by_cases exp : (d a.1 a.2.1).val ≤ a.2.2.val
    · simp only [ite_eq_left exp, Nat.not_lt.mpr exp, false_and, decide_false, Bool.false_eq_true, ite_false]
      change stopCell (onHit := onHit) u (if u a = v then _ else _) _ = _
      by_cases eq : u a = v
      · subst v
        rw [ite_eq_left rfl, ← addr, installed_hit]
        simp only [opening]
        split <;> apply back
      · rw [ite_eq_right eq, ← addr, wrong_predecessor _ _ _ _ _ _ _ _ eq]
        apply back
    · simp only [ite_eq_right exp, Nat.lt_of_not_ge exp, true_and, decide_eq_true_eq]
      change (if u a = v then _ else _) = (if u a = v then _ else _)
      split
      · rfl
      · rename_i ne
        rw [← addr,wrong_predecessor _ _ _ _ _ _ _ _ ne]
        apply back

/-- Execute a client on the installed physical hash oracle, optionally stopping on
the first concealed predecessor. Signing runs the ordinary backing oracle and returns
the actual signature together with its updated disclosure thresholds. -/
noncomputable def installedUntilWith {α β : Type} (onHit : β) (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer) (halt : Bool) :
    OracleComp (World + (SigningRequest →ₒ Option Signature)) α → DisclosureState →
      (α → DisclosureState → OracleComp World β) → OracleComp World β
  | .pure v, st, f => f v st
  | .queryBind (.inl (.inl n)) k, st, f =>
    .queryBind (.inl n) fun v ↦ installedUntilWith onHit p u ends high bases halt (k v) st f
  | .queryBind (.inl (.inr x)) k, st, f => if halt && contactAt p u st.depths x then pure onHit else do
    let v ← simulateQ (fun t ↦ hq t : QueryImpl HashSpec (OracleComp World)) (installed p u ends high x)
    installedUntilWith onHit p u ends high bases halt (k v) st f
  | .queryBind (.inr req) k, st, f => do
    let (v,d) ← simulateQ (atTable u) (disclosureSign p ends bases req st.depths)
    installedUntilWith onHit p u ends high bases halt (k v) ⟨d,st.log ++ [⟨req,v⟩]⟩ f

/-- Installed execution in which a detected contact succeeds immediately. -/
noncomputable abbrev installedUntil {α : Type} := installedUntilWith (α := α) true

/-- Stop a client on its first physical read of a concealed predecessor. -/
noncomputable abbrev installedFirst {α : Type} (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer) :=
  installedUntil (α := α) p u ends high bases true

private theorem stop_run {onHit : Bool} {α : Type} (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer)
    (x : OracleComp (World + (SigningRequest →ₒ Option Signature)) α) (st : DisclosureState)
    (f : α → DisclosureState → OracleComp World Bool) :
    stopOnMatch onHit u ((simulateQ (disclosureOracle p ends high bases) x).run st) (fun z ↦ f z.1 z.2) =
      installedUntilWith onHit p u ends high bases true x st f := by
  induction x using OracleComp.inductionOn generalizing st with
  | pure => rfl
  | query_bind t k ih =>
    rw [simulateQ_query_bind, StateT.run_bind, stop_bind]
    rcases t with (n | x) | req
    · exact congrArg (OracleComp.queryBind (.inl n)) (funext fun v ↦ ih v st)
    · change stopOnMatch onHit u ((fun v ↦ (v,st)) <$> maskedHash p ends high st.depths x) _ =
        (if contactAt p u st.depths x then _ else _)
      refine (stop_map u (maskedHash p ends high st.depths x) (fun v ↦ (v,st))
        (fun z ↦ stopOnMatch onHit u ((simulateQ (disclosureOracle p ends high bases) (k z.1)).run z.2) (fun z ↦ f z.1 z.2))).trans ?_
      rw [stop_hash]
      split
      · rfl
      · exact bind_congr fun v ↦ ih v st
    · change stopOnMatch onHit u ((fun z : Option Signature × Depths ↦ (z.1,DisclosureState.mk z.2 (st.log ++ [⟨req,z.1⟩]))) <$>
        disclosureSign p ends bases req st.depths) _ = _
      refine (stop_map u (disclosureSign p ends bases req st.depths)
        (fun z ↦ (z.1,DisclosureState.mk z.2 (st.log ++ [⟨req,z.1⟩])))
        (fun z ↦ stopOnMatch onHit u ((simulateQ (disclosureOracle p ends high bases) (k z.1)).run z.2) (fun z ↦ f z.1 z.2))).trans ?_
      rw [stop_zero _ _ (disclosureSign_zero ..)]
      exact bind_congr fun z ↦ ih z.1 _

/-- The installed game stopped on the first concealed chain input among all direct
adversary and verifier calls. Key generation and honest signing share its ROM cache. -/
noncomputable def installedFirstContact (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer) (a : HashAdversary) :
    OracleComp World Bool := do
  let root ← simulateQ (fun t ↦ hq t : QueryImpl HashSpec (OracleComp World)) (endpointTree p ends logLifetime 0)
  installedFirst p u ends high bases (submitAndVerify a (PublicKeyFields.toPublicKey ⟨root,p⟩))
    ⟨initialDepths,[]⟩ (fun _ _ ↦ pure false)

private theorem stop_disclosureGame (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer) (a : HashAdversary) :
    stop u (disclosureGame p ends high bases a) (fun _ ↦ pure false) =
      installedFirstContact p u ends high bases a := by
  unfold stop disclosureGame installedFirstContact
  rw [stop_bind, stop_zero _ _ (backingHash_zero _),ordinary_atTable]
  apply bind_congr
  intro root
  rw [stop_bind]
  exact stop_run p u ends high bases _ _ (fun _ _ ↦ pure false)

/-- Run the installed verifier and signing game, rejecting immediately on a
physical contact with a concealed predecessor. The terminal test uses the signing
log and verification result of the surviving path. -/
noncomputable def installedCleanGame (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer) (a : HashAdversary) :
    OracleComp World Bool := do
  let root ← simulateQ (fun t ↦ hq t : QueryImpl HashSpec (OracleComp World)) (endpointTree p ends logLifetime 0)
  installedUntilWith false p u ends high bases true (submitAndVerify a (PublicKeyFields.toPublicKey ⟨root,p⟩))
    ⟨initialDepths,[]⟩ fun (f,ok) st ↦
      pure (RandomPermutationModel.sufCmaScheme.winningCondition (st.log.map Rpm.SufCma.logEntry) f && ok)

/-- For each installed table, the contact-free masked execution is exactly the
installed execution killed at the first contact, including all oracle calls. -/
theorem masked_eq_installed_clean (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer) (a : HashAdversary) :
    stopOnMatch false u (disclosureGame p ends high bases a) pure =
      installedCleanGame p u ends high bases a := by
  unfold disclosureGame installedCleanGame
  rw [stop_bind, stop_zero _ _ (backingHash_zero _), ordinary_atTable]
  apply bind_congr
  intro root
  rw [stop_bind]
  rw [← stop_run]
  apply congrArg
  funext ⟨⟨f, ok⟩, st⟩
  rfl

private def matched (u : Position → Digest) : List (Position ⊕ (Position × Digest)) → Bool
  | [] => false
  | .inl _ :: qs => matched u qs
  | .inr (i,v) :: qs => decide (u i = v) || matched u qs

private theorem matched_iff (u : Position → Digest) (qs : List (Position ⊕ (Position × Digest))) :
    matched u qs = true ↔ ∃ j, Sum.inr (j,u j) ∈ qs := by
  induction qs with
  | nil => simp [matched]
  | cons cmd qs ih =>
    rcases cmd with i | ⟨i,v⟩
    · simpa only [matched,List.mem_cons,Sum.inr_ne_inl,false_or] using ih
    · simp only [matched,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons,exists_or,Sum.inr.injEq,Prod.mk.injEq]
      constructor
      · rintro (eq | tail)
        · exact Or.inl ⟨i,rfl,eq⟩
        · exact Or.inr tail
      · rintro (⟨j,rfl,eq⟩ | tail)
        · exact Or.inl eq
        · exact Or.inr tail

private theorem run_step {α : Type} (t : World.Domain) (k : World.Range t → OracleComp World α)
    (c : HashSpec.QueryCache) :
    (simulateQ HashSpec.romImpl (.queryBind t k)).run' c =
      ((HashSpec.romImpl t).run c >>= fun z ↦ (simulateQ HashSpec.romImpl (k z.1)).run' z.2) := by
  change (simulateQ HashSpec.romImpl (liftM (World.query t) >>= k)).run' c = _
  simp only [simulateQ_query_bind,StateT.run'_eq,StateT.run_bind,map_bind]
  rfl

private theorem stop_trace {α : Type} (u : Position → Digest) (x : OracleComp DisclosureSpec α)
    (c : HashSpec.QueryCache) :
    (simulateQ HashSpec.romImpl (stop u x (fun _ ↦ pure false))).run' c =ᵈ
      matched u <$> maskedCommands u x c := by
  induction x using OracleComp.inductionOn generalizing c with
  | pure =>
    change (simulateQ HashSpec.romImpl (pure false)).run' c =ᵈ matched u <$> pure []
    simp only [simulateQ_pure,StateT.run'_eq,StateT.run_pure,map_pure]
    exact EvalDistEq.refl (pure false : ProbComp Bool)
  | query_bind t k ih =>
    rcases t with t | (i | ⟨i,v⟩)
    · change (simulateQ HashSpec.romImpl (.queryBind t _)).run' c =ᵈ (matched u <$> ((HashSpec.romImpl t).run c >>= _))
      rw [run_step,map_bind]
      exact EvalDistEq.bind_right _ fun z ↦ ih z.1 z.2
    · change _ =ᵈ matched u <$> ((Sum.inl i :: ·) <$> maskedCommands u (k (u i)) c)
      rw [Functor.map_map]
      exact ih (u i) c
    · change (simulateQ HashSpec.romImpl (if u i = v then _ else _)).run' c =ᵈ
        matched u <$> ((Sum.inr (i,v) :: ·) <$> maskedCommands u (k ()) c)
      rw [Functor.map_map]
      by_cases eq : u i = v
      · simp only [ite_eq_left eq, matched,decide_eq_true eq,Bool.true_or]
        exact (EvalDistEq.map_const _ true).symm
      · simp only [ite_eq_right eq, matched,decide_eq_false eq,Bool.false_or]
        exact ih () c

open scoped ENNReal in
private theorem pr_installedFirstContact_eq (p : PublicParameter) (ends : Ends) (high : Position → BitVec 112)
    (bases : LeafIndex → Message → Randomizer) (a : HashAdversary) :
    Pr{let u ← $ᵗ (Position → Digest)
       let b ← (simulateQ HashSpec.romImpl (installedFirstContact p u ends high bases a)).run' ∅}[
      b = true] =
      Pr{let u ← $ᵗ (Position → Digest); let qs ← maskedCommands u (disclosureGame p ends high bases a) ∅}[
        ∃ j, Sum.inr (j,u j) ∈ qs] := by
  apply prEvent_bind_congr_of_forall
  intro u
  rw [← stop_disclosureGame, (stop_trace u _ ∅).prEvent_eq (· = true)]
  simp only [prEvent_map, matched_iff]

open scoped ENNReal in
/-- A first physical read of a still-concealed honest predecessor, running the
installed ROM up to that read, costs one unit per adversary or verifier call. -/
theorem pr_installedFirstContact_le (p : PublicParameter) (ends : Ends) (high : Position → BitVec 112)
    (bases : LeafIndex → Message → Randomizer) (a : HashAdversary) (q : Nat)
    (direct : ∀ pk, QueryCostAtMost (a pk) advHashCalls q) :
    Pr{let u ← $ᵗ (Position → Digest)
       let b ← (simulateQ HashSpec.romImpl (installedFirstContact p u ends high bases a)).run' ∅}[
      b = true] ≤ ((q+69 : Nat) : ℝ≥0∞) / 2^144 := by
  exact (pr_installedFirstContact_eq ..).le.trans (pr_masked_match_le p ends high bases a q direct)

open scoped ENNReal in
/-- The installed and masked transcripts share the same expected charge up
to first contact with a concealed predecessor. -/
theorem pr_installedFirstContact_le_expected (p : PublicParameter) (ends : Ends) (high : Position → BitVec 112)
    (bases : LeafIndex → Message → Randomizer) (a : HashAdversary) :
    Pr{let u ← $ᵗ (Position → Digest)
       let b ← (simulateQ HashSpec.romImpl (installedFirstContact p u ends high bases a)).run' ∅}[
      b = true] ≤ expectedProbeLoss (disclosureGame p ends high bases a) ∅ :=
  (pr_installedFirstContact_eq ..).le.trans (pr_masked_match_le_expected ..)

end LeanXmss.ProgrammedChains
end

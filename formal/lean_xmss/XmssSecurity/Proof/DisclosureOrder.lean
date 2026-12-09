module

public import XmssSecurity.Proof.DisclosureContact
public import XmssSecurity.Proof.DisclosureGame
import all XmssSecurity.Proof.SigningDisclosure
import all XmssSecurity.Proof.VisibleChains
import all XmssSecurity.Proof.DisclosureContact
import all XmssSecurity.Proof.DisclosureGame
import all XmssSecurity.Proof.HiddenProbes

/-!
# Order of chain probes and disclosures

For a fixed predecessor the caller remembers whether it has returned that cell.
Every subsequent probe of that predecessor would violate the access order.
The disclosure threshold accounts for prior successful signing responses at its leaf.
-/

public section
namespace LeanXmss.ProgrammedChains
open HashSig HashSig.OverPermutation Verification VerifierWitness OracleComp OracleSpec
open Common Common.SufCma

private def Exposed (depth : Depths) (j : Position) : Prop := (depth j.1 j.2.1).val ≤ j.2.2.val

/-- Pathwise access order for one cell. A read marks it seen and a probe requires
it still unseen. Ordinary hash or coin replies preserve the flag. -/
def Ordered {α : Type} (j : Position) (post : Bool → α → Prop) :
    OracleComp DisclosureSpec α → Bool → Prop
  | .pure x,s => post s x
  | .queryBind (.inl _) k,s => ∀ v, Ordered j post (k v) s
  | .queryBind (.inr (.inl i)) k,s => ∀ v, Ordered j post (k v) (s || decide (i = j))
  | .queryBind (.inr (.inr (i,_))) k,s => (i = j → s = false) ∧ Ordered j post (k ()) s

private theorem ordered_bind {α β : Type} (j : Position) (post : Bool → β → Prop)
    (x : OracleComp DisclosureSpec α) (k : α → OracleComp DisclosureSpec β) (s : Bool) :
    Ordered j post (x >>= k) s ↔ Ordered j (fun b v ↦ Ordered j post (k v) b) x s := by
  induction x using OracleComp.inductionOn generalizing s with
  | pure v => rfl
  | query_bind t next ih =>
    rcases t with t | (i | ⟨i,v⟩)
    · exact forall_congr' fun a ↦ ih a _
    · exact forall_congr' fun a ↦ ih a _
    · exact and_congr_right' (ih () _)

private theorem ordered_mono {α : Type} (j : Position) {p r : Bool → α → Prop}
    (x : OracleComp DisclosureSpec α) (s : Bool) (h : Ordered j p x s)
    (imp : ∀ b v, p b v → r b v) : Ordered j r x s := by
  induction x using OracleComp.inductionOn generalizing s with
  | pure v => exact imp s v h
  | query_bind t k ih =>
    rcases t with t | (i | ⟨i,v⟩)
    · exact fun a ↦ ih a _ (h a)
    · exact fun a ↦ ih a _ (h a)
    · exact ⟨h.1, ih () _ h.2⟩

private theorem ordered_back {α : Type} (j : Position) (x : OracleComp HashSpec α)
    (s : Bool) : Ordered j (fun b _ ↦ b = s) (simulateQ backingHash x) s := by
  induction x using OracleComp.inductionOn with
  | pure => trivial
  | query_bind t k ih =>
    rw [simulateQ_query_bind]
    exact fun v ↦ ih v

private theorem visible_read (d : Depths) (s : Bool) {i j : Position}
    (h : s = true → Exposed d j) (e : Exposed d i) :
    (s || decide (i = j)) = true → Exposed d j := by
  by_cases eq : i = j
  · subst i; exact fun _ ↦ e
  · simpa [eq] using h

private theorem back_with {α : Type} (j : Position) (x : OracleComp HashSpec α) (s : Bool)
    {P : Bool → Prop} (h : P s) : Ordered j (fun b _ ↦ P b) (simulateQ backingHash x) s :=
  ordered_mono j _ s (ordered_back j x s) (fun _ _ eq ↦ eq ▸ h)

private abbrev physicalRun (x : OracleComp (CellAccess Position) (OracleComp HashSpec HashOutput)) :=
  simulateQ (fun t ↦ liftM (DisclosureSpec.query (.inr t)) :
    QueryImpl (CellAccess Position) (OracleComp DisclosureSpec)) x >>= fun act ↦ simulateQ backingHash act

private theorem physical_read (j i : Position) (P : Bool → HashOutput → Prop) (s : Bool)
    (k : Digest → OracleComp (CellAccess Position) (OracleComp HashSpec HashOutput)) :
    Ordered j P (physicalRun (.queryBind (.inl i) k)) s ↔
      ∀ v, Ordered j P (physicalRun (k v)) (s || decide (i = j)) := Iff.rfl

private theorem ordered_hash (p : PublicParameter) (ends : Ends) (high : Position → BitVec 112)
    (d : Depths) (x : HashInput) (j : Position) (s : Bool) (h : s = true → Exposed d j) :
    Ordered j (fun b _ ↦ b = true → Exposed d j) (maskedHash p ends high d x) s := by
  change Ordered j _ (physicalRun _) s
  unfold physicalProbe
  cases dec : decodeProbe p x with
  | none => exact back_with j _ s h
  | some pair =>
    obtain ⟨i,v⟩ := pair
    dsimp only
    by_cases hi : (d i.1 i.2.1).val ≤ i.2.2.val
    · rw [ite_eq_left hi]
      apply (physical_read ..).2
      intro cur
      have h' := visible_read d s h (show Exposed d i from hi)
      by_cases hc : cur = v
      · simp only [hc, ite_true]
        by_cases hn : i.2.2.succ.val < 3
        · simp only [dite_eq_left hn]
          apply (physical_read ..).2
          intro nxt
          have e : Exposed d (i.1,i.2.1,⟨_,hn⟩) := Nat.le.step hi
          exact back_with j _ _ (visible_read d _ h' e)
        · simp only [dite_eq_right hn]
          exact back_with j _ _ h'
      · simp only [hc, ite_false]
        exact back_with j _ _ h'
    · rw [ite_eq_right hi]
      refine ⟨?_, back_with j _ s h⟩
      rintro rfl
      cases s with
      | false => rfl
      | true => exact False.elim (hi (h rfl))

private theorem ordered_sequence {α : Type} {n : Nat} (j : Position) (P : Bool → Prop)
    (f : Fin n → OracleComp DisclosureSpec α) (step : ∀ i b, P b → Ordered j (fun s _ ↦ P s) (f i) b)
    (b : Bool) (hb : P b) : Ordered j (fun s _ ↦ P s) (sequenceFin f) b := by
  induction n generalizing b with
  | zero => exact hb
  | succ n ih =>
    rw [sequenceFin_succ, ordered_bind]
    apply ordered_mono _ _ _ (step 0 b hb)
    intro s _ hs
    rw [ordered_bind]
    exact ih _ (fun i ↦ step i.succ) _ hs

private theorem ordered_sign (p : PublicParameter) (ends : Ends) (ctx : SigningContext)
    (r : XmssSecurity.SignRequest) (d : Depths) (j : Position) (s : Bool) (h : s = true → Exposed d j) :
    Ordered j (fun b v ↦ b = true → Exposed v.2 j) (disclosureSign p ctx.root ends r.leafIndex r.message (ctx.bases r.leafIndex r.message) XmssSecurity.signingAttemptLimit 0 (ctx.path r.leafIndex) d) s := by
  unfold disclosureSign
  rw [ordered_bind]
  apply ordered_mono _ _ _ (ordered_back ..)
  rintro b (_ | ⟨rho,ds⟩) eq <;> subst b
  · exact h
  · let d' := disclose d r.leafIndex ds
    have h' : s = true → Exposed d' j := fun hs ↦ Nat.le_trans (disclose_le ..) (h hs)
    apply (ordered_bind ..).2
    apply ordered_sequence j (fun b ↦ b = true → Exposed d' j) _ _ _ h'
    intro i b hb
    unfold readOpening
    split
    · rename_i short
      have exposed : Exposed d' (r.leafIndex,i,⟨(ds i).val,short⟩) := by
        change (disclose d r.leafIndex ds r.leafIndex i).val ≤ (ds i).val
        unfold disclose
        split
        · exact (min_le_right (d r.leafIndex i) (ds i) : _)
        · contradiction
      exact fun _ ↦ visible_read _ _ hb exposed
    · exact hb

private theorem ordered_oracle (p : PublicParameter) (ends : Ends) (high : Position → BitVec 112)
    (ctx : SigningContext) (j : Position) (t) (st : DisclosureState)
    (s : Bool) (h : s = true → Exposed st.depths j) :
    Ordered j (fun b z ↦ b = true → Exposed z.2.depths j)
      (((disclosureOracle p ends high ctx) t).run st) s := by
  rcases t with (n | x) | r
  · exact fun _ ↦ h
  · change Ordered j _ ((fun v ↦ (v,st)) <$> maskedHash p ends high st.depths x) s
    rw [← bind_pure_comp, ordered_bind]
    exact ordered_hash p ends high st.depths x j s h
  · change Ordered j _ ((fun (z : Option XmssSecurity.Signature × Depths) ↦ (z.1,DisclosureState.mk z.2 (st.log ++ [⟨r,z.1⟩]))) <$> _) s
    rw [← bind_pure_comp, ordered_bind]
    exact ordered_sign p ends ctx r st.depths j s h

private theorem ordered_run {α : Type} (p : PublicParameter) (ends : Ends) (high : Position → BitVec 112)
    (ctx : SigningContext) (j : Position)
    (x : OracleComp (World + XmssSecurity.SigningSpec) α) (st : DisclosureState)
    (s : Bool) (h : s = true → Exposed st.depths j) :
    Ordered j (fun b z ↦ b = true → Exposed z.2.depths j)
      ((simulateQ (disclosureOracle p ends high ctx) x).run st) s := by
  induction x using OracleComp.inductionOn generalizing s st with
  | pure => exact h
  | query_bind t k ih =>
    rw [simulateQ_query_bind, StateT.run_bind, ordered_bind]
    exact ordered_mono _ _ _ (ordered_oracle p ends high ctx j t st s h)
      fun b z hz ↦ ih z.1 _ _ hz

/-- For every reply path and every position, a physical probe of that position
precedes its first read. This includes all signing requests and final verification. -/
theorem disclosureRun_ordered {α : Type} (p : PublicParameter) (ends : Ends)
    (high : Position → BitVec 112) (ctx : SigningContext)
    (a : OracleComp (World + XmssSecurity.SigningSpec) α) (j : Position) :
    Ordered j (fun _ _ ↦ True) (disclosureRun p ends high ctx a) false :=
  ordered_mono _ _ _ (ordered_run p ends high ctx j a ⟨initialDepths,[]⟩ false (by simp))
    fun _ _ _ ↦ trivial

private theorem probe_before_read {α : Type} (u : Position → Digest) (j : Position)
    (x : OracleComp DisclosureSpec α) (c : HashSpec.QueryCache) (s : Bool)
    (h : Ordered j (fun _ _ ↦ True) x s) (qs : List (Position ⊕ (Position × Digest)))
    (hq : qs ∈ support (maskedCommands u x c)) (hit : .inr (j,u j) ∈ qs) :
    s = false ∧ u j ∈ guessesBefore j qs := by
  induction x using OracleComp.inductionOn generalizing c s qs with
  | pure v =>
    change qs ∈ support (pure [] : ProbComp _) at hq
    simp_all
  | query_bind t k ih =>
    rcases t with t | (i | ⟨i,v⟩)
    · change qs ∈ support ((HashSpec.romImpl t).run c >>= _) at hq
      rw [mem_support_bind_iff] at hq
      obtain ⟨z,_,hz⟩ := hq
      exact ih z.1 z.2 s (h _) qs hz hit
    · change qs ∈ support ((.inl i :: ·) <$> maskedCommands u (k (u i)) c) at hq
      rw [support_map] at hq
      obtain ⟨tail,ht,rfl⟩ := hq
      have sub := ih (u i) c _ (h _) tail ht (by simpa using hit)
      by_cases eq : i = j <;> simp_all [guessesBefore]
    · change qs ∈ support ((.inr (i,v) :: ·) <$> maskedCommands u (k ()) c) at hq
      rw [support_map] at hq
      obtain ⟨tail,ht,rfl⟩ := hq
      rcases List.mem_cons.mp hit with head | rest
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj head)
        exact ⟨h.1 rfl,by simp [guessesBefore]⟩
      · have sub := ih () c s h.2 tail ht rest
        by_cases eq : i = j <;> simp_all [guessesBefore]

open scoped ENNReal in
private theorem pr_masked_match_le_before {α : Type} (p : PublicParameter) (ends : Ends) (high : Position → BitVec 112)
    (ctx : SigningContext) (a : OracleComp (World + XmssSecurity.SigningSpec) α) (c : HashSpec.QueryCache) :
    Pr{let u ← $ᵗ (Position → Digest); let qs ← maskedCommands u (disclosureRun p ends high ctx a) c}[
      ∃ j, Sum.inr (j,u j) ∈ qs] ≤ Pr{let u ← $ᵗ (Position → Digest); let qs ← maskedCommands u (disclosureRun p ends high ctx a) c}[
        ∃ j, u j ∈ guessesBefore j qs] := by
  let joint := ($ᵗ (Position → Digest)) >>= fun u ↦ (Prod.mk u) <$> maskedCommands u (disclosureRun p ends high ctx a) c
  have cmp := prEvent_mono_of_support joint (fun (u,qs) ↦ ∃ j, Sum.inr (j,u j) ∈ qs)
    (fun (u,qs) ↦ ∃ j, u j ∈ guessesBefore j qs) (by
      rintro ⟨u,qs⟩ hq ⟨j,hj⟩
      unfold joint at hq
      rw [mem_support_bind_iff] at hq
      obtain ⟨t,_,ht⟩ := hq
      rw [support_map] at ht
      obtain ⟨xs,hxs,eq⟩ := ht
      cases eq
      exact ⟨j,(probe_before_read _ j _ c false (disclosureRun_ordered p ends high ctx a j) _ hxs hj).2⟩)
  simpa only [joint,map_bind,Functor.map_map,Function.comp_def] using cmp

open scoped ENNReal in
/-- Probability that any blind physical probe has the right predecessor at any point
of the game. Successful signatures, including repeated signatures, lower the depths
before the adversary resumes, so the trace needs no cutoff at the first cell read. -/
theorem pr_masked_match_le {α : Type} (p : PublicParameter) (ends : Ends) (high : Position → BitVec 112)
    (ctx : SigningContext) (a : OracleComp (World + XmssSecurity.SigningSpec) α) (c : HashSpec.QueryCache) (q : Nat)
    (direct : QueryCostAtMost a (chainCalls p) q) :
    Pr{let u ← $ᵗ (Position → Digest); let qs ← maskedCommands u (disclosureRun p ends high ctx a) c}[
      ∃ j, Sum.inr (j,u j) ∈ qs] ≤ (q : ℝ≥0∞) / 2^144 := by
  exact (pr_masked_match_le_before ..).trans (pr_commands_contact_le _ c q (disclosureRun_cost p ends high ctx a q direct))

open scoped ENNReal in
/-- A true blind guess is charged to the expected pre-disclosure attempts
on the very same adaptive cell transcript. -/
theorem pr_masked_match_le_expected {α : Type} (p : PublicParameter) (ends : Ends) (high : Position → BitVec 112)
    (ctx : SigningContext) (a : OracleComp (World + XmssSecurity.SigningSpec) α) (c : HashSpec.QueryCache) :
    Pr{let u ← $ᵗ (Position → Digest); let qs ← maskedCommands u (disclosureRun p ends high ctx a) c}[
      ∃ j, Sum.inr (j,u j) ∈ qs] ≤ expectedProbeLoss (disclosureRun p ends high ctx a) c :=
  (pr_masked_match_le_before ..).trans (pr_contact_le_expectedProbeLoss ..)

end LeanXmss.ProgrammedChains
end

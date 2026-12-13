module

public import LeanSphincs.Proof.SmallBudget.Linear.Step
public import LeanSphincs.Proof.Classification.Targeting
public import LeanSphincs.Proof.SmallBudget.Linear.Payments

@[expose] public section

/-! The linear potential on the interpreted comparison: every step keeps the invariant (`inv_step`),
and the chance that a completed table meets one or two contacts (`prob_fct`, `prob_fct2`). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.PotentialA

variable [Params]

open Concrete HiddenGraph HiddenDebt HiddenBridge HiddenCost HiddenReveal EncodingCode

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
attribute [local instance] Classical.propDecidable

namespace Ctx

variable (K : Ctx)

theorem inv_sample {s : St} (hinv : K.Inv s) (c : Coordinate) :
    ∀ r ∈ support (sampleCoordinate c s), K.Inv r.2 := by
  intro r hr
  cases hc : s.known c with
  | some v =>
      rw [sampleCoordinate_known c s v hc, support_pure, Set.mem_singleton_iff] at hr
      rw [hr]
      exact hinv
  | none =>
      rw [sampleCoordinate_expose c s r hr]
      exact hinv.expose c r.1 hc

theorem inv_read {s : St} (hinv : K.Inv s) (x : HashInput)
    (hguess : ∀ q, HiddenGraph.parse K.p (candidateActive) x = some q →
      s.known q.1.inputCoordinate = none → (q.1.inputCoordinate, q.2) ∈ s.guesses) :
    ∀ r ∈ support (readOutside x s), K.Inv r.2 := by
  intro r hr
  rcases readOutside_support x s r hr with h | ⟨hc, h⟩
  · rw [h]
    exact hinv
  · rw [h]
    exact hinv.store x r.1 hc hguess

section Model

variable (M : HiddenRows.Model HashInput HashOutput Address Coordinate)
  (hMp : M.parse = HiddenGraph.parse K.p (candidateActive))
  (hMi : M.incoming = Address.inputCoordinate)

include hMp hMi in
theorem inv_step (input : (SourceCostSpec HashInput HashOutput Coordinate).Domain) (s : St) (hinv : K.Inv s) :
    ∀ r ∈ support (costStep M input s), K.Inv r.2 := by
  intro r hr
  rcases input with (draw | (bytes | c)) | amount
  · rw [costStep_inl, lazyStep_draw, support_map] at hr
    obtain ⟨v, _, rfl⟩ := hr
    exact hinv
  · rw [costStep_inl] at hr
    cases hp : M.parse bytes with
    | none =>
        rw [lazyStep_unparsed M bytes s hp] at hr
        rcases unparsedStep_support M bytes _ s r hr with hr | hr
        · refine K.inv_read hinv bytes (fun q hq _ => ?_) r hr
          rw [← hMp, hp] at hq
          cases hq
        · rw [hr]
          exact hinv
    | some q =>
        have hq : HiddenGraph.parse K.p (candidateActive) bytes = some q := by rw [← hMp, hp]
        have huniq : ∀ q', HiddenGraph.parse K.p (candidateActive) bytes = some q' → q' = q :=
          fun q' hq' => Option.some.inj (hq'.symm.trans hq)
        cases hk : s.known (M.incoming q.1) with
        | none =>
            rw [lazyStep_guess M bytes s q hp hk, hMi] at hr
            refine K.inv_read (hinv.record _) bytes (fun q' hq' _ => ?_) r hr
            rw [huniq q' hq']
            exact List.mem_cons_self
        | some canonical =>
            by_cases heq : q.2 = canonical
            · rw [lazyStep_canonical M bytes s q hp canonical hk heq, support_map] at hr
              obtain ⟨r', hr', rfl⟩ := hr
              exact K.inv_sample hinv _ r' hr'
            · rw [lazyStep_other M bytes s q hp canonical hk heq] at hr
              refine K.inv_read hinv bytes (fun q' hq' hk' => ?_) r hr
              rw [huniq q' hq', ← hMi, hk] at hk'
              cases hk'
  · rw [costStep_inl, lazyStep_reveal] at hr
    exact K.inv_sample hinv c r hr
  · change r ∈ support (pure ((), s) : ProbComp _) at hr
    rw [support_pure, Set.mem_singleton_iff] at hr
    rw [hr]
    exact hinv

end Model

/-! ### The completed table -/

/-- The chance that a completed coordinate takes a value satisfying `Q`. -/
noncomputable def pinChance (o : Option Digest) (Q : Digest → Prop) : ℝ≥0∞ :=
  match o with
  | none => ((Finset.univ.filter Q).card : ℝ≥0∞) / (Fintype.card Digest : ℝ≥0∞)
  | some w => if Q w then 1 else 0

theorem completion_pin (known : Knowledge Coordinate) (P : Coordinate → Digest → Prop) :
    Pr{let T ← completion known}[∀ c, P c (T c)] = ∏ c, pinChance (known c) (P c) := by
  classical
  let allowed : Coordinate → Finset Digest := fun c => match known c with
    | none => Finset.univ.filter (P c)
    | some w => if P c w then Finset.univ else ∅
  have hset : (Finset.univ.filter (fun fresh : Coordinate → Digest => ∀ c, P c (tableExtending known fresh c))) =
      Fintype.piFinset allowed := by
    ext fresh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun c => ?_
    cases hc : known c with
    | none => simp [allowed, tableExtending, hc]
    | some w => by_cases hp : P c w <;> simp [allowed, tableExtending, hc, hp]
  rw [completion, prEvent_map, @SampleableType.prEvent_uniformSample _ HiddenReveal.tableSampleable, hset,
    Fintype.card_piFinset, Fintype.card_fun]
  rw [Nat.cast_prod, Nat.cast_pow, show ((Fintype.card Digest : ℝ≥0∞)) ^ (Fintype.card Coordinate) =
      ∏ _c : Coordinate, (Fintype.card Digest : ℝ≥0∞) by rw [Finset.prod_const, Finset.card_univ],
    ← ENNReal.prod_div_distrib_of_ne_zero]
  · refine Finset.prod_congr rfl fun c _ => ?_
    cases hc : known c with
    | none => simp only [allowed, hc, pinChance]
    | some w =>
        by_cases hp : P c w
        · simp only [allowed, hc, hp, ite_true, Finset.card_univ, pinChance]
          rw [card_digest_ennreal]
          exact ENNReal.div_self (by norm_num) (by norm_num)
        · simp [allowed, hc, hp, pinChance]
  · intro c _
    simp

theorem pinChance_true (o : Option Digest) : pinChance o (fun _ => True) = 1 := by
  cases o with
  | none =>
      simp only [pinChance]
      rw [Finset.filter_true, Finset.card_univ, card_digest_ennreal]
      exact ENNReal.div_self (by norm_num) (by norm_num)
  | some w => simp [pinChance]

theorem pinChance_congr (o : Option Digest) {Q Q' : Digest → Prop} (h : ∀ v, Q v ↔ Q' v) :
    pinChance o Q = pinChance o Q' := by
  have : Q = Q' := funext fun v => propext (h v)
  rw [this]

theorem pinChance_eq (o : Option Digest) (t : Digest) :
    pinChance o (fun v => v = t) = match o with | none => ν | some w => if w = t then 1 else 0 := by
  cases o with
  | none =>
      simp only [pinChance]
      have hc : ∀ inst : DecidablePred fun v : Digest => v = t,
          (@Finset.filter _ (fun v => v = t) inst Finset.univ).card = 1 :=
        fun inst => Finset.card_eq_one.2 ⟨t, by ext v; simp⟩
      rw [hc, Nat.cast_one, card_digest_ennreal, one_div]
      rfl
  | some w => simp [pinChance]

theorem prob_fct (s : St) (f : FIn) : Pr{let T ← completion s.known}[K.FCT T s f] = K.cw s f := by
  by_cases hfe : K.FE s f
  · obtain ⟨u, hu⟩ := hfe
    have huniq : ∀ v, K.Fr s (f.input K.p) v → v = u := fun v hv => by
      have h1 := hv.1
      rw [hu.1] at h1
      exact (Option.some.inj h1).symm
    have hev : ∀ T, K.FCT T s f ↔ ∀ c, (fun c v => c = f.outC → v = truncateHash u) c (T c) := fun T => by
      constructor
      · rintro ⟨v, hv, ht⟩ c rfl
        rw [← ht, huniq v hv]
      · intro h
        exact ⟨u, hu, (h f.outC rfl).symm⟩
    rw [(prEvent_congr_of_support _ _ _ (fun T _ => hev T)).trans
      (completion_pin s.known (fun c v => c = f.outC → v = truncateHash u))]
    rw [Finset.prod_eq_single f.outC]
    · rw [pinChance_congr _ (Q' := fun v => v = truncateHash u) (fun v => by simp), pinChance_eq]
      unfold cw
      cases hk : s.known f.outC with
      | none =>
          have h1 : ¬K.FC s f := fun ⟨_, w, _, hw, _⟩ => by rw [hk] at hw; cases hw
          have h2 : K.Lat s f := ⟨⟨u, hu⟩, hk⟩
          simp only [h1, h2, ite_false, ite_true]
      | some w =>
          have h2 : ¬K.Lat s f := fun hl => by
            have h3 := hl.2
            rw [hk] at h3
            cases h3
          by_cases hw : w = truncateHash u
          · have h1 : K.FC s f := ⟨u, w, hu, hk, hw.symm⟩
            simp only [h1, hw, ite_true]
          · have h1 : ¬K.FC s f := fun ⟨v, w', hv, hw', ht⟩ => by
              rw [hk] at hw'
              cases hw'
              exact hw (by rw [← ht, huniq v hv])
            simp only [h1, h2, hw, ite_false]
    · intro c _ hc
      rw [pinChance_congr _ (Q' := fun _ => True) (fun v => by simp [hc]), pinChance_true]
    · simp
  · have h0 := K.cw_of_not_fe hfe
    rw [h0]
    exact prEvent_eq_zero_of_forall_mem_support _ _ fun T _ ⟨u, hu, _⟩ => hfe ⟨u, hu⟩

theorem prob_fct2 (s : St) (f g : FIn) (hfg : f.outC ≠ g.outC) :
    Pr{let T ← completion s.known}[K.FCT T s f ∧ K.FCT T s g] = K.cw s f * K.cw s g := by
  by_cases hfe : K.FE s f
  · by_cases hge : K.FE s g
    · obtain ⟨u, hu⟩ := hfe
      obtain ⟨u', hu'⟩ := hge
      have huniq : ∀ (h : FIn) (w0 v : HashOutput), K.Fr s (h.input K.p) w0 → K.Fr s (h.input K.p) v → v = w0 :=
        fun h w0 v h0 hv => by
          have h1 := hv.1
          rw [h0.1] at h1
          exact (Option.some.inj h1).symm
      have hev : ∀ T, (K.FCT T s f ∧ K.FCT T s g) ↔
          ∀ c, (fun c v => (c = f.outC → v = truncateHash u) ∧ (c = g.outC → v = truncateHash u')) c (T c) :=
        fun T => by
          constructor
          · rintro ⟨⟨v, hv, ht⟩, ⟨v', hv', ht'⟩⟩ c
            refine ⟨fun hc => ?_, fun hc => ?_⟩
            · rw [hc, ← ht, huniq f u v hu hv]
            · rw [hc, ← ht', huniq g u' v' hu' hv']
          · intro h
            exact ⟨⟨u, hu, ((h f.outC).1 rfl).symm⟩, ⟨u', hu', ((h g.outC).2 rfl).symm⟩⟩
      have hf1 := K.prob_fct s f
      have hg1 := K.prob_fct s g
      rw [(prEvent_congr_of_support _ _ _ (fun T _ => hev T)).trans (completion_pin s.known
        (fun c v => (c = f.outC → v = truncateHash u) ∧ (c = g.outC → v = truncateHash u')))]
      have hsplit : ∀ c, pinChance (s.known c)
          (fun v => (c = f.outC → v = truncateHash u) ∧ (c = g.outC → v = truncateHash u')) =
          pinChance (s.known c) (fun v => c = f.outC → v = truncateHash u) *
            pinChance (s.known c) (fun v => c = g.outC → v = truncateHash u') := by
        intro c
        by_cases hcf : c = f.outC
        · have hcg : c ≠ g.outC := fun h => hfg (hcf.symm.trans h)
          rw [pinChance_congr _ (Q' := fun v => c = f.outC → v = truncateHash u) (fun v => by simp [hcg]),
            pinChance_congr (s.known c) (Q := fun v => c = g.outC → v = truncateHash u') (Q' := fun _ => True)
              (fun v => by simp [hcg]), pinChance_true, mul_one]
        · rw [pinChance_congr _ (Q' := fun v => c = g.outC → v = truncateHash u') (fun v => by simp [hcf]),
            pinChance_congr (s.known c) (Q := fun v => c = f.outC → v = truncateHash u) (Q' := fun _ => True)
              (fun v => by simp [hcf]), pinChance_true, one_mul]
      rw [Finset.prod_congr rfl fun c _ => hsplit c, Finset.prod_mul_distrib]
      have hf2 : Pr{let T ← completion s.known}[K.FCT T s f] =
          ∏ c, pinChance (s.known c) (fun v => c = f.outC → v = truncateHash u) := by
        refine (prEvent_congr_of_support _ _ _ fun T _ => ⟨fun ⟨v, hv, ht⟩ c hc => ?_, fun h => ⟨u, hu, (h f.outC rfl).symm⟩⟩).trans
          (completion_pin s.known (fun c v => c = f.outC → v = truncateHash u))
        rw [hc, ← ht, huniq f u v hu hv]
      have hg2 : Pr{let T ← completion s.known}[K.FCT T s g] =
          ∏ c, pinChance (s.known c) (fun v => c = g.outC → v = truncateHash u') := by
        rw [← completion_pin]
        refine prEvent_congr_of_support _ _ _ fun T _ => ⟨fun ⟨v, hv, ht⟩ c hc => ?_, fun h => ⟨u', hu', (h g.outC rfl).symm⟩⟩
        rw [hc, ← ht, huniq g u' v hu' hv]
      rw [← hf2, ← hg2, hf1, hg1]
    · rw [K.cw_of_not_fe hge, mul_zero]
      exact prEvent_eq_zero_of_forall_mem_support _ _ fun T _ ⟨_, ⟨u, hu, _⟩⟩ => hge ⟨u, hu⟩
  · rw [K.cw_of_not_fe hfe, zero_mul]
    exact prEvent_eq_zero_of_forall_mem_support _ _ fun T _ ⟨⟨u, hu, _⟩, _⟩ => hfe ⟨u, hu⟩

end Ctx

end leanSphincs.Security.PotentialA

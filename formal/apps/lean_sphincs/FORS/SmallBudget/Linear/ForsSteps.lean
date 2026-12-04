module

public import FORS.SmallBudget.Linear.Step
public import FORS.CoverPotential.GenericWitness
public import FORS.LazyRun.ExposedUniform

-- FORS/SmallBudget/Linear/Run.lean
section

@[expose] public section

/-! The linear potential on the interpreted comparison: every step of the cost-level lazy
comparison keeps the potential in expectation while paying the digest baseline, the invariant
is preserved, and the final payoff is bounded by the decided events, the pending debts and the
FORS part (completing the unexposed coordinates decides each latent query with chance `2^-128`,
independently at different coordinates). -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.PotentialA

variable [Params]

open Concrete HiddenGraph HiddenDebt HiddenBridge HiddenCost HiddenReveal EncodingCode

attribute [local instance] Classical.propDecidable

namespace Ctx

variable (K : Ctx)

/-- A reveal keeps the potential in expectation. -/
theorem sample_mean (y : ℕ) (s : St) (c : Coordinate) :
    ∑' r, Pr{let x ← sampleCoordinate c s}[x = r] * K.pot y r.2 ≤ K.pot y s := by
  cases hc : s.known c with
  | some v =>
      rw [sampleCoordinate_known c s v hc, OracleComp.tsum_prEvent_pure_mul]
  | none =>
      rw [sampleCoordinate_unknown c s hc, OracleComp.tsum_prEvent_map_mul]
      exact K.pot_expose_mean y s c hc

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
    (hguess : ∀ q, HiddenGraph.parse K.p (candidateActive K.p) x = some q →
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
  (hMp : M.parse = HiddenGraph.parse K.p (candidateActive K.p))
  (hMi : M.incoming = Address.inputCoordinate) (hMo : M.outgoing = Address.outputCoordinate)

include hMp hMi in
/-- **The invariant is preserved by every step.** -/
theorem inv_step (input : (SourceCostSpec HashInput HashOutput Coordinate).Domain) (s : St) (hinv : K.Inv s) :
    ∀ r ∈ support (costStep M input s), K.Inv r.2 := by
  intro r hr
  rcases input with (draw | (bytes | c)) | (amount | honest)
  · rw [costStep_inl, lazyStep_draw, support_map] at hr
    obtain ⟨v, _, rfl⟩ := hr
    exact hinv
  · rw [costStep_inl] at hr
    cases hp : M.parse bytes with
    | none =>
        rw [lazyStep_unparsed M bytes s hp] at hr
        refine K.inv_read hinv bytes (fun q hq _ => ?_) r hr
        rw [← hMp, hp] at hq
        cases hq
    | some q =>
        have hq : HiddenGraph.parse K.p (candidateActive K.p) bytes = some q := by rw [← hMp, hp]
        have huniq : ∀ q', HiddenGraph.parse K.p (candidateActive K.p) bytes = some q' → q' = q :=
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
  · exact Empty.elim honest

include hMp hMi in
/-- **The invariant is preserved by every step, honest reads of unparsed inputs included.** An
honest read is the outside read of its raw input. -/
theorem inv_stepH {H : Type} [HonestInputs H HashInput]
    (input : (SourceCostSpec HashInput HashOutput Coordinate H).Domain) (s : St) (hinv : K.Inv s)
    (hgood : ∀ honest, input = .inr (.inr honest) → M.parse (HonestInputs.toInput honest) = none) :
    ∀ r ∈ support (costStep M input s), K.Inv r.2 := by
  intro r hr
  rcases input with i | (amount | honest)
  · exact K.inv_step M hMp hMi (.inl i) s hinv r hr
  · exact K.inv_step M hMp hMi (.inr (.inl amount)) s hinv r hr
  · have hp := hgood honest rfl
    rw [costStep_honest, costStep_inl, lazyStep_unparsed M _ s hp] at hr
    refine K.inv_read hinv _ (fun q hq _ => ?_) r hr
    rw [← hMp, hp] at hq
    cases hq

theorem digestCount_bytes (tg' : Targeting HashInput HashOutput Coordinate) (bytes : HashInput) :
    (digestCount tg' (recorded (H := Empty) (D := HashInput) (R := HashOutput) (ι := Coordinate) (.inl (.inr (.inl bytes))))
      : ℝ≥0∞) = if tg'.digest bytes then 1 else 0 := by
  simp only [digestCount, recorded, List.filter_cons, List.filter_nil]
  split_ifs with h1 h2 h2 <;> simp_all

include hMp hMi hMo in
/-- **One step.** -/
theorem step (tg' : Targeting HashInput HashOutput Coordinate) (hdig : tg'.digest = ForsSigner.IsMsgInput)
    {total : ℕ} (hN : Numeric K.ρ ((total : ℝ) / 2 ^ 128))
    (hsec : ∀ x, SecondOrderInput K.p K.R x → K.tg.kind x = .none)
    (hmsg : ∀ x, ForsSigner.IsMsgInput x → K.tg.kind x = .none)
    (input : (SourceCostSpec HashInput HashOutput Coordinate).Domain) (budget : ℕ) (s : St) (hinv : K.Inv s)
    (hcost : sourceCost input ≤ budget) :
    ∑' r, Pr{let x ← costStep M input s}[x = r] * K.potCap total (budget - sourceCost input) r.2 +
      ENNReal.ofReal (K.ρ / 2 ^ 128) * digestCount tg' (recorded input) ≤ K.potCap total budget s := by
  unfold potCap
  by_cases hb : budget ≤ total
  swap
  · rw [ite_eq_right hb]
    exact le_top
  rw [ite_eq_left hb]
  have hpot : ∀ r : (SourceCostSpec HashInput HashOutput Coordinate).Range input × St,
      (if budget - sourceCost input ≤ total then K.pot (budget - sourceCost input) r.2 else ⊤) =
        K.pot (budget - sourceCost input) r.2 := fun r => ite_eq_left ((Nat.sub_le _ _).trans hb)
  simp only [hpot]
  have hxr : (0 : ℝ) ≤ (total : ℝ) / 2 ^ 128 := by positivity
  rcases input with (draw | (bytes | c)) | (amount | honest)
  · have hrec : digestCount tg' (recorded (H := Empty) (D := HashInput) (R := HashOutput) (ι := Coordinate)
        (.inl (.inl draw))) = 0 := rfl
    rw [hrec, Nat.cast_zero, mul_zero, add_zero, costStep_inl, lazyStep_draw, OracleComp.tsum_prEvent_map_mul]
    simp only [sourceCost, Nat.sub_zero]
    rw [ENNReal.tsum_mul_right]
    exact mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)
  · have hcost1 : sourceCost (H := Empty) (D := HashInput) (R := HashOutput) (ι := Coordinate) (.inl (.inr (.inl bytes))) = 1 :=
      rfl
    rw [hcost1] at hcost ⊢
    obtain ⟨y', rfl⟩ : ∃ y', budget = y' + 1 := ⟨budget - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    have hY : (y' : ℝ≥0∞) * ν ≤ ENNReal.ofReal ((total : ℝ) / 2 ^ 128) := budget_le_x (by omega)
    rw [digestCount_bytes, hdig, payment_eq, costStep_inl]
    cases hp : M.parse bytes with
    | none =>
        rw [lazyStep_unparsed M bytes s hp]
        cases hc : s.cache bytes with
        | some u =>
            rw [readOutside_cached bytes s u hc, OracleComp.tsum_prEvent_pure_mul]
            show K.pot y' s + _ ≤ _
            have h := K.pot_same hN.high (by linarith [hN.low]) y' s
              (if ForsSigner.IsMsgInput bytes then 1 else 0) (by split_ifs <;> simp)
            calc K.pot y' s + ν * ENNReal.ofReal K.ρ * (if ForsSigner.IsMsgInput bytes then 1 else 0)
                = K.pot y' s + ν * ((if ForsSigner.IsMsgInput bytes then 1 else 0) * ENNReal.ofReal K.ρ) := by ring
              _ ≤ _ := h
        | none =>
            by_cases hd : ForsSigner.IsMsgInput bytes
            · rw [ite_eq_left hd, mul_one]
              exact K.fresh_digest hN hmsg hinv hc hd
            · rw [ite_eq_right hd, mul_zero, add_zero]
              exact K.fresh_zero hN hxr hY hsec hinv hc
    | some q =>
        have hq : HiddenGraph.parse K.p (candidateActive K.p) bytes = some q := by rw [← hMp, hp]
        have hd : ¬ForsSigner.IsMsgInput bytes := fun hd => by
          rw [parse_msg_none _ _ bytes hd] at hq
          cases hq
        rw [ite_eq_right hd, mul_zero, add_zero]
        cases hk : s.known (M.incoming q.1) with
        | none =>
            rw [lazyStep_guess M bytes s q hp hk, hMi]
            rw [hMi] at hk
            cases hc : s.cache bytes with
            | some u =>
                have hc' : (s.record (q.1.inputCoordinate, q.2)).cache bytes = some u := hc
                rw [readOutside_cached bytes _ u hc', OracleComp.tsum_prEvent_pure_mul]
                exact K.guess_cached hN y' hinv hc q hq hk
            | none => exact K.guess_fresh hN hxr hY hsec hinv hc q hq hk
        | some canonical =>
            by_cases heq : q.2 = canonical
            · rw [lazyStep_canonical M bytes s q hp canonical hk heq, OracleComp.tsum_prEvent_map_mul]
              calc ∑' r, Pr{let x ← sampleCoordinate (M.outgoing q.1) s}[x = r] * K.pot y' r.2
                  ≤ ∑' r, Pr{let x ← sampleCoordinate (M.outgoing q.1) s}[x = r] * K.pot (y' + 1) r.2 :=
                    tsum_le_tsum fun r => mul_le_mul_of_nonneg_left (K.pot_mono (Nat.le_succ _) _) bot_le
                _ ≤ _ := K.sample_mean (y' + 1) s _
            · rw [lazyStep_other M bytes s q hp canonical hk heq]
              cases hc : s.cache bytes with
              | some u =>
                  rw [readOutside_cached bytes s u hc, OracleComp.tsum_prEvent_pure_mul]
                  exact K.pot_mono (Nat.le_succ _) s
              | none => exact K.fresh_zero hN hxr hY hsec hinv hc
  · have hrec : digestCount tg' (recorded (H := Empty) (D := HashInput) (R := HashOutput) (ι := Coordinate)
        (.inl (.inr (.inr c)))) = 0 := rfl
    rw [hrec, Nat.cast_zero, mul_zero, add_zero, costStep_inl, lazyStep_reveal]
    simp only [sourceCost, Nat.sub_zero]
    exact K.sample_mean budget s c
  · have hrec : digestCount tg' (recorded (H := Empty) (D := HashInput) (R := HashOutput) (ι := Coordinate) (.inr (.inl amount))) = 0 :=
      rfl
    rw [hrec, Nat.cast_zero, mul_zero, add_zero]
    change ∑' r, Pr{let x ← (pure ((), s) : ProbComp _)}[x = r] * _ ≤ _
    rw [OracleComp.tsum_prEvent_pure_mul]
    exact K.pot_mono (Nat.sub_le _ _) s
  · exact Empty.elim honest

end Model

/-! ### The final payoff -/

/-- Completing an unexposed coordinate hits a set with its share of the space. -/
theorem completion_mem (known : Knowledge Coordinate) (c : Coordinate) (hc : known c = none)
    (S : Set Digest) : Pr{let T ← completion known}[T c ∈ S] ≤ (S.encard : ℝ≥0∞) * ν := by
  set Sf : Finset Digest := Finset.univ.filter (· ∈ S) with hSf
  have hS : (S.encard : ℝ≥0∞) = (Sf.card : ℝ≥0∞) := by
    have : S = (Sf : Set Digest) := by
      ext t
      simp [hSf]
    rw [this, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  calc Pr{let T ← completion known}[T c ∈ S] = Pr{let T ← completion known}[∃ v ∈ Sf, T c = v] := by
        refine prEvent_congr_of_support _ _ _ fun T _ => ?_
        simp [hSf]
    _ ≤ ∑ v ∈ Sf, Pr{let T ← completion known}[T c = v] := prEvent_exists_finset_le _ _ _
    _ = ∑ _v ∈ Sf, ν := Finset.sum_congr rfl fun v _ => by rw [completion_guess known c v hc, one_div]; rfl
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hS]

/-- The chance that a completed coordinate takes a value satisfying `Q`. -/
noncomputable def pinChance (o : Option Digest) (Q : Digest → Prop) : ℝ≥0∞ :=
  match o with
  | none => ((Finset.univ.filter Q).card : ℝ≥0∞) / (Fintype.card Digest : ℝ≥0∞)
  | some w => if Q w then 1 else 0

/-- **Pinning coordinates.** Completing a knowledge cache satisfies coordinatewise conditions with
the product of their chances. -/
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

/-- The chance of one FORS contact against the completion is its contact weight. -/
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

/-- The chance of two FORS contacts writing different coordinates is the product of their weights. -/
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

/-- The indicator of a FORS contact without guess record against a completed table. -/
noncomputable def ngInd (T : Coordinate → Digest) (s : St) (f : FIn) : ℝ≥0∞ :=
  if Recd s f then 0 else if K.FCT T s f then 1 else 0

/-- The indicator of two related recorded FORS contacts against a completed table. -/
noncomputable def pairInd (T : Coordinate → Digest) (s : St) (f g : FIn) : ℝ≥0∞ :=
  if Recd s f ∧ Recd s g ∧ f.Rel g then (if K.FCT T s f ∧ K.FCT T s g then 1 else 0) else 0

/-- The pointwise bound of the payoff. -/
theorem payoff_le_split (T : Coordinate → Digest) (s : St) :
    K.payoff T s ≤ (if Hit K.tg K.initial T s ∨ K.WotsBad s then 1 else 0) + ∑ f, K.ngInd T s f +
      (∑ f, ∑ g, K.pairInd T s f g) / 2 := by
  unfold payoff
  by_cases h : Hit K.tg K.initial T s ∨ K.WotsBad s ∨ (∃ f, K.FCT T s f ∧ ¬Recd s f) ∨
      (∃ f g, f.Rel g ∧ K.FCT T s f ∧ K.FCT T s g)
  swap
  · rw [ite_eq_right h]
    exact bot_le
  rw [ite_eq_left h]
  have hng : ∀ f, K.FCT T s f → ¬Recd s f → (1 : ℝ≥0∞) ≤ ∑ f, K.ngInd T s f := fun f hc hr => by
    have h1 : K.ngInd T s f = 1 := by rw [ngInd, ite_eq_right hr, ite_eq_left hc]
    rw [← h1]
    exact Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ f)
  rcases h with h | h | ⟨f, hc, hr⟩ | ⟨f, g, hrel, hcf, hcg⟩
  · rw [ite_eq_left (Or.inl h)]; exact le_add_right le_self_add
  · rw [ite_eq_left (Or.inr h)]; exact le_add_right le_self_add
  · exact le_add_right ((hng f hc hr).trans le_add_self)
  · by_cases hrf : Recd s f
    · by_cases hrg : Recd s g
      · refine le_add_left ?_
        have hfgv : K.pairInd T s f g = 1 := by
          rw [pairInd, ite_eq_left (show Recd s f ∧ Recd s g ∧ f.Rel g from ⟨hrf, hrg, hrel⟩),
            ite_eq_left (show K.FCT T s f ∧ K.FCT T s g from ⟨hcf, hcg⟩)]
        have hgfv : K.pairInd T s g f = 1 := by
          rw [pairInd, ite_eq_left (show Recd s g ∧ Recd s f ∧ g.Rel f from ⟨hrg, hrf, FIn.rel_symm hrel⟩),
            ite_eq_left (show K.FCT T s g ∧ K.FCT T s f from ⟨hcg, hcf⟩)]
        have hne : f ≠ g := fun e => hrel.2 (by rw [e])
        have hrow : ∀ a b, K.pairInd T s a b ≤ ∑ b', K.pairInd T s a b' := fun a b =>
          Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ b)
        have h2 : (2 : ℝ≥0∞) ≤ ∑ a, ∑ b, K.pairInd T s a b := by
          calc (2 : ℝ≥0∞) = K.pairInd T s f g + K.pairInd T s g f := by rw [hfgv, hgfv]; norm_num
            _ ≤ ∑ b, K.pairInd T s f b + ∑ b, K.pairInd T s g b := add_le_add (hrow f g) (hrow g f)
            _ = ∑ a ∈ {f, g}, ∑ b, K.pairInd T s a b := by rw [Finset.sum_pair hne]
            _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        calc (1 : ℝ≥0∞) = 2 / 2 := (ENNReal.div_self (by norm_num) (by norm_num)).symm
          _ ≤ _ := ENNReal.div_le_div_right h2 2
      · exact le_add_right ((hng g hcg hrg).trans le_add_self)
    · exact le_add_right ((hng f hcf hrf).trans le_add_self)

theorem tsum_ind (μ : ProbComp (Coordinate → Digest)) (E : (Coordinate → Digest) → Prop) [DecidablePred E] :
    ∑' T, Pr{let x ← μ}[x = T] * (if E T then (1 : ℝ≥0∞) else 0) = Pr{let x ← μ}[E x] := by
  rw [OracleComp.prEvent_eq_tsum_ite]
  refine tsum_congr fun T => ?_
  split_ifs <;> simp

/-- **Final payoff.** The expected payoff is at most the decided events, the pending debts and the
FORS part. -/
theorem endValue_le (s : St) (y : ℕ) : endValue K.payoff s ≤ K.pot y s := by
  have hHW : ∑' T, Pr{let x ← completion s.known}[x = T] * (if Hit K.tg K.initial T s ∨ K.WotsBad s then 1 else 0) ≤
      K.done s + K.pend s := by
    by_cases hb : K.Bad s
    · calc _ ≤ ∑' T, Pr{let x ← completion s.known}[x = T] :=
            tsum_le_tsum fun T => mul_le_of_le_one_right' (by split_ifs <;> simp)
        _ ≤ 1 := (OracleComp.tsum_prEvent_le_one _)
        _ = K.done s := by rw [done, ite_eq_left hb]
        _ ≤ _ := le_self_add
    · have hpay : ∀ T, (if Hit K.tg K.initial T s ∨ K.WotsBad s then (1 : ℝ≥0∞) else 0) ≤
          if ∃ c, s.known c = none ∧ T c ∈ debts K.tg K.initial s c then 1 else 0 := by
        intro T
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso
          rcases h1 with (hr | ⟨c, hc, hT⟩) | hw
          · exact hb (Or.inl hr)
          · exact h2 ⟨c, hc, hT⟩
          · exact hb (Or.inr hw)
        · exact bot_le
        · exact le_rfl
      calc _ ≤ ∑' T, Pr{let x ← completion s.known}[x = T] *
              (if ∃ c, s.known c = none ∧ T c ∈ debts K.tg K.initial s c then 1 else 0) :=
            tsum_le_tsum fun T => mul_le_mul_of_nonneg_left (hpay T) bot_le
        _ = Pr{let T ← completion s.known}[∃ c ∈ (Finset.univ : Finset Coordinate), s.known c = none ∧
              T c ∈ debts K.tg K.initial s c] := by
            rw [OracleComp.prEvent_eq_tsum_ite]
            refine tsum_congr fun T => ?_
            simp only [Finset.mem_univ, true_and]
            split_ifs <;> simp
        _ ≤ ∑ c ∈ (Finset.univ : Finset Coordinate),
              Pr{let T ← completion s.known}[s.known c = none ∧ T c ∈ debts K.tg K.initial s c] :=
            prEvent_exists_finset_le _ _ _
        _ ≤ K.pend s := by
            unfold pend
            refine Finset.sum_le_sum fun c _ => ?_
            by_cases hc : s.known c = none
            · rw [ite_eq_left hc]
              calc Pr{let T ← completion s.known}[s.known c = none ∧ T c ∈ debts K.tg K.initial s c]
                  ≤ Pr{let T ← completion s.known}[T c ∈ debts K.tg K.initial s c] :=
                    prEvent_mono_of_support _ _ _ fun T _ h => h.2
                _ ≤ _ := completion_mem s.known c hc _
            · rw [ite_eq_right hc]
              exact le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun T _ h => hc h.1)
        _ ≤ _ := le_add_self
  have hcell1 : ∀ f, ∑' T, Pr{let x ← completion s.known}[x = T] * K.ngInd T s f = if Recd s f then 0 else K.cw s f := by
    intro f
    by_cases hr : Recd s f
    · simp only [ngInd, hr, ite_true, mul_zero, tsum_zero]
    · simp only [ngInd, hr, ite_false]
      rw [tsum_ind, K.prob_fct s f]
  have hNG : ∑' T, Pr{let x ← completion s.known}[x = T] * ∑ f, K.ngInd T s f = K.ng s := by
    simp only [Finset.mul_sum]
    rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    exact Finset.sum_congr rfl fun f _ => hcell1 f
  have hcell2 : ∀ f g, ∑' T, Pr{let x ← completion s.known}[x = T] * K.pairInd T s f g =
      if Recd s f ∧ Recd s g ∧ f.Rel g then K.cw s f * K.cw s g else 0 := by
    intro f g
    by_cases hr : Recd s f ∧ Recd s g ∧ f.Rel g
    · simp only [pairInd, ite_eq_left hr]
      rw [tsum_ind, K.prob_fct2 s f g (FIn.outC_ne_of_rel hr.2.2)]
    · simp only [pairInd, hr, ite_false, mul_zero, tsum_zero]
  have hPP : ∑' T, Pr{let x ← completion s.known}[x = T] * ((∑ f, ∑ g, K.pairInd T s f g) / 2) = K.pp s / 2 := by
    have hmul : ∀ T, Pr{let x ← completion s.known}[x = T] * ((∑ f, ∑ g, K.pairInd T s f g) / 2) =
        (∑ f, ∑ g, Pr{let x ← completion s.known}[x = T] * K.pairInd T s f g) * 2⁻¹ := by
      intro T
      rw [div_eq_mul_inv, ← mul_assoc, Finset.mul_sum]
      simp only [Finset.mul_sum]
    refine (tsum_congr hmul).trans ?_
    rw [ENNReal.tsum_mul_right, Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
      Finset.sum_congr rfl fun f _ => Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable), div_eq_mul_inv]
    refine congrArg (· * 2⁻¹) ?_
    unfold pp
    exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => hcell2 f g
  calc endValue K.payoff s
      ≤ ∑' T, Pr{let x ← completion s.known}[x = T] * ((if Hit K.tg K.initial T s ∨ K.WotsBad s then 1 else 0) +
          ∑ f, K.ngInd T s f + (∑ f, ∑ g, K.pairInd T s f g) / 2) :=
        tsum_le_tsum fun T => mul_le_mul_of_nonneg_left (K.payoff_le_split T s) bot_le
    _ = ∑' T, Pr{let x ← completion s.known}[x = T] * (if Hit K.tg K.initial T s ∨ K.WotsBad s then 1 else 0) +
        ∑' T, Pr{let x ← completion s.known}[x = T] * ∑ f, K.ngInd T s f +
        ∑' T, Pr{let x ← completion s.known}[x = T] * ((∑ f, ∑ g, K.pairInd T s f g) / 2) := by
        simp only [mul_add]
        rw [tsum_add, tsum_add]
    _ ≤ K.done s + K.pend s + K.ng s + K.pp s / 2 := by
        rw [hNG, hPP]
        exact add_le_add (add_le_add hHW le_rfl) le_rfl
    _ ≤ K.pot y s := by
        unfold pot latent
        rw [← add_assoc (K.done s + K.pend s)]
        exact le_add_right le_self_add

theorem endValue_le_cap (total y : ℕ) (s : St) : endValue K.payoff s ≤ K.potCap total y s := by
  unfold potCap
  split_ifs
  · exact K.endValue_le s y
  · exact le_top

end Ctx

end FORS.Security.PotentialA
end

end

-- FORS/SmallBudget/Linear/ForsSteps.lean
section

@[expose] public section

/-! The linear potential of the small-budget route pays, besides the digest baseline, a fixed
amount at every FORS leaf query (the hash of a FORS secret). A fresh FORS leaf query costs the
potential at most `(1 + Y + K_F) 2^-128` (a guess, a recorded contact weight at the remaining budget
`Y`, and its pairs with the weighted recorded contacts `K_F`), while the rate decreases by at least
`(ρ + K_F) 2^-128`; every other answer of a FORS leaf query (canonical, cached, or at a known secret)
costs at most `(1 + Y) 2^-128`. So each FORS leaf query, fresh or cached, leaves
`(ρ - 1 - x) 2^-128`, `x = total / 2^128`, which the potential pays out. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.HiddenBridge

variable [Params]

/-- The FORS leaf inputs of a public parameter: hashes of a FORS secret. -/
def IsFleafIn (parameter : PublicParameter) (input : HashInput) : Prop :=
  ∃ f : PotentialA.FIn, input = f.input parameter

end FORS.Security.HiddenBridge

namespace FORS.Security.PotentialA

variable [Params]

open Concrete HiddenGraph HiddenDebt HiddenBridge HiddenCost HiddenReveal EncodingCode

attribute [local instance] Classical.propDecidable

/-- The slack of one FORS leaf query: `1 + Y + (ρ - 1 - x) ≤ ρ` for `Y ≤ x`. -/
theorem arith_fleaf {ρ x : ℝ} (hN : Numeric ρ x) (hx : 0 ≤ x) {Y : ℝ≥0∞} (hY : Y ≤ ENNReal.ofReal x) :
    1 + Y + ENNReal.ofReal (ρ - 1 - x) ≤ ENNReal.ofReal ρ := by
  have hd : 0 ≤ ρ - 1 - x := by linarith [hN.contact]
  calc 1 + Y + ENNReal.ofReal (ρ - 1 - x)
      ≤ ENNReal.ofReal 1 + ENNReal.ofReal x + ENNReal.ofReal (ρ - 1 - x) :=
        add_le_add (add_le_add (by rw [ENNReal.ofReal_one]) hY) le_rfl
    _ = ENNReal.ofReal (1 + x + (ρ - 1 - x)) := by
        rw [ENNReal.ofReal_add (by linarith) hd, ENNReal.ofReal_add (by norm_num) hx]
    _ = ENNReal.ofReal ρ := by
        congr 1
        ring

namespace Ctx

variable (K : Ctx)

section Arith

variable {xr : ℝ} (hN : Numeric K.ρ xr) (hxr : 0 ≤ xr) {Y : ℝ≥0∞} (hY : Y ≤ ENNReal.ofReal xr)
include hN hxr

theorem one_add_slack_le_rate (s : St) : 1 + ENNReal.ofReal (K.ρ - 1 - xr) ≤ K.rate s :=
  calc 1 + ENNReal.ofReal (K.ρ - 1 - xr) = 1 + 0 + ENNReal.ofReal (K.ρ - 1 - xr) := by rw [add_zero]
    _ ≤ ENNReal.ofReal K.ρ := arith_fleaf hN hxr (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal xr)
    _ ≤ _ := K.rate_ge_rho hN s

include hY in
/-- **A fresh FORS leaf query leaves the slack.** -/
theorem arithFF (s : St) {f : FIn} {g : ℝ≥0∞} (hg : g ≤ 1) (hrec : g = 0 ∨ Recd s f) :
    g + (if Recd s f then Y + K.kf s else 1) + ENNReal.ofReal (K.ρ - 1 - xr) ≤ K.rate s := by
  have hbase : 1 + Y + ENNReal.ofReal (K.ρ - 1 - xr) ≤ ENNReal.ofReal K.ρ := arith_fleaf hN hxr hY
  set d := ENNReal.ofReal (K.ρ - 1 - xr) with hd
  by_cases hr : Recd s f
  · rw [ite_eq_left hr]
    calc g + (Y + K.kf s) + d ≤ (1 + Y + d) + K.kf s := by
          calc g + (Y + K.kf s) + d ≤ 1 + (Y + K.kf s) + d := add_le_add (add_le_add hg le_rfl) le_rfl
            _ = (1 + Y + d) + K.kf s := by ring
      _ ≤ ENNReal.ofReal K.ρ + K.kf s := add_le_add hbase le_rfl
      _ ≤ K.vrate s + K.kf s := add_le_add (K.vrate_ge hN.high s) le_rfl
      _ ≤ _ := K.rate_ge_kf s
  · have hg0 : g = 0 := hrec.resolve_right hr
    rw [hg0, ite_eq_right hr, zero_add]
    calc 1 + d ≤ 1 + Y + d := add_le_add le_self_add le_rfl
      _ ≤ ENNReal.ofReal K.ρ := hbase
      _ ≤ _ := K.rate_ge_rho hN s

end Arith

/-! ### FORS leaf queries leave the slack -/

section Fresh

variable {xr : ℝ} (hN : Numeric K.ρ xr) (hxr : 0 ≤ xr) {y' : ℕ} (hY : (y' : ℝ≥0∞) * ν ≤ ENNReal.ofReal xr)
  (hsec : ∀ x, SecondOrderInput K.p K.R x → K.tg.kind x = .none)

include hN hxr hY in
/-- A fresh FORS leaf query pays its guess and the slack. -/
theorem fresh_fleafF {s : St} (hinv : K.Inv s) {x : HashInput} (hx : s.cache x = none) {f : FIn}
    (hxF : x = f.input K.p) (hk : K.tg.kind x = .none) {g : ℝ≥0∞} (hg : g ≤ 1) (hrec : g = 0 ∨ Recd s f) :
    ∑' r, Pr{let y ← readOutside x s}[y = r] * K.pot y' r.2 + ν * g + ν * ENNReal.ofReal (K.ρ - 1 - xr) ≤
      K.pot (y' + 1) s := by
  have hi := initial_none_of_fresh K.initial s hinv.prepared x hx
  have h := K.step_fleaf y' hx hi hxF hk
  have ha := K.arithFF hN hxr hY s hg hrec
  rw [K.pot_succ]
  calc ∑' r, Pr{let y ← readOutside x s}[y = r] * K.pot y' r.2 + ν * g + ν * ENNReal.ofReal (K.ρ - 1 - xr)
      ≤ K.pot y' s + ν * (if Recd s f then (y' : ℝ≥0∞) * ν + K.kf s else 1) + ν * g +
          ν * ENNReal.ofReal (K.ρ - 1 - xr) :=
        add_le_add (add_le_add h le_rfl) le_rfl
    _ = K.pot y' s + ν * (g + (if Recd s f then (y' : ℝ≥0∞) * ν + K.kf s else 1) +
          ENNReal.ofReal (K.ρ - 1 - xr)) := by ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left ha bot_le)

include hN hxr hY hsec in
/-- **A guess at a fresh FORS leaf query** pays the guess, the answer and the slack. -/
theorem guess_freshF {s : St} (hinv : K.Inv s) {x : HashInput} (hx : s.cache x = none) (q : Address × Digest)
    (hp : HiddenGraph.parse K.p (candidateActive K.p) x = some q) (hk : s.known q.1.inputCoordinate = none)
    (hF : IsFleafIn K.p x) :
    ∑' r, Pr{let y ← readOutside x (s.record (q.1.inputCoordinate, q.2))}[y = r] * K.pot y' r.2 +
      ν * ENNReal.ofReal (K.ρ - 1 - xr) ≤ K.pot (y' + 1) s := by
  obtain ⟨rfl, -⟩ := (parse_some_iff _ _ x q).1 hp
  obtain ⟨addr, v⟩ := q
  obtain ⟨f₀, hxF⟩ := hF
  have hinv₁ := hinv.record (addr.inputCoordinate, v)
  have hx₁ : (s.record (addr.inputCoordinate, v)).cache (HiddenGraph.input K.p (addr, v)) = none := hx
  cases addr with
  | chain lay tree leaf chain step =>
      exfalso
      have hd := (domain_eq_of_input hxF trivial trivial).1
      cases hd
  | fleaf index κ leaf =>
      have hKF : ∀ f : FIn, ((Address.fleaf index κ leaf).inputCoordinate, v) = (f.inC, f.v) →
          K.FE s f → ((Address.fleaf index κ leaf).inputCoordinate, v) ∈ s.guesses := by
        intro f hg hfe
        exfalso
        obtain ⟨w, hfr⟩ := hfe
        rw [fin_eq_of_inC hg] at hfr
        have h1 := hfr.1
        change s.cache (HiddenGraph.input K.p (Address.fleaf _ _ _, _)) = some w at h1
        rw [hx] at h1
        cases h1
      have hkind := hsec _ (Or.inr ⟨index, κ, leaf, v, rfl⟩)
      rw [input_fleaf] at hx₁ ⊢
      have main := K.fresh_fleafF hN hxr hY hinv₁ hx₁ rfl hkind le_rfl (Or.inr List.mem_cons_self)
      have hrec := K.pot_record (y' + 1) s ((Address.fleaf index κ leaf).inputCoordinate, v) hk hKF
      rw [mul_one] at main
      refine (ENNReal.add_le_add_iff_right ν_ne_top).1 ?_
      calc ∑' r, Pr{let x ← (readOutside ((FIn.mk index κ leaf v).input K.p)
              (s.record ((Address.fleaf index κ leaf).inputCoordinate, v)))}[x = r] * K.pot y' r.2 +
            ν * ENNReal.ofReal (K.ρ - 1 - xr) + ν
          = ∑' r, Pr{let x ← (readOutside ((FIn.mk index κ leaf v).input K.p)
              (s.record ((Address.fleaf index κ leaf).inputCoordinate, v)))}[x = r] * K.pot y' r.2 + ν +
            ν * ENNReal.ofReal (K.ρ - 1 - xr) := by ring
        _ ≤ K.pot (y' + 1) (s.record ((Address.fleaf index κ leaf).inputCoordinate, v)) := main
        _ ≤ _ := hrec

end Fresh

/-- **A guess at a cached FORS leaf query** pays the guess and the slack. -/
theorem guess_cachedF {xr : ℝ} (hN : Numeric K.ρ xr) (hxr : 0 ≤ xr) (y' : ℕ) {s : St} (hinv : K.Inv s)
    {x : HashInput} {u : HashOutput} (hc : s.cache x = some u) (q : Address × Digest)
    (hp : HiddenGraph.parse K.p (candidateActive K.p) x = some q) (hk : s.known q.1.inputCoordinate = none) :
    K.pot y' (s.record (q.1.inputCoordinate, q.2)) + ν * ENNReal.ofReal (K.ρ - 1 - xr) ≤ K.pot (y' + 1) s := by
  obtain ⟨rfl, -⟩ := (parse_some_iff _ _ x q).1 hp
  have hKF : ∀ f : FIn, (q.1.inputCoordinate, q.2) = (f.inC, f.v) → K.FE s f →
      (q.1.inputCoordinate, q.2) ∈ s.guesses := by
    intro f hg hfe
    obtain ⟨addr, v⟩ := q
    cases addr with
    | chain lay tree' leaf' chain step =>
        have := congrArg Prod.fst hg
        cases this
    | fleaf index κ leaf =>
        obtain ⟨w, hfr⟩ := hfe
        rw [fin_eq_of_inC hg] at hfr
        exact hinv.guessed _ w _ hfr hp hk
  calc K.pot y' (s.record (q.1.inputCoordinate, q.2)) + ν * ENNReal.ofReal (K.ρ - 1 - xr)
      ≤ K.pot y' s + ν + ν * ENNReal.ofReal (K.ρ - 1 - xr) := add_le_add (K.pot_record y' s _ hk hKF) le_rfl
    _ = K.pot y' s + ν * (1 + ENNReal.ofReal (K.ρ - 1 - xr)) := by ring
    _ ≤ K.pot y' s + ν * K.rate s :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (K.one_add_slack_le_rate hN hxr s) bot_le)
    _ = _ := (K.pot_succ y' s).symm

/-- A step that keeps the state pays the slack from the rate. -/
theorem pot_same_slack {xr : ℝ} (hN : Numeric K.ρ xr) (hxr : 0 ≤ xr) (y' : ℕ) (s : St) :
    K.pot y' s + ν * ENNReal.ofReal (K.ρ - 1 - xr) ≤ K.pot (y' + 1) s := by
  rw [K.pot_succ]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ bot_le)
  exact le_trans le_add_self (K.one_add_slack_le_rate hN hxr s)

/-! ### One step -/

section Model

variable (M : HiddenRows.Model HashInput HashOutput Address Coordinate)
  (hMp : M.parse = HiddenGraph.parse K.p (candidateActive K.p))
  (hMi : M.incoming = Address.inputCoordinate) (hMo : M.outgoing = Address.outputCoordinate)

include hMp hMi in
/-- **A FORS leaf query** pays the slack `(ρ - 1 - x) 2^-128`, fresh or cached, at a known or an
unknown secret. -/
theorem stepFleaf {total : ℕ} (hN : Numeric K.ρ ((total : ℝ) / 2 ^ 128))
    (hsec : ∀ x, SecondOrderInput K.p K.R x → K.tg.kind x = .none)
    (bytes : HashInput) (hF : IsFleafIn K.p bytes) (budget : ℕ) (s : St) (hinv : K.Inv s) (hcost : 1 ≤ budget) :
    ∑' r, Pr{let x ← costStep (H := Empty) M (.inl (.inr (.inl bytes))) s}[x = r] * K.potCap total (budget - 1) r.2 +
      ν * ENNReal.ofReal (K.ρ - 1 - (total : ℝ) / 2 ^ 128) ≤ K.potCap total budget s := by
  unfold potCap
  by_cases hb : budget ≤ total
  swap
  · rw [ite_eq_right hb]
    exact le_top
  rw [ite_eq_left hb]
  have hpot : ∀ r : HashOutput × St,
      (if budget - 1 ≤ total then K.pot (budget - 1) r.2 else ⊤) = K.pot (budget - 1) r.2 :=
    fun r => ite_eq_left ((Nat.sub_le _ _).trans hb)
  simp only [hpot]
  have hxr : (0 : ℝ) ≤ (total : ℝ) / 2 ^ 128 := by positivity
  obtain ⟨y', rfl⟩ : ∃ y', budget = y' + 1 := ⟨budget - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hY : (y' : ℝ≥0∞) * ν ≤ ENNReal.ofReal ((total : ℝ) / 2 ^ 128) := budget_le_x (by omega)
  have hsame := K.pot_same_slack hN hxr y' s
  obtain ⟨f, hxF⟩ := hF
  have hkF : K.tg.kind bytes = .none := hsec _ (Or.inr ⟨f.index, f.κ, f.leaf, f.v, hxF⟩)
  rw [costStep_inl]
  cases hp : M.parse bytes with
  | none =>
      rw [lazyStep_unparsed M bytes s hp]
      cases hc : s.cache bytes with
      | some u =>
          rw [readOutside_cached bytes s u hc, OracleComp.tsum_prEvent_pure_mul]
          exact hsame
      | none =>
          have h := K.fresh_fleafF hN hxr hY hinv hc hxF hkF (g := 0) bot_le (Or.inl rfl)
          rw [mul_zero, add_zero] at h
          exact h
  | some q =>
      have hq : HiddenGraph.parse K.p (candidateActive K.p) bytes = some q := by rw [← hMp, hp]
      cases hk : s.known (M.incoming q.1) with
      | none =>
          rw [lazyStep_guess M bytes s q hp hk, hMi]
          rw [hMi] at hk
          cases hc : s.cache bytes with
          | some u =>
              have hc' : (s.record (q.1.inputCoordinate, q.2)).cache bytes = some u := hc
              rw [readOutside_cached bytes _ u hc', OracleComp.tsum_prEvent_pure_mul]
              exact K.guess_cachedF hN hxr y' hinv hc q hq hk
          | none => exact K.guess_freshF hN hxr hY hsec hinv hc q hq hk ⟨f, hxF⟩
      | some canonical =>
          by_cases heq : q.2 = canonical
          · rw [lazyStep_canonical M bytes s q hp canonical hk heq, OracleComp.tsum_prEvent_map_mul]
            calc ∑' r, Pr{let x ← sampleCoordinate (M.outgoing q.1) s}[x = r] * K.pot y' r.2 +
                  ν * ENNReal.ofReal (K.ρ - 1 - (total : ℝ) / 2 ^ 128)
                ≤ K.pot y' s + ν * ENNReal.ofReal (K.ρ - 1 - (total : ℝ) / 2 ^ 128) :=
                  add_le_add (K.sample_mean y' s _) le_rfl
              _ ≤ _ := hsame
          · rw [lazyStep_other M bytes s q hp canonical hk heq]
            cases hc : s.cache bytes with
            | some u =>
                rw [readOutside_cached bytes s u hc, OracleComp.tsum_prEvent_pure_mul]
                exact hsame
            | none =>
                have h := K.fresh_fleafF hN hxr hY hinv hc hxF hkF (g := 0) bot_le (Or.inl rfl)
                rw [mul_zero, add_zero] at h
                exact h

theorem digestCount_fleaf (tg' : Targeting HashInput HashOutput Coordinate)
    (hdig : tg'.digest = ForsSigner.IsMsgInput) (bytes : HashInput) (hF : IsFleafIn K.p bytes) :
    digestCount tg' (recorded (H := Empty) (D := HashInput) (R := HashOutput) (ι := Coordinate) (.inl (.inr (.inl bytes)))) =
      0 := by
  have hnm : ¬ForsSigner.IsMsgInput bytes := by
    obtain ⟨f, rfl⟩ := hF
    exact fun hd => msg_ne_fleaf hd rfl
  have h := digestCount_bytes tg' bytes
  rw [hdig, ite_eq_right hnm] at h
  exact_mod_cast h

include hMp hMi hMo in
/-- **One step with both payments.** -/
theorem stepF (tg' : Targeting HashInput HashOutput Coordinate) (hdig : tg'.digest = ForsSigner.IsMsgInput)
    {total : ℕ} (hN : Numeric K.ρ ((total : ℝ) / 2 ^ 128))
    (hsec : ∀ x, SecondOrderInput K.p K.R x → K.tg.kind x = .none)
    (hmsg : ∀ x, ForsSigner.IsMsgInput x → K.tg.kind x = .none)
    (input : (SourceCostSpec HashInput HashOutput Coordinate).Domain) (budget : ℕ) (s : St) (hinv : K.Inv s)
    (hcost : sourceCost input ≤ budget) :
    ∑' r, Pr{let x ← costStep M input s}[x = r] * K.potCap total (budget - sourceCost input) r.2 +
      ENNReal.ofReal (K.ρ / 2 ^ 128) * digestCount tg' (recorded input) +
      ENNReal.ofReal ((K.ρ - 1 - (total : ℝ) / 2 ^ 128) / 2 ^ 128) * fleafCount (IsFleafIn K.p) (recorded input) ≤
        K.potCap total budget s := by
  by_cases hF : ∃ bytes, input = .inl (.inr (.inl bytes)) ∧ IsFleafIn K.p bytes
  · obtain ⟨bytes, rfl, hF⟩ := hF
    have hc1 : sourceCost (H := Empty) (D := HashInput) (R := HashOutput) (ι := Coordinate) (.inl (.inr (.inl bytes))) = 1 :=
      rfl
    rw [hc1] at hcost ⊢
    rw [K.digestCount_fleaf tg' hdig bytes hF, Nat.cast_zero, mul_zero, add_zero, fleafCount_recorded_inl,
      ite_eq_left hF, mul_one, payment_eq]
    exact K.stepFleaf M hMp hMi hN hsec bytes hF budget s hinv hcost
  · have hfc : fleafCount (IsFleafIn K.p) (recorded input) = 0 :=
      fleafCount_recorded_eq_zero _ input fun bytes h hb => hF ⟨bytes, h, hb⟩
    rw [hfc, Nat.cast_zero, mul_zero, add_zero]
    exact K.step M hMp hMi hMo tg' hdig hN hsec hmsg input budget s hinv hcost

/-! ### Honest reads -/

/-- The raw inputs an honest read of the small route may stand for: unparsed, and prepared in the
initial cache (answered from it) or a message-digest input (no potential term reads its answer). -/
def LinearHonest (x : HashInput) : Prop :=
  M.parse x = none ∧ (K.initial x ≠ none ∨ ForsSigner.IsMsgInput x)

/-- **An honest read keeps the potential at the same budget.** A prepared input is answered from
the cache; a fresh message-digest input is untargeted, so its answer raises no term. -/
theorem honest_readOutside (hmsg : ∀ x, ForsSigner.IsMsgInput x → K.tg.kind x = .none)
    {total : ℕ} {x : HashInput} (hx : K.LinearHonest M x) (budget : ℕ) (s : St) (hinv : K.Inv s) :
    ∑' r, Pr{let y ← readOutside x s}[y = r] * K.potCap total budget r.2 ≤ K.potCap total budget s := by
  unfold potCap
  by_cases hb : budget ≤ total
  swap
  · rw [ite_eq_right hb]
    exact le_top
  simp only [ite_eq_left hb]
  cases hc : s.cache x with
  | some u =>
      rw [readOutside_cached x s u hc, OracleComp.tsum_prEvent_pure_mul]
  | none =>
      have hi := initial_none_of_fresh K.initial s hinv.prepared x hc
      have hd : ForsSigner.IsMsgInput x := hx.2.resolve_left fun h => h hi
      have h := K.step_other budget hc hi (fun l _ => ⟨fun i h => ?_, fun i v h => ?_⟩)
        (fun l msg ctr _ hlen h => msg_ne_enc hd (by omega) h) (fun f h => msg_ne_fleaf hd h)
      · rwa [K.kindUnit_none (hmsg x hd), mul_zero, add_zero] at h
      · obtain ⟨st, pay, -, h⟩ := h
        exact msg_ne_chain hd h
      · obtain ⟨st, -, h⟩ := h
        exact msg_ne_chain hd h

include hMp hMi hMo in
/-- **One step with both payments, honest reads of the small route's class included.** -/
theorem stepFH {H : Type} [HonestInputs H HashInput] (tg' : Targeting HashInput HashOutput Coordinate)
    (hdig : tg'.digest = ForsSigner.IsMsgInput)
    {total : ℕ} (hN : Numeric K.ρ ((total : ℝ) / 2 ^ 128))
    (hsec : ∀ x, SecondOrderInput K.p K.R x → K.tg.kind x = .none)
    (hmsg : ∀ x, ForsSigner.IsMsgInput x → K.tg.kind x = .none)
    (input : (SourceCostSpec HashInput HashOutput Coordinate H).Domain) (budget : ℕ) (s : St) (hinv : K.Inv s)
    (hcost : sourceCost input ≤ budget)
    (hgood : ∀ honest, input = .inr (.inr honest) → K.LinearHonest M (HonestInputs.toInput honest)) :
    ∑' r, Pr{let x ← costStep M input s}[x = r] * K.potCap total (budget - sourceCost input) r.2 +
      ENNReal.ofReal (K.ρ / 2 ^ 128) * digestCount tg' (recorded input) +
      ENNReal.ofReal ((K.ρ - 1 - (total : ℝ) / 2 ^ 128) / 2 ^ 128) * fleafCount (IsFleafIn K.p) (recorded input) ≤
        K.potCap total budget s := by
  rcases input with ((draw | bytes | c)) | (amount | honest)
  · exact K.stepF M hMp hMi hMo tg' hdig hN hsec hmsg (.inl (.inl draw)) budget s hinv hcost
  · exact K.stepF M hMp hMi hMo tg' hdig hN hsec hmsg (.inl (.inr (.inl bytes))) budget s hinv hcost
  · exact K.stepF M hMp hMi hMo tg' hdig hN hsec hmsg (.inl (.inr (.inr c))) budget s hinv hcost
  · exact K.stepF M hMp hMi hMo tg' hdig hN hsec hmsg (.inr (.inl amount)) budget s hinv hcost
  · have hx := hgood honest rfl
    have hc0 : sourceCost (D := HashInput) (R := HashOutput) (ι := Coordinate)
        (.inr (.inr honest) : (SourceCostSpec HashInput HashOutput Coordinate H).Domain) = 0 := rfl
    have hr0 : recorded (D := HashInput) (R := HashOutput) (ι := Coordinate)
        (.inr (.inr honest) : (SourceCostSpec HashInput HashOutput Coordinate H).Domain) = [] := rfl
    rw [hc0, hr0, Nat.sub_zero, costStep_honest, costStep_inl, lazyStep_unparsed M _ s hx.1]
    simpa [digestCount, fleafCount] using K.honest_readOutside M hmsg hx budget s hinv

end Model

end Ctx

section Sample

variable (parameterOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
  (remaining : RemainingOutputs) (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)
  (known : Knowledge Coordinate) (ρ : ℝ)

/-- The raw inputs an honest read of the small route may stand for: unparsed, and prepared in the
initial cache or a message-digest input (`Ctx.LinearHonest` at the route's context). -/
def SmallHonest (x : HashInput) : Prop :=
  (sampleModel parameterOutput highs).parse x = none ∧ (prepared.2 x ≠ none ∨ ForsSigner.IsMsgInput x)

end Sample

end FORS.Security.PotentialA
end

end

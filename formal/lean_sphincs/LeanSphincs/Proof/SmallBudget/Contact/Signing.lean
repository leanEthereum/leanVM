module

public import LeanSphincs.Proof.SmallBudget.Contact.Potential
public import LeanSphincs.Proof.LazyRun.ExposedUniform

@[expose] public section

/-! The contact potential through a signing call. The signer queries no FORS leaf input, so it records no FORS
leaf query and keeps every FORS leaf answer. A contact whose leaf the call opens is paid by the drop of the
reveal rate, and a latent contact exposed by the call is decided with chance `2^-D` (`D = digestBits`, 144). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.ForsPotential

variable [Params]

open leanSphincs.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner HiddenBridge
open PotentialA

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
attribute [local instance] Classical.propDecidable

/-! ### What a run avoiding FORS leaf inputs does to FORS leaf queries -/

section Avoid

variable (K : Ctx) (model : HiddenRows.Model HashInput HashOutput Address Coordinate)
  (hMp : model.parse = HiddenGraph.parse K.p (candidateActive))
  (hMi : model.incoming = Address.inputCoordinate) (hMo : model.outgoing = Address.outputCoordinate)

include hMp hMi in
theorem interp_recd_avoid {α : Type} (comp : OracleComp CostSpec α) (h : Avoids (IsFleafIn K.p) comp) :
    ∀ budget (s : State), ∀ out ∈ support (interp K.tg K.initial model comp budget s),
      ∀ f, Ctx.Recd out.2 f → Ctx.Recd s f := by
  induction comp using OracleComp.inductionOn with
  | pure value =>
      intro budget s out hout f hf
      rw [interp_pure, support_pure, Set.mem_singleton_iff] at hout
      subst hout
      exact hf
  | query_bind input next ih =>
      intro budget s out hout f hf
      obtain ⟨hin, hnext⟩ := (avoids_query_bind (IsFleafIn K.p) input next).1 h
      rw [interp_query_bind] at hout
      split_ifs at hout with hcost
      · rw [support_bind] at hout
        simp only [Set.mem_iUnion, support_map, Set.mem_image] at hout
        obtain ⟨result, hresult, inner, hinner, rfl⟩ := hout
        have h1 := ih result.1 (hnext result.1) _ result.2 inner hinner f hf
        rcases input with (draw | (bytes | coordinate)) | amount
        · change result ∈ support ((fun v => (v, s)) <$> (liftM (unifSpec.query draw) : ProbComp _)) at hresult
          rw [support_map] at hresult
          obtain ⟨v, _, rfl⟩ := hresult
          exact h1
        · rw [costStep_ordinary] at hresult
          rcases ordinaryStep_shape bytes s result hresult with ⟨_, h2 | ⟨_, h2⟩⟩ |
              ⟨a, v, hp, _, ⟨_, h2⟩ | ⟨_, h2⟩⟩ | ⟨a, v, val, _, h2⟩
          · rw [h2] at h1; exact h1
          · rw [h2] at h1; exact h1
          · rw [h2] at h1
            rcases List.mem_cons.1 h1 with he | he
            · exact absurd ⟨f, K.input_of_guess model hMp hMi hp he.symm⟩ (hin bytes rfl)
            · exact he
          · rw [h2] at h1
            rcases List.mem_cons.1 h1 with he | he
            · exact absurd ⟨f, K.input_of_guess model hMp hMi hp he.symm⟩ (hin bytes rfl)
            · exact he
          · rw [h2] at h1; exact h1
        · change result ∈ support (sampleCoordinate coordinate s) at hresult
          rw [sampleCoordinate_expose _ s result hresult] at h1
          exact h1
        · change result ∈ support (pure ((), s) : ProbComp _) at hresult
          rw [support_pure, Set.mem_singleton_iff] at hresult
          subst hresult
          exact h1
      · rw [support_pure, Set.mem_singleton_iff] at hout
        subst hout
        exact hf

include hMp hMo in
theorem writes_fleaf {c : Coordinate} (hc : IsFc c) {x : HashInput} (h : Writes model c x) : IsFleafIn K.p x := by
  obtain ⟨a, v, hp, hout⟩ := h
  rw [hMp] at hp
  obtain ⟨hx, -⟩ := (parse_some_iff _ _ x (a, v)).1 hp
  rw [hMo] at hout
  obtain ⟨index, κ, leaf, q, rfl⟩ := hc
  cases a with
  | chain lay tree leaf chainIdx step =>
      simp only [Address.outputCoordinate] at hout
      cases hout
  | fleaf index' κ' leaf' =>
      exact ⟨FIn.mk index' κ' leaf' v, by rw [hx]; rfl⟩

end Avoid

theorem avoids_source_fleaf (p : PublicParameter) (parameter : PublicParameter) (data : PublicData)
    (message : Message) : Avoids (D := HashInput) (R := HashOutput) (ι := Coordinate) (IsFleafIn p)
      (signCostSource parameter data message) :=
  avoids_bind _ (avoids_liftProb _ _) fun ρ => avoids_loop_fleaf p parameter data message _ ρ

/-! ### One contact through a signing call -/

section Contact

variable (K : Ctx) (data : PublicData) (Qtot : ℕ) (model : HiddenRows.Model HashInput HashOutput Address Coordinate)
  (hMp : model.parse = HiddenGraph.parse K.p (candidateActive))
  (hMo : model.outgoing = Address.outputCoordinate)

/-- The call opens the leaf of a query: it reveals the leaf's secret or its value (the value is revealed when
the call opens the leaf or its sibling). -/
def OpensF (f : FIn) (reveals : List Coordinate) : Prop :=
  ∃ q, Coordinate.fors f.index f.κ f.leaf q ∈ reveals

variable {K data Qtot model}

include hMp hMo in
theorem sign_step_facts {m : Message} {budget : ℕ} {s : State} {R : List Coordinate}
    (o1 : Run HashInput Coordinate (Option Signature) × State)
    (ho1 : o1 ∈ support (interp K.tg K.initial model (signCostSource K.p data m) budget s))
    (f : FIn) :
    (∀ u, K.Fr o1.2 (f.input K.p) u ↔ K.Fr s (f.input K.p) u) ∧
    (o1.2.known f.outC ≠ none → s.known f.outC = none → OpensF f o1.1.2.1) ∧
    (¬OpensF f o1.1.2.1 → K.cw o1.2 f = K.cw s f) ∧
    (Settled (R ++ o1.1.2.1) f → ¬Settled R f → OpensF f o1.1.2.1) := by
  have havoid := avoids_source_fleaf K.p K.p data m
  have hcache := interp_avoids_cache K.tg K.initial model _ _ havoid budget s o1 ho1 (f.input K.p) ⟨f, rfl⟩
  have hext := interp_extends K.tg K.initial model _ budget s o1 ho1
  have hfr : ∀ u, K.Fr o1.2 (f.input K.p) u ↔ K.Fr s (f.input K.p) u := fun u => by
    unfold Ctx.Fr
    rw [hcache]
  have hexp : o1.2.known f.outC ≠ none → s.known f.outC = none → OpensF f o1.1.2.1 := by
    intro hk hs
    have hw : Avoids (Writes model f.outC) (signCostSource K.p data m) :=
      avoids_mono (fun x hx => writes_fleaf K model hMp hMo ⟨_, _, _, _, rfl⟩ hx) havoid
    rcases interp_known_new K.tg K.initial model _ f.outC hw budget s o1 ho1 hk with h | h
    · exact absurd hs h
    ·
      exact ⟨1, h⟩
  refine ⟨hfr, hexp, fun hno => ?_, fun hS hnS => ?_⟩
  · refine K.cw_congr1 f hfr ?_
    cases hk : s.known f.outC with
    | none =>
        by_contra hne
        exact hno (hexp hne hk)
    | some w => exact hext.2.1 _ _ hk
  · rcases List.mem_append.1 hS with h | h
    · exact absurd h hnS
    · exact ⟨0, h⟩

include hMp hMo in
theorem sign_cw_mean {m : Message} {budget : ℕ} {s : State} {R : List Coordinate} (f : FIn) :
    ∑' o1, Pr{let x ← interp K.tg K.initial model (signCostSource K.p data m) budget s}[x = o1] *
        K.cw o1.2 f ≤ K.cw s f ∧
    ∑' o1, Pr{let x ← interp K.tg K.initial model (signCostSource K.p data m) budget s}[x = o1] *
        ((if OpensF f o1.1.2.1 then 1 else 0) * K.cw o1.2 f) ≤
      K.cw s f * ∑' o1, Pr{let x ← interp K.tg K.initial model (signCostSource K.p data m) budget s}[x = o1] *
        (if OpensF f o1.1.2.1 then 1 else 0) := by
  set run := interp K.tg K.initial model (signCostSource K.p data m) budget s with hrun
  have hfacts := fun o1 (ho1 : o1 ∈ support run) => sign_step_facts (R := R) hMp hMo o1 ho1 f
  have hmass : ∑' o1, Pr{let x ← run}[x = o1] = 1 := HiddenDebt.interp_mass _ _ _ _ _ _
  by_cases hlat : K.Lat s f
  · -- a latent contact: decided only through an exposure, with chance `2^-D`
    obtain ⟨⟨u0, hu0⟩, hk⟩ := hlat
    have hfc : ¬K.FC s f := fun ⟨_, w, _, hw, _⟩ => by rw [hk] at hw; cases hw
    have hcw : K.cw s f = ν := by
      unfold Ctx.cw
      rw [ite_eq_right hfc, ite_eq_left ⟨⟨u0, hu0⟩, hk⟩]
    have hpt : ∀ o1 ∈ support run, K.cw o1.2 f ≤
        (if o1.2.known f.outC = some (truncateHash u0) then 1 else 0) +
          ν * (if o1.2.known f.outC = none then 1 else 0) := by
      intro o1 ho1
      obtain ⟨hfr, -, -, -⟩ := hfacts o1 ho1
      unfold Ctx.cw
      by_cases h1 : K.FC o1.2 f
      · have h2 : o1.2.known f.outC = some (truncateHash u0) := by
          obtain ⟨u, w, hu, hw, ht⟩ := h1
          have hu' := (hfr u).1 hu
          have : u = u0 := by
            have e1 := hu'.1
            rw [hu0.1] at e1
            exact (Option.some.inj e1).symm
          subst this
          rw [hw, ht]
        rw [ite_eq_left h1, ite_eq_left h2]
        exact le_self_add
      · rw [ite_eq_right h1]
        by_cases h3 : K.Lat o1.2 f
        · rw [ite_eq_left h3, ite_eq_left h3.2, mul_one]
          exact le_add_self
        · rw [ite_eq_right h3]
          exact zero_le
    have hvalue := HiddenDebt.interp_value_le K.tg K.initial model (signCostSource K.p data m)
      f.outC (truncateHash u0) budget s hk
    have hsplit : ∀ o1 ∈ support run, (if o1.2.known f.outC ≠ none then (1 : ℝ≥0∞) else 0) ≤
        (if OpensF f o1.1.2.1 then 1 else 0) * (if o1.2.known f.outC ≠ none then 1 else 0) := by
      intro o1 ho1
      by_cases hne : o1.2.known f.outC ≠ none
      · rw [ite_eq_left hne, ite_eq_left ((hfacts o1 ho1).2.1 hne hk), one_mul]
      · rw [ite_eq_right hne]; exact zero_le
    have hshare : HiddenDebt.shareν = ν := rfl
    rw [hshare] at hvalue
    constructor
    · calc _ ≤ ∑' o1, Pr{let x ← run}[x = o1] * ((if o1.2.known f.outC = some (truncateHash u0) then 1 else 0) +
            ν * (if o1.2.known f.outC = none then 1 else 0)) := by
            refine tsum_le_tsum fun o1 => ?_
            by_cases ho1 : o1 ∈ support run
            · exact mul_le_mul_right (hpt o1 ho1) _
            · rw [(prEvent_eq_zero_of_not_mem_support _) ho1, zero_mul, zero_mul]
        _ = ∑' o1, Pr{let x ← run}[x = o1] * (if o1.2.known f.outC = some (truncateHash u0) then 1 else 0) +
            ν * ∑' o1, Pr{let x ← run}[x = o1] * (if o1.2.known f.outC = none then 1 else 0) := by
            simp only [mul_add, tsum_add]
            rw [← ENNReal.tsum_mul_left]
            congr 1
            exact tsum_congr fun o1 => by ring
        _ ≤ ν * ∑' o1, Pr{let x ← run}[x = o1] * (if o1.2.known f.outC ≠ none then 1 else 0) +
            ν * ∑' o1, Pr{let x ← run}[x = o1] * (if o1.2.known f.outC = none then 1 else 0) := add_le_add hvalue le_rfl
        _ = ν * ∑' o1, Pr{let x ← run}[x = o1] := by
            rw [← mul_add, ← tsum_add]
            congr 1
            refine tsum_congr fun o1 => ?_
            by_cases h : o1.2.known f.outC = none <;> simp [h]
        _ = K.cw s f := by rw [hmass, mul_one, hcw]
    · calc _ ≤ ∑' o1, Pr{let x ← run}[x = o1] * ((if o1.2.known f.outC = some (truncateHash u0) then 1 else 0) +
            ν * ((if OpensF f o1.1.2.1 then 1 else 0) * (if o1.2.known f.outC = none then 1 else 0))) := by
            refine tsum_le_tsum fun o1 => ?_
            by_cases ho1 : o1 ∈ support run
            · refine mul_le_mul_right ?_ _
              by_cases hO : OpensF f o1.1.2.1
              · rw [ite_eq_left hO, one_mul, one_mul]
                exact hpt o1 ho1
              · rw [ite_eq_right hO, zero_mul, zero_mul, mul_zero, add_zero]
                exact zero_le
            · rw [(prEvent_eq_zero_of_not_mem_support _) ho1, zero_mul, zero_mul]
        _ = ∑' o1, Pr{let x ← run}[x = o1] * (if o1.2.known f.outC = some (truncateHash u0) then 1 else 0) +
            ν * ∑' o1, Pr{let x ← run}[x = o1] *
              ((if OpensF f o1.1.2.1 then 1 else 0) * (if o1.2.known f.outC = none then 1 else 0)) := by
            simp only [mul_add, tsum_add]
            rw [← ENNReal.tsum_mul_left]
            congr 1
            exact tsum_congr fun o1 => by ring
        _ ≤ ν * ∑' o1, Pr{let x ← run}[x = o1] *
              ((if OpensF f o1.1.2.1 then 1 else 0) * (if o1.2.known f.outC ≠ none then 1 else 0)) +
            ν * ∑' o1, Pr{let x ← run}[x = o1] *
              ((if OpensF f o1.1.2.1 then 1 else 0) * (if o1.2.known f.outC = none then 1 else 0)) := by
            refine add_le_add (le_trans hvalue (mul_le_mul_right (tsum_le_tsum fun o1 => ?_) _)) le_rfl
            by_cases ho1 : o1 ∈ support run
            · exact mul_le_mul_right (hsplit o1 ho1) _
            · rw [(prEvent_eq_zero_of_not_mem_support _) ho1, zero_mul, zero_mul]
        _ = ν * ∑' o1, Pr{let x ← run}[x = o1] * (if OpensF f o1.1.2.1 then 1 else 0) := by
            rw [← mul_add, ← tsum_add]
            congr 1
            refine tsum_congr fun o1 => ?_
            by_cases h : o1.2.known f.outC = none <;> by_cases hO : OpensF f o1.1.2.1 <;> simp [h, hO]
        _ = _ := by rw [hcw]
  ·
    have hconst : ∀ o1 ∈ support run, K.cw o1.2 f = K.cw s f := by
      intro o1 ho1
      obtain ⟨hfr, -, -, -⟩ := hfacts o1 ho1
      by_cases hfe : K.FE s f
      · have hk : s.known f.outC ≠ none := fun h => hlat ⟨hfe, h⟩
        obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 hk
        exact K.cw_congr1 f hfr (by rw [(interp_extends K.tg K.initial model _ budget s o1 ho1).2.1 _ _ hw, hw])
      · have hfe' : ¬K.FE o1.2 f := fun ⟨u, hu⟩ => hfe ⟨u, (hfr u).1 hu⟩
        rw [K.cw_of_not_fe hfe, K.cw_of_not_fe hfe']
    have hcongr : ∀ (G : Run HashInput Coordinate (Option Signature) × State → ℝ≥0∞),
        ∑' o1, Pr{let x ← run}[x = o1] * (G o1 * K.cw o1.2 f) = K.cw s f * ∑' o1, Pr{let x ← run}[x = o1] * G o1 := by
      intro G
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun o1 => ?_
      by_cases ho1 : o1 ∈ support run
      · rw [hconst o1 ho1]
        ring
      · rw [(prEvent_eq_zero_of_not_mem_support _) ho1, zero_mul, zero_mul, mul_zero]
    constructor
    · have h := hcongr (fun _ => 1)
      simp only [one_mul, mul_one] at h
      rw [h, hmass, mul_one]
    · exact le_of_eq (hcongr _)

end Contact

/-! ### Coins and capped coefficients through a signing call -/

section Coins

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate) (initial : HiddenOutside.Cache HashInput HashOutput)
  (model : HiddenRows.Model HashInput HashOutput A Coordinate) {parameter : PublicParameter} {data : PublicData}

theorem offSum_split {s : State} {Ms : List Message} (hM : MInv parameter data s Ms) {L : QueryLog SigningSpec}
    {m : Message} (hm : MsgLive L m) :
    ((live L Ms).map fun m' => offMass parameter data s m').sum =
      offMass parameter data s m + ((restMsgs m L Ms).map fun m' => offMass parameter data s m').sum := by
  rw [← offSum_addMsg hM L m, ((live_perm hm hM.nodup).map _).sum_eq, List.map_cons, List.sum_cons]

theorem offSum_after (m : Message) (budget : ℕ) (s : State) (Ms : List Message) (L : QueryLog SigningSpec)
    (out : Run HashInput Coordinate (Option Signature) × State)
    (hout : out ∈ support (interp tg initial model (signCostSource parameter data m) budget s))
    (r : Option Signature) :
    ((live (L ++ [⟨m, r⟩]) (addMsg Ms m)).map fun m' => offMass parameter data out.2 m').sum =
      ((restMsgs m L Ms).map fun m' => offMass parameter data s m').sum := by
  have hkept : ∀ m' ∈ restMsgs m L Ms, offMass parameter data out.2 m' = offMass parameter data s m' := by
    intro m' hm'
    have hne : m' ≠ m := by
      unfold restMsgs at hm'
      simpa using (List.mem_filter.1 hm').2
    exact offMass_congr fun ρ =>
      other_message_keptS tg initial model budget s out hout (m', ρ) hne firstCall
  rw [live_after, List.map_congr_left hkept]

end Coins

end leanSphincs.Security.ForsPotential

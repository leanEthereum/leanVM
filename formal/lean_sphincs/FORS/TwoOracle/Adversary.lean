module

public import FORS.TwoOracle.Absorb
public import FORS.TwoOracle.AgreeUntil

@[expose] public section

/-!
# The absorbed adversary

A two-oracle adversary as an adversary of the one-oracle world (`absorb`): its XOF queries absorbed
(`absorbW`), its signing requests forwarded. Its Keccak-256 queries are all short, so internalizing
it changes nothing (`internalize_absorb`). Absorbing with two XOF tables that differ only on the
inputs that name a seed, the first adversary's answers also changed on a region of marked inputs
(`reprog`), gives two adversaries that agree until a marked Keccak-256 query (`agree_absorb`), and
so do their deterministic cost games (`agree_costGameDet`).
-/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.TwoOracle

variable [Params]

open Short Internalize Agree AdvCount GraphView HiddenCost Det

attribute [local instance] Classical.propDecidable

/-- A marked Keccak-256 query of an adversary of the one-oracle world. -/
def AdvMarked (marked : HashInput → Prop) (t : AdvSpec.Domain) : Prop :=
  ∃ x, t = .inl (.inr x) ∧ marked x

/-- An XOF query of a two-oracle adversary on an input `names` selects. -/
def XNamed (names : HashInput → Prop) (t : (ℕ ⊕ (HashInput ⊕ HashInput)) ⊕ Message) : Prop :=
  ∃ x, t = .inl (.inr (.inr x)) ∧ names x

/-! ### Reprogramming a region -/

/-- Keccak-256 queries in `region` answered by `value`, after the query. -/
noncomputable def reprogImpl (region : HashInput → Prop) (value : HashInput → HashOutput) :
    QueryImpl AdvSpec (OracleComp AdvSpec)
  | .inl (.inl draw) => liftM (AdvSpec.query (.inl (.inl draw)))
  | .inl (.inr x) => (liftM (AdvSpec.query (.inl (.inr x))) : OracleComp AdvSpec HashOutput) >>= fun a =>
      pure (if region x then value x else a)
  | .inr message => liftM (AdvSpec.query (.inr message))

/-- The adversary with the answers in `region` replaced by `value`. -/
noncomputable def reprog (region : HashInput → Prop) (value : HashInput → HashOutput) (adversary : Adversary) :
    Adversary :=
  ⟨fun pk => simulateQ (reprogImpl region value) (adversary.main pk)⟩

theorem agree_reprogImpl {marked region : HashInput → Prop} (hreg : ∀ x, region x → marked x)
    (value : HashInput → HashOutput) (t : AdvSpec.Domain) :
    AgreeUntil (AdvMarked marked) (reprogImpl region value t) (liftM (AdvSpec.query t)) := by
  rcases t with (draw | x) | message
  · exact AgreeUntil.refl _
  · by_cases hx : region x
    · rw [← bind_pure (liftM (AdvSpec.query (.inl (.inr x))) : OracleComp AdvSpec HashOutput)]
      exact .stop _ ⟨x, rfl, hreg x hx⟩ _ _
    · simp only [reprogImpl, hx, ↓reduceIte, bind_pure]
      exact AgreeUntil.refl _
  · exact AgreeUntil.refl _

theorem agree_reprog {marked region : HashInput → Prop} (hreg : ∀ x, region x → marked x)
    (value : HashInput → HashOutput) {β : Type} (M : OracleComp AdvSpec β) :
    AgreeUntil (AdvMarked marked) (simulateQ (reprogImpl region value) M) M := by
  induction M using OracleComp.inductionOn with
  | pure value => exact .ret _
  | query_bind t next ih =>
      rw [simulateQ_bind, simulateQ_spec_query]
      exact (agree_reprogImpl hreg value t).bind ih

/-- A stateless simulation after a stateful one is one stateful simulation. -/
theorem simulateQ_run_stateT {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'} {σ α : Type}
    (g : QueryImpl spec' (OracleComp spec')) (h : QueryImpl spec (StateT σ (OracleComp spec')))
    (M : OracleComp spec α) (s : σ) :
    simulateQ g ((simulateQ h M).run s) =
      (simulateQ (fun t => (StateT.mk fun s => simulateQ g ((h t).run s) : StateT σ (OracleComp spec') _))
        M).run s := by
  induction M using OracleComp.inductionOn generalizing s with
  | pure value => simp
  | query_bind t next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, ih]
      rfl

section Adversary

variable {W : Type} [SampleableType W] [Fintype W] [Nonempty W]
  (xshort : HashInput → Prop) [Finite {x : HashInput // xshort x}] (dummy : HashInput → HashInput)

/-- The two-oracle adversary's queries in the one-oracle world. -/
noncomputable def absorbAdv (gs : XTable xshort W) :
    QueryImpl (World2 W + SigningSpec) (StateT (PState W) (OracleComp AdvSpec))
  | .inl t => fun st => liftWorld ((absorbW xshort dummy gs t).run st)
  | .inr message => fun st =>
      (fun answer => (answer, st)) <$> (liftM (AdvSpec.query (.inr message)) : OracleComp AdvSpec _)

/-- A two-oracle adversary as an adversary of the one-oracle world, with its XOF answers on the
selected inputs read from `gs`. -/
noncomputable def absorb (gs : XTable xshort W)
    (main : PublicKey → OracleComp (World2 W + SigningSpec) Forgery) : Adversary :=
  ⟨fun pk => (simulateQ (absorbAdv xshort dummy gs) (main pk)).run' (∅, ∅)⟩

omit [Fintype W] [Nonempty W] [Finite {x : HashInput // xshort x}] in
/-- Absorbing with two tables equal off the inputs `names` selects, the first adversary also
reprogrammed on a region of marked inputs: the two agree until a marked Keccak-256 query. -/
theorem agree_absorb {marked names region : HashInput → Prop} (value : HashInput → HashOutput)
    (gs gs' : XTable xshort W) (hdummy : ∀ x, names x → marked (dummy x)) (hreg : ∀ x, region x → marked x)
    (hgs : ∀ y : XIn xshort, ¬names y.1 → gs' y = gs y) {β : Type}
    (M : OracleComp (World2 W + SigningSpec) β) (st : PState W) :
    AgreeUntil (AdvMarked marked)
      (simulateQ (reprogImpl region value) ((simulateQ (absorbAdv xshort dummy gs') M).run st))
      ((simulateQ (absorbAdv xshort dummy gs) M).run st) := by
  rw [simulateQ_run_stateT]
  refine AgreeUntil.simulateQ_state _ _ (marked := XNamed names) ?_ ?_ (AgreeUntil.refl M) st
  · rintro t s ⟨x, rfl, hx⟩
    refine ⟨.inl (.inr (dummy x)), ⟨dummy x, rfl, hdummy x hx⟩, ?m₁, ?m₂, ?e₁, ?e₂⟩
    case e₁ =>
      change simulateQ (reprogImpl region value) (liftWorld
        ((liftM (OracleWorld.query (.inr (dummy x))) : OracleComp OracleWorld HashOutput) >>= fun _ =>
          (xAnswer xshort gs' x).run s)) = _
      simp only [liftWorld, simulateQ_bind, simulateQ_spec_query, liftWorldImpl, reprogImpl, bind_assoc]
      rfl
    case e₂ =>
      change liftWorld ((liftM (OracleWorld.query (.inr (dummy x))) : OracleComp OracleWorld HashOutput) >>=
        fun _ => (xAnswer xshort gs x).run s) = _
      simp only [liftWorld, simulateQ_bind, simulateQ_spec_query, liftWorldImpl]
      rfl
  · intro t s ht
    have hsame : (absorbAdv xshort dummy gs' t).run s = (absorbAdv xshort dummy gs t).run s := by
      rcases t with (draw | x | x) | message
      · rfl
      · rfl
      · have hnot : ¬names x := fun hx => ht ⟨x, rfl, hx⟩
        have hx : xAnswer xshort gs' x = xAnswer xshort gs x := by
          unfold xAnswer
          split
          · rw [hgs ⟨x, ‹_›⟩ hnot]
          · rfl
        change liftWorld ((liftM (OracleWorld.query (.inr (dummy x))) : OracleComp OracleWorld HashOutput) >>=
          fun _ => (xAnswer xshort gs' x).run s) = liftWorld ((liftM (OracleWorld.query (.inr (dummy x))) :
            OracleComp OracleWorld HashOutput) >>= fun _ => (xAnswer xshort gs x).run s)
        rw [hx]
      · rfl
    change AgreeUntil _ (simulateQ (reprogImpl region value) ((absorbAdv xshort dummy gs' t).run s)) _
    rw [hsame]
    exact agree_reprog hreg value _

/-! ### Only short Keccak-256 queries -/

omit [Fintype W] [Nonempty W] [Finite {x : HashInput // xshort x}] in
theorem onlyW_absorbW (hdummy : ∀ x, IsShort (dummy x)) (gs : XTable xshort W) (t : (World2 W).Domain)
    (st : PState W) : OnlyW ((absorbW xshort dummy gs t).run st) := by
  have hprivX : ∀ x, OnlyW ((privateX (W := W) x).run st) := by
    intro x
    change OnlyW (match st.2 x with
      | some answer => pure (answer, st)
      | none => _)
    split
    · exact OnlyW.pure' _
    · exact OnlyW.map _ (OnlyW.liftProb _)
  rcases t with draw | x | x
  · exact OnlyW.map _ (OnlyW.queryDraw draw)
  · change OnlyW ((if IsShort x then forwardW (.inr x) else privateH x).run st)
    split
    · exact OnlyW.map _ (OnlyW.queryShort ‹_›)
    · change OnlyW (match st.1 x with
        | some answer => pure (answer, st)
        | none => _)
      split
      · exact OnlyW.pure' _
      · exact OnlyW.map _ (OnlyW.liftProb _)
  · refine OnlyW.bind (OnlyW.queryShort (hdummy x)) fun _ => ?_
    unfold xAnswer
    split
    · exact OnlyW.pure' _
    · exact hprivX x

omit [Fintype W] [Nonempty W] [Finite {x : HashInput // xshort x}] in
theorem onlyAdv_absorb (hdummy : ∀ x, IsShort (dummy x)) (gs : XTable xshort W) {β : Type}
    (M : OracleComp (World2 W + SigningSpec) β) (st : PState W) :
    OnlyAdv ((simulateQ (absorbAdv xshort dummy gs) M).run st) := by
  induction M using OracleComp.inductionOn generalizing st with
  | pure value => simp [OnlyAdv]
  | query_bind t next ih =>
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      refine OnlyAdv.bind ?_ fun result => ih result.1 result.2
      rcases t with t | message
      · exact OnlyAdv.ofLiftWorld _ (onlyW_absorbW xshort dummy hdummy gs t st)
      · exact OnlyAdv.map _ (OnlyAdv.query (by simp [LongAdv]))

/-- A short-only adversary computation is unchanged by internalizing. -/
theorem run_internal_of_onlyAdv {β : Type} (M : OracleComp AdvSpec β) (h : OnlyAdv M)
    (cache : QueryCache HashSpec) : (simulateQ internalImpl M).run cache = (fun a => (a, cache)) <$> M := by
  induction M using OracleComp.inductionOn generalizing cache with
  | pure value => simp
  | query_bind t next ih =>
      rw [OnlyAdv, isQueryBoundP_query_bind_iff] at h
      have hnext : ∀ answer, OnlyAdv (next answer) := fun answer => by
        have := h.2 answer
        split at this <;> simpa [OnlyAdv] using this
      have hnot : ¬LongAdv t := by
        rcases h.1 with hnot | hzero
        · exact hnot
        · omega
      have hforward : (internalImpl t).run cache = (forward t).run cache := by
        rcases t with (draw | bytes) | message
        · rfl
        · have hshort : IsShort bytes := by simpa [LongAdv] using hnot
          simp only [internalImpl, hshort, ↓reduceIte]
        · rfl
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, hforward]
      change ((fun answer => (answer, cache)) <$> (liftM (AdvSpec.query t) : OracleComp AdvSpec _)) >>= _ = _
      rw [bind_map_left, map_bind]
      exact bind_congr fun answer => ih answer (hnext answer) cache

omit [Fintype W] [Nonempty W] [Finite {x : HashInput // xshort x}] in
/-- The absorbed adversary is its own internalization. -/
theorem internalize_absorb (hdummy : ∀ x, IsShort (dummy x)) (gs : XTable xshort W)
    (main : PublicKey → OracleComp (World2 W + SigningSpec) Forgery) :
    internalize (absorb xshort dummy gs main) = absorb xshort dummy gs main := by
  have h : ∀ pk, (internalize (absorb xshort dummy gs main)).main pk = (absorb xshort dummy gs main).main pk := by
    intro pk
    change (simulateQ internalImpl ((simulateQ (absorbAdv xshort dummy gs) (main pk)).run' (∅, ∅))).run' ∅ = _
    have honly : OnlyAdv ((simulateQ (absorbAdv xshort dummy gs) (main pk)).run' (∅, ∅)) := by
      rw [StateT.run'_eq]
      exact OnlyAdv.map _ (onlyAdv_absorb xshort dummy hdummy gs _ _)
    rw [StateT.run'_eq (simulateQ internalImpl _), run_internal_of_onlyAdv _ honly, Functor.map_map]
    exact id_map _
  cases h' : absorb xshort dummy gs main
  rw [h'] at h
  exact congrArg Adversary.mk (funext h)

end Adversary

/-! ### The deterministic cost games -/

/-- Adversaries that agree until a marked Keccak-256 query give capped deterministic cost games
that agree until a marked raw query. -/
theorem agree_costGameDet {marked : HashInput → Prop} (A₁ A₂ : Adversary)
    (h : ∀ pk, AgreeUntil (AdvMarked marked) (A₁.main pk) (A₂.main pk)) (parameter : PublicParameter)
    (data : PublicData) (rnd : RTable) (budget : ℕ) :
    AgreeUntil (CostMarkedH marked) (cap (costGameDet parameter data rnd A₁) budget)
      (cap (costGameDet parameter data rnd A₂) budget) := by
  refine AgreeUntil.capH ?_ budget
  unfold costGameDet costRestDet
  refine (AgreeUntil.refl _).bind fun _ => ?_
  refine AgreeUntil.bind ?_ fun _ => AgreeUntil.refl _
  refine AgreeUntil.simulateQ_writer _ _ ?_ (fun _ _ => AgreeUntil.refl _) (h _)
  rintro t ⟨x, rfl, hx⟩
  have e : (costInteractionDet parameter data rnd (.inl (.inr x))).run =
      (liftM (CostSpecH.query (.inl (.inr (.inl x)))) : OracleComp CostSpecH HashOutput) >>=
        fun a => pure (a, ∅) := by
    change (liftM (ordinaryCostSourceH (.inr x)) :
      WriterT (QueryLog SigningSpec) (OracleComp CostSpecH) HashOutput).run = _
    rw [WriterT.run_liftM, map_eq_bind_pure_comp]
    rfl
  exact ⟨.inl (.inr (.inl x)), ⟨x, rfl, hx⟩, _, _, e, e⟩

end FORS.Security.TwoOracle

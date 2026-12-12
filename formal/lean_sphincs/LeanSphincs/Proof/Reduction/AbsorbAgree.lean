module

public import LeanSphincs.Proof.Reduction.AgreeUntil
public import LeanSphincs.Proof.Reduction.CostProgram
public import LeanSphincs.Proof.Reduction.Absorb

@[expose] public section

/-!
# Two absorbed adversaries agree until a marked query

Two tables of SHAKE256 answers that differ only at marked short inputs give absorbed adversaries that
agree until a Keccak-256 query on a marked input (`absorb_agree`, `costGameDet_agree`).
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.Absorb

variable [Params]

open Agree Internalize Short HiddenCost GraphView TwoOracles

attribute [local instance] Classical.propDecidable

/-- A Keccak-256 query of an adversary of the one-oracle world on a short marked input. -/
def AdvMarked (marked : HashInput → Prop) : AdvSpec.Domain → Prop
  | .inl (.inr input) => marked input ∧ IsShort input
  | _ => False

/-- A SHAKE256 query of an adversary of the two-oracle world on a short marked input. -/
def ShakeMarked (marked : HashInput → Prop) : (HashWorld + SigningSpec).Domain → Prop
  | .inl (.inr (.inr input)) => marked input ∧ IsShort input
  | _ => False

theorem liftWorld_query_bind {α : Type} (t : OracleWorld.Domain)
    (k : OracleWorld.Range t → OracleComp OracleWorld α) :
    liftWorld (liftM (OracleWorld.query t) >>= k) =
      liftM (AdvSpec.query (.inl t)) >>= fun u => liftWorld (k u) := by
  simp only [liftWorld, simulateQ_bind, simulateQ_spec_query]
  rfl

theorem absorbM_agree (marked : HashInput → Prop) (gs₁ gs₂ : STab)
    (hgs : ∀ input : TwoOracles.ShortIn IsShort, ¬marked input.1 → gs₁ input = gs₂ input)
    {β : Type} (main : OracleComp (HashWorld + SigningSpec) β) :
    AgreeUntil (AdvMarked marked) ((simulateQ (absorbAdv gs₁) main).run' ∅)
      ((simulateQ (absorbAdv gs₂) main).run' ∅) := by
  simp only [StateT.run'_eq]
  refine AgreeUntil.map _ (AgreeUntil.simulateQ_state (marked := ShakeMarked marked) _ _ ?_ ?_
    (AgreeUntil.refl _) ∅)
  · intro t st ht
    rcases t with ((draw | (input | input)) | message) <;> simp only [ShakeMarked] at ht
    have hrun : ∀ gs : STab, (absorbAdv gs (.inl (.inr (.inr input)))).run st =
        liftM (AdvSpec.query (.inl (.inr input))) >>= fun _ =>
          liftWorld ((shakeAnswer IsShort gs input).run st) := by
      intro gs
      show liftWorld (absorbShake IsShort gs input st) = _
      simp only [absorbShake]
      exact liftWorld_query_bind (.inr input) _
    exact ⟨.inl (.inr input), ht, _, _, hrun gs₁, hrun gs₂⟩
  · intro t st ht
    have hsame : (absorbAdv gs₁ t).run st = (absorbAdv gs₂ t).run st := by
      rcases t with ((draw | (input | input)) | message)
      · rfl
      · rfl
      · show liftWorld (absorbShake IsShort gs₁ input st) = liftWorld (absorbShake IsShort gs₂ input st)
        simp only [ShakeMarked] at ht
        have hanswer : shakeAnswer IsShort gs₁ input = shakeAnswer IsShort gs₂ input := by
          unfold shakeAnswer
          by_cases hs : IsShort input
          · rw [dite_eq_left hs, dite_eq_left hs, hgs ⟨input, hs⟩ fun h => ht ⟨h, hs⟩]
          · rw [dite_eq_right hs, dite_eq_right hs]
        simp only [absorbShake, hanswer]
      · rfl
    rw [hsame]
    exact AgreeUntil.refl _

/-- Two absorbed adversaries whose tables differ only at marked inputs agree until a query on one. -/
theorem absorb_agree (marked : HashInput → Prop) (gs₁ gs₂ : STab)
    (hgs : ∀ input : TwoOracles.ShortIn IsShort, ¬marked input.1 → gs₁ input = gs₂ input)
    (adversary : Game.Adversary) (pk : PublicKey) :
    AgreeUntil (AdvMarked marked) ((absorb gs₁ adversary).main pk) ((absorb gs₂ adversary).main pk) :=
  absorbM_agree marked gs₁ gs₂ hgs (adversary.main pk)

theorem internalizeM_agree (marked : HashInput → Prop) {β : Type} {M₁ M₂ : OracleComp AdvSpec β}
    (h : AgreeUntil (AdvMarked marked) M₁ M₂) :
    AgreeUntil (AdvMarked marked) ((simulateQ internalImpl M₁).run' ∅)
      ((simulateQ internalImpl M₂).run' ∅) := by
  simp only [StateT.run'_eq]
  refine AgreeUntil.map _ (AgreeUntil.simulateQ_state _ _ ?_ (fun _ _ _ => AgreeUntil.refl _) h ∅)
  intro t s ht
  rcases t with ((draw | input) | message) <;> simp only [AdvMarked] at ht
  have hshort : IsShort input := ht.2
  have hrun : (internalImpl (.inl (.inr input))).run s =
      liftM (AdvSpec.query (.inl (.inr input))) >>= fun u => pure (u, s) := by
    show (if IsShort input then forward (.inl (.inr input)) else privateRead input) s = _
    rw [ite_eq_left hshort, forward, map_eq_bind_pure_comp]
    rfl
  exact ⟨.inl (.inr input), ht, _, _, hrun, hrun⟩

theorem internalize_agree (marked : HashInput → Prop) {B₁ B₂ : Adversary} {pk : PublicKey}
    (h : AgreeUntil (AdvMarked marked) (B₁.main pk) (B₂.main pk)) :
    AgreeUntil (AdvMarked marked) ((internalize B₁).main pk) ((internalize B₂).main pk) :=
  internalizeM_agree marked h

theorem interactionDet_agree (advMarked marked : HashInput → Prop)
    (hsub : ∀ input, advMarked input → marked input) (parameter : PublicParameter)
    (data : PublicData) (rnd : Det.RTable) {β : Type} {M₁ M₂ : OracleComp AdvSpec β}
    (h : AgreeUntil (AdvMarked advMarked) M₁ M₂) :
    AgreeUntil (CostMarked marked) (simulateQ (Det.costInteractionDet parameter data rnd) M₁).run
      (simulateQ (Det.costInteractionDet parameter data rnd) M₂).run := by
  refine AgreeUntil.simulateQ_writer _ _ ?_ (fun _ _ => AgreeUntil.refl _) h
  intro t ht
  rcases t with ((draw | input) | message) <;> simp only [AdvMarked] at ht
  have hrun : (Det.costInteractionDet parameter data rnd (.inl (.inr input))).run =
      liftM (CostSpec.query (.inl (.inr (.inl input)))) >>= fun u => pure (u, ∅) := by
    show (liftM (ordinaryCostSource (.inr input)) :
      WriterT (QueryLog SigningSpec) (OracleComp CostSpec) _).run = _
    rw [WriterT.run_liftM, ordinaryCostSource, map_eq_bind_pure_comp]
    rfl
  exact ⟨.inl (.inr (.inl input)), ⟨input, rfl, hsub input ht.1⟩, _, _, hrun, hrun⟩

theorem costRestDet_agree (advMarked marked : HashInput → Prop)
    (hsub : ∀ input, advMarked input → marked input) (parameter : PublicParameter)
    (data : PublicData) (rnd : Det.RTable) {B₁ B₂ : Adversary}
    (h : AgreeUntil (AdvMarked advMarked) (B₁.main ⟨data.root, parameter⟩) (B₂.main ⟨data.root, parameter⟩)) :
    AgreeUntil (CostMarked marked) (Det.costRestDet parameter data rnd B₁)
      (Det.costRestDet parameter data rnd B₂) := by
  unfold Det.costRestDet
  exact AgreeUntil.bind (interactionDet_agree advMarked marked hsub parameter data rnd h)
    (fun _ => AgreeUntil.refl _)

theorem costGameDet_agree (advMarked marked : HashInput → Prop)
    (hsub : ∀ input, advMarked input → marked input) (parameter : PublicParameter)
    (data : PublicData) (rnd : Det.RTable) (gs₁ gs₂ : STab)
    (hgs : ∀ input : TwoOracles.ShortIn IsShort, ¬advMarked input.1 → gs₁ input = gs₂ input)
    (adversary : Game.Adversary) (budget : Nat) :
    AgreeUntil (CostMarked marked)
      (cap (Det.costGameDet parameter data rnd (internalize (absorb gs₁ adversary))) budget)
      (cap (Det.costGameDet parameter data rnd (internalize (absorb gs₂ adversary))) budget) := by
  refine AgreeUntil.cap ?_ budget
  unfold Det.costGameDet
  exact AgreeUntil.bind_left _ fun _ => costRestDet_agree advMarked marked hsub parameter data rnd
    (internalize_agree advMarked (absorb_agree advMarked gs₁ gs₂ hgs adversary _))

end leanSphincs.Security.Absorb

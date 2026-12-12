module

public import XmssSecurity.Proof.Bridge.Real

/-!
# The one-hash adversary's own calls and ticks

The one-hash adversary `adv1` makes at most the adversary's own hash calls (`adv1_own`): each of
its SHAKE256 calls costs it one Keccak-256 call, its tick at the empty input. The ticks carry the
adversary's expected SHAKE256 calls from the game with labels to the one-hash game: a count of
queries commutes with a simulation that makes as many counted queries (`counted_simulateQ`,
`counted_run'_simulateQ`), and a discarded call changes no distribution under the lazy random
oracle (`run'_intST`). So the real game is won at most as often as the one-hash game, plus a guess
of `S` per expected tick (`real_le_game1`).
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace XmssSecurity.Bridge

open Seeded DeterministicSigning ShakeBridge Common.QueryCount

set_option backward.isDefEq.respectTransparency false

/-! ## The one-hash adversary's own calls -/

/-- An own hash call of the two-hash adversary. -/
abbrev OwnQuery2 (t : (Common.TwoHash.World HashSig.HashOutput LeanXmss.ShakeOutput +
    LeanXmss.SigningOracleSpecFields).Domain) : Prop := (t matches .inl (.inr _)) = true

/-- No query satisfies `False`. -/
theorem isQueryBoundP_false {ι : Type} {spec : OracleSpec ι} {α : Type} (oa : OracleComp spec α)
    (n : Nat) : IsQueryBoundP oa (fun _ => False) n :=
  ((isQueryBoundP_congr_pred (fun _ => by simp)).mp ((isQueryBoundP_zero_iff oa (fun _ => True)).2
    (allQueriesSatisfy_of_forall (fun _ => trivial) _))).mono (Nat.zero_le _)

/-- A computation of coins and Keccak-256, lifted beside the signing oracle. -/
theorem liftLeft_bound {α : Type} (X : OracleComp LeanXmss.OracleWorld α)
    (pY : (LeanXmss.OracleWorld + LeanXmss.SigningOracleSpecFields).Domain → Prop) [DecidablePred pY]
    (pX : LeanXmss.OracleWorld.Domain → Prop) [DecidablePred pX] (hp : ∀ u, pX u ↔ pY (.inl u))
    (n : Nat) (h : IsQueryBoundP X pX n) :
    IsQueryBoundP (liftLeft (spec₂ := LeanXmss.SigningOracleSpecFields) X) pY n := by
  unfold liftLeft
  exact IsQueryBoundP.liftComp_subSpec (q := pY) hp h

theorem intA_own (t : (Common.TwoHash.World HashSig.HashOutput LeanXmss.ShakeOutput +
    LeanXmss.SigningOracleSpecFields).Domain) (c : ShakeP.QueryCache) :
    IsQueryBoundP ((intA t).run c)
      (fun u : (LeanXmss.OracleWorld + LeanXmss.SigningOracleSpecFields).Domain =>
        (u matches .inl (.inr _)) = true) (if OwnQuery2 t then 1 else 0) := by
  rcases t with (n | m | m) | request
  · refine liftLeft_bound _ _ (fun u => (u matches .inr _) = true)
      (fun u => by rcases u with _ | _ <;> simp) _ ?_
    simp [intST, isQueryBoundP_map_iff]
  · refine liftLeft_bound _ _ (fun u => (u matches .inr _) = true)
      (fun u => by rcases u with _ | _ <;> simp) _ ?_
    simp [intST, isQueryBoundP_map_iff]
  · refine liftLeft_bound _ _ (fun u => (u matches .inr _) = true)
      (fun u => by rcases u with _ | _ <;> simp) _ ?_
    simp only [intST, StateT.run_mk]
    rw [isQueryBoundP_query_bind_iff]
    refine ⟨Or.inr (by norm_num), fun _ => ?_⟩
    exact (IsQueryBoundP.liftComp_subSpec (p := fun _ => False) (fun u => by simp)
      (isQueryBoundP_false _ _)).mono (Nat.zero_le _)
  · simp [intA, isQueryBoundP_map_iff]

/-- The one-hash adversary makes at most the adversary's own hash calls. -/
theorem adv1_own (main : LeanXmss.PublicKeyFields → OracleComp (Common.TwoHash.World HashSig.HashOutput
    LeanXmss.ShakeOutput + LeanXmss.SigningOracleSpecFields) LeanXmss.ForgeryFields) (q : Nat)
    (hq : ∀ pk, IsQueryBoundP (main pk) OwnQuery2 q) : OwnBound1 (adv1 main) q := fun pk => by
  unfold adv1
  rw [StateT.run'_eq, isQueryBoundP_map_iff]
  exact (hq pk).simulateQ_run_StateT_of_step (fun t c => intA_own t c) _

/-! ## Counting through a simulation -/

section Counting

variable {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'} (P : ι → Prop) [DecidablePred P]
  (P' : ι' → Prop) [DecidablePred P']

/-- A handler whose every answer makes as many `P'`-queries as `P` holds of the query: counting
commutes with the simulation. -/
theorem counted_simulateQ (h : QueryImpl spec (OracleComp spec'))
    (hstep : ∀ t, counted P' (h t) = (fun x => (x, if P t then 1 else 0)) <$> h t)
    {α : Type} (computation : OracleComp spec α) :
    counted P' (simulateQ h computation) = simulateQ h (counted P computation) := by
  induction computation using OracleComp.inductionOn with
  | pure a => simp [counted_pure]
  | query_bind t k ih =>
      rw [counted_query_bind]
      simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, counted_bind, hstep, bind_map_left,
        ih]

/-- The same for a handler with a state. -/
theorem counted_run'_simulateQ {σ : Type} (h : QueryImpl spec (StateT σ (OracleComp spec')))
    (hstep : ∀ t s, counted P' ((h t).run s) =
      (fun x => (x, if P t then 1 else 0)) <$> (h t).run s)
    {α : Type} (computation : OracleComp spec α) (s : σ) :
    counted P' ((simulateQ h computation).run' s) = (simulateQ h (counted P computation)).run' s := by
  induction computation using OracleComp.inductionOn generalizing s with
  | pure a => simp [counted_pure]
  | query_bind t k ih =>
      rw [counted_query_bind]
      simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run'_eq, StateT.run_bind,
        StateT.run_pure, map_bind, map_pure, counted_bind, hstep, bind_map_left]
      refine bind_congr fun p => ?_
      have := ih p.1 p.2
      simp only [StateT.run'_eq] at this
      simp only [this, bind_pure_comp, Functor.map_map]

end Counting

/-! ## The ticks -/

/-- A SHAKE256 call, or a Keccak-256 call at the empty input. -/
def TickW (t : (Common.TwoHash.World HashSig.HashOutput LeanXmss.ShakeOutput).Domain) : Prop :=
  t = .inr (.inl []) ∨ (t matches .inr (.inr _)) = true

noncomputable instance : DecidablePred TickW := Classical.decPred _

/-- A call of `intST` makes one tick exactly when it is a SHAKE256 call or a Keccak-256 call at the
empty input. -/
theorem counted_intST (t : (Common.TwoHash.World HashSig.HashOutput LeanXmss.ShakeOutput).Domain)
    (s : ShakeP.QueryCache) :
    counted Tick ((intST t).run s) = (fun x => (x, if TickW t then 1 else 0)) <$> (intST t).run s := by
  rcases t with n | m | m
  · simp [intST, counted_map, counted_query, Functor.map_map, TickW, Tick, hashBad]
  · simp [intST, counted_map, counted_query, Functor.map_map, TickW, Tick, hashBad]
  · have hcoins : IsQueryBoundP (liftM ((ShakeP.randomOracle m).run s) :
        OracleComp OracleWorld (LeanXmss.ShakeOutput × ShakeP.QueryCache)) Tick 0 :=
      IsQueryBoundP.liftComp_subSpec (p := fun _ => False) (fun _ => Iff.rfl)
        (isQueryBoundP_false _ _)
    simp only [intST, StateT.run_mk, counted_bind, counted_query, counted_of_isQueryBoundP_zero Tick _ hcoins,
      bind_map_left, map_bind]
    simp [TickW, Tick, hashBad]

/-- A tick is a discarded call: the one-hash game is won as often without it. -/
theorem run'_intST {α : Type} (computation : OracleComp (Common.TwoHash.World HashSig.HashOutput
    LeanXmss.ShakeOutput) α) (cS : ShakeP.QueryCache) (cK : QueryCache HashSpec) :
    ((simulateQ romImpl ((simulateQ intST computation).run' cS)).run' cK) =ᵈ
      ((simulateQ romImpl ((simulateQ intS computation).run' cS)).run' cK) := by
  induction computation using OracleComp.inductionOn generalizing cS cK with
  | pure a =>
      simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure]
      exact EvalDistEq.rfl
  | query_bind t k ih =>
      have hsplit : ∀ H : QueryImpl (Common.TwoHash.World HashSig.HashOutput LeanXmss.ShakeOutput)
          (StateT ShakeP.QueryCache (OracleComp OracleWorld)),
          (simulateQ romImpl ((simulateQ H (liftM ((Common.TwoHash.World HashSig.HashOutput
            LeanXmss.ShakeOutput).query t) >>= k)).run' cS)).run' cK =
            ((simulateQ romImpl ((H t).run cS)).run cK >>= fun q =>
              (simulateQ romImpl ((simulateQ H (k q.1.1)).run' q.1.2)).run' q.2) := by
        intro H
        simp only [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind, map_bind,
          simulateQ_map, StateT.run_map, Functor.map_map]
      rw [hsplit intST, hsplit intS]
      refine (EvalDistEq.bind_right ((simulateQ romImpl ((intST t).run cS)).run cK)
        fun q => ih q.1.1 q.1.2 q.2).trans ?_
      rcases t with n | m | m
      · exact EvalDistEq.rfl
      · exact EvalDistEq.rfl
      · have hrest : ∀ c : QueryCache HashSpec,
            ((simulateQ romImpl ((intS (.inr (.inr m))).run cS)).run c >>= fun q =>
              (simulateQ romImpl ((simulateQ intS (k q.1.1)).run' q.1.2)).run' q.2) =
            (simulateQ romImpl ((intS (.inr (.inr m))).run cS >>= fun x =>
              (simulateQ intS (k x.1)).run' x.2)).run' c := fun c => by
          simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
        have htick : ((simulateQ romImpl ((intST (.inr (.inr m))).run cS)).run cK >>= fun q =>
              (simulateQ romImpl ((simulateQ intS (k q.1.1)).run' q.1.2)).run' q.2) =
            ((simulateQ romImpl (liftM (OracleWorld.query (.inr [])) : OracleComp OracleWorld _)).run cK >>=
              fun r => (simulateQ romImpl ((intS (.inr (.inr m))).run cS >>= fun x =>
                (simulateQ intS (k x.1)).run' x.2)).run' r.2) := by
          simp only [intST, intS, StateT.run_mk, simulateQ_bind, StateT.run_bind, bind_assoc, StateT.run'_eq,
            map_bind]
          rfl
        rw [htick, hrest]
        exact (evalDist_presample_computation _ _ cK).symm

/-- The public random oracles' game is the one-hash game against the adversary with its SHAKE256
internalized. -/
theorem internalize_run' {α : Type} (oa : OracleComp (Common.TwoHash.World HashSig.HashOutput
    LeanXmss.ShakeOutput) α) :
    (simulateQ Pub.romImpl oa).run' ∅ = (simulateQ romImpl ((simulateQ intS oa).run' ∅)).run' ∅ := by
  have h := congrArg (fun p ↦ Prod.fst <$> p) (internalize_run oa ∅ ∅)
  simp only [Functor.map_map, QueryCache.addEquiv_empty] at h
  rw [StateT.run'_eq, ← h, StateT.run'_eq, StateT.run'_eq, simulateQ_map, StateT.run_map, Functor.map_map]
  rfl

/-- **SHAKE256 eliminated, the ticks counted**: the real game is won at most as often as the
one-hash game over a uniform table of the labels' answers against `adv1`, plus a guess of the
secret key per expected tick. -/
theorem real_le_game1 (main : LeanXmss.PublicKeyFields → OracleComp (Common.TwoHash.World
    HashSig.HashOutput LeanXmss.ShakeOutput + LeanXmss.SigningOracleSpecFields) LeanXmss.ForgeryFields) :
    Pr{let r ← Common.TwoHash.romExperiment LeanXmss.cut
        LeanXmss.RandomPermutationModel.schemeWithHash main}[r.1 = true] ≤
      tickValue (($ᵗ Table : ProbComp _) >>= fun g ↦
        (simulateQ romImpl (counted Tick (game1 g (adv1 main)))).run' ∅) := by
  set M := (simulateQ (SecretEncoding.idealImpl Pub Label LeanXmss.ShakeOutput)
    (counted (OnW TickW) (labGame main))).run' (∅, ∅) with hM
  have hmono : expectedSimulatedQueryCount (SecretEncoding.idealImpl Pub Label LeanXmss.ShakeOutput)
      ShakeQuery (labGame main) (∅, ∅) ≤
      expectedSimulatedQueryCount (SecretEncoding.idealImpl Pub Label LeanXmss.ShakeOutput)
        (OnW TickW) (labGame main) (∅, ∅) :=
    expectedSimulatedQueryCount_mono _ (fun t ht => by
      rcases t with ((_ | _ | _) | _) <;> simp_all [ShakeQuery, OnW, TickW]) _ _
  have hvalue : Pr{let z ← (simulateQ (SecretEncoding.idealImpl Pub Label LeanXmss.ShakeOutput)
        (labGame main)).run (∅, ∅)}[z.1 = true] +
      ((2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹ * expectedSimulatedQueryCount
        (SecretEncoding.idealImpl Pub Label LeanXmss.ShakeOutput) (OnW TickW) (labGame main) (∅, ∅) =
      tickValue M := by
    have hfst : Prod.fst <$> M = (simulateQ (SecretEncoding.idealImpl Pub Label LeanXmss.ShakeOutput)
        (labGame main)).run' (∅, ∅) := by
      rw [hM]
      conv_rhs => rw [← counted_forget (OnW TickW) (labGame main)]
      simp only [simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map]
    have hwin : Pr{let z ← (simulateQ (SecretEncoding.idealImpl Pub Label LeanXmss.ShakeOutput)
        (labGame main)).run (∅, ∅)}[z.1 = true] = Pr{let x ← M}[x.1 = true] := by
      rw [← prEvent_map (p := fun b => b = true) (mx := M) (f := Prod.fst), hfst, StateT.run'_eq, prEvent_map]
    have hcount : expectedSimulatedQueryCount (SecretEncoding.idealImpl Pub Label LeanXmss.ShakeOutput)
        (OnW TickW) (labGame main) (∅, ∅) = ∑' x, Pr{let y ← M}[y = x] * (x.2 : ℝ≥0∞) := by
      rw [expectedSimulatedQueryCount_eq_counted, hM, StateT.run'_eq, OracleComp.tsum_prEvent_map_mul]
    unfold tickValue
    rw [hwin, hcount, one_div]
  have hlabT : ∀ (g : Table) t, counted TickW (labT g t) =
      (fun x => (x, if OnW TickW t then 1 else 0)) <$> labT g t := by
    intro g t
    rcases t with t | l
    · simp [labT, counted_query, OnW]
    · simp [labT, counted_pure, OnW]
  have hM : M =ᵈ (($ᵗ Table : ProbComp _) >>= fun g ↦
      (simulateQ romImpl (counted Tick (game1 g (adv1 main)))).run' ∅) := by
    refine (ideal_eq_table _).trans (EvalDistEq.bind_right _ fun g => ?_)
    rw [← counted_simulateQ (OnW TickW) TickW (labT g) (hlabT g), internalize_run', ← intST_labGame main g,
      counted_run'_simulateQ TickW Tick intST counted_intST]
    exact (run'_intST _ ∅ ∅).symm
  calc _ ≤ _ := real_le_ideal main
    _ ≤ _ := add_le_add le_rfl (mul_le_mul' le_rfl hmono)
    _ = tickValue M := hvalue
    _ = _ := tickValue_congr hM

end XmssSecurity.Bridge
end

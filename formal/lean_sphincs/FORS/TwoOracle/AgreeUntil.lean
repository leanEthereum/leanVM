module

public import FORS.ScanSigner.Scan

@[expose] public section

/-!
# Two computations that agree until a marked query

`AgreeUntil marked c₁ c₂`: the same value, or the same first query followed by continuations that
agree for every answer, any continuations once the query is marked. It survives binds and
simulation, and on the cost interface with honest reads it bounds the change of the program and of
the answer function off the marked inputs by the chance of a marked raw query
(`probEvent_costRunH_le₂`).
-/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.Agree

section Generic

variable {ι : Type} {spec : OracleSpec.{0, 0} ι}

/-- Two computations that agree until a marked query. -/
inductive AgreeUntil (marked : ι → Prop) : {α : Type} → OracleComp spec α → OracleComp spec α → Prop
  | ret {α : Type} (a : α) : AgreeUntil marked (pure a) (pure a)
  | stop {α : Type} (t : ι) (ht : marked t) (k₁ k₂ : spec.Range t → OracleComp spec α) :
      AgreeUntil marked (liftM (spec.query t) >>= k₁) (liftM (spec.query t) >>= k₂)
  | step {α : Type} (t : ι) (k₁ k₂ : spec.Range t → OracleComp spec α)
      (h : ∀ u, AgreeUntil marked (k₁ u) (k₂ u)) :
      AgreeUntil marked (liftM (spec.query t) >>= k₁) (liftM (spec.query t) >>= k₂)

variable {marked : ι → Prop}

theorem AgreeUntil.refl {α : Type} (c : OracleComp spec α) : AgreeUntil marked c c := by
  induction c using OracleComp.inductionOn with
  | pure a => exact .ret a
  | query_bind t k ih => exact .step t k k ih

theorem AgreeUntil.bind {α β : Type} {c₁ c₂ : OracleComp spec α} {k₁ k₂ : α → OracleComp spec β}
    (h : AgreeUntil marked c₁ c₂) (hk : ∀ a, AgreeUntil marked (k₁ a) (k₂ a)) :
    AgreeUntil marked (c₁ >>= k₁) (c₂ >>= k₂) := by
  induction h with
  | ret a => simpa only [pure_bind] using hk a
  | stop t ht m₁ m₂ =>
      rw [bind_assoc, bind_assoc]
      exact .stop t ht _ _
  | step t m₁ m₂ _ ih =>
      rw [bind_assoc, bind_assoc]
      exact .step t _ _ fun u => ih u

theorem AgreeUntil.map {α β : Type} {c₁ c₂ : OracleComp spec α} (f : α → β)
    (h : AgreeUntil marked c₁ c₂) : AgreeUntil marked (f <$> c₁) (f <$> c₂) := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact h.bind fun a => .ret (f a)

theorem AgreeUntil.mono {marked₂ : ι → Prop} (hm : ∀ t, marked t → marked₂ t) {α : Type}
    {c₁ c₂ : OracleComp spec α} (h : AgreeUntil marked c₁ c₂) : AgreeUntil marked₂ c₁ c₂ := by
  induction h with
  | ret a => exact .ret a
  | stop t ht k₁ k₂ => exact .stop t (hm t ht) k₁ k₂
  | step t k₁ k₂ _ ih => exact .step t k₁ k₂ ih

variable {ι' : Type} {spec' : OracleSpec.{0, 0} ι'} {marked' : ι' → Prop}

/-- Simulation with stateful handlers that start a marked query with the same marked query, and
agree on the others. -/
theorem AgreeUntil.simulateQ_state {σ : Type} (h₁ h₂ : QueryImpl spec (StateT σ (OracleComp spec')))
    (hstop : ∀ t s, marked t → ∃ j, marked' j ∧ ∃ m₁ m₂,
      (h₁ t).run s = liftM (spec'.query j) >>= m₁ ∧ (h₂ t).run s = liftM (spec'.query j) >>= m₂)
    (hstep : ∀ t s, ¬marked t → AgreeUntil marked' ((h₁ t).run s) ((h₂ t).run s))
    {α : Type} {A₁ A₂ : OracleComp spec α} (hA : AgreeUntil marked A₁ A₂) (s : σ) :
    AgreeUntil marked' ((simulateQ h₁ A₁).run s) ((simulateQ h₂ A₂).run s) := by
  induction hA generalizing s with
  | ret a =>
      simp only [simulateQ_pure, StateT.run_pure]
      exact .ret _
  | stop t ht k₁ k₂ =>
      obtain ⟨j, hj, m₁, m₂, e₁, e₂⟩ := hstop t s ht
      rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query, StateT.run_bind,
        StateT.run_bind, e₁, e₂, bind_assoc, bind_assoc]
      exact .stop j hj _ _
  | step t k₁ k₂ _ ih =>
      rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query, StateT.run_bind,
        StateT.run_bind]
      by_cases ht : marked t
      · obtain ⟨j, hj, m₁, m₂, e₁, e₂⟩ := hstop t s ht
        rw [e₁, e₂, bind_assoc, bind_assoc]
        exact .stop j hj _ _
      · exact (hstep t s ht).bind fun p => ih p.1 p.2

open WriterT.AppendWP

variable {ω : Type} [EmptyCollection ω] [Append ω] [Std.Associative (α := ω) (· ++ ·)]
  [Std.LawfulIdentity (α := ω) (· ++ ·) ∅]

theorem writer_run_bind {α β : Type}
    (x : WriterT ω (OracleComp spec') α) (f : α → WriterT ω (OracleComp spec') β) :
    (x >>= f).run = x.run >>= fun p => (fun q => (q.1, p.2 ++ q.2)) <$> (f p.1).run := rfl

theorem writer_run_pure {α : Type} (a : α) :
    (pure a : WriterT ω (OracleComp spec') α).run = pure (a, ∅) := rfl

/-- Simulation with writer handlers, as `simulateQ_state`. -/
theorem AgreeUntil.simulateQ_writer (h₁ h₂ : QueryImpl spec (WriterT ω (OracleComp spec')))
    (hstop : ∀ t, marked t → ∃ j, marked' j ∧ ∃ m₁ m₂,
      (h₁ t).run = liftM (spec'.query j) >>= m₁ ∧ (h₂ t).run = liftM (spec'.query j) >>= m₂)
    (hstep : ∀ t, ¬marked t → AgreeUntil marked' (h₁ t).run (h₂ t).run)
    {α : Type} {A₁ A₂ : OracleComp spec α} (hA : AgreeUntil marked A₁ A₂) :
    AgreeUntil marked' (simulateQ h₁ A₁).run (simulateQ h₂ A₂).run := by
  induction hA with
  | ret a =>
      rw [simulateQ_pure, simulateQ_pure, writer_run_pure]
      exact .ret _
  | stop t ht k₁ k₂ =>
      obtain ⟨j, hj, m₁, m₂, e₁, e₂⟩ := hstop t ht
      rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query, writer_run_bind,
        writer_run_bind, e₁, e₂, bind_assoc, bind_assoc]
      exact .stop j hj _ _
  | step t k₁ k₂ _ ih =>
      rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query, writer_run_bind,
        writer_run_bind]
      by_cases ht : marked t
      · obtain ⟨j, hj, m₁, m₂, e₁, e₂⟩ := hstop t ht
        rw [e₁, e₂, bind_assoc, bind_assoc]
        exact .stop j hj _ _
      · exact (hstep t ht).bind fun p => (ih p.1).map _

end Generic

open HiddenCost GraphView Stop

variable [Params]

/-- A marked raw hash query of the cost interface with honest reads. -/
def CostMarkedH (marked : HashInput → Prop) (input : CostSpecH.Domain) : Prop :=
  ∃ bytes, input = .inl (.inr (.inl bytes)) ∧ marked bytes

theorem AgreeUntil.capH {marked : HashInput → Prop} {α : Type} {P₁ P₂ : OracleComp CostSpecH α}
    (h : AgreeUntil (CostMarkedH marked) P₁ P₂) (budget : Nat) :
    AgreeUntil (CostMarkedH marked) (cap P₁ budget) (cap P₂ budget) := by
  induction h generalizing budget with
  | ret a => exact .ret _
  | stop t ht k₁ k₂ =>
      rw [capH_query_bind, capH_query_bind]
      split
      · exact .stop t ht _ _
      · exact .ret _
  | step t k₁ k₂ _ ih =>
      rw [capH_query_bind, capH_query_bind]
      split
      · exact .step t _ _ fun u => ih u _
      · exact .ret _

/-- A cost run that starts with a marked raw query hits a marked input. -/
theorem prEvent_hits_start {β : Type} (f : HashInput → HashOutput) (table : HiddenGraph.Table)
    (marked : HashInput → Prop) (bytes : HashInput) (k : HashOutput → OracleComp CostSpecH β)
    (hbytes : marked bytes) :
    Pr{let result ← costRunH f table (liftM (CostSpecH.query (.inl (.inr (.inl bytes)))) >>= k)}[
      Hits marked result.2] = 1 := by
  refine OracleComp.prEvent_eq_one_of_forall_mem_support _ _ fun result hresult => ?_
  rw [costRunH_query_bind, mem_support_bind_iff] at hresult
  obtain ⟨answer, _, hmap⟩ := hresult
  rw [support_map] at hmap
  obtain ⟨tail, _, rfl⟩ := hmap
  exact ⟨bytes, by simp [recorded], hbytes⟩

/-- **Identical until a marked input, two programs.** Changing the answer function on the marked
inputs, and the program after a marked raw query, costs at most the chance that the second run
records a marked raw query, when no honest read of the first program is marked. -/
theorem probEvent_costRunH_le₂ {α : Type} (f f₀ : HashInput → HashOutput) (table : HiddenGraph.Table)
    (marked : HashInput → Prop) (hagree : ∀ input, ¬marked input → f input = f₀ input)
    {P₁ P₂ : OracleComp CostSpecH α} (hP : AgreeUntil (CostMarkedH marked) P₁ P₂)
    (hhonest : HonestUnmarked marked P₁) (event : α × List (Entry HashInput) → Prop) :
    Pr{let x ← costRunH f table P₁}[event x] ≤
      Pr{let x ← costRunH f₀ table P₂}[event x] +
        Pr{let result ← costRunH f₀ table P₂}[Hits marked result.2] := by
  induction hP generalizing event with
  | ret a => simp [costRunH_pure]
  | stop t ht k₁ k₂ =>
      obtain ⟨bytes, rfl, hbytes⟩ := ht
      rw [prEvent_hits_start f₀ table marked bytes k₂ hbytes]
      exact (prEvent_le_one _).trans le_add_self
  | step t k₁ k₂ _ ih =>
      obtain ⟨hhere, hrest⟩ := (honestUnmarked_query_bind marked t k₁).1 hhonest
      by_cases ht : CostMarkedH marked t
      · obtain ⟨bytes, rfl, hbytes⟩ := ht
        rw [prEvent_hits_start f₀ table marked bytes k₂ hbytes]
        exact (prEvent_le_one _).trans le_add_self
      · have hsame : fixedCostPH f table t = fixedCostPH f₀ table t := by
          rcases t with (draw | (bytes | coordinate)) | (amount | honest)
          · rfl
          · simp only [fixedCostPH]
            rw [hagree bytes (fun h => ht ⟨bytes, rfl, h⟩)]
          · rfl
          · rfl
          · simp only [fixedCostPH]
            rw [hagree honest (hhere honest rfl)]
        have hnot : ∀ bytes, t = .inl (.inr (.inl bytes)) → ¬marked bytes :=
          fun bytes heq h => ht ⟨bytes, heq, h⟩
        rw [costRunH_query_bind, costRunH_query_bind, hsame]
        simp only [OracleComp.prEvent_bind_eq_tsum, prEvent_map]
        rw [← tsum_add]
        refine tsum_le_tsum (fun answer => ?_)
        rw [← mul_add]
        refine mul_le_mul' le_rfl ?_
        have h := ih answer (hrest answer) (event ∘ fun result : α × List (Entry HashInput) =>
          (result.1, recorded (D := HashInput) (R := HashOutput) (ι := HiddenGraph.Coordinate) t ++
            result.2))
        simp only [hits_append_recorded marked t _ hnot]
        simpa only [Function.comp_def] using h

end FORS.Security.Agree

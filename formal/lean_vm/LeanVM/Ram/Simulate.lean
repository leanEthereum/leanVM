module

public import LeanVM.Ram.SimPrim
public import LeanVM.Ram.SimData
public import LeanVM.Ram.SimCall
public import LeanVM.Ram.Bridge

/-!
# The simulation

**`simulate_all`**: where `P`'s compilation covers it (`RamSupported P`) and its addresses stay
below `Hmax`, of at most `a` limbs, every run of the compiler's machine on `P` is simulated by
`compile P`: a term's (`SimTerm`), a list's (`SimList`), a body's (`SimBody`), each at most
`priceFactor a = 20a + 16` times its price on the compiler's machine (`Ram/Sim.lean`). The proof is
the mutual induction on the fuel (`evaluateTerm.mutual_induct`), each construct's step its lemma
(`Ram/SimPrim.lean`, `Ram/SimData.lean`, `Ram/SimCall.lean`).

With the prelude and the epilogue (`Ram/Bridge.lean`): **`outputWithin_compile`**, the compiled
program outputs what function `0` returns, within `ramPrice`; `outputWithin_compile_eq`, any
output it gives is that one.
-/

namespace LeanVM.Ram

open LeanVM.Cost (MachineValue MachineProgram Term PrimitiveOperation encodeValue limbs_mono)
open LeanVM.Machine (Instruction Program State Op limbs)

@[expose] public section

/-- A list's run has a value per term. -/
theorem evaluateTerms_length {P : MachineProgram} {n : ℕ} {env : List MachineValue} :
    ∀ {ts : List Term} {vs : List MachineValue} {c : ℕ},
      Cost.evaluateTerms P n env ts = some (vs, c) → vs.length = ts.length
  | [], _, _, h => by
    simp only [Cost.evaluateTerms, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | _ :: _, _, _, h => by
    simp only [Cost.evaluateTerms, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
      Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, _, _, _, hl, rfl, rfl⟩ := h
    simp [evaluateTerms_length hl]

/-- **Every run of `P` is simulated by `compile P`**: a term's, a list's, a body's. -/
theorem simulate_all {P : MachineProgram} {a Hmax : ℕ} (hP : RamSupported P = true)
    (ha : limbs Hmax ≤ a) :
    (∀ env t v c, Cost.Runs P env t v c → SimTerm P a Hmax env t v c) ∧
    (∀ env ts vs c, Cost.RunsList P env ts vs c → SimList P a Hmax env ts vs c) ∧
    (∀ f vs v c, Cost.RunsBody P f vs v c → SimBody P a Hmax f vs v c) := by
  have h := Cost.evaluateTerm.mutual_induct P
    (fun n env t ↦ ∀ v c, Cost.evaluateTerm P n env t = some (v, c) →
      SimTerm P a Hmax env t v c)
    (fun n f vs ↦ ∀ v c, Cost.evaluateFunctionBody P n f vs = some (v, c) →
      SimBody P a Hmax f vs v c)
    (fun n env ts ↦ ∀ vs c, Cost.evaluateTerms P n env ts = some (vs, c) →
      SimList P a Hmax env ts vs c)
    -- position
    (fun _ _ _ v c h ↦ by
      simp only [Cost.evaluateTerm, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨_, hi, rfl, rfl⟩ := h
      exact sim_position hP ha hi)
    -- literal
    (fun _ _ _ v c h ↦ by
      simp only [Cost.evaluateTerm, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact sim_literal hP ha _)
    -- primitive
    (fun _ _ _ _ ih v c h ↦ by
      simp only [Cost.evaluateTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, hl, _, _, ho, rfl, rfl⟩ := h
      exact sim_primitive hP ha (ih _ _ hl) ho)
    -- constructor
    (fun _ _ _ _ ih v c h ↦ by
      simp only [Cost.evaluateTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, hl, rfl, rfl⟩ := h
      exact sim_constructor hP ha (evaluateTerms_length hl) (ih _ _ hl))
    -- field
    (fun _ _ _ _ ih v c h ↦ by
      simp only [Cost.evaluateTerm, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Prod.exists] at h
      obtain ⟨w, _, hw, h⟩ := h
      cases w with
      | constructor k fs =>
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨_, hx, rfl, rfl⟩ := h
        exact sim_field hP ha (ih _ _ hw) hx
      | _ => simp at h)
    -- case
    (fun _ _ _ _ ars ih iha v c h ↦ by
      rw [Cost.evaluateTerm_case] at h
      obtain ⟨⟨w, _⟩, hw, h⟩ := Option.bind_eq_some_iff.1 h
      cases w with
      | constructor k fs =>
        simp only at h
        obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
        by_cases har : ars[k]? = some fs.length
        · rw [ite_eq_left_of_eq_true _ _ (eq_true har)] at h
          obtain ⟨⟨_, _⟩, hr, h⟩ := Option.map_eq_some_iff.1 h
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact sim_case hP ha (ih _ _ hw) hb har (iha k fs b hb _ _ hr)
        · rw [ite_eq_right_of_eq_false _ _ (eq_false har)] at h
          exact absurd h (by simp)
      | _ => simp at h)
    -- letIn
    (fun _ _ _ _ ih ihb v c h ↦ by
      simp only [Cost.evaluateTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, hw, _, _, hb, rfl, rfl⟩ := h
      exact sim_letIn hP ha (ih _ _ hw) (ihb _ _ _ hb))
    -- call
    (fun _ _ _ _ ih ihb v c h ↦ by
      simp only [Cost.evaluateTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, hl, _, _, hb, rfl, rfl⟩ := h
      exact sim_call hP ha (ih _ _ hl) (ihb _ _ _ hb))
    -- closure
    (fun _ _ _ _ ih v c h ↦ by
      simp only [Cost.evaluateTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, hl, rfl, rfl⟩ := h
      exact sim_closure hP ha (ih _ _ hl))
    -- applyClosure
    (fun _ _ _ _ ih ihl ihb v c h ↦ by
      simp only [Cost.evaluateTerm, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Prod.exists] at h
      obtain ⟨g, _, hg, vs, _, hl, h⟩ := h
      cases g with
      | closure f us =>
        simp only [Option.bind_eq_some_iff, Prod.exists, Option.pure_def, Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨_, _, hb, rfl, rfl⟩ := h
        exact sim_applyClosure hP ha (ih _ _ hg) (ihl _ _ hl) (ihb vs f us _ _ hb)
      | _ => simp at h)
    -- body: no fuel
    (fun _ _ _ _ h ↦ by simp [Cost.evaluateFunctionBody] at h)
    -- body
    (fun _ _ _ _ hb ih v c h ↦ by
      simp only [Cost.evaluateFunctionBody, hb] at h
      exact sim_body hP ha hb (ih _ _ h))
    -- body: no function
    (fun _ _ _ hb v c h ↦ by simp [Cost.evaluateFunctionBody, hb] at h)
    -- no terms
    (fun _ _ vs c h ↦ by
      simp only [Cost.evaluateTerms, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact sim_nil hP ha)
    -- a term, then the rest
    (fun _ _ _ _ ih ihl vs c h ↦ by
      simp only [Cost.evaluateTerms, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, hv, _, _, hl, rfl, rfl⟩ := h
      exact sim_cons hP ha (ih _ _ hv) (ihl _ _ hl))
  exact ⟨fun env t v c ⟨n, hr⟩ ↦ h.1 n env t v c hr,
    fun env ts vs c ⟨n, hr⟩ ↦ h.2.2 n env ts vs c hr,
    fun f vs v c ⟨n, hr⟩ ↦ h.2.1 n f vs v c hr⟩

/-! ## The bridge -/

theorem compile_runs {P : MachineProgram} (hP : RamSupported P = true) {l out : List ℕ} {c a : ℕ}
    (h : Cost.RunsBody P 0 [encodeValue l.toArray] (encodeValue out) c)
    (ha : limbs (heapBound P l.length c) ≤ a) :
    ∃ s', Steps (compile P) (initState l) s' ∧ (compile P)[s'.pc]? = none ∧ s'.output = out ∧
      s'.cost ≤ ramPrice P a l.length out.length c := by
  have hW : 2 * 1 ≤ ((layoutOf P).maxFrame + 2) * (c + 1) :=
    Nat.mul_le_mul (Nat.le_add_left 2 _) (Nat.le_add_left 1 c)
  obtain ⟨s₁, w₁, pc₁, hHP₁, h₁, hf₁, -⟩ := prelude_spec (P := P) (l := l)
    (Hmax := heapBound P l.length c) (by simp only [heapBound]; omega) ha
  obtain ⟨s₂, D₂, st₂, pc₂, -, h₂, -, -, hv₂, -, -, cost₂, -, out₂⟩ :=
    (simulate_all hP ha).2.2 0 _ _ c h pc₁ h₁ hf₁
      (by rw [hHP₁]; simp only [heapBound]; omega)
  obtain ⟨s₃, st₃, pc₃, out₃, cost₃⟩ := epilogue_spec ha pc₂ h₂ hv₂
  refine ⟨s₃, w₁.steps.trans (st₂.trans st₃), ?_, ?_, ?_⟩
  · rw [pc₃, ← compile_length]; exact List.getElem?_eq_none (Nat.le_refl _)
  · rw [out₃, out₂, w₁.output_eq]; rfl
  · have := w₁.cost_le
    simp only [ramPrice, preludePrice, priceFactor, reserve, bodyOverhead, initState,
      Nat.mul_succ] at cost₂ this ⊢
    omega

/-- **The bridge**: the compiled program outputs what function `0` returns, within `ramPrice`. -/
theorem outputWithin_compile {P : MachineProgram} (hP : RamSupported P = true) {l out : List ℕ}
    {c a S B : ℕ} (h : Cost.RunsBody P 0 [encodeValue l.toArray] (encodeValue out) c)
    (hS : (compile P).size ≤ S) (ha : limbs (heapBound P l.length c) ≤ a)
    (hB : ramPrice P a l.length out.length c ≤ B) :
    Machine.outputWithin (compile P) S B l = some out := by
  obtain ⟨s', hs, hend, hout, hcost⟩ := compile_runs hP h ha
  have hr : Machine.run (compile P) (B + 1) (initState l) = some s' :=
    run_of_steps hs hend (by simp only [initState]; omega)
  unfold Machine.outputWithin
  rw [ite_eq_left hS]
  change (Machine.run (compile P) (B + 1) (initState l)).bind _ = _
  rw [hr]
  simp only [Option.bind_some]
  rw [ite_eq_left (by omega), hout]

/-- Any output is the run's. -/
theorem outputWithin_compile_eq {P : MachineProgram} (hP : RamSupported P = true)
    {l out : List ℕ} {c S B : ℕ} {w : List ℕ}
    (h : Cost.RunsBody P 0 [encodeValue l.toArray] (encodeValue out) c)
    (hw : Machine.outputWithin (compile P) S B l = some w) : w = out := by
  obtain ⟨s', hs, hend, hout, -⟩ := compile_runs hP h (Nat.le_refl _)
  unfold Machine.outputWithin at hw
  split_ifs at hw
  change (Machine.run (compile P) (B + 1) (initState l)).bind _ = _ at hw
  obtain ⟨s'', hr, hw⟩ := Option.bind_eq_some_iff.1 hw
  rw [run_eq_of_steps hs hend hr] at hw
  split_ifs at hw
  cases hw
  exact hout

end

end LeanVM.Ram

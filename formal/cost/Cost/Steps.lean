module

public import LeanVM.Ram.Defs

/-!
# Runs of the RAM inside a program

`Steps` composes (`Steps.trans`), never lowers the price (`Steps.cost_mono`), and a run that ends
outside the program is `CostMachine.run`'s (`run_of_steps`, `run_eq_of_steps`).

The simulation chains code pieces through `StepsWithin Q s s' c`: steps from `s` to `s'` at price
at most `c`, input and output unchanged, composed by `StepsWithin.trans` (prices add). Every
instruction and every snippet of `Ram/Defs.lean` has a lemma of one shape:

```
(hc : CodeAt Q pc code) (hpc : s.pc = pc) (distinct registers) (pool cells) (address limbs) :
  ∃ s', StepsWithin Q s s' price ∧ s'.pc = pc' ∧ s'.m = Function.update … s.m …
```

so that a node's code, split by `codeAt_append`, is run piece by piece: each piece's `s'.pc`
equation is the next piece's `hpc`. `input` and `output` change the input or the output, so their
lemmas state `Steps` and the price exactly instead.
-/

namespace LeanVM.Ram

open LeanVM.Ram.Lang (MachineValue MachineProgram Term PrimitiveOperation limbs_mono one_le_limbs)
open LeanVM.CostMachine (Instruction Program State Op limbs)

@[expose] public section

/-! ## Steps -/

theorem Steps.trans {Q : Program} {s₁ s₂ s₃ : State} (h₁ : Steps Q s₁ s₂) (h₂ : Steps Q s₂ s₃) :
    Steps Q s₁ s₃ := by
  induction h₁ with
  | refl => exact h₂
  | step hi _ ih => exact .step hi (ih h₂)

/-- One instruction. -/
theorem Steps.single {Q : Program} {s : State} {i : Instruction} (h : Q[s.pc]? = some i) :
    Steps Q s (i.step s) :=
  .step h (.refl _)

/-- Every operation costs at least `1`. -/
theorem one_le_price (o : Op) (x y : ℕ) : 1 ≤ o.price x y := by
  cases o <;> simp only [Op.price] <;>
    first
    | exact Nat.le_min.2 ⟨one_le_limbs _, one_le_limbs _⟩
    | exact Nat.le_trans (one_le_limbs _) (Nat.le_max_left _ _)

/-- Every step costs at least `1`. -/
theorem step_cost (s : State) (i : Instruction) : s.cost + 1 ≤ (i.step s).cost := by
  cases i with
  | const => exact Nat.le_refl _
  | op o d x y => exact Nat.add_le_add_left (one_le_price o _ _) _
  | load => exact Nat.add_le_add_left (one_le_limbs _) _
  | store => exact Nat.add_le_add_left (one_le_limbs _) _
  | jumpIf => exact Nat.le_refl _
  | input => exact Nat.le_refl _
  | output => exact Nat.le_refl _

theorem Steps.cost_mono {Q : Program} {s s' : State} (h : Steps Q s s') : s.cost ≤ s'.cost := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ _ ih => exact Nat.le_trans (Nat.le_trans (Nat.le_succ _) (step_cost _ _)) ih

theorem run_of_steps {Q : Program} {s s' : State} {fuel : ℕ} (h : Steps Q s s')
    (hend : Q[s'.pc]? = none) (hf : s'.cost - s.cost < fuel) :
    CostMachine.run Q fuel s = some s' := by
  induction h generalizing fuel with
  | refl s =>
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
    simp only [CostMachine.run, hend]
  | @step s₀ s₁ i hi hs ih =>
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
    have h₁ := step_cost s₀ i
    have h₂ := hs.cost_mono
    simp only [CostMachine.run, hi]
    exact ih hend (by omega)

theorem run_eq_of_steps {Q : Program} {s s' s'' : State} {fuel : ℕ} (h : Steps Q s s')
    (hend : Q[s'.pc]? = none) (hr : CostMachine.run Q fuel s = some s'') : s'' = s' := by
  induction h generalizing fuel with
  | refl s =>
    cases fuel with
    | zero => simp only [CostMachine.run, reduceCtorEq] at hr
    | succ n => simp only [CostMachine.run, hend, Option.some.injEq] at hr; exact hr.symm
  | step hi _ ih =>
    cases fuel with
    | zero => simp only [CostMachine.run, reduceCtorEq] at hr
    | succ n => simp only [CostMachine.run, hi] at hr; exact ih hend hr

/-! ## Runs at a price -/

/-- Steps inside `Q` from `s` to `s'` at price at most `c`, the input and the output unchanged. -/
structure StepsWithin (Q : Program) (s s' : State) (c : ℕ) : Prop where
  steps : Steps Q s s'
  cost_le : s'.cost ≤ s.cost + c
  input_eq : s'.input = s.input
  output_eq : s'.output = s.output

theorem StepsWithin.refl (Q : Program) (s : State) : StepsWithin Q s s 0 :=
  ⟨.refl s, Nat.le_refl _, rfl, rfl⟩

theorem StepsWithin.trans {Q : Program} {s₁ s₂ s₃ : State} {c₁ c₂ : ℕ}
    (h₁ : StepsWithin Q s₁ s₂ c₁) (h₂ : StepsWithin Q s₂ s₃ c₂) : StepsWithin Q s₁ s₃ (c₁ + c₂) :=
  ⟨h₁.steps.trans h₂.steps, by have := h₁.cost_le; have := h₂.cost_le; omega,
    h₂.input_eq.trans h₁.input_eq, h₂.output_eq.trans h₁.output_eq⟩

theorem StepsWithin.mono {Q : Program} {s s' : State} {c c' : ℕ} (h : StepsWithin Q s s' c)
    (hc : c ≤ c') : StepsWithin Q s s' c' :=
  ⟨h.steps, Nat.le_trans h.cost_le (Nat.add_le_add_left hc _), h.input_eq, h.output_eq⟩

/-! ## Code at an address -/

theorem codeAt_nil {Q : Program} {pc : ℕ} : CodeAt Q pc [] := fun _ h ↦ absurd h (Nat.not_lt_zero _)

theorem codeAt_iff {Q : Program} {pc : ℕ} {code : List Instruction} :
    CodeAt Q pc code ↔ ∀ i x, code[i]? = some x → Q[pc + i]? = some x := by
  refine ⟨fun h i x hx ↦ ?_, fun h i hi ↦ h i _ (List.getElem?_eq_getElem hi)⟩
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  exact h i hi

theorem codeAt_append {Q : Program} {pc : ℕ} {c₁ c₂ : List Instruction} :
    CodeAt Q pc (c₁ ++ c₂) ↔ CodeAt Q pc c₁ ∧ CodeAt Q (pc + c₁.length) c₂ := by
  simp only [codeAt_iff]
  constructor
  · intro h
    refine ⟨fun i x hx ↦ h i x ?_, fun i x hx ↦ ?_⟩
    · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hx).1]; exact hx
    · have := h (c₁.length + i) x
        (by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact hx)
      rwa [← Nat.add_assoc] at this
  · rintro ⟨h₁, h₂⟩ i x hx
    by_cases hi : i < c₁.length
    · rw [List.getElem?_append_left hi] at hx; exact h₁ i x hx
    · rw [List.getElem?_append_right (by omega)] at hx
      have := h₂ _ x hx
      rwa [Nat.add_assoc, Nat.add_sub_cancel' (by omega)] at this

theorem CodeAt.left {Q : Program} {pc : ℕ} {c₁ c₂ : List Instruction} (h : CodeAt Q pc (c₁ ++ c₂)) :
    CodeAt Q pc c₁ :=
  (codeAt_append.1 h).1

theorem CodeAt.right {Q : Program} {pc : ℕ} {c₁ c₂ : List Instruction}
    (h : CodeAt Q pc (c₁ ++ c₂)) : CodeAt Q (pc + c₁.length) c₂ :=
  (codeAt_append.1 h).2

theorem codeAt_cons {Q : Program} {pc : ℕ} {i : Instruction} {c : List Instruction} :
    CodeAt Q pc (i :: c) ↔ Q[pc]? = some i ∧ CodeAt Q (pc + 1) c := by
  rw [← List.singleton_append, codeAt_append]
  refine and_congr ⟨fun h ↦ h 0 (Nat.zero_lt_one), fun h j hj ↦ ?_⟩ Iff.rfl
  obtain rfl : j = 0 := by simp only [List.length_singleton] at hj; omega
  exact h

theorem codeAt_singleton {Q : Program} {pc : ℕ} {i : Instruction} :
    CodeAt Q pc [i] ↔ Q[pc]? = some i := by
  rw [codeAt_cons]; exact and_iff_left codeAt_nil

theorem CodeAt.head {Q : Program} {pc : ℕ} {i : Instruction} {c : List Instruction}
    (h : CodeAt Q pc (i :: c)) : CodeAt Q pc [i] :=
  codeAt_singleton.2 (codeAt_cons.1 h).1

theorem CodeAt.tail {Q : Program} {pc : ℕ} {i : Instruction} {c : List Instruction}
    (h : CodeAt Q pc (i :: c)) : CodeAt Q (pc + 1) c :=
  (codeAt_cons.1 h).2

/-- A word-sized number is one limb. -/
theorem limbs_eq_one {n : ℕ} (h : n < 2 ^ 64) : limbs n = 1 := LeanVM.Ram.Lang.limbs_of_lt h

/-! ## One instruction -/

section Instructions

variable {Q : Program} {s : State} {pc : ℕ}

theorem steps_of_codeAt {i : Instruction} (hc : CodeAt Q pc [i]) (hpc : s.pc = pc) :
    Steps Q s (i.step s) :=
  .single (by rw [hpc]; exact codeAt_singleton.1 hc)

theorem const_spec {d n : ℕ} (hc : CodeAt Q pc [.const d n]) (hpc : s.pc = pc) :
    ∃ s', StepsWithin Q s s' 1 ∧ s'.pc = pc + 1 ∧ s'.m = Function.update s.m d n :=
  ⟨_, ⟨steps_of_codeAt hc hpc, Nat.le_refl _, rfl, rfl⟩, congrArg (· + 1) hpc, rfl⟩

theorem op_spec {o : Op} {d x y : ℕ} (hc : CodeAt Q pc [.op o d x y]) (hpc : s.pc = pc) :
    ∃ s', StepsWithin Q s s' (o.price (s.m x) (s.m y)) ∧ s'.pc = pc + 1 ∧
      s'.m = Function.update s.m d (o.eval (s.m x) (s.m y)) :=
  ⟨_, ⟨steps_of_codeAt hc hpc, Nat.le_refl _, rfl, rfl⟩, congrArg (· + 1) hpc, rfl⟩

theorem load_spec {d x : ℕ} (hc : CodeAt Q pc [.load d x]) (hpc : s.pc = pc) :
    ∃ s', StepsWithin Q s s' (limbs (s.m x)) ∧ s'.pc = pc + 1 ∧
      s'.m = Function.update s.m d (s.m (s.m x)) :=
  ⟨_, ⟨steps_of_codeAt hc hpc, Nat.le_refl _, rfl, rfl⟩, congrArg (· + 1) hpc, rfl⟩

theorem store_spec {x v : ℕ} (hc : CodeAt Q pc [.store x v]) (hpc : s.pc = pc) :
    ∃ s', StepsWithin Q s s' (limbs (s.m x)) ∧ s'.pc = pc + 1 ∧
      s'.m = Function.update s.m (s.m x) (s.m v) :=
  ⟨_, ⟨steps_of_codeAt hc hpc, Nat.le_refl _, rfl, rfl⟩, congrArg (· + 1) hpc, rfl⟩

theorem jumpIf_spec {c x : ℕ} (hc : CodeAt Q pc [.jumpIf c x]) (hpc : s.pc = pc) :
    ∃ s', StepsWithin Q s s' 1 ∧ s'.pc = (if s.m c ≠ 0 then s.m x else pc + 1) ∧ s'.m = s.m :=
  ⟨_, ⟨steps_of_codeAt hc hpc, Nat.le_refl _, rfl, rfl⟩, by simp only [Instruction.step, hpc], rfl⟩

/-- `input`: the next input number (`0` once exhausted), the input advanced. -/
theorem input_spec {d : ℕ} (hc : CodeAt Q pc [.input d]) (hpc : s.pc = pc) :
    ∃ s', Steps Q s s' ∧ s'.pc = pc + 1 ∧ s'.m = Function.update s.m d (s.input.headD 0) ∧
      s'.cost = s.cost + 1 ∧ s'.input = s.input.tail ∧ s'.output = s.output :=
  ⟨_, steps_of_codeAt hc hpc, congrArg (· + 1) hpc, rfl, rfl, rfl, rfl⟩

/-- `output`: `m[v]` appended to the output. -/
theorem output_spec {v : ℕ} (hc : CodeAt Q pc [.output v]) (hpc : s.pc = pc) :
    ∃ s', Steps Q s s' ∧ s'.pc = pc + 1 ∧ s'.m = s.m ∧ s'.cost = s.cost + 1 ∧
      s'.input = s.input ∧ s'.output = s.output ++ [s.m v] :=
  ⟨_, steps_of_codeAt hc hpc, congrArg (· + 1) hpc, rfl, rfl, rfl, rfl⟩

end Instructions

/-! ## Snippets

Hypotheses in this order: the code, the `pc`, the registers that must differ, the pool cells
read, the limbs of the addresses. -/

@[simp] theorem addrI_length (L : Layout) (X j : ℕ) : (addrI L X j).length = 1 := rfl
@[simp] theorem fetchI_slot_length (L : Layout) (R o : ℕ) : (fetchI L R (.slot o)).length = 2 :=
  rfl
@[simp] theorem fetchI_imm_length (L : Layout) (R n : ℕ) : (fetchI L R (.imm n)).length = 1 := rfl
@[simp] theorem putI_length (L : Layout) (dest : Dest) (R : ℕ) : (putI L dest R).length = 2 := by
  cases dest <;> rfl
@[simp] theorem fwdI_length (L : Layout) (X j R : ℕ) : (fwdI L X j R).length = 2 := rfl
@[simp] theorem jmpI_length (ℓ : ℕ) : (jmpI ℓ).length = 2 := rfl
@[simp] theorem jnzI_length (C ℓ : ℕ) : (jnzI C ℓ).length = 2 := rfl
@[simp] theorem copyI_length (Dst Src : ℕ) : (copyI Dst Src).length = 2 := rfl

section Snippets

variable {Q : Program} {s : State} {pc : ℕ} {L : Layout} {a : ℕ}

/-- `addrI`: `rT := m[X] + j`. -/
theorem addrI_spec {X j : ℕ} (hc : CodeAt Q pc (addrI L X j)) (hpc : s.pc = pc)
    (hj : s.m (L.poolBase + j) = j) (ha : limbs (s.m X + j) ≤ a) :
    ∃ s', StepsWithin Q s s' a ∧ s'.pc = pc + 1 ∧ s'.m = Function.update s.m rT (s.m X + j) := by
  obtain ⟨s', h, hpc', hm⟩ := op_spec hc hpc
  refine ⟨s', h.mono ?_, hpc', by rw [hm, hj]; rfl⟩
  rw [hj]
  exact Nat.max_le.2 ⟨ha, Nat.max_le.2 ⟨Nat.le_trans (limbs_mono (Nat.le_add_right _ _)) ha,
    Nat.le_trans (limbs_mono (Nat.le_add_left _ _)) ha⟩⟩

/-- `fetchI` of a slot: `R := m[m[rFP] + o]`, through `rT`. -/
theorem fetchI_slot_spec {R o : ℕ} (hc : CodeAt Q pc (fetchI L R (.slot o))) (hpc : s.pc = pc)
    (hT : s.m rFP + o ≠ rT) (hj : s.m (L.poolBase + o) = o) (ha : limbs (s.m rFP + o) ≤ a) :
    ∃ s', StepsWithin Q s s' (2 * a) ∧ s'.pc = pc + 2 ∧
      s'.m = Function.update (Function.update s.m rT (s.m rFP + o)) R (s.m (s.m rFP + o)) := by
  obtain ⟨s₁, h₁, hpc₁, hm₁⟩ := addrI_spec hc.left hpc hj ha
  obtain ⟨s₂, h₂, hpc₂, hm₂⟩ := load_spec hc.right (by rw [hpc₁]; rfl)
  rw [hm₁, Function.update_self] at h₂ hm₂
  rw [Function.update_of_ne hT] at hm₂
  exact ⟨s₂, (h₁.trans h₂).mono (by omega), by rw [hpc₂]; rfl, hm₂⟩

/-- `fetchI` of a constant: `R := n`. -/
theorem fetchI_imm_spec {R n : ℕ} (hc : CodeAt Q pc (fetchI L R (.imm n))) (hpc : s.pc = pc) :
    ∃ s', StepsWithin Q s s' 1 ∧ s'.pc = pc + 1 ∧ s'.m = Function.update s.m R n :=
  const_spec hc hpc

/-- `fetchI`: the operand's word in `R`, `rT` the only other cell written. -/
theorem fetchI_spec {Q : Program} {s : State} {L : Layout} {R a : ℕ} {o : Operand}
    (hc : CodeAt Q s.pc (fetchI L R o)) (hT : ∀ off, o = .slot off → s.m rFP + off ≠ rT)
    (ha1 : 1 ≤ a) (hpool : ∀ off, o = .slot off → s.m (L.poolBase + off) = off)
    (ha : ∀ off, o = .slot off → limbs (s.m rFP + off) ≤ a) :
    ∃ s', Steps Q s s' ∧ s'.pc = s.pc + (fetchI L R o).length ∧
      (∀ x, x ≠ rT → x ≠ R → s'.m x = s.m x) ∧ s'.m R = o.read s.m (s.m rFP) ∧
      s'.cost ≤ s.cost + 2 * a ∧ s'.input = s.input ∧ s'.output = s.output := by
  cases o with
  | slot off =>
    obtain ⟨s', h, hpc', hm⟩ := fetchI_slot_spec hc rfl (hT off rfl) (hpool off rfl) (ha off rfl)
    refine ⟨s', h.steps, hpc', fun x h₁ h₂ ↦ ?_, ?_, h.cost_le, h.input_eq, h.output_eq⟩
    · rw [hm, Function.update_of_ne h₂, Function.update_of_ne h₁]
    · rw [hm, Function.update_self]; rfl
  | imm n =>
    obtain ⟨s', h, hpc', hm⟩ := fetchI_imm_spec hc rfl
    refine ⟨s', h.steps, hpc', fun x _ h₂ ↦ ?_, ?_, Nat.le_trans h.cost_le (by omega), h.input_eq,
      h.output_eq⟩
    · rw [hm, Function.update_of_ne h₂]
    · rw [hm, Function.update_self]; rfl

/-- `putI` into a slot: `m[m[rFP] + o] := m[R]`, through `rT`. -/
theorem putI_slot_spec {R o : ℕ} (hc : CodeAt Q pc (putI L (.slot o) R)) (hpc : s.pc = pc)
    (hR : R ≠ rT) (hj : s.m (L.poolBase + o) = o) (ha : limbs (s.m rFP + o) ≤ a) :
    ∃ s', StepsWithin Q s s' (2 * a) ∧ s'.pc = pc + 2 ∧
      s'.m = Function.update (Function.update s.m rT (s.m rFP + o)) (s.m rFP + o) (s.m R) := by
  obtain ⟨s₁, h₁, hpc₁, hm₁⟩ := addrI_spec hc.left hpc hj ha
  obtain ⟨s₂, h₂, hpc₂, hm₂⟩ := store_spec hc.right (by rw [hpc₁]; rfl)
  rw [hm₁, Function.update_self, Function.update_of_ne hR] at hm₂
  rw [hm₁, Function.update_self] at h₂
  exact ⟨s₂, (h₁.trans h₂).mono (by omega), by rw [hpc₂]; rfl, hm₂⟩

/-- `putI` into `rRes`: `m[rRes] := m[R]`, through `rT`. -/
theorem putI_res_spec {R : ℕ} (hc : CodeAt Q pc (putI L .res R)) (hpc : s.pc = pc)
    (hR : R ≠ rT) :
    ∃ s', StepsWithin Q s s' 2 ∧ s'.pc = pc + 2 ∧
      s'.m = Function.update (Function.update s.m rT rRes) rRes (s.m R) := by
  obtain ⟨s₁, h₁, hpc₁, hm₁⟩ := const_spec hc.head hpc
  obtain ⟨s₂, h₂, hpc₂, hm₂⟩ := store_spec hc.tail hpc₁
  rw [hm₁, Function.update_self, Function.update_of_ne hR] at hm₂
  rw [hm₁, Function.update_self, limbs_eq_one (n := rRes) (by decide)] at h₂
  exact ⟨s₂, h₁.trans h₂, hpc₂, hm₂⟩

/-- `fwdI`: `m[m[X] + j] := m[R]`, through `rT`. -/
theorem fwdI_spec {X j R : ℕ} (hc : CodeAt Q pc (fwdI L X j R)) (hpc : s.pc = pc)
    (hR : R ≠ rT) (hj : s.m (L.poolBase + j) = j) (ha : limbs (s.m X + j) ≤ a) :
    ∃ s', StepsWithin Q s s' (2 * a) ∧ s'.pc = pc + 2 ∧
      s'.m = Function.update (Function.update s.m rT (s.m X + j)) (s.m X + j) (s.m R) := by
  obtain ⟨s₁, h₁, hpc₁, hm₁⟩ := addrI_spec hc.left hpc hj ha
  obtain ⟨s₂, h₂, hpc₂, hm₂⟩ := store_spec hc.right (by rw [hpc₁]; rfl)
  rw [hm₁, Function.update_self, Function.update_of_ne hR] at hm₂
  rw [hm₁, Function.update_self] at h₂
  exact ⟨s₂, (h₁.trans h₂).mono (by omega), by rw [hpc₂]; rfl, hm₂⟩

/-- `jnzI`: to `ℓ` if `m[C] ≠ 0`, else on; `rT := ℓ`. -/
theorem jnzI_spec {C ℓ : ℕ} (hc : CodeAt Q pc (jnzI C ℓ)) (hpc : s.pc = pc) (hC : C ≠ rT) :
    ∃ s', StepsWithin Q s s' 2 ∧ s'.pc = (if s.m C ≠ 0 then ℓ else pc + 2) ∧
      s'.m = Function.update s.m rT ℓ := by
  obtain ⟨s₁, h₁, hpc₁, hm₁⟩ := const_spec hc.head hpc
  obtain ⟨s₂, h₂, hpc₂, hm₂⟩ := jumpIf_spec hc.tail hpc₁
  rw [hm₁, Function.update_self, Function.update_of_ne hC] at hpc₂
  exact ⟨s₂, h₁.trans h₂, hpc₂, hm₂.trans hm₁⟩

theorem jnzI_taken {C ℓ : ℕ} (hc : CodeAt Q pc (jnzI C ℓ)) (hpc : s.pc = pc) (hC : C ≠ rT)
    (h : s.m C ≠ 0) :
    ∃ s', StepsWithin Q s s' 2 ∧ s'.pc = ℓ ∧ s'.m = Function.update s.m rT ℓ := by
  obtain ⟨s', h', hpc', hm⟩ := jnzI_spec hc hpc hC
  exact ⟨s', h', by simp only [hpc', ne_eq, h, not_false_eq_true, ite_true], hm⟩

theorem jnzI_not_taken {C ℓ : ℕ} (hc : CodeAt Q pc (jnzI C ℓ)) (hpc : s.pc = pc) (hC : C ≠ rT)
    (h : s.m C = 0) :
    ∃ s', StepsWithin Q s s' 2 ∧ s'.pc = pc + 2 ∧ s'.m = Function.update s.m rT ℓ := by
  obtain ⟨s', h', hpc', hm⟩ := jnzI_spec hc hpc hC
  exact ⟨s', h', by simp only [hpc', ne_eq, h, not_true_eq_false, ite_false], hm⟩

/-- `jmpI`: to `ℓ`; `rT := ℓ`. -/
theorem jmpI_spec {ℓ : ℕ} (hc : CodeAt Q pc (jmpI ℓ)) (hpc : s.pc = pc) (h1 : s.m rOne = 1) :
    ∃ s', StepsWithin Q s s' 2 ∧ s'.pc = ℓ ∧ s'.m = Function.update s.m rT ℓ :=
  jnzI_taken hc hpc (by decide) (by rw [h1]; exact Nat.one_ne_zero)

/-- `copyI`: `m[Dst] := m[Src]`, through `rT`. -/
theorem copyI_spec {Dst Src : ℕ} (hc : CodeAt Q pc (copyI Dst Src)) (hpc : s.pc = pc)
    (hS : Src ≠ rT) (hD : Dst < regEnd) :
    ∃ s', StepsWithin Q s s' 2 ∧ s'.pc = pc + 2 ∧
      s'.m = Function.update (Function.update s.m rT Dst) Dst (s.m Src) := by
  obtain ⟨s₁, h₁, hpc₁, hm₁⟩ := const_spec hc.head hpc
  obtain ⟨s₂, h₂, hpc₂, hm₂⟩ := store_spec hc.tail hpc₁
  rw [hm₁, Function.update_self, Function.update_of_ne hS] at hm₂
  rw [hm₁, Function.update_self, limbs_eq_one (Nat.lt_trans hD (by decide))] at h₂
  exact ⟨s₂, h₁.trans h₂, hpc₂, hm₂⟩

end Snippets

end

end LeanVM.Ram

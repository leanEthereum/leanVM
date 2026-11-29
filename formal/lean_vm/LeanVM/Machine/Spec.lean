module

public import Statement.CostMachine

/-!
# Runs of the statement's machine

`Runs P env t v c`: the term `t` evaluates in `env` to `v` at price `c`, for some fuel. More fuel
never changes a run that succeeds (`eval_le`), so runs compose: one rule per construct. A run of
price `c` needs `c` nested calls at most (`eval_fuel`), so a run within the budget is the output
(`outputWithin_of_runs`), and an output is a run (`runsBody_of_outputWithin`).
-/

namespace LeanVM.Machine

@[expose] public section

/-- `t` evaluates in `env` to `v` at price `c`. -/
def Runs (P : Program) (env : List Value) (t : Term) (v : Value) (c : ℕ) : Prop :=
  ∃ n, evaluate P n env t = some (v, c)

/-- The terms evaluate in `env` to `vs` at total price `c`. -/
def RunsList (P : Program) (env : List Value) (ts : List Term) (vs : List Value) (c : ℕ) : Prop :=
  ∃ n, evaluateList P n env ts = some (vs, c)

/-- Function `f` on the arguments `vs` returns `v` at price `c`. -/
def RunsBody (P : Program) (f : ℕ) (vs : List Value) (v : Value) (c : ℕ) : Prop :=
  ∃ n, evaluateBody P n f vs = some (v, c)

/-- The `case` step on a block: the alternative's run, if there is one. -/
theorem evaluate_case (P : Program) (n : ℕ) (env : List Value) (t : Term) (alts : List Term) :
    evaluate P n env (.case t alts) = (evaluate P n env t).bind fun (v, c) ↦
      match v with
      | .block k fs => (alts[k]?).bind fun a ↦
          (evaluate P n (fs.toList ++ env) a).map fun (w, d) ↦ (w, c + d + fs.size + 1)
      | _ => none := by
  rw [evaluate]
  simp only [Option.bind_eq_bind, Option.pure_def]
  congr 1
  funext ⟨v, c⟩
  cases v with
  | block k fs =>
    simp only
    split
    · next a h => simp only [h, Option.bind_some]; cases evaluate P n (fs.toList ++ env) a <;> rfl
    · next h => simp [h]
  | _ => rfl

theorem eval_mono (P : Program) :
    (∀ n env t r, evaluate P n env t = some r → evaluate P (n + 1) env t = some r) ∧
    (∀ n env ts r, evaluateList P n env ts = some r → evaluateList P (n + 1) env ts = some r) ∧
    (∀ n f vs r, evaluateBody P n f vs = some r → evaluateBody P (n + 1) f vs = some r) := by
  have h := evaluate.mutual_induct P
    (fun n env t ↦ ∀ r, evaluate P n env t = some r → evaluate P (n + 1) env t = some r)
    (fun n f vs ↦ ∀ r, evaluateBody P n f vs = some r → evaluateBody P (n + 1) f vs = some r)
    (fun n env ts ↦ ∀ r, evaluateList P n env ts = some r → evaluateList P (n + 1) env ts = some r)
    (fun _ _ _ _ h ↦ by simpa [evaluate] using h)
    (fun _ _ _ _ h ↦ by simpa [evaluate] using h)
    (fun n env o ts ih r h ↦ by
      simp only [evaluate] at h ⊢
      obtain ⟨⟨vs, c⟩, hl, h⟩ := Option.bind_eq_some_iff.1 h
      rw [ih _ hl]
      simp only [Option.bind_eq_bind, Option.bind_some]
      simpa using h)
    (fun n env t b ih ihb r h ↦ by
      simp only [evaluate] at h ⊢
      obtain ⟨⟨v, c⟩, hl, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨w, d⟩, hb, h⟩ := Option.bind_eq_some_iff.1 h
      rw [ih _ hl]
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [ihb v _ hb]
      simpa using h)
    (fun n env t alts ih iha r h ↦ by
      rw [evaluate_case] at h ⊢
      obtain ⟨⟨v, c⟩, hl, h⟩ := Option.bind_eq_some_iff.1 h
      rw [ih _ hl]
      simp only [Option.bind_some]
      cases v with
      | block k fs =>
        simp only at h ⊢
        obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨⟨w, d⟩, hb, h⟩ := Option.map_eq_some_iff.1 h
        rw [ha, Option.bind_some, iha k fs a ha _ hb]
        simpa using h
      | _ => simp at h)
    (fun n env f ts ih ihb r h ↦ by
      simp only [evaluate] at h ⊢
      obtain ⟨⟨vs, c⟩, hl, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨w, d⟩, hb, h⟩ := Option.bind_eq_some_iff.1 h
      rw [ih _ hl]
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [ihb vs _ hb]
      simpa using h)
    (fun _ _ r h ↦ by simp [evaluateBody] at h)
    (fun n f vs b hb ih r h ↦ by
      simp only [evaluateBody, hb] at h ⊢
      exact ih _ h)
    (fun n f vs hb r h ↦ by simp [evaluateBody, hb] at h)
    (fun _ _ r h ↦ by simpa [evaluateList] using h)
    (fun n env t ts ih ihl r h ↦ by
      simp only [evaluateList] at h ⊢
      obtain ⟨⟨v, c⟩, hv, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨vs, d⟩, hl, h⟩ := Option.bind_eq_some_iff.1 h
      rw [ih _ hv]
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [ihl _ hl]
      simp only [Option.bind_some]
      simpa using h)
  exact ⟨h.1, h.2.2, h.2.1⟩

section Mono

variable {P : Program}

theorem eval_le {n m : ℕ} (h : n ≤ m) {env : List Value} {t : Term} {r : Value × ℕ}
    (he : evaluate P n env t = some r) : evaluate P m env t = some r := by
  induction m, h using Nat.le_induction with
  | base => exact he
  | succ m _ ih => exact (eval_mono P).1 _ _ _ _ ih

theorem evalList_le {n m : ℕ} (h : n ≤ m) {env : List Value} {ts : List Term} {r : List Value × ℕ}
    (he : evaluateList P n env ts = some r) : evaluateList P m env ts = some r := by
  induction m, h using Nat.le_induction with
  | base => exact he
  | succ m _ ih => exact (eval_mono P).2.1 _ _ _ _ ih

theorem evalBody_le {n m : ℕ} (h : n ≤ m) {f : ℕ} {vs : List Value} {r : Value × ℕ}
    (he : evaluateBody P n f vs = some r) : evaluateBody P m f vs = some r := by
  induction m, h using Nat.le_induction with
  | base => exact he
  | succ m _ ih => exact (eval_mono P).2.2 _ _ _ _ ih

end Mono

/-! ## One rule per construct -/

namespace Runs

variable {P : Program} {env : List Value}

theorem var {i : ℕ} {v : Value} (h : env[i]? = some v) : Runs P env (.var i) v 1 :=
  ⟨0, by simp [evaluate, h]⟩

theorem lit (v : Value) : Runs P env (.lit v) v 1 := ⟨0, by simp [evaluate]⟩

theorem op {o : Op} {ts : List Term} {vs : List Value} {v : Value} {c d : ℕ}
    (h : RunsList P env ts vs c) (ho : o.apply vs = some (v, d)) :
    Runs P env (.op o ts) v (c + d) := by
  obtain ⟨n, h⟩ := h
  exact ⟨n, by simp [evaluate, h, ho]⟩

theorem letIn {t b : Term} {v w : Value} {c d : ℕ} (h : Runs P env t v c)
    (hb : Runs P (v :: env) b w d) : Runs P env (.letIn t b) w (c + d + 1) := by
  obtain ⟨n, h⟩ := h
  obtain ⟨m, hb⟩ := hb
  refine ⟨max n m, ?_⟩
  simp [evaluate, eval_le (le_max_left n m) h, eval_le (le_max_right n m) hb]

theorem case {t : Term} {alts : List Term} {k : ℕ} {fs : Array Value} {a : Term} {v : Value}
    {c d : ℕ} (h : Runs P env t (.block k fs) c) (ha : alts[k]? = some a)
    (hb : Runs P (fs.toList ++ env) a v d) : Runs P env (.case t alts) v (c + d + fs.size + 1) := by
  obtain ⟨n, h⟩ := h
  obtain ⟨m, hb⟩ := hb
  refine ⟨max n m, ?_⟩
  simp [evaluate_case, eval_le (le_max_left n m) h, ha, eval_le (le_max_right n m) hb]

theorem call {f : ℕ} {ts : List Term} {vs : List Value} {w : Value} {c d : ℕ}
    (h : RunsList P env ts vs c) (hb : RunsBody P f vs w d) :
    Runs P env (.call f ts) w (c + d + 1) := by
  obtain ⟨n, h⟩ := h
  obtain ⟨m, hb⟩ := hb
  refine ⟨max n m, ?_⟩
  simp [evaluate, evalList_le (le_max_left n m) h, evalBody_le (le_max_right n m) hb]

theorem cost_le {t : Term} {v : Value} {c : ℕ} (h : Runs P env t v c) : ∃ c', c' = c ∧ Runs P env t v c' :=
  ⟨c, rfl, h⟩

end Runs

theorem RunsList.nil {P : Program} {env : List Value} : RunsList P env [] [] 0 :=
  ⟨0, by simp [evaluateList]⟩

theorem RunsList.cons {P : Program} {env : List Value} {t : Term} {ts : List Term} {v : Value}
    {vs : List Value} {c d : ℕ} (h : Runs P env t v c) (hl : RunsList P env ts vs d) :
    RunsList P env (t :: ts) (v :: vs) (c + d) := by
  obtain ⟨n, h⟩ := h
  obtain ⟨m, hl⟩ := hl
  refine ⟨max n m, ?_⟩
  simp [evaluateList, eval_le (le_max_left n m) h, evalList_le (le_max_right n m) hl]

theorem RunsBody.intro {P : Program} {f : ℕ} {b : Term} {vs : List Value} {v : Value} {c : ℕ}
    (hf : P[f]? = some b) (h : Runs P vs b v c) : RunsBody P f vs v c := by
  obtain ⟨n, h⟩ := h
  exact ⟨n + 1, by simp [evaluateBody, hf, h]⟩

theorem RunsBody.unique {P : Program} {f : ℕ} {vs : List Value} {v v' : Value} {c c' : ℕ}
    (h : RunsBody P f vs v c) (h' : RunsBody P f vs v' c') : v = v' ∧ c = c' := by
  obtain ⟨n, h⟩ := h
  obtain ⟨n', h'⟩ := h'
  have e := (evalBody_le (le_max_left n n') h).symm.trans (evalBody_le (le_max_right n n') h')
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  exact e

/-! ## The price bounds the fuel -/

/-- A run of price `c` needs at most `c` nested calls. -/
theorem eval_fuel (P : Program) :
    (∀ n env t v c, evaluate P n env t = some (v, c) → evaluate P c env t = some (v, c)) ∧
    (∀ n env ts vs c, evaluateList P n env ts = some (vs, c) → evaluateList P c env ts = some (vs, c)) ∧
    (∀ n f vs v c, evaluateBody P n f vs = some (v, c) → evaluateBody P (c + 1) f vs = some (v, c)) := by
  have h := evaluate.mutual_induct P
    (fun n env t ↦ ∀ v c, evaluate P n env t = some (v, c) → evaluate P c env t = some (v, c))
    (fun n f vs ↦ ∀ v c, evaluateBody P n f vs = some (v, c) → evaluateBody P (c + 1) f vs = some (v, c))
    (fun n env ts ↦ ∀ vs c, evaluateList P n env ts = some (vs, c) → evaluateList P c env ts = some (vs, c))
    (fun _ _ _ v c h ↦ by simpa [evaluate] using h)
    (fun _ _ _ v c h ↦ by simpa [evaluate] using h)
    (fun n env o ts ih v c h ↦ by
      simp only [evaluate, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨vs, c₁, hl, w, d, ho, rfl, rfl⟩ := h
      simp [evaluate, evalList_le (m := c₁ + d) (by omega) (ih _ _ hl), ho])
    (fun n env t b ih ihb v c h ↦ by
      simp only [evaluate, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨w, c₁, hl, w', d, hb, rfl, rfl⟩ := h
      simp [evaluate, eval_le (m := c₁ + d + 1) (by omega) (ih _ _ hl),
        eval_le (m := c₁ + d + 1) (by omega) (ihb _ _ _ hb)])
    (fun n env t alts ih iha v c h ↦ by
      rw [evaluate_case] at h
      obtain ⟨⟨w, c₁⟩, hl, h⟩ := Option.bind_eq_some_iff.1 h
      cases w with
      | block k fs =>
        simp only at h
        obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨⟨w', d⟩, hb, h⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hb' := iha k fs a ha _ _ hb
        rw [evaluate_case]
        simp [eval_le (m := c₁ + d + fs.size + 1) (by omega) (ih _ _ hl), ha,
          eval_le (m := c₁ + d + fs.size + 1) (by omega) hb']
      | _ => simp at h)
    (fun n env f ts ih ihb v c h ↦ by
      simp only [evaluate, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨vs, c₁, hl, w, d, hb, rfl, rfl⟩ := h
      simp [evaluate, evalList_le (m := c₁ + d + 1) (by omega) (ih _ _ hl),
        evalBody_le (m := c₁ + d + 1) (by omega) (ihb _ _ _ hb)])
    (fun _ _ _ _ h ↦ by simp [evaluateBody] at h)
    (fun n f vs b hb ih v c h ↦ by
      simp only [evaluateBody, hb] at h ⊢
      exact ih _ _ h)
    (fun n f vs hb v c h ↦ by simp [evaluateBody, hb] at h)
    (fun _ _ vs c h ↦ by simpa [evaluateList] using h)
    (fun n env t ts ih ihl vs c h ↦ by
      simp only [evaluateList, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨v, c₁, hv, vs', d, hl, rfl, rfl⟩ := h
      simp [evaluateList, eval_le (m := c₁ + d) (by omega) (ih _ _ hv),
        evalList_le (m := c₁ + d) (by omega) (ihl _ _ hl)])
  exact ⟨h.1, h.2.2, h.2.1⟩

/-- **A run within the budget, of a program within the size bound, outputs its value.** -/
theorem outputWithin_of_runs {P : Program} {s : ℕ} {x v : Value} {c b : ℕ}
    (hs : Program.size P ≤ s) (h : RunsBody P 0 [x] v c) (hc : c ≤ b) :
    outputWithin P s b x = some v := by
  obtain ⟨n, h⟩ := h
  have := evalBody_le (show c + 1 ≤ b + 1 by omega) ((eval_fuel P).2.2 _ _ _ _ _ h)
  simp [outputWithin, run, this, hc, hs]

/-- An output within a budget is the value of a run. -/
theorem runsBody_of_outputWithin {P : Program} {s : ℕ} {x v : Value} {b : ℕ}
    (h : outputWithin P s b x = some v) : ∃ c, RunsBody P 0 [x] v c := by
  unfold outputWithin run at h
  split at h
  · split at h
    · rename_i v' c hr
      split at h
      · obtain rfl : v' = v := Option.some.inj h
        exact ⟨c, b + 1, hr⟩
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  · exact absurd h (by simp)

end

end LeanVM.Machine

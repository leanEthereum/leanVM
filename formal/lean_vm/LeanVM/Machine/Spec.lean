module

public import Statement.CostMachine

/-!
# Runs of the statement's machine

`Runs P env t v c`: the term `t` evaluates in `env` to `v` at price `c`, for some fuel. A run of
price `c` succeeds at every fuel from `c` on (`eval_fuel`), so runs compose, one rule per
construct, and a run within the budget is the output (`outputWithin_of_runs`); an output is a run
(`runsBody_of_outputWithin`).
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

/-- **A run of price `c` succeeds at every fuel from `c` on**, a body's from `c + 1`: each step
costs at least `1`, a call one more than its body. -/
theorem eval_fuel (P : Program) :
    (∀ n env t v c, evaluate P n env t = some (v, c) →
      ∀ m, c ≤ m → evaluate P m env t = some (v, c)) ∧
    (∀ n env ts vs c, evaluateList P n env ts = some (vs, c) →
      ∀ m, c ≤ m → evaluateList P m env ts = some (vs, c)) ∧
    (∀ n f vs v c, evaluateBody P n f vs = some (v, c) →
      ∀ m, c < m → evaluateBody P m f vs = some (v, c)) := by
  have h := evaluate.mutual_induct P
    (fun n env t ↦ ∀ v c, evaluate P n env t = some (v, c) →
      ∀ m, c ≤ m → evaluate P m env t = some (v, c))
    (fun n f vs ↦ ∀ v c, evaluateBody P n f vs = some (v, c) →
      ∀ m, c < m → evaluateBody P m f vs = some (v, c))
    (fun n env ts ↦ ∀ vs c, evaluateList P n env ts = some (vs, c) →
      ∀ m, c ≤ m → evaluateList P m env ts = some (vs, c))
    (fun _ _ _ v c h m _ ↦ by simpa [evaluate] using h)
    (fun _ _ _ v c h m _ ↦ by simpa [evaluate] using h)
    (fun n env o ts ih v c h m hm ↦ by
      simp only [evaluate, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨vs, c₁, hl, w, d, ho, rfl, rfl⟩ := h
      simp [evaluate, ih _ _ hl m (by omega), ho])
    (fun n env t b ih ihb v c h m hm ↦ by
      simp only [evaluate, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨w, c₁, hl, w', d, hb, rfl, rfl⟩ := h
      simp [evaluate, ih _ _ hl m (by omega), ihb _ _ _ hb m (by omega)])
    (fun n env t alts ih iha v c h m hm ↦ by
      rw [evaluate_case] at h
      obtain ⟨⟨w, c₁⟩, hl, h⟩ := Option.bind_eq_some_iff.1 h
      cases w with
      | block k fs =>
        simp only at h
        obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨⟨w', d⟩, hb, h⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [evaluate_case]
        simp [ih _ _ hl m (by omega), ha, iha k fs a ha _ _ hb m (by omega)]
      | _ => simp at h)
    (fun n env f ts ih ihb v c h m hm ↦ by
      simp only [evaluate, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨vs, c₁, hl, w, d, hb, rfl, rfl⟩ := h
      simp [evaluate, ih _ _ hl m (by omega), ihb _ _ _ hb m (by omega)])
    (fun _ _ _ _ h ↦ by simp [evaluateBody] at h)
    (fun n f vs b hb ih v c h m hm ↦ by
      simp only [evaluateBody, hb] at h
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp only [evaluateBody, hb]
      exact ih _ _ h m (by omega))
    (fun n f vs hb v c h ↦ by simp [evaluateBody, hb] at h)
    (fun _ _ vs c h m _ ↦ by simpa [evaluateList] using h)
    (fun n env t ts ih ihl vs c h m hm ↦ by
      simp only [evaluateList, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨v, c₁, hv, vs', d, hl, rfl, rfl⟩ := h
      simp [evaluateList, ih _ _ hv m (by omega), ihl _ _ hl m (by omega)])
  exact ⟨h.1, h.2.2, h.2.1⟩

theorem Runs.fuel {P : Program} {env : List Value} {t : Term} {v : Value} {c : ℕ}
    (h : Runs P env t v c) (m : ℕ) (hm : c ≤ m) : evaluate P m env t = some (v, c) :=
  let ⟨n, h⟩ := h; (eval_fuel P).1 n env t v c h m hm

theorem RunsList.fuel {P : Program} {env : List Value} {ts : List Term} {vs : List Value} {c : ℕ}
    (h : RunsList P env ts vs c) (m : ℕ) (hm : c ≤ m) : evaluateList P m env ts = some (vs, c) :=
  let ⟨n, h⟩ := h; (eval_fuel P).2.1 n env ts vs c h m hm

theorem RunsBody.fuel {P : Program} {f : ℕ} {vs : List Value} {v : Value} {c : ℕ}
    (h : RunsBody P f vs v c) (m : ℕ) (hm : c < m) : evaluateBody P m f vs = some (v, c) :=
  let ⟨n, h⟩ := h; (eval_fuel P).2.2 n f vs v c h m hm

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
    (hb : Runs P (v :: env) b w d) : Runs P env (.letIn t b) w (c + d + 1) :=
  ⟨c + d, by simp [evaluate, h.fuel (c + d) (by omega), hb.fuel (c + d) (by omega)]⟩

theorem case {t : Term} {alts : List Term} {k : ℕ} {fs : Array Value} {a : Term} {v : Value}
    {c d : ℕ} (h : Runs P env t (.block k fs) c) (ha : alts[k]? = some a)
    (hb : Runs P (fs.toList ++ env) a v d) : Runs P env (.case t alts) v (c + d + fs.size + 1) :=
  ⟨c + d, by simp [evaluate_case, h.fuel (c + d) (by omega), ha, hb.fuel (c + d) (by omega)]⟩

theorem call {f : ℕ} {ts : List Term} {vs : List Value} {w : Value} {c d : ℕ}
    (h : RunsList P env ts vs c) (hb : RunsBody P f vs w d) :
    Runs P env (.call f ts) w (c + d + 1) :=
  ⟨c + d + 1, by simp [evaluate, h.fuel (c + d + 1) (by omega), hb.fuel (c + d + 1) (by omega)]⟩

end Runs

theorem RunsList.nil {P : Program} {env : List Value} : RunsList P env [] [] 0 :=
  ⟨0, by simp [evaluateList]⟩

theorem RunsList.cons {P : Program} {env : List Value} {t : Term} {ts : List Term} {v : Value}
    {vs : List Value} {c d : ℕ} (h : Runs P env t v c) (hl : RunsList P env ts vs d) :
    RunsList P env (t :: ts) (v :: vs) (c + d) :=
  ⟨c + d, by simp [evaluateList, h.fuel (c + d) (by omega), hl.fuel (c + d) (by omega)]⟩

theorem RunsBody.intro {P : Program} {f : ℕ} {b : Term} {vs : List Value} {v : Value} {c : ℕ}
    (hf : P[f]? = some b) (h : Runs P vs b v c) : RunsBody P f vs v c := by
  obtain ⟨n, h⟩ := h
  exact ⟨n + 1, by simp [evaluateBody, hf, h]⟩

theorem RunsBody.unique {P : Program} {f : ℕ} {vs : List Value} {v v' : Value} {c c' : ℕ}
    (h : RunsBody P f vs v c) (h' : RunsBody P f vs v' c') : v = v' ∧ c = c' := by
  have e := (h.fuel (c + c' + 1) (by omega)).symm.trans (h'.fuel (c + c' + 1) (by omega))
  simpa using e

/-- **A run within the budget, of a program within the size bound, outputs its value.** -/
theorem outputWithin_of_runs {P : Program} {s : ℕ} {x v : Value} {c b : ℕ}
    (hs : Program.size P ≤ s) (h : RunsBody P 0 [x] v c) (hc : c ≤ b) :
    outputWithin P s b x = some v := by
  simp [outputWithin, h.fuel (b + 1) (by omega), hc, hs]

/-- An output within a budget is the value of a run. -/
theorem runsBody_of_outputWithin {P : Program} {s : ℕ} {x v : Value} {b : ℕ}
    (h : outputWithin P s b x = some v) : ∃ c, RunsBody P 0 [x] v c := by
  unfold outputWithin at h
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

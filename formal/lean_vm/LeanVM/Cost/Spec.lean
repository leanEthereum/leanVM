module

public import LeanVM.Cost.Machine

/-!
# The evaluator and its runs

`evaluateTerm`: a term's value and price. `Runs P env t v c`: the term `t` evaluates in `env` to `v`
at price `c`, for some fuel. More fuel never changes a run that succeeds (`eval_mono`), so runs
compose: one rule per construct (`Runs.var`, `Runs.op`, `Runs.call`, …).
-/

namespace LeanVM.Cost

@[expose] public section

/-! ## The evaluator -/

/-- The result `r` of an operation reading `a` and `b` once: the limbs it reads or writes, the
larger count. -/
def linearlyPricedResult (r a b : ℕ) : Option (MachineValue × ℕ) :=
  some (.nat r, max (limbCount r) (max (limbCount a) (limbCount b)))

/-- The result `r` of an operation pairing each limb of `a` with each limb of `b`: the product of
their counts, at least the limbs it writes. -/
def quadraticallyPricedResult (r a b : ℕ) : Option (MachineValue × ℕ) :=
  some (.nat r, max (limbCount r) (limbCount a * limbCount b))

/-- A primitive's value and price on its arguments, or `none` on a misuse. -/
def PrimitiveOperation.apply : PrimitiveOperation → List MachineValue → Option (MachineValue × ℕ)
  | .bitwiseAnd, [.nat a, .nat b] => linearlyPricedResult (a &&& b) a b
  | .bitwiseOr, [.nat a, .nat b] => linearlyPricedResult (a ||| b) a b
  | .bitwiseXor, [.nat a, .nat b] => linearlyPricedResult (a ^^^ b) a b
  | .shiftLeft, [.nat a, .nat k] => linearlyPricedResult (a <<< k) a k
  | .shiftRight, [.nat a, .nat k] => linearlyPricedResult (a >>> k) a k
  | .add, [.nat a, .nat b] => linearlyPricedResult (a + b) a b
  | .truncatedSubtract, [.nat a, .nat b] => linearlyPricedResult (a - b) a b
  | .equal, [.nat a, .nat b] => some (.ofBool (decide (a = b)), max (limbCount a) (limbCount b))
  | .lessThan, [.nat a, .nat b] => some (.ofBool (decide (a < b)), max (limbCount a) (limbCount b))
  | .multiply, [.nat a, .nat b] => quadraticallyPricedResult (a * b) a b
  | .divide, [.nat a, .nat b] => quadraticallyPricedResult (a / b) a b
  | .modulo, [.nat a, .nat b] => quadraticallyPricedResult (a % b) a b
  | .carrylessMultiply, [.nat a, .nat b] =>
    quadraticallyPricedResult (Protocol.Verifier.carryless a b) a b
  | .arraySize, [.array xs] => some (.nat xs.size, 1)
  | .arrayGet, [.array xs, .nat i, d] => some (xs.getD i d, 1)
  | .arraySet, [.array xs, .nat i, v] => some (.array (xs.setIfInBounds i v), xs.size + 1)
  | .arrayPush, [.array xs, v] => some (.array (xs.push v), xs.size + 2)
  | .arrayOfList, [l] => (MachineValue.toList? l).map fun xs ↦ (.array xs.toArray, xs.length + 1)
  | .arrayToList, [.array xs] => some (.ofList xs.toList, 3 * xs.size + 1)
  | .arrayAppend, [.array xs, .array ys] => some (.array (xs ++ ys), xs.size + ys.size + 1)
  | .arrayExtract, [.array xs, .nat i, .nat j] =>
    some (.array (xs.extract i j), (xs.extract i j).size + 1)
  | .arrayReplicate, [.nat n, v] => some (.array (Array.replicate n v), n + 1)
  | _, _ => none

mutual

/-- A term's value and price in an environment, with `fuel` nested calls at most. -/
def evaluateTerm (program : MachineProgram) :
    ℕ → List MachineValue → Term → Option (MachineValue × ℕ)
  | _, env, .position i => env[i]?.map (·, 1)
  | _, _, .literal v => some (v, 1)
  | n, env, .primitive o ts => do
    let (vs, c) ← evaluateTerms program n env ts
    let (v, d) ← o.apply vs
    pure (v, c + d)
  | n, env, .constructor k ts => do
    let (vs, c) ← evaluateTerms program n env ts
    pure (.constructor k vs, c + vs.length + 1)
  | n, env, .field i t => do
    let (v, c) ← evaluateTerm program n env t
    match v with
    | .constructor _ fs => fs[i]?.map (·, c + 1)
    | _ => none
  | n, env, .case t alts ars => do
    let (v, c) ← evaluateTerm program n env t
    match v with
    | .constructor k fs =>
      match _h : alts[k]? with
      | some a =>
        if ars[k]? = some fs.length then do
          let (w, d) ← evaluateTerm program n (fs ++ env) a
          pure (w, c + d + fs.length + 1)
        else none
      | none => none
    | _ => none
  | n, env, .letIn t b => do
    let (v, c) ← evaluateTerm program n env t
    let (w, d) ← evaluateTerm program n (v :: env) b
    pure (w, c + d + 1)
  | n, env, .call f ts => do
    let (vs, c) ← evaluateTerms program n env ts
    let (w, d) ← evaluateFunctionBody program n f vs
    pure (w, c + d + 1)
  | n, env, .closure f ts => do
    let (vs, c) ← evaluateTerms program n env ts
    pure (.closure f vs, c + vs.length + 1)
  | n, env, .applyClosure t ts => do
    let (g, c) ← evaluateTerm program n env t
    let (vs, d) ← evaluateTerms program n env ts
    match g with
    | .closure f us => do
      let (w, e) ← evaluateFunctionBody program n f (us ++ vs)
      pure (w, c + d + e + us.length + 1)
    | _ => none
termination_by n _ t => (n, sizeOf t)
decreasing_by
  all_goals
    (try have := List.sizeOf_lt_of_mem (List.mem_of_getElem? ‹(_ : List Term)[_]? = some _›))
    decreasing_tactic

/-- The terms' values, in order, and their total price. -/
def evaluateTerms (program : MachineProgram) :
    ℕ → List MachineValue → List Term → Option (List MachineValue × ℕ)
  | _, _, [] => some ([], 0)
  | n, env, t :: ts => do
    let (v, c) ← evaluateTerm program n env t
    let (vs, d) ← evaluateTerms program n env ts
    pure (v :: vs, c + d)
termination_by n _ ts => (n, sizeOf ts)

/-- Function `f`'s body on the arguments `vs`, one call deeper. -/
def evaluateFunctionBody (program : MachineProgram) :
    ℕ → ℕ → List MachineValue → Option (MachineValue × ℕ)
  | 0, _, _ => none
  | n + 1, f, vs => match program[f]? with
    | some b => evaluateTerm program n vs b
    | none => none
termination_by n _ _ => (n, 0)

end

/-- **A run**: function `0` on the input `input`, with `fuel` nested calls at most below it: its
value and price, the sum of its steps' prices, or `none` when the run misuses a value (a primitive
on the wrong kind of value, a missing variable, field, alternative or function, a `case` on a
constructor of another arity) or nests deeper. A
misuse is a failure, never undefined behavior. -/
def runMachineProgram (program : MachineProgram) (fuel : ℕ) (input : MachineValue) : Option
    (MachineValue × ℕ) :=
  evaluateFunctionBody program (fuel + 1) 0 [input]

/-- **The output within a size bound and a budget**: `program`'s value on `input` if `program`'s
size is at most `sizeBound` (`MachineProgram.size`) and its run costs at most `budget`; `none`
otherwise. Each call costs at least `1`, so the fuel `budget` never fails a run of price at most
`budget`. -/
def outputWithin (program : MachineProgram) (sizeBound budget : ℕ) (input : MachineValue) :
    Option MachineValue :=
  if MachineProgram.size program ≤ sizeBound then
    match runMachineProgram program budget input with
    | some (v, c) => if c ≤ budget then some v else none
    | none => none
  else none

/-- `t` evaluates in `env` to `v` at price `c`. -/
def Runs (P : MachineProgram) (env : List MachineValue) (t : Term) (v : MachineValue) (c : ℕ) : Prop :=
  ∃ n, evaluateTerm P n env t = some (v, c)

/-- The terms evaluate in `env` to `vs` at total price `c`. -/
def RunsList (P : MachineProgram) (env : List MachineValue) (ts : List Term) (vs : List MachineValue) (c : ℕ) : Prop :=
  ∃ n, evaluateTerms P n env ts = some (vs, c)

/-- Function `f` on the arguments `vs` returns `v` at price `c`. -/
def RunsBody (P : MachineProgram) (f : ℕ) (vs : List MachineValue) (v : MachineValue) (c : ℕ) : Prop :=
  ∃ n, evaluateFunctionBody P n f vs = some (v, c)

/-! ## More fuel -/

/-- The `case` step on a constructor: the alternative's run, if there is one and the arity is the
constructor's. -/
theorem evaluateTerm_case (P : MachineProgram) (n : ℕ) (env : List MachineValue) (t : Term)
    (alts : List Term) (ars : List ℕ) :
    evaluateTerm P n env (.case t alts ars) = (evaluateTerm P n env t).bind fun (v, c) ↦
      match v with
      | .constructor k fs => (alts[k]?).bind fun a ↦
          if ars[k]? = some fs.length then
            (evaluateTerm P n (fs ++ env) a).map fun (w, d) ↦ (w, c + d + fs.length + 1)
          else none
      | _ => none := by
  rw [evaluateTerm]
  simp only [Option.bind_eq_bind, Option.pure_def]
  congr 1
  funext ⟨v, c⟩
  cases v with
  | constructor k fs =>
    simp only
    split
    · next a h =>
      simp only [h, Option.bind_some]
      split
      · cases evaluateTerm P n (fs ++ env) a <;> rfl
      · rfl
    · next h => simp [h]
  | _ => rfl

theorem eval_mono (P : MachineProgram) :
    (∀ n env t r, evaluateTerm P n env t = some r → evaluateTerm P (n + 1) env t = some r) ∧
    (∀ n env ts r, evaluateTerms P n env ts = some r → evaluateTerms P (n + 1) env ts = some r) ∧
    (∀ n f vs r, evaluateFunctionBody P n f vs = some r → evaluateFunctionBody P (n + 1) f vs = some r) := by
  have h := evaluateTerm.mutual_induct P
    (fun n env t ↦ ∀ r, evaluateTerm P n env t = some r → evaluateTerm P (n + 1) env t = some r)
    (fun n f vs ↦ ∀ r, evaluateFunctionBody P n f vs = some r → evaluateFunctionBody P (n + 1) f vs = some r)
    (fun n env ts ↦ ∀ r, evaluateTerms P n env ts = some r → evaluateTerms P (n + 1) env ts = some r)
    (fun _ _ _ _ h ↦ by simpa [evaluateTerm] using h)
    (fun _ _ _ _ h ↦ by simpa [evaluateTerm] using h)
    (fun n env o ts ih r h ↦ by
      simp only [evaluateTerm] at h ⊢
      obtain ⟨⟨vs, c⟩, hl, h⟩ := Option.bind_eq_some_iff.1 h
      rw [ih _ hl]
      simp only [Option.bind_eq_bind, Option.bind_some]
      simpa using h)
    (fun n env k ts ih r h ↦ by
      simp only [evaluateTerm] at h ⊢
      obtain ⟨⟨vs, c⟩, hl, h⟩ := Option.bind_eq_some_iff.1 h
      rw [ih _ hl]
      simp only [Option.bind_eq_bind, Option.bind_some]
      simpa using h)
    (fun n env i t ih r h ↦ by
      simp only [evaluateTerm] at h ⊢
      obtain ⟨⟨v, c⟩, hl, h⟩ := Option.bind_eq_some_iff.1 h
      rw [ih _ hl]
      simp only [Option.bind_eq_bind, Option.bind_some]
      simpa using h)
    (fun n env t alts ars ih iha r h ↦ by
      rw [evaluateTerm_case] at h ⊢
      obtain ⟨⟨v, c⟩, hl, h⟩ := Option.bind_eq_some_iff.1 h
      rw [ih _ hl]
      simp only [Option.bind_some]
      cases v with
      | constructor k fs =>
        simp only at h ⊢
        obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
        by_cases har : ars[k]? = some fs.length
        · rw [ite_eq_left_of_eq_true _ _ (eq_true har)] at h
          obtain ⟨⟨w, d⟩, hb, h⟩ := Option.map_eq_some_iff.1 h
          rw [ha, Option.bind_some, ite_eq_left_of_eq_true _ _ (eq_true har), iha k fs a ha _ hb]
          simpa using h
        · rw [ite_eq_right_of_eq_false _ _ (eq_false har)] at h; exact absurd h (by simp)
      | _ => simp at h)
    (fun n env t b ih ihb r h ↦ by
      simp only [evaluateTerm] at h ⊢
      obtain ⟨⟨v, c⟩, hl, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨w, d⟩, hb, h⟩ := Option.bind_eq_some_iff.1 h
      rw [ih _ hl]
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [ihb v _ hb]
      simpa using h)
    (fun n env f ts ih ihb r h ↦ by
      simp only [evaluateTerm] at h ⊢
      obtain ⟨⟨vs, c⟩, hl, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨w, d⟩, hb, h⟩ := Option.bind_eq_some_iff.1 h
      rw [ih _ hl]
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [ihb vs _ hb]
      simpa using h)
    (fun n env f ts ih r h ↦ by
      simp only [evaluateTerm] at h ⊢
      obtain ⟨⟨vs, c⟩, hl, h⟩ := Option.bind_eq_some_iff.1 h
      rw [ih _ hl]
      simp only [Option.bind_eq_bind, Option.bind_some]
      simpa using h)
    (fun n env t ts ih ihl ihb r h ↦ by
      simp only [evaluateTerm] at h ⊢
      obtain ⟨⟨g, c⟩, hg, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨vs, d⟩, hl, h⟩ := Option.bind_eq_some_iff.1 h
      rw [ih _ hg]
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [ihl _ hl]
      simp only [Option.bind_some]
      cases g with
      | closure f us =>
        simp only at h ⊢
        obtain ⟨⟨w, e⟩, hb, h⟩ := Option.bind_eq_some_iff.1 h
        rw [ihb vs f us _ hb]
        simpa using h
      | _ => simp at h)
    (fun _ _ _ h ↦ by simp [evaluateFunctionBody] at h)
    (fun n f vs b hb ih r h ↦ by
      simp only [evaluateFunctionBody, hb] at h ⊢
      exact ih _ h)
    (fun n f vs hb r h ↦ by simp [evaluateFunctionBody, hb] at h)
    (fun _ _ r h ↦ by simpa [evaluateTerms] using h)
    (fun n env t ts ih ihl r h ↦ by
      simp only [evaluateTerms] at h ⊢
      obtain ⟨⟨v, c⟩, hv, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨vs, d⟩, hl, h⟩ := Option.bind_eq_some_iff.1 h
      rw [ih _ hv]
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [ihl _ hl]
      simp only [Option.bind_some]
      simpa using h)
  exact ⟨h.1, h.2.2, h.2.1⟩

section Mono

variable {P : MachineProgram}

theorem eval_le {n m : ℕ} (h : n ≤ m) {env : List MachineValue} {t : Term} {r : MachineValue × ℕ}
    (he : evaluateTerm P n env t = some r) : evaluateTerm P m env t = some r := by
  induction m, h using Nat.le_induction with
  | base => exact he
  | succ m _ ih => exact (eval_mono P).1 _ _ _ _ ih

theorem evalList_le {n m : ℕ} (h : n ≤ m) {env : List MachineValue} {ts : List Term} {r : List MachineValue × ℕ}
    (he : evaluateTerms P n env ts = some r) : evaluateTerms P m env ts = some r := by
  induction m, h using Nat.le_induction with
  | base => exact he
  | succ m _ ih => exact (eval_mono P).2.1 _ _ _ _ ih

theorem evalBody_le {n m : ℕ} (h : n ≤ m) {f : ℕ} {vs : List MachineValue} {r : MachineValue × ℕ}
    (he : evaluateFunctionBody P n f vs = some r) : evaluateFunctionBody P m f vs = some r := by
  induction m, h using Nat.le_induction with
  | base => exact he
  | succ m _ ih => exact (eval_mono P).2.2 _ _ _ _ ih

end Mono

/-! ## One rule per construct -/

namespace Runs

variable {P : MachineProgram} {env : List MachineValue}

theorem var {i : ℕ} {v : MachineValue} (h : env[i]? = some v) : Runs P env (.position i) v 1 :=
  ⟨0, by simp [evaluateTerm, h]⟩

theorem val (v : MachineValue) : Runs P env (.literal v) v 1 := ⟨0, by simp [evaluateTerm]⟩

theorem op {o : PrimitiveOperation} {ts : List Term} {vs : List MachineValue} {v : MachineValue} {c d : ℕ}
    (h : RunsList P env ts vs c) (ho : o.apply vs = some (v, d)) :
    Runs P env (.primitive o ts) v (c + d) := by
  obtain ⟨n, h⟩ := h
  exact ⟨n, by simp [evaluateTerm, h, ho]⟩

theorem ctor {k : ℕ} {ts : List Term} {vs : List MachineValue} {c : ℕ} (h : RunsList P env ts vs c) :
    Runs P env (.constructor k ts) (.constructor k vs) (c + vs.length + 1) := by
  obtain ⟨n, h⟩ := h
  exact ⟨n, by simp [evaluateTerm, h]⟩

theorem field {i k : ℕ} {t : Term} {fs : List MachineValue} {v : MachineValue} {c : ℕ}
    (h : Runs P env t (.constructor k fs) c) (hi : fs[i]? = some v) :
    Runs P env (.field i t) v (c + 1) := by
  obtain ⟨n, h⟩ := h
  exact ⟨n, by simp [evaluateTerm, h, hi]⟩

theorem case {t : Term} {alts : List Term} {ars : List ℕ} {k : ℕ} {fs : List MachineValue} {a : Term}
    {v : MachineValue} {c d : ℕ} (h : Runs P env t (.constructor k fs) c) (ha : alts[k]? = some a)
    (har : ars[k]? = some fs.length) (hb : Runs P (fs ++ env) a v d) :
    Runs P env (.case t alts ars) v (c + d + fs.length + 1) := by
  obtain ⟨n, h⟩ := h
  obtain ⟨m, hb⟩ := hb
  refine ⟨max n m, ?_⟩
  simp [evaluateTerm_case, eval_le (le_max_left n m) h, ha, har, eval_le (le_max_right n m) hb]

/-- `case` on a constructor without fields. -/
theorem case0 {t : Term} {alts : List Term} {ars : List ℕ} {k : ℕ} {a : Term} {v : MachineValue}
    {c d : ℕ} (h : Runs P env t (.constructor k []) c) (ha : alts[k]? = some a)
    (har : ars[k]? = some 0) (hb : Runs P env a v d) : Runs P env (.case t alts ars) v (c + d + 1) :=
  case h ha har hb

/-- `case`, the fields' count `m` added to the alternative's price. -/
theorem caseAt {t : Term} {alts : List Term} {ars : List ℕ} {k : ℕ} {fs : List MachineValue} {a : Term}
    {v : MachineValue} {c d m : ℕ} (h : Runs P env t (.constructor k fs) c) (ha : alts[k]? = some a)
    (har : ars[k]? = some m) (hb : Runs P (fs ++ env) a v d) (hm : fs.length = m) :
    Runs P env (.case t alts ars) v (c + (d + m) + 1) := by
  have := case h ha (hm ▸ har) hb
  rw [hm] at this
  rw [show c + (d + m) + 1 = c + d + m + 1 by omega]; exact this

theorem letIn {t b : Term} {v w : MachineValue} {c d : ℕ} (h : Runs P env t v c)
    (hb : Runs P (v :: env) b w d) : Runs P env (.letIn t b) w (c + d + 1) := by
  obtain ⟨n, h⟩ := h
  obtain ⟨m, hb⟩ := hb
  refine ⟨max n m, ?_⟩
  simp [evaluateTerm, eval_le (le_max_left n m) h, eval_le (le_max_right n m) hb]

theorem call {f : ℕ} {ts : List Term} {vs : List MachineValue} {w : MachineValue} {c d : ℕ}
    (h : RunsList P env ts vs c) (hb : RunsBody P f vs w d) :
    Runs P env (.call f ts) w (c + d + 1) := by
  obtain ⟨n, h⟩ := h
  obtain ⟨m, hb⟩ := hb
  refine ⟨max n m, ?_⟩
  simp [evaluateTerm, evalList_le (le_max_left n m) h, evalBody_le (le_max_right n m) hb]

theorem closure {f : ℕ} {ts : List Term} {vs : List MachineValue} {c : ℕ} (h : RunsList P env ts vs c) :
    Runs P env (.closure f ts) (.closure f vs) (c + vs.length + 1) := by
  obtain ⟨n, h⟩ := h
  exact ⟨n, by simp [evaluateTerm, h]⟩

theorem applyClosure {t : Term} {ts : List Term} {f : ℕ} {us vs : List MachineValue} {w : MachineValue} {c d e : ℕ}
    (h : Runs P env t (.closure f us) c) (hl : RunsList P env ts vs d)
    (hb : RunsBody P f (us ++ vs) w e) : Runs P env (.applyClosure t ts) w (c + d + e + us.length + 1) := by
  obtain ⟨n, h⟩ := h
  obtain ⟨m, hl⟩ := hl
  obtain ⟨k, hb⟩ := hb
  refine ⟨max n (max m k), ?_⟩
  simp [evaluateTerm, eval_le (show n ≤ max n (max m k) by omega) h,
    evalList_le (show m ≤ max n (max m k) by omega) hl,
    evalBody_le (show k ≤ max n (max m k) by omega) hb]

theorem cost_eq {t : Term} {v : MachineValue} {c c' : ℕ} (h : Runs P env t v c) (hc : c = c') :
    Runs P env t v c' := hc ▸ h

end Runs

theorem RunsList.nil {P : MachineProgram} {env : List MachineValue} : RunsList P env [] [] 0 := ⟨0, by simp [evaluateTerms]⟩

theorem RunsList.cons {P : MachineProgram} {env : List MachineValue} {t : Term} {ts : List Term} {v : MachineValue}
    {vs : List MachineValue} {c d : ℕ} (h : Runs P env t v c) (hl : RunsList P env ts vs d) :
    RunsList P env (t :: ts) (v :: vs) (c + d) := by
  obtain ⟨n, h⟩ := h
  obtain ⟨m, hl⟩ := hl
  refine ⟨max n m, ?_⟩
  simp [evaluateTerms, eval_le (le_max_left n m) h, evalList_le (le_max_right n m) hl]

theorem RunsBody.intro {P : MachineProgram} {f : ℕ} {b : Term} {vs : List MachineValue} {v : MachineValue} {c : ℕ}
    (hf : P[f]? = some b) (h : Runs P vs b v c) : RunsBody P f vs v c := by
  obtain ⟨n, h⟩ := h
  exact ⟨n + 1, by simp [evaluateFunctionBody, hf, h]⟩

/-! ## The price bounds the fuel -/

/-- A run of price `c` needs at most `c` nested calls. -/
theorem eval_fuel (P : MachineProgram) :
    (∀ n env t v c, evaluateTerm P n env t = some (v, c) → evaluateTerm P c env t = some (v, c)) ∧
    (∀ n env ts vs c, evaluateTerms P n env ts = some (vs, c) → evaluateTerms P c env ts = some (vs, c)) ∧
    (∀ n f vs v c, evaluateFunctionBody P n f vs = some (v, c) → evaluateFunctionBody P (c + 1) f vs = some (v, c)) := by
  have h := evaluateTerm.mutual_induct P
    (fun n env t ↦ ∀ v c, evaluateTerm P n env t = some (v, c) → evaluateTerm P c env t = some (v, c))
    (fun n f vs ↦ ∀ v c, evaluateFunctionBody P n f vs = some (v, c) → evaluateFunctionBody P (c + 1) f vs = some (v, c))
    (fun n env ts ↦ ∀ vs c, evaluateTerms P n env ts = some (vs, c) → evaluateTerms P c env ts = some (vs, c))
    (fun _ _ _ v c h ↦ by simpa [evaluateTerm] using h)
    (fun _ _ _ v c h ↦ by simpa [evaluateTerm] using h)
    (fun n env o ts ih v c h ↦ by
      simp only [evaluateTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨vs, c₁, hl, w, d, ho, rfl, rfl⟩ := h
      simp [evaluateTerm, evalList_le (m := c₁ + d) (by omega) (ih _ _ hl), ho])
    (fun n env k ts ih v c h ↦ by
      simp only [evaluateTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨vs, c₁, hl, rfl, rfl⟩ := h
      simp [evaluateTerm, evalList_le (m := c₁ + vs.length + 1) (by omega) (ih _ _ hl)])
    (fun n env i t ih v c h ↦ by
      simp only [evaluateTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
      obtain ⟨w, c₁, hl, h⟩ := h
      cases w with
      | constructor k fs =>
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨x, hx, rfl, rfl⟩ := h
        simp [evaluateTerm, eval_le (m := c₁ + 1) (by omega) (ih _ _ hl), hx]
      | _ => simp at h)
    (fun n env t alts ars ih iha v c h ↦ by
      rw [evaluateTerm_case] at h
      obtain ⟨⟨w, c₁⟩, hl, h⟩ := Option.bind_eq_some_iff.1 h
      cases w with
      | constructor k fs =>
        simp only at h
        obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
        by_cases har : ars[k]? = some fs.length
        · rw [ite_eq_left_of_eq_true _ _ (eq_true har)] at h
          obtain ⟨⟨w', d⟩, hb, h⟩ := Option.map_eq_some_iff.1 h
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hb' := iha k fs a ha _ _ hb
          rw [evaluateTerm_case]
          simp [eval_le (m := c₁ + d + fs.length + 1) (by omega) (ih _ _ hl), ha, har,
            eval_le (m := c₁ + d + fs.length + 1) (by omega) hb']
        · rw [ite_eq_right_of_eq_false _ _ (eq_false har)] at h; exact absurd h (by simp)
      | _ => simp at h)
    (fun n env t b ih ihb v c h ↦ by
      simp only [evaluateTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨w, c₁, hl, w', d, hb, rfl, rfl⟩ := h
      simp [evaluateTerm, eval_le (m := c₁ + d + 1) (by omega) (ih _ _ hl),
        eval_le (m := c₁ + d + 1) (by omega) (ihb _ _ _ hb)])
    (fun n env f ts ih ihb v c h ↦ by
      simp only [evaluateTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨vs, c₁, hl, w, d, hb, rfl, rfl⟩ := h
      simp [evaluateTerm, evalList_le (m := c₁ + d + 1) (by omega) (ih _ _ hl),
        evalBody_le (m := c₁ + d + 1) (by omega) (ihb _ _ _ hb)])
    (fun n env f ts ih v c h ↦ by
      simp only [evaluateTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨vs, c₁, hl, rfl, rfl⟩ := h
      simp [evaluateTerm, evalList_le (m := c₁ + vs.length + 1) (by omega) (ih _ _ hl)])
    (fun n env t ts ih ihl ihb v c h ↦ by
      simp only [evaluateTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
      obtain ⟨g, c₁, hg, vs, d, hl, h⟩ := h
      cases g with
      | closure f us =>
        simp only [Option.bind_eq_some_iff, Prod.exists, Option.pure_def, Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨w, e, hb, rfl, rfl⟩ := h
        simp [evaluateTerm, eval_le (m := c₁ + d + e + us.length + 1) (by omega) (ih _ _ hg),
          evalList_le (m := c₁ + d + e + us.length + 1) (by omega) (ihl _ _ hl),
          evalBody_le (m := c₁ + d + e + us.length + 1) (by omega) (ihb vs f us _ _ hb)]
      | _ => simp at h)
    (fun _ _ _ _ h ↦ by simp [evaluateFunctionBody] at h)
    (fun n f vs b hb ih v c h ↦ by
      simp only [evaluateFunctionBody, hb] at h ⊢
      exact ih _ _ h)
    (fun n f vs hb v c h ↦ by simp [evaluateFunctionBody, hb] at h)
    (fun _ _ vs c h ↦ by simpa [evaluateTerms] using h)
    (fun n env t ts ih ihl vs c h ↦ by
      simp only [evaluateTerms, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨v, c₁, hv, vs', d, hl, rfl, rfl⟩ := h
      simp [evaluateTerms, eval_le (m := c₁ + d) (by omega) (ih _ _ hv),
        evalList_le (m := c₁ + d) (by omega) (ihl _ _ hl)])
  exact ⟨h.1, h.2.2, h.2.1⟩

/-- **A run within the budget, of a program within the size bound, outputs its value.** -/
theorem outputWithin_of_runs {P : MachineProgram} {s : ℕ} {x v : MachineValue} {c b : ℕ}
    (hs : MachineProgram.size P ≤ s) (h : RunsBody P 0 [x] v c) (hc : c ≤ b) : outputWithin P s b x = some v := by
  obtain ⟨n, h⟩ := h
  have := evalBody_le (show c + 1 ≤ b + 1 by omega) ((eval_fuel P).2.2 _ _ _ _ _ h)
  simp [outputWithin, runMachineProgram, this, hc, hs]

end

end LeanVM.Cost

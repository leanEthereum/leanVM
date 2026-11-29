module

public import LeanVM.Cost.Machine

/-!
# Runs of the cost machine

`Runs P env t v c`: the term `t` evaluates in `env` to `v` at price `c`, for some fuel. More fuel
never changes a run that succeeds (`eval_mono`), so runs compose: one rule per construct
(`Runs.var`, `Runs.op`, `Runs.call`, …), the steps the compiler's proofs chain.
-/

namespace LeanVM.Cost

@[expose] public section

/-! ## Limbs -/

/-- A word-sized number is one limb. -/
theorem limbs_of_lt {n : ℕ} (h : n < 2 ^ 64) : limbCount n = 1 := by
  unfold limbCount Machine.limbs
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  · have := (Nat.log2_lt (Nat.pos_iff_ne_zero.1 hn)).2 h
    omega

theorem one_le_limbs (n : ℕ) : 1 ≤ limbCount n := by unfold limbCount Machine.limbs; omega

/-- At most `L` limbs: below `2^(64 L)`. -/
theorem limbs_le_iff {n L : ℕ} (hL : 1 ≤ L) : limbCount n ≤ L ↔ n < 2 ^ (64 * L) := by
  unfold limbCount Machine.limbs
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.log2_zero, Nat.zero_div, Nat.zero_add, hL, Nat.two_pow_pos]
  · rw [← Nat.log2_lt (Nat.pos_iff_ne_zero.1 hn)]; omega

theorem lt_two_pow_limbs (n : ℕ) : n < 2 ^ (64 * limbCount n) :=
  (limbs_le_iff (one_le_limbs n)).1 le_rfl

theorem limbs_mono {a b : ℕ} (h : a ≤ b) : limbCount a ≤ limbCount b :=
  (limbs_le_iff (one_le_limbs b)).2 (Nat.lt_of_le_of_lt h (lt_two_pow_limbs b))

/-- Two limbs: from `2^64` to below `2^128`. -/
theorem limbs_two {n : ℕ} (h : 2 ^ 64 ≤ n) (h' : n < 2 ^ 128) : limbCount n = 2 := by
  have h2 := (limbs_le_iff (n := n) (L := 2) (by omega)).2 h'
  have h1 : ¬ limbCount n ≤ 1 := fun e ↦ absurd ((limbs_le_iff (L := 1) le_rfl).1 e) (by omega)
  omega

theorem limbs_le_max_left {r a : ℕ} {b : ℕ} (h : r ≤ a) :
    limbCount r ≤ max (limbCount a) (limbCount b) :=
  Nat.le_trans (limbs_mono h) (Nat.le_max_left _ _)

theorem limbs_le_mul_left {r a : ℕ} {b : ℕ} (h : r ≤ a) : limbCount r ≤ limbCount a * limbCount b :=
  Nat.le_trans (limbs_mono h) (Nat.le_mul_of_pos_right _ (one_le_limbs b))

theorem limbs_or_le (a b : ℕ) : limbCount (a ||| b) ≤ max (limbCount a) (limbCount b) := by
  have hL : 1 ≤ max (limbCount a) (limbCount b) := Nat.le_trans (one_le_limbs a) (Nat.le_max_left _ _)
  refine (limbs_le_iff hL).2 (Nat.or_lt_two_pow ?_ ?_)
  · exact Nat.lt_of_lt_of_le (lt_two_pow_limbs a)
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (Nat.le_max_left _ _)))
  · exact Nat.lt_of_lt_of_le (lt_two_pow_limbs b)
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (Nat.le_max_right _ _)))

theorem limbs_xor_le (a b : ℕ) : limbCount (a ^^^ b) ≤ max (limbCount a) (limbCount b) := by
  have hL : 1 ≤ max (limbCount a) (limbCount b) := Nat.le_trans (one_le_limbs a) (Nat.le_max_left _ _)
  refine (limbs_le_iff hL).2 (Nat.xor_lt_two_pow ?_ ?_)
  · exact Nat.lt_of_lt_of_le (lt_two_pow_limbs a)
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (Nat.le_max_left _ _)))
  · exact Nat.lt_of_lt_of_le (lt_two_pow_limbs b)
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (Nat.le_max_right _ _)))

theorem max_limbs_one (n : ℕ) : max (limbCount n) 1 = limbCount n := Nat.max_eq_left (one_le_limbs n)

theorem max_one_limbs (n : ℕ) : max 1 (limbCount n) = limbCount n := Nat.max_eq_right (one_le_limbs n)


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

/-- The program holds the bodies `l` at their indices. -/
def Includes (P : MachineProgram) (l : List (ℕ × Term)) : Prop := ∀ p ∈ l, P[p.1]? = some p.2

theorem Includes.get {P : MachineProgram} {l : List (ℕ × Term)} (h : Includes P l) {i : ℕ} {b : Term}
    (hm : (i, b) ∈ l) : P[i]? = some b := h _ hm

theorem Includes.mono {P : MachineProgram} {l l' : List (ℕ × Term)} (h : Includes P l)
    (hl : ∀ p ∈ l', p ∈ l) : Includes P l' := fun p hp ↦ h p (hl p hp)

theorem Includes.ofForall {P : MachineProgram} {l l' : List (ℕ × Term)} (h : Includes P l)
    (hl : List.Forall (· ∈ l) l') : Includes P l' :=
  h.mono fun _ hp ↦ List.forall_iff_forall_mem.1 hl _ hp

/-- `Includes` of a sublist (the dependency lists are sorted by index: a callee's is a sublist of
its caller's, proved by constructors alone). -/
theorem Includes.ofSublist {P : MachineProgram} {l l' : List (ℕ × Term)} (h : Includes P l)
    (hs : List.Sublist l' l) : Includes P l' :=
  h.mono fun _ hp ↦ hs.subset hp

/-- The program holding the bodies `l` at their indices (the last body given an index wins), the
other entries a literal `0`. -/
def MachineProgram.ofList (l : List (ℕ × Term)) : MachineProgram :=
  let n := (l.map (·.1)).foldr max 0 + 1
  l.foldl (fun P p ↦ P.setIfInBounds p.1 p.2) (Array.replicate n (.literal (.nat 0)))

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

module

public import LeanVM.Ram.Rules.CoreCall
public import LeanVM.Ram.Rules.CoreData

/-!
# Rules: variables, literals, `let`, constructors, fields, matches, calls, closures

`Cost/Rules.lean`'s rules of the same names, over the new judgment (`LeanVM.Ram.Rule`, the
compiler's rule table switching namespace): the same hypotheses and terms, the prices sums of
named `Price`s. A leaf costs `0` (`1` before), a constructor of `n` fields `Price.ctor n`, a field
`Price.field`, a `let` `Price.letIn`, a `case` `Price.fields n + Price.case` (`n` the taken
alternative's fields), a call `Price.call n`, a closure applied `Price.apply n` and its captured
values through `RunsApp`. Each proof is the old one from the core rules (`Ram/Rules/Core*.lean`).

A rule that binds (`let`, a match, `if`) is stated over `RunsS` first (`letInS`, `caseListS`, …):
the dictionary threaded from the scrutinee into the branches, each ending with its own, as a
function taking a dictionary compiles. Its form over `Runs` follows at every dictionary.
-/

namespace LeanVM.Ram.Rule

open LeanVM.Cost (MachineValue MachineProgram Term MachineEncoding encodeValue)

@[expose] public section

variable {P : MachineProgram} {env : List MachineValue} {α β γ : Type} [MachineEncoding α]
  [MachineEncoding β] [MachineEncoding γ]

/-! ## Leaves -/

theorem var {i : ℕ} {x : α} (h : env[i]? = some (encodeValue x)) :
    Runs P env (.position i) (encodeValue x) 0 := Runs.var h

/-- A raw value of the environment (a function parameter's closure). -/
theorem rawVar {i : ℕ} {v : MachineValue} (h : env[i]? = some v) : Runs P env (.position i) v 0 :=
  Runs.var h

theorem natLit (n : ℕ) : Runs P env (.literal (.nat n)) (encodeValue n) 0 := Runs.val _

theorem boolLit (b : Bool) : Runs P env (.literal (MachineValue.ofBool b)) (encodeValue b) 0 :=
  Runs.val _

/-! ## `let` -/

theorem letInS {d₀ d₁ d₂ : Dict} {t b : Term} {v : α} {f : α → β} {c : ℕ} {e : α → ℕ}
    (h : RunsS P env d₀ t (encodeValue v) d₁ c)
    (hb : ∀ x, x = v → RunsS P (encodeValue x :: env) d₁ b (encodeValue (f x)) d₂ (e x)) :
    RunsS P env d₀ (.letIn t b) (encodeValue (f v)) d₂ (c + e v + Price.letIn) :=
  RunsS.letIn h (hb v rfl)

theorem letIn {t b : Term} {v : α} {f : α → β} {c : ℕ} {d : α → ℕ}
    (h : Runs P env t (encodeValue v) c)
    (hb : ∀ x, x = v → Runs P (encodeValue x :: env) b (encodeValue (f x)) (d x)) :
    Runs P env (.letIn t b) (encodeValue (f v)) (c + d v + Price.letIn) :=
  fun d₀ ↦ letInS (h d₀) fun x hx ↦ hb x hx d₀

/-- `let`, the body run with the value itself in front of the environment. -/
theorem letVS {d₀ d₁ d₂ : Dict} {t b : Term} {v : α} {w : β} {c e : ℕ}
    (h : RunsS P env d₀ t (encodeValue v) d₁ c)
    (hb : RunsS P (encodeValue v :: env) d₁ b (encodeValue w) d₂ e) :
    RunsS P env d₀ (.letIn t b) (encodeValue w) d₂ (c + e + Price.letIn) :=
  RunsS.letIn h hb

theorem letV {t b : Term} {v : α} {w : β} {c d : ℕ} (h : Runs P env t (encodeValue v) c)
    (hb : Runs P (encodeValue v :: env) b (encodeValue w) d) :
    Runs P env (.letIn t b) (encodeValue w) (c + d + Price.letIn) :=
  Runs.letIn h hb

/-! ## Constructors and fields -/

theorem none : Runs P env (.constructor 0 []) (encodeValue (none : Option α)) 0 := Runs.tag 0

theorem some {t : Term} {a : α} {c : ℕ} (h : Runs P env t (encodeValue a) c) :
    Runs P env (.constructor 1 [t]) (encodeValue (some a)) (c + Price.ctor 1) :=
  (Runs.ctor (List.cons_ne_nil _ _) (RunsList.cons h RunsList.nil)).of_eq rfl

theorem nil : Runs P env (.constructor 0 []) (encodeValue ([] : List α)) 0 := Runs.tag 0

theorem cons {t u : Term} {a : α} {l : List α} {c d : ℕ} (h : Runs P env t (encodeValue a) c)
    (hl : Runs P env u (encodeValue l) d) :
    Runs P env (.constructor 1 [t, u]) (encodeValue (a :: l)) (c + d + Price.ctor 2) :=
  (Runs.ctor (List.cons_ne_nil _ _) (RunsList.cons h (RunsList.cons hl RunsList.nil))).of_eq rfl

theorem pair {t u : Term} {a : α} {b : β} {c d : ℕ} (h : Runs P env t (encodeValue a) c)
    (hb : Runs P env u (encodeValue b) d) :
    Runs P env (.constructor 0 [t, u]) (encodeValue (a, b)) (c + d + Price.ctor 2) :=
  (Runs.ctor (List.cons_ne_nil _ _) (RunsList.cons h (RunsList.cons hb RunsList.nil))).of_eq rfl

theorem fst {t : Term} {p : α × β} {c : ℕ} (h : Runs P env t (encodeValue p) c) :
    Runs P env (.field 0 t) (encodeValue p.1) (c + Price.field) :=
  Runs.field (k := 0) (fs := [encodeValue p.1, encodeValue p.2]) h rfl

theorem snd {t : Term} {p : α × β} {c : ℕ} (h : Runs P env t (encodeValue p) c) :
    Runs P env (.field 1 t) (encodeValue p.2) (c + Price.field) :=
  Runs.field (k := 0) (fs := [encodeValue p.1, encodeValue p.2]) h rfl

/-! ## Matches

Each branch ends with its own dictionary, the match's the match of theirs; over `Runs`, every
branch leaves it alone. A value holding the dictionary (`Dict × β`) ends with its first component
(`iteP`, `diteP`, `condP`): a match of pairs, the pair's. -/

theorem caseOptionS {d₀ d₁ d₂ : Dict} {d₃ : α → Dict} {t a b : Term} {o : Option α} {e₀ : β}
    {e₁ : α → β} {c c₀ : ℕ} {c₁ : α → ℕ} (h : RunsS P env d₀ t (encodeValue o) d₁ c)
    (h₀ : o = .none → RunsS P env d₁ a (encodeValue e₀) d₂ c₀)
    (h₁ : ∀ x, o = .some x →
      RunsS P (encodeValue x :: env) d₁ b (encodeValue (e₁ x)) (d₃ x) (c₁ x)) :
    RunsS P env d₀ (.case t [a, b] [0, 1])
      (encodeValue (Option.casesOn (motive := fun _ ↦ β) o e₀ e₁))
      (Option.casesOn (motive := fun _ ↦ Dict) o d₂ d₃)
      (c + Option.casesOn (motive := fun _ ↦ ℕ) o c₀ (fun x ↦ c₁ x + Price.fields 1) +
        Price.case) := by
  cases o with
  | none => exact (RunsS.case (k := 0) (fs := []) h rfl rfl (h₀ rfl)).of_eq rfl
  | some x =>
    exact (RunsS.case (k := 1) (fs := [encodeValue x]) h rfl rfl (h₁ x rfl)).of_eq
      (by rw [← Nat.add_assoc]; rfl)

theorem caseOption {t a b : Term} {o : Option α} {e₀ : β} {e₁ : α → β} {c c₀ : ℕ} {c₁ : α → ℕ}
    (h : Runs P env t (encodeValue o) c) (h₀ : o = .none → Runs P env a (encodeValue e₀) c₀)
    (h₁ : ∀ x, o = .some x → Runs P (encodeValue x :: env) b (encodeValue (e₁ x)) (c₁ x)) :
    Runs P env (.case t [a, b] [0, 1]) (encodeValue (Option.casesOn (motive := fun _ ↦ β) o e₀ e₁))
      (c + Option.casesOn (motive := fun _ ↦ ℕ) o c₀ (fun x ↦ c₁ x + Price.fields 1) +
        Price.case) :=
  fun d ↦ (caseOptionS (h d) (fun ho ↦ h₀ ho d) fun x ho ↦ h₁ x ho d).of_dict
    (by cases o <;> rfl)

theorem caseListS {d₀ d₁ d₂ : Dict} {d₃ : α → List α → Dict} {t a b : Term} {l : List α}
    {e₀ : β} {e₁ : α → List α → β} {c c₀ : ℕ} {c₁ : α → List α → ℕ}
    (h : RunsS P env d₀ t (encodeValue l) d₁ c)
    (h₀ : l = [] → RunsS P env d₁ a (encodeValue e₀) d₂ c₀)
    (h₁ : ∀ x xs, l = x :: xs → RunsS P (encodeValue x :: encodeValue xs :: env) d₁ b
      (encodeValue (e₁ x xs)) (d₃ x xs) (c₁ x xs)) :
    RunsS P env d₀ (.case t [a, b] [0, 2])
      (encodeValue (List.casesOn (motive := fun _ ↦ β) l e₀ e₁))
      (List.casesOn (motive := fun _ ↦ Dict) l d₂ d₃)
      (c + List.casesOn (motive := fun _ ↦ ℕ) l c₀ (fun x xs ↦ c₁ x xs + Price.fields 2) +
        Price.case) := by
  cases l with
  | nil => exact (RunsS.case (k := 0) (fs := []) h rfl rfl (h₀ rfl)).of_eq rfl
  | cons x xs =>
    exact (RunsS.case (k := 1) (fs := [encodeValue x, encodeValue xs]) h rfl rfl
      (h₁ x xs rfl)).of_eq (by rw [← Nat.add_assoc]; rfl)

theorem caseList {t a b : Term} {l : List α} {e₀ : β} {e₁ : α → List α → β} {c c₀ : ℕ}
    {c₁ : α → List α → ℕ} (h : Runs P env t (encodeValue l) c)
    (h₀ : l = [] → Runs P env a (encodeValue e₀) c₀)
    (h₁ : ∀ x xs, l = x :: xs →
      Runs P (encodeValue x :: encodeValue xs :: env) b (encodeValue (e₁ x xs)) (c₁ x xs)) :
    Runs P env (.case t [a, b] [0, 2]) (encodeValue (List.casesOn (motive := fun _ ↦ β) l e₀ e₁))
      (c + List.casesOn (motive := fun _ ↦ ℕ) l c₀ (fun x xs ↦ c₁ x xs + Price.fields 2) +
        Price.case) :=
  fun d ↦ (caseListS (h d) (fun hl ↦ h₀ hl d) fun x xs hl ↦ h₁ x xs hl d).of_dict
    (by cases l <;> rfl)

theorem casePairS {d₀ d₁ : Dict} {d₂ : α → β → Dict} {t b : Term} {p : α × β} {e : α → β → γ}
    {c : ℕ} {c₁ : α → β → ℕ} (h : RunsS P env d₀ t (encodeValue p) d₁ c)
    (h₁ : ∀ x y, p = (x, y) → RunsS P (encodeValue x :: encodeValue y :: env) d₁ b
      (encodeValue (e x y)) (d₂ x y) (c₁ x y)) :
    RunsS P env d₀ (.case t [b] [2]) (encodeValue (Prod.casesOn (motive := fun _ ↦ γ) p e))
      (Prod.casesOn (motive := fun _ ↦ Dict) p d₂)
      (c + Prod.casesOn (motive := fun _ ↦ ℕ) p c₁ + Price.fields 2 + Price.case) := by
  obtain ⟨x, y⟩ := p
  exact RunsS.case (k := 0) (fs := [encodeValue x, encodeValue y]) h rfl rfl (h₁ x y rfl)

theorem casePair {t b : Term} {p : α × β} {e : α → β → γ} {c : ℕ} {c₁ : α → β → ℕ}
    (h : Runs P env t (encodeValue p) c)
    (h₁ : ∀ x y, p = (x, y) →
      Runs P (encodeValue x :: encodeValue y :: env) b (encodeValue (e x y)) (c₁ x y)) :
    Runs P env (.case t [b] [2]) (encodeValue (Prod.casesOn (motive := fun _ ↦ γ) p e))
      (c + Prod.casesOn (motive := fun _ ↦ ℕ) p c₁ + Price.fields 2 + Price.case) :=
  fun d ↦ casePairS (h d) fun x y hp ↦ h₁ x y hp d

theorem iteS {d₀ d₁ da db : Dict} {tc ta tb : Term} {p : Prop} [Decidable p] {a b : α}
    {c ca cb : ℕ} (h : RunsS P env d₀ tc (encodeValue (decide p)) d₁ c)
    (ha : p → RunsS P env d₁ ta (encodeValue a) da ca)
    (hb : ¬p → RunsS P env d₁ tb (encodeValue b) db cb) :
    RunsS P env d₀ (.case tc [tb, ta] [0, 0]) (encodeValue (if p then a else b))
      (if p then da else db) (c + (if p then ca else cb) + Price.case) := by
  by_cases hp : p
  · rw [decide_eq_true hp] at h
    simp only [ite_eq_left hp]
    exact (RunsS.case (k := 1) (fs := []) h rfl rfl (ha hp)).of_eq rfl
  · rw [decide_eq_false hp] at h
    simp only [ite_eq_right hp]
    exact (RunsS.case (k := 0) (fs := []) h rfl rfl (hb hp)).of_eq rfl

theorem iteP {d₀ d₁ : Dict} {tc ta tb : Term} {p : Prop} [Decidable p] {a b : Dict × β}
    {c ca cb : ℕ} (h : RunsS P env d₀ tc (encodeValue (decide p)) d₁ c)
    (ha : p → RunsS P env d₁ ta (encodeValue a) a.1 ca)
    (hb : ¬p → RunsS P env d₁ tb (encodeValue b) b.1 cb) :
    RunsS P env d₀ (.case tc [tb, ta] [0, 0]) (encodeValue (if p then a else b))
      (if p then a else b).1 (c + (if p then ca else cb) + Price.case) :=
  (iteS h ha hb).of_dict (apply_ite Prod.fst p a b).symm

theorem ite {tc ta tb : Term} {p : Prop} [Decidable p] {a b : α} {c ca cb : ℕ}
    (h : Runs P env tc (encodeValue (decide p)) c) (ha : p → Runs P env ta (encodeValue a) ca)
    (hb : ¬p → Runs P env tb (encodeValue b) cb) :
    Runs P env (.case tc [tb, ta] [0, 0]) (encodeValue (if p then a else b))
      (c + (if p then ca else cb) + Price.case) :=
  fun d ↦ (iteS (h d) (fun hp ↦ ha hp d) fun hp ↦ hb hp d).of_dict (ite_self d)

theorem diteS {d₀ d₁ : Dict} {tc ta tb : Term} {p : Prop} [Decidable p] {da : p → Dict}
    {db : ¬p → Dict} {a : p → α} {b : ¬p → α} {c : ℕ} {ca : p → ℕ} {cb : ¬p → ℕ}
    (h : RunsS P env d₀ tc (encodeValue (decide p)) d₁ c)
    (ha : ∀ hp : p, RunsS P env d₁ ta (encodeValue (a hp)) (da hp) (ca hp))
    (hb : ∀ hp : ¬p, RunsS P env d₁ tb (encodeValue (b hp)) (db hp) (cb hp)) :
    RunsS P env d₀ (.case tc [tb, ta] [0, 0]) (encodeValue (if hp : p then a hp else b hp))
      (if hp : p then da hp else db hp) (c + (if hp : p then ca hp else cb hp) + Price.case) := by
  by_cases hp : p
  · rw [decide_eq_true hp] at h
    simp only [dite_eq_left hp]
    exact (RunsS.case (k := 1) (fs := []) h rfl rfl (ha hp)).of_eq rfl
  · rw [decide_eq_false hp] at h
    simp only [dite_eq_right hp]
    exact (RunsS.case (k := 0) (fs := []) h rfl rfl (hb hp)).of_eq rfl

theorem diteP {d₀ d₁ : Dict} {tc ta tb : Term} {p : Prop} [Decidable p] {a : p → Dict × β}
    {b : ¬p → Dict × β} {c : ℕ} {ca : p → ℕ} {cb : ¬p → ℕ}
    (h : RunsS P env d₀ tc (encodeValue (decide p)) d₁ c)
    (ha : ∀ hp : p, RunsS P env d₁ ta (encodeValue (a hp)) (a hp).1 (ca hp))
    (hb : ∀ hp : ¬p, RunsS P env d₁ tb (encodeValue (b hp)) (b hp).1 (cb hp)) :
    RunsS P env d₀ (.case tc [tb, ta] [0, 0]) (encodeValue (if hp : p then a hp else b hp))
      (if hp : p then a hp else b hp).1 (c + (if hp : p then ca hp else cb hp) + Price.case) :=
  (diteS h ha hb).of_dict (apply_dite Prod.fst p a b).symm

theorem dite {tc ta tb : Term} {p : Prop} [Decidable p] {a : p → α} {b : ¬p → α} {c : ℕ}
    {ca : p → ℕ} {cb : ¬p → ℕ} (h : Runs P env tc (encodeValue (decide p)) c)
    (ha : ∀ hp : p, Runs P env ta (encodeValue (a hp)) (ca hp))
    (hb : ∀ hp : ¬p, Runs P env tb (encodeValue (b hp)) (cb hp)) :
    Runs P env (.case tc [tb, ta] [0, 0]) (encodeValue (if hp : p then a hp else b hp))
      (c + (if hp : p then ca hp else cb hp) + Price.case) :=
  fun d ↦ (diteS (h d) (fun hp ↦ ha hp d) fun hp ↦ hb hp d).of_dict
    (dite_eq_ite.trans (ite_self d))

theorem condS {d₀ d₁ da db : Dict} {tc ta tb : Term} {b : Bool} {x y : α} {c ca cb : ℕ}
    (h : RunsS P env d₀ tc (encodeValue b) d₁ c)
    (ha : b = true → RunsS P env d₁ ta (encodeValue x) da ca)
    (hb : b = false → RunsS P env d₁ tb (encodeValue y) db cb) :
    RunsS P env d₀ (.case tc [tb, ta] [0, 0]) (encodeValue (bif b then x else y))
      (bif b then da else db) (c + (bif b then ca else cb) + Price.case) := by
  cases b
  · exact (RunsS.case (k := 0) (fs := []) h rfl rfl (hb rfl)).of_eq rfl
  · exact (RunsS.case (k := 1) (fs := []) h rfl rfl (ha rfl)).of_eq rfl

theorem condP {d₀ d₁ : Dict} {tc ta tb : Term} {b : Bool} {x y : Dict × β} {c ca cb : ℕ}
    (h : RunsS P env d₀ tc (encodeValue b) d₁ c)
    (ha : b = true → RunsS P env d₁ ta (encodeValue x) x.1 ca)
    (hb : b = false → RunsS P env d₁ tb (encodeValue y) y.1 cb) :
    RunsS P env d₀ (.case tc [tb, ta] [0, 0]) (encodeValue (bif b then x else y))
      (bif b then x else y).1 (c + (bif b then ca else cb) + Price.case) :=
  (condS h ha hb).of_dict (Bool.apply_cond Prod.fst).symm

theorem cond {tc ta tb : Term} {b : Bool} {x y : α} {c ca cb : ℕ}
    (h : Runs P env tc (encodeValue b) c) (ha : b = true → Runs P env ta (encodeValue x) ca)
    (hb : b = false → Runs P env tb (encodeValue y) cb) :
    Runs P env (.case tc [tb, ta] [0, 0]) (encodeValue (bif b then x else y))
      (c + (bif b then ca else cb) + Price.case) :=
  fun d ↦ (condS (h d) (fun hb' ↦ ha hb' d) fun hb' ↦ hb hb' d).of_dict (Bool.cond_self b d)

/-! ## Booleans -/

/-- `a || b`, short-circuit. -/
theorem boolOr {t u : Term} {a b : Bool} {c d : ℕ} (h : Runs P env t (encodeValue a) c)
    (hb : a = false → Runs P env u (encodeValue b) d) :
    Runs P env (.case t [u, .constructor 1 []] [0, 0]) (encodeValue (a || b))
      (c + (if a then 0 else d) + Price.case) := by
  cases a
  · exact (Runs.case (k := 0) (fs := []) h rfl rfl (hb rfl)).of_eq rfl
  · exact (Runs.case (k := 1) (fs := []) h rfl rfl (Runs.tag 1)).of_eq rfl

/-- `a && b`, short-circuit. -/
theorem boolAnd {t u : Term} {a b : Bool} {c d : ℕ} (h : Runs P env t (encodeValue a) c)
    (hb : a = true → Runs P env u (encodeValue b) d) :
    Runs P env (.case t [.constructor 0 [], u] [0, 0]) (encodeValue (a && b))
      (c + (if a then d else 0) + Price.case) := by
  cases a
  · exact (Runs.case (k := 0) (fs := []) h rfl rfl (Runs.tag 0)).of_eq rfl
  · exact (Runs.case (k := 1) (fs := []) h rfl rfl (hb rfl)).of_eq rfl

theorem boolNot {t : Term} {a : Bool} {c : ℕ} (h : Runs P env t (encodeValue a) c) :
    Runs P env (.case t [.constructor 1 [], .constructor 0 []] [0, 0]) (encodeValue (!a))
      (c + Price.case) := by
  cases a
  · exact (Runs.case (k := 0) (fs := []) h rfl rfl (Runs.tag 1)).of_eq rfl
  · exact (Runs.case (k := 1) (fs := []) h rfl rfl (Runs.tag 0)).of_eq rfl

/-! ## Calls and closures -/

/-- A closure of function `j` with the values of `ts`. -/
theorem closure {j : ℕ} {ts : List Term} {vs : List MachineValue} {c : ℕ}
    (h : RunsList P env ts vs c) :
    Runs P env (.closure j ts) (.closure j vs) (c + Price.closure ts.length) := Runs.closure h

/-- A call of a function on the encodings of its arguments. -/
theorem call {f : ℕ} {ts : List Term} {vs : List MachineValue} {w : MachineValue} {c e : ℕ}
    (h : RunsList P env ts vs c) (hb : RunsBody P f vs w e) :
    Runs P env (.call f ts) w (c + e + Price.call ts.length) := Runs.call h hb

/-- A closure applied to the values of `ts`. -/
theorem applyClosure {t : Term} {ts : List Term} {g : MachineValue} {vs : List MachineValue}
    {w : MachineValue} {c e e' : ℕ} (h : Runs P env t g c) (hl : RunsList P env ts vs e)
    (ha : RunsApp P g vs w e') :
    Runs P env (.applyClosure t ts) w (c + e + e' + Price.apply ts.length) :=
  Runs.applyClosure h hl ha

end

end LeanVM.Ram.Rule

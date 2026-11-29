import LeanVM.Ram.Rules.Data
import LeanVM.Ram.Rules.Nat

/-!
# Tests: what the compiler emits on the RAM

By hand, the declarations `cost_compile` is to emit per function (T5a), on three small
functions: `f.costBody`, `f.costIdx`, `f.costDeps` as today; the price `f.price`, a Lean function
of the arguments (a function argument `g` brings its price `pg`); `f.price_eq`, its recurrence;
the branch equations; `f.costSpec`, the run at `f.price` from the rules.

* non-recursive (`double`): `f.price` is the folded sum of the rules' prices;
* recursive with `measure m` (`len`): `f.price` is `WellFounded.fix` on `m`, each recursive price
  guarded by `m y < m x` (true wherever the recursive call runs), `f.price_eq` by `fix_eq`, the
  spec by `RunsBody.induction`;
* a function argument (`twice`): the spec takes the argument's runs at its price `pg`
  (`RunsApp`), as a hypothesis on its closure `gv`.
-/

namespace LeanVMTests.Ram

open LeanVM.Cost (MachineValue MachineProgram Term Includes encodeValue)
open LeanVM.Ram

/-! ## Non-recursive -/

def double (n : ℕ) : ℕ := n + n

def double.costBody : Term := .primitive .add [.position 0, .position 0]
def double.costIdx : ℕ := 1
def double.costDeps : List (ℕ × Term) := [(double.costIdx, double.costBody)]

def double.price (n : ℕ) : ℕ := Price.op .add n n + Price.body

theorem double.costSpec (P : MachineProgram) (hP : Includes P double.costDeps) (n : ℕ) :
    RunsBody P double.costIdx [encodeValue n] (encodeValue (double n)) (double.price n) :=
  (RunsBody.intro (hP.get List.mem_cons_self) (Rule.natAdd (Rule.var rfl) (Rule.var rfl))).of_eq
    (by simp [double.price])

/-! ## Recursive -/

def len : List ℕ → ℕ
  | [] => 0
  | _ :: xs => len xs + 1

def len.costIdx : ℕ := 2
def len.costBody : Term :=
  .case (.position 0)
    [.literal (.nat 0), .primitive .add [.call len.costIdx [.position 1], .literal (.nat 1)]] [0, 2]
def len.costDeps : List (ℕ × Term) := [(len.costIdx, len.costBody)]

/-- The price, by `fix` on `List.length`: the recursive call's price guarded by its measure. -/
noncomputable def len.price : List ℕ → ℕ :=
  (invImage List.length Nat.lt_wfRel).wf.fix fun l pr ↦
    List.casesOn (motive := fun _ ↦ ℕ) l 0 (fun _ xs ↦
      (if h : xs.length < l.length then pr xs h else 0) + Price.call 1 +
        Price.op .add (len xs) 1 + Price.fields 2) + Price.case + Price.body

theorem len.price_eq (l : List ℕ) : len.price l =
    List.casesOn (motive := fun _ ↦ ℕ) l 0 (fun _ xs ↦
      (if xs.length < l.length then len.price xs else 0) + Price.call 1 +
        Price.op .add (len xs) 1 + Price.fields 2) + Price.case + Price.body := by
  rw [len.price, WellFounded.fix_eq]
  simp only [dite_eq_ite]

theorem len.price_nil : len.price [] = Price.case + Price.body := by
  rw [len.price_eq]; simp

theorem len.price_cons (x : ℕ) (xs : List ℕ) : len.price (x :: xs) =
    len.price xs + Price.call 1 + Price.op .add (len xs) 1 + Price.fields 2 + Price.case +
      Price.body := by
  rw [len.price_eq]; simp

theorem len.costSpec (P : MachineProgram) (hP : Includes P len.costDeps) :
    ∀ l, RunsBody P len.costIdx [encodeValue l] (encodeValue (len l)) (len.price l) := by
  refine RunsBody.induction List.length (fun l ↦ [encodeValue l]) (fun l ↦ encodeValue (len l))
    len.price fun l ih ↦ ?_
  have hb := hP.get List.mem_cons_self
  cases l with
  | nil =>
    exact (RunsBody.intro hb (Rule.caseList (l := ([] : List ℕ)) (e₁ := fun _ xs ↦ len xs + 1)
      (c₁ := fun _ _ ↦ 0) (Rule.var rfl) (fun _ ↦ Rule.natLit 0)
      (fun _ _ h ↦ nomatch h))).of_eq (by rw [len.price_nil]; simp)
  | cons x xs =>
    have hrec := Rule.natAdd (P := P)
      (env := [encodeValue x, encodeValue xs, encodeValue (x :: xs)])
      (Rule.call (RunsList.cons (Rule.var (i := 1) rfl) RunsList.nil) (ih xs (by simp)))
      (Rule.natLit 1)
    exact (RunsBody.intro hb (Rule.caseList (l := x :: xs) (e₀ := 0)
      (e₁ := fun _ ys ↦ len ys + 1)
      (c₀ := 0) (c₁ := fun _ _ ↦ len.price xs + Price.call 1 + Price.op .add (len xs) 1)
      (Rule.var rfl)
      (fun h ↦ nomatch h) (fun _ _ h ↦ by cases h; exact hrec.of_eq (by simp)))).of_eq
      (by rw [len.price_cons]; simp)

/-! ## A function argument -/

def twice (g : ℕ → ℕ) (n : ℕ) : ℕ := g (g n)

def twice.costIdx : ℕ := 3
def twice.costBody : Term :=
  .applyClosure (.position 0) [.applyClosure (.position 0) [.position 1]]
def twice.costDeps : List (ℕ × Term) := [(twice.costIdx, twice.costBody)]

/-- The price, `g`'s price `pg` a parameter. -/
def twice.price (g : ℕ → ℕ) (pg : ℕ → ℕ) (n : ℕ) : ℕ :=
  pg n + Price.apply 1 + pg (g n) + Price.apply 1 + Price.body

theorem twice.costSpec (P : MachineProgram) (hP : Includes P twice.costDeps) (g : ℕ → ℕ)
    (gv : MachineValue) (pg : ℕ → ℕ)
    (hg : ∀ a, RunsApp P gv [encodeValue a] (encodeValue (g a)) (pg a)) (n : ℕ) :
    RunsBody P twice.costIdx [gv, encodeValue n] (encodeValue (twice g n)) (twice.price g pg n) :=
  (RunsBody.intro (hP.get List.mem_cons_self)
    (Rule.applyClosure (Rule.rawVar rfl)
      (RunsList.cons (Rule.applyClosure (Rule.rawVar rfl) (RunsList.cons (Rule.var rfl)
        RunsList.nil) (hg n)) RunsList.nil) (hg (g n)))).of_eq
    (by simp [twice.price])

end LeanVMTests.Ram

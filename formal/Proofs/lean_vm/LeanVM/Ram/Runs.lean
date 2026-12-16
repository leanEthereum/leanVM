module

public import LeanVM.Ram.Compile
public import LeanVM.Ram.Dict
public import LeanVM.Ram.Price
public import LeanVM.Ram.Steps
import Mathlib.Order.Basic
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Basic

/-!
# Runs on the RAM

The one semantics of `Term`: its code (`compileTerm`) run on the statement's RAM. A run of `t` in
the environment `env` to `v` at price `c` (`Runs`) is a Hoare triple with a price on `t`'s code,
from any state where the invariants of `Ram/Defs.lean` hold with the heap below `heapCap`: the code
ends past itself with `v` in its destination, at most `c` spent. The runs that read or write the
dictionary (`RunsS`) also take it from `d` to `d'`.

* `RunsS P env d t v d' c`: a leaf (no code) has its operand hold `v` and leaves the dictionary
  alone; any other term's code runs (`RunsCode`).
* `RunsListS`: the terms' code in order, each value in its operand.
* `RunsBodyS P f d vs v d' c`: a call of function `f` on `vs`, from its entry to its return, its
  prologue and return included.
* `RunsAppS`: a closure applied, its captured values' copy (`Price.capture`) included.
* `Runs`, `RunsList`, `RunsBody`, `RunsApp`: the same, whatever the dictionary holds, which they
  leave alone.

Every run with code ends in a `RunPost` (its steps and price, the invariants, the frozen cells
kept, the heap's growth, the dictionary), then the facts of its kind: where the code ends, the
frame, the new frozen cells, the value.

**The dictionary** (`Dict`) is the memory above the heap: key `k` at `dictAddr k = (k + 1) <<<
(64·A)`, at least `heapCap`, `0` where never written (`DictOK`). Every other store is below
`heapCap`, so every construct but `dictSet` keeps it. In the machine's values, a dictionary is a
token, `dictToken`: its contents are the judgment's.

Every judgment is monotone in its price (`RunsS.mono`, …): the prices are upper bounds.
-/

namespace LeanVM.Ram

open LeanVM.Ram.Lang (MachineValue MachineProgram Term PrimitiveOperation MachineEncoding)
open LeanVM.CostMachine (Instruction Program State Op limbs)

@[expose] public section

/-! ## The dictionary in memory -/

/-- A dictionary's word in the machine's values: its contents are the judgment's. -/
def dictToken : MachineValue := .nat 0

instance : MachineEncoding Dict := ⟨fun _ ↦ dictToken⟩

/-- The cell of key `k`: above the heap, one per key. -/
def dictAddr (k : ℕ) : ℕ := (k + 1) <<< (64 * A)

/-- The memory holds the dictionary `d`. -/
def DictOK (m : ℕ → ℕ) (d : Dict) : Prop := ∀ k, m (dictAddr k) = d.get k

theorem heapCap_le_dictAddr (k : ℕ) : heapCap ≤ dictAddr k := by
  rw [dictAddr, Nat.shiftLeft_eq, heapCap]
  exact Nat.le_mul_of_pos_left _ (Nat.succ_pos k)

theorem dictAddr_injective : Function.Injective dictAddr := by
  intro k j h
  simp only [dictAddr, Nat.shiftLeft_eq] at h
  have := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) h
  omega

/-- The memory never written holds the empty dictionary. -/
theorem DictOK.empty : DictOK (fun _ ↦ 0) Dict.empty := fun _ ↦ rfl

/-- A write below `heapCap` keeps the dictionary. -/
theorem DictOK.update {m : ℕ → ℕ} {d : Dict} (h : DictOK m d) {x : ℕ} (hx : x < heapCap)
    (w : ℕ) : DictOK (Function.update m x w) d := fun k ↦ by
  rw [Function.update_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hx (heapCap_le_dictAddr k)))]
  exact h k

/-- `dictSet`'s write. -/
theorem DictOK.set {m : ℕ → ℕ} {d : Dict} (h : DictOK m d) (k w : ℕ) :
    DictOK (Function.update m (dictAddr k) w) (d.set k w) := fun j ↦ by
  by_cases hj : j = k
  · subst hj; simp
  · rw [Function.update_of_ne (dictAddr_injective.ne hj), Dict.get_set_of_ne _ _ hj]
    exact h j

/-! ## Scalars -/

/-- A scalar primitive's value on `a` and `b` (`none` for the others): `primBodyI`'s. -/
def scalarResult : PrimitiveOperation → ℕ → ℕ → Option MachineValue
  | .bitwiseAnd, a, b => some (.nat (a &&& b))
  | .bitwiseOr, a, b => some (.nat (a ||| b))
  | .bitwiseXor, a, b => some (.nat (a ^^^ b))
  | .shiftLeft, a, b => some (.nat (a <<< b))
  | .shiftRight, a, b => some (.nat (a >>> b))
  | .add, a, b => some (.nat (a + b))
  | .truncatedSubtract, a, b => some (.nat (a - b))
  | .equal, a, b => some (.ofBool (decide (a = b)))
  | .lessThan, a, b => some (.ofBool (decide (a < b)))
  | .multiply, a, b => some (.nat (a * b))
  | .divide, a, b => some (.nat (a / b))
  | .modulo, a, b => some (.nat (a % b))
  | .carrylessMultiply, a, b => some (.nat (CostMachine.carryless a b))
  | _, _, _ => none


/-! ## The end of a run -/

/-- **The end of a run** from `s` to `s'` at price `c`, the frozen cells from `D` to `D'`: the
program's steps, at most `c` spent, the input and output unchanged (`run`); the invariants, the
heap below `heapCap` (`inv`); `D`'s cells frozen with their values (`ext`); the heap pointer grown
by at most `(maxFrame + 2) · c` (`hp_le`, `hp_grow`); the dictionary `d'` in memory (`dict`). -/
structure RunPost (P : MachineProgram) (s s' : State) (D D' : ℕ → Prop) (d' : Dict) (c : ℕ) :
    Prop where
  run : StepsWithin (compile P) s s' c
  inv : Inv (layoutOf P) D' s' heapCap
  ext : Extends D D' s.m s'.m
  hp_le : s.m rHP ≤ s'.m rHP
  hp_grow : s'.m rHP ≤ s.m rHP + ((layoutOf P).maxFrame + 2) * c
  dict : DictOK s'.m d'

/-- The heap's room for a price leaves room for a smaller one. -/
theorem room_mono {h W c c' H : ℕ} (hc : c ≤ c') (hH : h + W * c' ≤ H) : h + W * c ≤ H :=
  Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left W hc) h) hH

namespace RunPost

variable {P : MachineProgram} {s s₁ s₂ : State} {D D₁ D₂ : ℕ → Prop} {d₁ d₂ : Dict} {c e : ℕ}

theorem mono (h : RunPost P s s₁ D D₁ d₁ c) (hc : c ≤ e) : RunPost P s s₁ D D₁ d₁ e :=
  { h with
    run := h.run.mono hc
    hp_grow := h.hp_grow.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _) }

theorem trans (h₁ : RunPost P s s₁ D D₁ d₁ c) (h₂ : RunPost P s₁ s₂ D₁ D₂ d₂ e) :
    RunPost P s s₂ D D₂ d₂ (c + e) where
  run := h₁.run.trans h₂.run
  inv := h₂.inv
  ext x hx := ⟨(h₂.ext x (h₁.ext x hx).1).1, (h₂.ext x (h₁.ext x hx).1).2.trans (h₁.ext x hx).2⟩
  hp_le := h₁.hp_le.trans h₂.hp_le
  hp_grow := by have := h₁.hp_grow; have := h₂.hp_grow; rw [Nat.mul_add]; omega
  dict := h₂.dict

/-- No step. -/
theorem refl (hI : Inv (layoutOf P) D s heapCap) (hd : DictOK s.m d₁) : RunPost P s s D D d₁ 0 :=
  ⟨.refl _ s, hI, fun _ hx ↦ ⟨hx, rfl⟩, le_rfl, Nat.le_add_right _ _, hd⟩

/-- A run that leaves the heap pointer where it was. -/
theorem keep (h : StepsWithin (compile P) s s₁ c) (hI : Inv (layoutOf P) D₁ s₁ heapCap)
    (he : Extends D D₁ s.m s₁.m) (hp : s₁.m rHP = s.m rHP) (hd : DictOK s₁.m d₁) :
    RunPost P s s₁ D D₁ d₁ c :=
  ⟨h, hI, he, hp.ge, hp ▸ Nat.le_add_right _ _, hd⟩

/-- The heap's room left after a run at price `c`, for the rest `e` of a price `x`. -/
theorem room (h : RunPost P s s₁ D D₁ d₁ c) {e x : ℕ}
    (hH : s.m rHP + ((layoutOf P).maxFrame + 2) * x ≤ heapCap) (hx : c + e ≤ x) :
    s₁.m rHP + ((layoutOf P).maxFrame + 2) * e ≤ heapCap := by
  have := h.hp_grow
  have := Nat.mul_le_mul_left ((layoutOf P).maxFrame + 2) hx
  rw [Nat.mul_add] at this
  omega

end RunPost

/-! ## The judgments -/

/-- **A term's code runs**: from any state where the invariants hold, the environment `env` in
its operands and the dictionary `d` in memory, `t`'s code ends past itself (`RunPost`: at most `c`
spent, `d'` in memory), new frozen cells only in its own slots, its destination and the new heap
(`Footprint`), `v` in its destination. -/
def RunsCode (P : MachineProgram) (env : List MachineValue) (d : Dict) (t : Term)
    (v : MachineValue) (d' : Dict) (c : ℕ) : Prop :=
  ∀ ⦃ops : List Operand⦄ ⦃next pc : ℕ⦄ ⦃dest : Dest⦄ ⦃s : State⦄ ⦃D : ℕ → Prop⦄ ⦃f fp : ℕ⦄,
    let L := layoutOf P
    let r := compileTerm L ops next pc dest t
    CodeAt (compile P) pc r.1 → s.pc = pc → r.2 ≤ L.frameSize f →
    Inv L D s heapCap → FrameInv L D s f fp next → EnvOK L D s.m fp ops env →
    (∀ off, Operand.slot off ∈ ops → off < next) →
    DestFree D fp next dest → DictOK s.m d → s.m rHP + (L.maxFrame + 2) * c ≤ heapCap →
    ∃ s' D', RunPost P s s' D D' d' c ∧ s'.pc = pc + r.1.length ∧ FrameInv L D' s' f fp r.2 ∧
      Footprint D D' fp next r.2 dest (s.m rHP) ∧ DestHolds L D' s'.m fp dest v

/-- **A run** of `t` in `env` to `v` at price `c`, taking the dictionary from `d` to `d'`: in a
program the compilation covers, a leaf's operand holds `v` wherever the environment's do (the
dictionary untouched, the price its consumer's), any other term's code runs. -/
def RunsS (P : MachineProgram) (env : List MachineValue) (d : Dict) (t : Term) (v : MachineValue)
    (d' : Dict) (c : ℕ) : Prop :=
  RamSupported P = true → InProgram P t →
    (isLeaf t = true → d' = d ∧ ∀ ⦃ops : List Operand⦄ ⦃D : ℕ → Prop⦄ ⦃m : ℕ → ℕ⦄ ⦃fp : ℕ⦄,
      StaticOK (layoutOf P) D m → EnvOK (layoutOf P) D m fp ops env →
      OpOK (layoutOf P) D m fp (leafOp (layoutOf P) ops t) v) ∧
    (isLeaf t = false → RunsCode P env d t v d' c)

/-- A run that leaves the dictionary alone, whatever it holds. -/
def Runs (P : MachineProgram) (env : List MachineValue) (t : Term) (v : MachineValue) (c : ℕ) :
    Prop :=
  ∀ d, RunsS P env d t v d c

/-- **A run of terms**: their code in order, each value in its operand (a fresh slot, or the
term's own). -/
def RunsListS (P : MachineProgram) (env : List MachineValue) (d : Dict) (ts : List Term)
    (vs : List MachineValue) (d' : Dict) (c : ℕ) : Prop :=
  RamSupported P = true → (∀ t ∈ ts, InProgram P t) →
  ∀ ⦃ops : List Operand⦄ ⦃next pc : ℕ⦄ ⦃s : State⦄ ⦃D : ℕ → Prop⦄ ⦃f fp : ℕ⦄,
    let L := layoutOf P
    let r := compileArgs L ops next pc ts
    CodeAt (compile P) pc r.1 → s.pc = pc → r.2.2 ≤ L.frameSize f →
    Inv L D s heapCap → FrameInv L D s f fp next → EnvOK L D s.m fp ops env →
    (∀ off, Operand.slot off ∈ ops → off < next) → DictOK s.m d →
    s.m rHP + (L.maxFrame + 2) * c ≤ heapCap →
    ∃ s' D', RunPost P s s' D D' d' c ∧ s'.pc = pc + r.1.length ∧
      FrameInv L D' s' f fp r.2.2 ∧ Footprint D D' fp next r.2.2 .res (s.m rHP) ∧
      EnvOK L D' s'.m fp r.2.1 vs ∧ r.2.1.length = vs.length ∧
      ∀ off, Operand.slot off ∈ r.2.1 → off < r.2.2

/-- A run of terms that leaves the dictionary alone. -/
def RunsList (P : MachineProgram) (env : List MachineValue) (ts : List Term)
    (vs : List MachineValue) (c : ℕ) : Prop :=
  ∀ d, RunsListS P env d ts vs d c

/-- **A call's run**: function `f` on `vs`, from its entry (the caller's sequence done,
`CallFrame`) to its return, the caller's frame pointer back, new frozen cells only from the
callee's frame on, `v` in `rRes`; its prologue and return included in `c`. -/
def RunsBodyS (P : MachineProgram) (f : ℕ) (d : Dict) (vs : List MachineValue) (v : MachineValue)
    (d' : Dict) (c : ℕ) : Prop :=
  RamSupported P = true →
  ∀ ⦃s : State⦄ ⦃D : ℕ → Prop⦄ ⦃callerFp ret : ℕ⦄,
    let L := layoutOf P
    s.pc = L.entry f → Inv L D s heapCap → CallFrame L D s f vs callerFp ret → DictOK s.m d →
    s.m rHP + (L.maxFrame + 2) * c ≤ heapCap →
    ∃ s' D', RunPost P s s' D D' d' c ∧ s'.pc = ret ∧ s'.m rFP = callerFp ∧
      (∀ x, D' x → ¬ D x → s.m rFP ≤ x) ∧ ValRep L D' s'.m (s'.m rRes) v

/-- A call's run that leaves the dictionary alone. -/
def RunsBody (P : MachineProgram) (f : ℕ) (vs : List MachineValue) (v : MachineValue) (c : ℕ) :
    Prop :=
  ∀ d, RunsBodyS P f d vs v d c

/-- **A closure applied** to `vs`: its function's run on its captured values and `vs`, and the
captured values' copy. -/
def RunsAppS (P : MachineProgram) (d : Dict) (g : MachineValue) (vs : List MachineValue)
    (w : MachineValue) (d' : Dict) (c : ℕ) : Prop :=
  ∃ f us e, g = .closure f us ∧ RunsBodyS P f d (us ++ vs) w d' e ∧
    e + Price.capture us.length ≤ c

/-- A closure applied, leaving the dictionary alone. -/
def RunsApp (P : MachineProgram) (g : MachineValue) (vs : List MachineValue) (w : MachineValue)
    (c : ℕ) : Prop :=
  ∀ d, RunsAppS P d g vs w d c

/-! ## Prices are upper bounds -/

section Mono

variable {P : MachineProgram} {env : List MachineValue} {d d' : Dict} {c c' : ℕ}

theorem RunsCode.mono {t : Term} {v : MachineValue} (h : RunsCode P env d t v d' c)
    (hc : c ≤ c') : RunsCode P env d t v d' c' :=
  fun _ _ _ _ _ _ _ _ hcode hpc hle hI hF hE hops hdf hd hH ↦
    (h hcode hpc hle hI hF hE hops hdf hd (room_mono hc hH)).imp fun _ ↦
      .imp fun _ h ↦ ⟨h.1.mono hc, h.2⟩

theorem RunsS.mono {t : Term} {v : MachineValue} (h : RunsS P env d t v d' c) (hc : c ≤ c') :
    RunsS P env d t v d' c' := fun hP hin ↦
  ⟨(h hP hin).1, fun hl ↦ ((h hP hin).2 hl).mono hc⟩

theorem Runs.mono {t : Term} {v : MachineValue} (h : Runs P env t v c) (hc : c ≤ c') :
    Runs P env t v c' := fun d ↦ (h d).mono hc

theorem RunsListS.mono {ts : List Term} {vs : List MachineValue}
    (h : RunsListS P env d ts vs d' c) (hc : c ≤ c') : RunsListS P env d ts vs d' c' :=
  fun hP hin _ _ _ _ _ _ _ hcode hpc hle hI hF hE hops hd hH ↦
    (h hP hin hcode hpc hle hI hF hE hops hd (room_mono hc hH)).imp fun _ ↦
      .imp fun _ h ↦ ⟨h.1.mono hc, h.2⟩

theorem RunsList.mono {ts : List Term} {vs : List MachineValue} (h : RunsList P env ts vs c)
    (hc : c ≤ c') : RunsList P env ts vs c' := fun d ↦ (h d).mono hc

theorem RunsBodyS.mono {f : ℕ} {vs : List MachineValue} {v : MachineValue}
    (h : RunsBodyS P f d vs v d' c) (hc : c ≤ c') : RunsBodyS P f d vs v d' c' :=
  fun hP _ _ _ _ hpc hI hCF hd hH ↦
    (h hP hpc hI hCF hd (room_mono hc hH)).imp fun _ ↦ .imp fun _ h ↦ ⟨h.1.mono hc, h.2⟩

theorem RunsBody.mono {f : ℕ} {vs : List MachineValue} {v : MachineValue}
    (h : RunsBody P f vs v c) (hc : c ≤ c') : RunsBody P f vs v c' := fun d ↦ (h d).mono hc

theorem RunsAppS.mono {g w : MachineValue} {vs : List MachineValue}
    (h : RunsAppS P d g vs w d' c) (hc : c ≤ c') : RunsAppS P d g vs w d' c' :=
  let ⟨f, us, e, hg, hb, he⟩ := h
  ⟨f, us, e, hg, hb, Nat.le_trans he hc⟩

theorem RunsApp.mono {g w : MachineValue} {vs : List MachineValue} (h : RunsApp P g vs w c)
    (hc : c ≤ c') : RunsApp P g vs w c' := fun d ↦ (h d).mono hc

theorem RunsS.of_eq {t : Term} {v : MachineValue} (h : RunsS P env d t v d' c) (hc : c = c') :
    RunsS P env d t v d' c' := hc ▸ h

/-- The dictionary after a run, restated. -/
theorem RunsS.of_dict {t : Term} {v : MachineValue} {d'' : Dict} (h : RunsS P env d t v d' c)
    (hd : d' = d'') : RunsS P env d t v d'' c := hd ▸ h

theorem Runs.of_eq {t : Term} {v : MachineValue} (h : Runs P env t v c) (hc : c = c') :
    Runs P env t v c' := hc ▸ h

theorem RunsBodyS.of_eq {f : ℕ} {vs : List MachineValue} {v : MachineValue}
    (h : RunsBodyS P f d vs v d' c) (hc : c = c') : RunsBodyS P f d vs v d' c' := hc ▸ h

theorem RunsBody.of_eq {f : ℕ} {vs : List MachineValue} {v : MachineValue}
    (h : RunsBody P f vs v c) (hc : c = c') : RunsBody P f vs v c' := hc ▸ h

end Mono


/-! ## Specs by strong induction

A compiled function's spec at its price `f.price`, by strong induction on a measure: each step
uses the spec only at arguments of smaller measure. No fuel: the price is a Lean function. -/

theorem RunsBodyS.induction {P : MachineProgram} {f : ℕ} {α : Type} (m : α → ℕ)
    (d : α → Dict) (args : α → List MachineValue) (val : α → MachineValue) (d' : α → Dict)
    (price : α → ℕ)
    (step : ∀ x, (∀ y, m y < m x → RunsBodyS P f (d y) (args y) (val y) (d' y) (price y)) →
      RunsBodyS P f (d x) (args x) (val x) (d' x) (price x)) :
    ∀ x, RunsBodyS P f (d x) (args x) (val x) (d' x) (price x) := by
  intro x
  induction h : m x using Nat.strong_induction_on generalizing x with
  | _ n ih => exact step x fun y hy ↦ ih (m y) (h ▸ hy) y rfl

theorem RunsBody.induction {P : MachineProgram} {f : ℕ} {α : Type} (m : α → ℕ)
    (args : α → List MachineValue) (val : α → MachineValue) (price : α → ℕ)
    (step : ∀ x, (∀ y, m y < m x → RunsBody P f (args y) (val y) (price y)) →
      RunsBody P f (args x) (val x) (price x)) :
    ∀ x, RunsBody P f (args x) (val x) (price x) := by
  intro x
  induction h : m x using Nat.strong_induction_on generalizing x with
  | _ n ih => exact step x fun y hy ↦ ih (m y) (h ▸ hy) y rfl

end

end LeanVM.Ram

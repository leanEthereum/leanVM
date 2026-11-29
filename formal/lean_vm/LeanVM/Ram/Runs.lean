module

public import LeanVM.Ram.Compile
public import LeanVM.Ram.Dict
public import LeanVM.Ram.Price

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

**The dictionary** (`Dict`) is the memory above the heap: key `k` at `dictAddr k = (k + 1) <<<
(64·A)`, at least `heapCap`, `0` where never written (`DictOK`). Every other store is below
`heapCap`, so every construct but `dictSet` keeps it. In the machine's values, a dictionary is a
token, `dictToken`: its contents are the judgment's.

Every judgment is monotone in its price (`RunsS.mono`, …): the prices are upper bounds.
-/

namespace LeanVM.Ram

open LeanVM.Cost (MachineValue MachineProgram Term PrimitiveOperation MachineEncoding)
open LeanVM.Machine (Instruction Program State Op limbs)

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
  | .carrylessMultiply, a, b => some (.nat (Protocol.Verifier.carryless a b))
  | _, _, _ => none

/-! ## The judgments -/

/-- **A term's code runs**: from any state where the invariants hold, the environment `env` in
its operands and the dictionary `d` in memory, `t`'s code ends past itself with `v` in its
destination and `d'` in memory, at most `c` spent, the heap grown by at most `(maxFrame + 2) · c`,
new frozen cells only in its own slots, its destination and the new heap (`Footprint`). -/
def RunsCode (P : MachineProgram) (env : List MachineValue) (d : Dict) (t : Term)
    (v : MachineValue) (d' : Dict) (c : ℕ) : Prop :=
  ∀ ⦃ops : List Operand⦄ ⦃next pc : ℕ⦄ ⦃dest : Dest⦄ ⦃s : State⦄ ⦃D : ℕ → Prop⦄ ⦃f fp : ℕ⦄,
    let L := layoutOf P
    let r := compileTerm L ops next pc dest t
    CodeAt (compile P) pc r.1 → s.pc = pc → r.2 ≤ L.frameSize f →
    Inv L D s heapCap → FrameInv L D s f fp next → EnvOK L D s.m fp ops env →
    (∀ off, Operand.slot off ∈ ops → off < next) →
    DestFree D fp next dest → DictOK s.m d → s.m rHP + (L.maxFrame + 2) * c ≤ heapCap →
    ∃ s' D', Steps (compile P) s s' ∧ s'.pc = pc + r.1.length ∧ Inv L D' s' heapCap ∧
      FrameInv L D' s' f fp r.2 ∧ Extends D D' s.m s'.m ∧
      Footprint D D' fp next r.2 dest (s.m rHP) ∧ DestHolds L D' s'.m fp dest v ∧
      s.m rHP ≤ s'.m rHP ∧ s'.m rHP ≤ s.m rHP + (L.maxFrame + 2) * c ∧ DictOK s'.m d' ∧
      s'.cost ≤ s.cost + c ∧ s'.input = s.input ∧ s'.output = s.output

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
    ∃ s' D', Steps (compile P) s s' ∧ s'.pc = pc + r.1.length ∧ Inv L D' s' heapCap ∧
      FrameInv L D' s' f fp r.2.2 ∧ Extends D D' s.m s'.m ∧
      Footprint D D' fp next r.2.2 .res (s.m rHP) ∧ EnvOK L D' s'.m fp r.2.1 vs ∧
      r.2.1.length = vs.length ∧ (∀ off, Operand.slot off ∈ r.2.1 → off < r.2.2) ∧
      s.m rHP ≤ s'.m rHP ∧ s'.m rHP ≤ s.m rHP + (L.maxFrame + 2) * c ∧ DictOK s'.m d' ∧
      s'.cost ≤ s.cost + c ∧ s'.input = s.input ∧ s'.output = s.output

/-- A run of terms that leaves the dictionary alone. -/
def RunsList (P : MachineProgram) (env : List MachineValue) (ts : List Term)
    (vs : List MachineValue) (c : ℕ) : Prop :=
  ∀ d, RunsListS P env d ts vs d c

/-- **A call's run**: function `f` on `vs`, from its entry (the caller's sequence done,
`CallFrame`) to its return, the caller's frame pointer back, `v` in `rRes`, new frozen cells only
from the callee's frame on; its prologue and return included in `c`. -/
def RunsBodyS (P : MachineProgram) (f : ℕ) (d : Dict) (vs : List MachineValue) (v : MachineValue)
    (d' : Dict) (c : ℕ) : Prop :=
  RamSupported P = true →
  ∀ ⦃s : State⦄ ⦃D : ℕ → Prop⦄ ⦃callerFp ret : ℕ⦄,
    let L := layoutOf P
    s.pc = L.entry f → Inv L D s heapCap → CallFrame L D s f vs callerFp ret → DictOK s.m d →
    s.m rHP + (L.maxFrame + 2) * c ≤ heapCap →
    ∃ s' D', Steps (compile P) s s' ∧ s'.pc = ret ∧ s'.m rFP = callerFp ∧ Inv L D' s' heapCap ∧
      Extends D D' s.m s'.m ∧ (∀ x, D' x → ¬ D x → s.m rFP ≤ x) ∧
      ValRep L D' s'.m (s'.m rRes) v ∧ s.m rHP ≤ s'.m rHP ∧
      s'.m rHP ≤ s.m rHP + (L.maxFrame + 2) * c ∧ DictOK s'.m d' ∧ s'.cost ≤ s.cost + c ∧
      s'.input = s.input ∧ s'.output = s.output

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
    (hc : c ≤ c') : RunsCode P env d t v d' c' := by
  intro ops next pc dest s D f fp
  dsimp only
  intro hcode hpc hle hI hF hE hops hdf hd hH
  have hW := Nat.mul_le_mul_left ((layoutOf P).maxFrame + 2) hc
  obtain ⟨s', D', hs, hpc', hI', hF', hE', hfp, hdh, hhp, hhp', hd', hcost, hin, hout⟩ :=
    h hcode hpc hle hI hF hE hops hdf hd (by omega)
  exact ⟨s', D', hs, hpc', hI', hF', hE', hfp, hdh, hhp, by omega, hd', by omega, hin, hout⟩

theorem RunsS.mono {t : Term} {v : MachineValue} (h : RunsS P env d t v d' c) (hc : c ≤ c') :
    RunsS P env d t v d' c' := fun hP hin ↦
  ⟨(h hP hin).1, fun hl ↦ ((h hP hin).2 hl).mono hc⟩

theorem Runs.mono {t : Term} {v : MachineValue} (h : Runs P env t v c) (hc : c ≤ c') :
    Runs P env t v c' := fun d ↦ (h d).mono hc

theorem RunsListS.mono {ts : List Term} {vs : List MachineValue}
    (h : RunsListS P env d ts vs d' c) (hc : c ≤ c') : RunsListS P env d ts vs d' c' := by
  intro hP hin ops next pc s D f fp
  dsimp only
  intro hcode hpc hle hI hF hE hops hd hH
  have hW := Nat.mul_le_mul_left ((layoutOf P).maxFrame + 2) hc
  obtain ⟨s', D', hs, hpc', hI', hF', hE', hfp, hEnv, hlen, hsl, hhp, hhp', hd', hcost, hin',
    hout⟩ := h hP hin hcode hpc hle hI hF hE hops hd (by omega)
  exact ⟨s', D', hs, hpc', hI', hF', hE', hfp, hEnv, hlen, hsl, hhp, by omega, hd', by omega,
    hin', hout⟩

theorem RunsList.mono {ts : List Term} {vs : List MachineValue} (h : RunsList P env ts vs c)
    (hc : c ≤ c') : RunsList P env ts vs c' := fun d ↦ (h d).mono hc

theorem RunsBodyS.mono {f : ℕ} {vs : List MachineValue} {v : MachineValue}
    (h : RunsBodyS P f d vs v d' c) (hc : c ≤ c') : RunsBodyS P f d vs v d' c' := by
  intro hP s D callerFp ret
  dsimp only
  intro hpc hI hCF hd hH
  have hW := Nat.mul_le_mul_left ((layoutOf P).maxFrame + 2) hc
  obtain ⟨s', D', hs, hpc', hfp, hI', hE', hnew, hv, hhp, hhp', hd', hcost, hin, hout⟩ :=
    h hP hpc hI hCF hd (by omega)
  exact ⟨s', D', hs, hpc', hfp, hI', hE', hnew, hv, hhp, by omega, hd', by omega, hin, hout⟩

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

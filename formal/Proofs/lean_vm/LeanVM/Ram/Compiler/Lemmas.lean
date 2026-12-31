module

-- The rules the proofs `ram_compile` builds name: its users import them through here.
public import LeanVM.Ram.Rules.Data  -- shake: keep
public import LeanVM.Ram.Rules.Nat  -- shake: keep
public import LeanVM.Ram.Rules.Words  -- shake: keep
public import LeanVM.Ram.Rules.Arrays  -- shake: keep
public import LeanVM.Ram.Rules.CoreDict  -- shake: keep
public import LeanVM.Ram.Rules.CoreData  -- shake: keep
public import LeanVM.Ram.Rules.CoreCall  -- shake: keep

/-!
# The compiler's lemmas

The facts the proofs `ram_compile` builds cite by name: a case split leaving one dictionary, sums
nested to the left, and the cases of a `case` at a known constructor.
-/

namespace LeanVM.Ram.Compiler

open LeanVM.Ram.Lang (MachineValue MachineProgram Term encodeValue)

@[expose] public section

/-- `n + 0 = n`, not by `rfl`: `simp` rewrites with it by a proof, never by unification (which
the kernel checks by evaluating `n` against `0`, a price of a large constant's limbs). -/
theorem add_zero_eq (n : ℕ) : n + 0 = n := (Nat.add_comm n 0).trans (Nat.zero_add n)

/-- Both cases of a number leaving the same dictionary. -/
theorem natCasesOn_self (n : ℕ) (d : Dict) :
    Nat.casesOn (motive := fun _ ↦ Dict) n d (fun _ ↦ d) = d := by
  cases n <;> rfl

/-- Both branches of a dependent `if` leaving the same dictionary. -/
theorem dite_self (p : Prop) [Decidable p] (d : Dict) : (if _ : p then d else d) = d := by
  split <;> rfl

/-- Sums nested to the left. -/
theorem add_left_nest (a b c : ℕ) : a + (b + c) = a + b + c := (Nat.add_assoc a b c).symm

variable {P : MachineProgram} {env : List MachineValue}

/-- `case` on a constructor without fields, threading the dictionary. -/
theorem case0S {d₀ d₁ d₂ : Dict} {t a : Term} {alts : List Term} {ars : List ℕ} {k : ℕ}
    {v : MachineValue} {c e : ℕ} (h : RunsS P env d₀ t (.constructor k []) d₁ c)
    (ha : alts[k]? = some a) (har : ars[k]? = some 0) (hb : RunsS P env d₁ a v d₂ e) :
    RunsS P env d₀ (.case t alts ars) v d₂ (c + e + Price.case) :=
  (RunsS.case h ha har hb).of_eq (by simp)

/-- `case` on a constructor of `m` fields, their price with the alternative's, threading the
dictionary. -/
theorem caseAtS {d₀ d₁ d₂ : Dict} {t a : Term} {alts : List Term} {ars : List ℕ} {k : ℕ}
    {fs : List MachineValue} {v : MachineValue} {c e m : ℕ}
    (h : RunsS P env d₀ t (.constructor k fs) d₁ c) (ha : alts[k]? = some a)
    (har : ars[k]? = some m) (hb : RunsS P (fs ++ env) d₁ a v d₂ e) (hm : fs.length = m) :
    RunsS P env d₀ (.case t alts ars) v d₂ (c + (e + Price.fields m) + Price.case) :=
  (RunsS.case h ha (hm ▸ har) hb).of_eq (by subst hm; omega)

/-- `case` on a constructor without fields. -/
theorem case0 {t a : Term} {alts : List Term} {ars : List ℕ} {k : ℕ} {v : MachineValue}
    {c d : ℕ} (h : Runs P env t (.constructor k []) c) (ha : alts[k]? = some a)
    (har : ars[k]? = some 0) (hb : Runs P env a v d) :
    Runs P env (.case t alts ars) v (c + d + Price.case) :=
  fun d₀ ↦ case0S (h d₀) ha har (hb d₀)

/-- `case` on a constructor of `m` fields, their price with the alternative's. -/
theorem caseAt {t a : Term} {alts : List Term} {ars : List ℕ} {k : ℕ} {fs : List MachineValue}
    {v : MachineValue} {c d m : ℕ} (h : Runs P env t (.constructor k fs) c)
    (ha : alts[k]? = some a) (har : ars[k]? = some m) (hb : Runs P (fs ++ env) a v d)
    (hm : fs.length = m) :
    Runs P env (.case t alts ars) v (c + (d + Price.fields m) + Price.case) :=
  fun d₀ ↦ caseAtS (h d₀) ha har (hb d₀) hm

end

end LeanVM.Ram.Compiler

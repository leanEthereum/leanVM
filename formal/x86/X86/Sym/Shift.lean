module

public import X86.Sym.Basic

/-!
# Values that differ by a shift of the variables

A vectorized loop computes the same value in each lane, over the lane's own variables. `isShift s x y`: `y` is `x`
with each variable `i` read as `i + s`, checked structurally; `eval_of_isShift`: `y` has `x`'s value in the
environment whose variable `i` is `i + s`'s (`Env.shift`). A check of one lane's value, by normal forms, then serves
every lane at the cost of a comparison.
-/

namespace X86.Sym

@[expose] public section

/-- The environment whose variable `i` is `env`'s variable `i + s`. -/
def Env.shift (env : Env) (s : Nat) : Env := { env with vars := fun i => env.vars (i + s) }

/-- `y` is `x` with each variable `i` replaced by `i + s`; literals and loads stay. -/
def isShift (s : Nat) : Sym → Sym → Bool
  | .var i, y => y == .var (i + s)
  | .lit n, y => y == .lit n
  | .load r o n, y => y == .load r o n
  | .bin op w a b, y => match y with
    | .bin op' w' a' b' => decide (op = op') && decide (w = w') && isShift s a a' && isShift s b b'
    | _ => false
  | .un op w a, y => match y with
    | .un op' w' a' => decide (op = op') && decide (w = w') && isShift s a a'
    | _ => false
  | _, _ => false

@[simp] theorem Env.shift_zero (env : Env) : env.shift 0 = env := rfl

variable [Labels] {env : Env} {s : Nat}

/-- **A shifted value** has the value of the original in the shifted environment. -/
theorem eval_of_isShift : ∀ {x y : Sym}, isShift s x y = true → y.eval env = x.eval (env.shift s)
  | .var i, y, h => by
    simp only [isShift, beq_iff_eq] at h
    subst h
    rfl
  | .lit n, y, h => by
    simp only [isShift, beq_iff_eq] at h
    subst h
    rfl
  | .load r o n, y, h => by
    simp only [isShift, beq_iff_eq] at h
    subst h
    rfl
  | .bin op w a b, y, h => by
    cases y <;> simp only [isShift, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
    obtain ⟨⟨⟨rfl, rfl⟩, ha⟩, hb⟩ := h
    simp only [Sym.eval, eval_of_isShift ha, eval_of_isShift hb]
  | .un op w a, y, h => by
    cases y <;> simp only [isShift, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
    obtain ⟨⟨rfl, rfl⟩, ha⟩ := h
    simp only [Sym.eval, eval_of_isShift ha]
  | .reg _, _, h | .ptr _ _, _, h | .label _, _, h | .gotSlot _, _, h | .loadx _ _ _ _, _, h | .retAddr, _, h
  | .tern _ _ _ _ _, _, h | .ite _ _ _, _, h | .vlane _ _, _, h => by simp [isShift] at h

end

end X86.Sym

/-
  LeanVM.Guest.Packed.Lanes

  Vectors of `w`-bit lanes packed in one `ℕ`, checked against a list in one pass.
-/

module

public import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Util.CompileInductive
import Mathlib.Tactic.Attr.Core
import Mathlib.Tactic.Push

/-!
# Lane vectors

A vector of lanes of `w` bits is one number `v`, lane `i` at bits `[w·i, w·(i+1))`
(`lane v w i`). `lanesEq w cs L` checks that the lanes of `L` are the list `cs`, then `0`
(`lanesEq_getD`), by one pass over `cs` of operations the kernel computes natively on literals.
-/

namespace LeanVM.Guest.Packed

@[expose] public section

/-- Lane `i` of `v`, in lanes of `w` bits. -/
def lane (v w i : ℕ) : ℕ := Nat.mod (Nat.shiftRight v (Nat.mul w i)) (Nat.pow 2 w)

/-- **Lane `i` of `L` is `cs[i]`, and `0` past `cs`**: one pass over `cs`, one division a step, by the recursor. -/
def lanesEq (w : ℕ) (cs : List ℕ) (L : ℕ) : Bool :=
  List.rec (motive := fun _ ↦ ℕ → Bool) (fun L ↦ Nat.beq L 0)
    (fun c _ ih L ↦ Nat.beq (Nat.mod L (Nat.pow 2 w)) c && ih (Nat.div L (Nat.pow 2 w))) cs L

end

variable {w : ℕ}

public theorem lane_eq (v w i : ℕ) : lane v w i = v / 2 ^ (w * i) % 2 ^ w := by
  rw [← Nat.shiftRight_eq_div_pow]; rfl

public theorem lane_zero_right (v w : ℕ) : lane v w 0 = v % 2 ^ w := by simp [lane_eq]

public theorem lane_succ (v w i : ℕ) : lane v w (i + 1) = lane (v / 2 ^ w) w i := by
  simp only [lane_eq, Nat.div_div_eq_div_mul, ← pow_add, Nat.mul_succ, Nat.add_comm (w * i)]

@[simp] public theorem lane_zero_left (w i : ℕ) : lane 0 w i = 0 := by simp [lane_eq]

public theorem lanesEq_getD : ∀ {cs : List ℕ} {L : ℕ}, lanesEq w cs L = true → ∀ i, cs.getD i 0 = lane L w i
  | [], L, h, i => by
    have h0 : L = 0 := Nat.eq_of_beq_eq_true h
    subst h0
    simp
  | c :: cs, L, h, i => by
    change (Nat.beq (Nat.mod L (Nat.pow 2 w)) c && lanesEq w cs (Nat.div L (Nat.pow 2 w))) = true at h
    rw [Bool.and_eq_true] at h
    cases i with
    | zero =>
      rw [lane_zero_right, List.getD_cons_zero]
      exact (Nat.eq_of_beq_eq_true h.1).symm
    | succ i =>
      rw [lane_succ, List.getD_cons_succ]
      exact lanesEq_getD h.2 i

end LeanVM.Guest.Packed

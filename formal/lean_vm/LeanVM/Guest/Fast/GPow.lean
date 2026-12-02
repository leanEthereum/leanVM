/-
  LeanVM.Guest.Fast.GPow

  `g ^ e` by square-and-multiply on `K`'s word-level product, for compiled code. No proof reads it.
-/

module

public import Common.FieldBridge
public import Statement.Field

/-!
# Powers of `g`, compiled

`addressOfIndex e = g ^ e` compiles as CompPoly's `npow`, whose products are bit-vector folds
(`FastFields.FieldWords` restates the product and the instances, not `npow`). `gpowFast` is `g ^ e`
by square-and-multiply on `K`'s product, which compiles as the word-level one (`gpowFast_eq`).
-/

@[expose] public section

namespace LeanVM.Guest.Fast

open LeanVM.Parameters

/-- `acc · b ^ e`, by square-and-multiply. -/
def powGo (b acc : K) (e : ℕ) : K :=
  if e = 0 then acc else powGo (b * b) (if e % 2 = 1 then acc * b else acc) (e / 2)
termination_by e
decreasing_by omega

theorem powGo_eq (b acc : K) (e : ℕ) : powGo b acc e = acc * b ^ e := by
  induction e using Nat.strong_induction_on generalizing b acc with
  | _ e ih =>
    rw [powGo]
    split
    · subst e; simp
    · rw [ih (e / 2) (by omega), ← pow_two, ← pow_mul]
      have he := Nat.div_add_mod e 2
      split
      · rw [mul_assoc, ← pow_succ']
        congr 2
        omega
      · congr 2
        omega

/-- `g ^ e`, by square-and-multiply. -/
def gpowFast (e : ℕ) : K := powGo g 1 e

theorem gpowFast_eq (e : ℕ) : addressOfIndex e = gpowFast e := by
  simp [gpowFast, powGo_eq, addressOfIndex]

end LeanVM.Guest.Fast

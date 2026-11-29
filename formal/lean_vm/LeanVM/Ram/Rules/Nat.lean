module

public import LeanVM.Ram.Rules.CoreData
public import LeanVM.Ram.Rules.CoreScalar

/-!
# Rules: natural numbers

`Cost/Rules.lean`'s rules on `ℕ` (`natAdd` to `natShiftLeft`, `caseNat`), over the new judgment:
a primitive of two numbers costs `Price.op o a b`, the operation's `Machine.Op.price` with both
fetches and the put. `Price.op`'s value on one-limb operands is a lemma per operation
(`Price.op_add_lt`, …), for the bounds.
-/

namespace LeanVM.Ram

open LeanVM.Cost (MachineValue MachineProgram Term MachineEncoding encodeValue)
open LeanVM.Machine (Op limbs)

@[expose] public section

namespace Rule

variable {P : MachineProgram} {env : List MachineValue} {α : Type} [MachineEncoding α]

theorem natAdd {t u : Term} {a b : ℕ} {c d : ℕ} (h : Runs P env t (encodeValue a) c)
    (hb : Runs P env u (encodeValue b) d) :
    Runs P env (.primitive .add [t, u]) (encodeValue (a + b)) (c + d + Price.op .add a b) :=
  (Runs.op (RunsList.cons h (RunsList.cons hb RunsList.nil)) rfl).of_eq (by omega)

theorem natSub {t u : Term} {a b : ℕ} {c d : ℕ} (h : Runs P env t (encodeValue a) c)
    (hb : Runs P env u (encodeValue b) d) :
    Runs P env (.primitive .truncatedSubtract [t, u]) (encodeValue (a - b))
      (c + d + Price.op .truncatedSubtract a b) :=
  (Runs.op (RunsList.cons h (RunsList.cons hb RunsList.nil)) rfl).of_eq (by omega)

theorem natMul {t u : Term} {a b : ℕ} {c d : ℕ} (h : Runs P env t (encodeValue a) c)
    (hb : Runs P env u (encodeValue b) d) :
    Runs P env (.primitive .multiply [t, u]) (encodeValue (a * b))
      (c + d + Price.op .multiply a b) :=
  (Runs.op (RunsList.cons h (RunsList.cons hb RunsList.nil)) rfl).of_eq (by omega)

theorem natDiv {t u : Term} {a b : ℕ} {c d : ℕ} (h : Runs P env t (encodeValue a) c)
    (hb : Runs P env u (encodeValue b) d) :
    Runs P env (.primitive .divide [t, u]) (encodeValue (a / b)) (c + d + Price.op .divide a b) :=
  (Runs.op (RunsList.cons h (RunsList.cons hb RunsList.nil)) rfl).of_eq (by omega)

theorem natMod {t u : Term} {a b : ℕ} {c d : ℕ} (h : Runs P env t (encodeValue a) c)
    (hb : Runs P env u (encodeValue b) d) :
    Runs P env (.primitive .modulo [t, u]) (encodeValue (a % b)) (c + d + Price.op .modulo a b) :=
  (Runs.op (RunsList.cons h (RunsList.cons hb RunsList.nil)) rfl).of_eq (by omega)

theorem natLt {t u : Term} {a b : ℕ} {c d : ℕ} (h : Runs P env t (encodeValue a) c)
    (hb : Runs P env u (encodeValue b) d) :
    Runs P env (.primitive .lessThan [t, u]) (encodeValue (decide (a < b)))
      (c + d + Price.op .lessThan a b) :=
  (Runs.op (RunsList.cons h (RunsList.cons hb RunsList.nil)) rfl).of_eq (by omega)

/-- `a ≤ b`: `¬ b < a`. -/
theorem natLe {t u : Term} {a b : ℕ} {c d : ℕ} (h : Runs P env t (encodeValue a) c)
    (hb : Runs P env u (encodeValue b) d) :
    Runs P env (.case (.primitive .lessThan [u, t]) [.constructor 1 [], .constructor 0 []] [0, 0])
      (encodeValue (decide (a ≤ b))) (c + d + Price.op .lessThan b a + Price.case) := by
  have hlt := natLt hb h
  by_cases hab : b < a
  · rw [decide_eq_true hab] at hlt
    rw [decide_eq_false (Nat.not_le.2 hab)]
    exact (Runs.case (k := 1) (fs := []) hlt rfl rfl (Runs.tag 0)).of_eq (by
      simp only [List.length_nil, Price.fields_zero]; omega)
  · rw [decide_eq_false hab] at hlt
    rw [decide_eq_true (Nat.le_of_not_lt hab)]
    exact (Runs.case (k := 0) (fs := []) hlt rfl rfl (Runs.tag 1)).of_eq (by
      simp only [List.length_nil, Price.fields_zero]; omega)

theorem natEq {t u : Term} {a b : ℕ} {c d : ℕ} (h : Runs P env t (encodeValue a) c)
    (hb : Runs P env u (encodeValue b) d) :
    Runs P env (.primitive .equal [t, u]) (encodeValue (decide (a = b)))
      (c + d + Price.op .equal a b) :=
  (Runs.op (RunsList.cons h (RunsList.cons hb RunsList.nil)) rfl).of_eq (by omega)

theorem natBEq {t u : Term} {a b : ℕ} {c d : ℕ} (h : Runs P env t (encodeValue a) c)
    (hb : Runs P env u (encodeValue b) d) :
    Runs P env (.primitive .equal [t, u]) (encodeValue (a == b)) (c + d + Price.op .equal a b) :=
  (Runs.op (RunsList.cons h (RunsList.cons hb RunsList.nil)) (by
    rw [beq_eq_decide]; rfl)).of_eq (by omega)

theorem natAnd {t u : Term} {a b : ℕ} {c d : ℕ} (h : Runs P env t (encodeValue a) c)
    (hb : Runs P env u (encodeValue b) d) :
    Runs P env (.primitive .bitwiseAnd [t, u]) (encodeValue (a &&& b))
      (c + d + Price.op .bitwiseAnd a b) :=
  (Runs.op (RunsList.cons h (RunsList.cons hb RunsList.nil)) rfl).of_eq (by omega)

theorem natOr {t u : Term} {a b : ℕ} {c d : ℕ} (h : Runs P env t (encodeValue a) c)
    (hb : Runs P env u (encodeValue b) d) :
    Runs P env (.primitive .bitwiseOr [t, u]) (encodeValue (a ||| b))
      (c + d + Price.op .bitwiseOr a b) :=
  (Runs.op (RunsList.cons h (RunsList.cons hb RunsList.nil)) rfl).of_eq (by omega)

theorem natXor {t u : Term} {a b : ℕ} {c d : ℕ} (h : Runs P env t (encodeValue a) c)
    (hb : Runs P env u (encodeValue b) d) :
    Runs P env (.primitive .bitwiseXor [t, u]) (encodeValue (a ^^^ b))
      (c + d + Price.op .bitwiseXor a b) :=
  (Runs.op (RunsList.cons h (RunsList.cons hb RunsList.nil)) rfl).of_eq (by omega)

theorem natShiftRight {t u : Term} {a k : ℕ} {c d : ℕ} (h : Runs P env t (encodeValue a) c)
    (hb : Runs P env u (encodeValue k) d) :
    Runs P env (.primitive .shiftRight [t, u]) (encodeValue (a >>> k))
      (c + d + Price.op .shiftRight a k) :=
  (Runs.op (RunsList.cons h (RunsList.cons hb RunsList.nil)) rfl).of_eq (by omega)

theorem natShiftLeft {t u : Term} {a k : ℕ} {c d : ℕ} (h : Runs P env t (encodeValue a) c)
    (hb : Runs P env u (encodeValue k) d) :
    Runs P env (.primitive .shiftLeft [t, u]) (encodeValue (a <<< k))
      (c + d + Price.op .shiftLeft a k) :=
  (Runs.op (RunsList.cons h (RunsList.cons hb RunsList.nil)) rfl).of_eq (by omega)

/-! ## `Nat.casesOn`

`n = 0` tested, then the predecessor `n - 1` bound for the successor's branch: the scrutinee's
code runs twice, so it does not touch the dictionary. Each branch ends with its own dictionary;
a value holding the dictionary (`Dict × α`) with its first component (`caseNatP`). -/

theorem caseNatS {d₀ d₁ : Dict} {d₂ : ℕ → Dict} {t a b : Term} {n : ℕ} {e₀ : α} {e₁ : ℕ → α}
    {c c₀ : ℕ} {c₁ : ℕ → ℕ} (h : Runs P env t (encodeValue n) c)
    (h₀ : n = 0 → RunsS P env d₀ a (encodeValue e₀) d₁ c₀)
    (h₁ : ∀ k, n = k + 1 →
      RunsS P (encodeValue k :: env) d₀ b (encodeValue (e₁ k)) (d₂ k) (c₁ k)) :
    RunsS P env d₀
      (.case (.primitive .equal [t, .literal (.nat 0)])
        [.letIn (.primitive .truncatedSubtract [t, .literal (.nat 1)]) b, a] [0, 0])
      (encodeValue (Nat.casesOn (motive := fun _ ↦ α) n e₀ e₁))
      (Nat.casesOn (motive := fun _ ↦ Dict) n d₁ d₂)
      (c + Price.op .equal n 0 +
        Nat.casesOn (motive := fun _ ↦ ℕ) n c₀
          (fun k ↦ c + Price.op .truncatedSubtract n 1 + c₁ k + Price.letIn) + Price.case) := by
  have hz := natEq (b := 0) h (Runs.val _)
  cases n with
  | zero =>
    exact (RunsS.case (k := 1) (fs := []) (hz d₀) rfl rfl (h₀ rfl)).of_eq rfl
  | succ k =>
    exact (RunsS.case (k := 0) (fs := []) (hz d₀) rfl rfl
      (RunsS.letIn (natSub (b := 1) h (Runs.val _) d₀) (h₁ k rfl))).of_eq rfl

theorem caseNatP {d₀ : Dict} {t a b : Term} {n : ℕ} {e₀ : Dict × α} {e₁ : ℕ → Dict × α}
    {c c₀ : ℕ} {c₁ : ℕ → ℕ} (h : Runs P env t (encodeValue n) c)
    (h₀ : n = 0 → RunsS P env d₀ a (encodeValue e₀) e₀.1 c₀)
    (h₁ : ∀ k, n = k + 1 →
      RunsS P (encodeValue k :: env) d₀ b (encodeValue (e₁ k)) (e₁ k).1 (c₁ k)) :
    RunsS P env d₀
      (.case (.primitive .equal [t, .literal (.nat 0)])
        [.letIn (.primitive .truncatedSubtract [t, .literal (.nat 1)]) b, a] [0, 0])
      (encodeValue (Nat.casesOn (motive := fun _ ↦ Dict × α) n e₀ e₁))
      (Nat.casesOn (motive := fun _ ↦ Dict × α) n e₀ e₁).1
      (c + Price.op .equal n 0 +
        Nat.casesOn (motive := fun _ ↦ ℕ) n c₀
          (fun k ↦ c + Price.op .truncatedSubtract n 1 + c₁ k + Price.letIn) + Price.case) :=
  (caseNatS h h₀ h₁).of_dict (by cases n <;> rfl)

theorem caseNat {t a b : Term} {n : ℕ} {e₀ : α} {e₁ : ℕ → α} {c c₀ : ℕ} {c₁ : ℕ → ℕ}
    (h : Runs P env t (encodeValue n) c)
    (h₀ : n = 0 → Runs P env a (encodeValue e₀) c₀)
    (h₁ : ∀ k, n = k + 1 → Runs P (encodeValue k :: env) b (encodeValue (e₁ k)) (c₁ k)) :
    Runs P env
      (.case (.primitive .equal [t, .literal (.nat 0)])
        [.letIn (.primitive .truncatedSubtract [t, .literal (.nat 1)]) b, a] [0, 0])
      (encodeValue (Nat.casesOn (motive := fun _ ↦ α) n e₀ e₁))
      (c + Price.op .equal n 0 +
        Nat.casesOn (motive := fun _ ↦ ℕ) n c₀
          (fun k ↦ c + Price.op .truncatedSubtract n 1 + c₁ k + Price.letIn) + Price.case) :=
  fun d ↦ (caseNatS h (fun hn ↦ h₀ hn d) fun k hn ↦ h₁ k hn d).of_dict (by cases n <;> rfl)

end Rule

/-! ## Prices on one-limb operands -/

namespace Price

variable {a b : ℕ}

theorem op_add_lt (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hab : a + b < 2 ^ 64) :
    op .add a b = 2 * fetch + 1 + put := by
  simp only [op, opBody, Op.price, Op.eval, limbs_eq_one ha, limbs_eq_one hb, limbs_eq_one hab,
    Nat.max_self]

theorem op_sub_lt (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    op .truncatedSubtract a b = 2 * fetch + 1 + put := by
  simp only [op, opBody, Op.price, Op.eval, limbs_eq_one ha, limbs_eq_one hb,
    limbs_eq_one (Nat.lt_of_le_of_lt (Nat.sub_le a b) ha), Nat.max_self]

theorem op_mul_lt (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hab : a * b < 2 ^ 64) :
    op .multiply a b = 2 * fetch + 1 + put := by
  simp only [op, opBody, Op.price, Op.eval, limbs_eq_one ha, limbs_eq_one hb, limbs_eq_one hab,
    Nat.mul_one, Nat.max_self]

theorem op_div_lt (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    op .divide a b = 2 * fetch + 1 + put := by
  simp only [op, opBody, Op.price, Op.eval, limbs_eq_one ha, limbs_eq_one hb,
    limbs_eq_one (Nat.lt_of_le_of_lt (Nat.div_le_self a b) ha), Nat.mul_one, Nat.max_self]

theorem op_mod_lt (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    op .modulo a b = 2 * fetch + 3 + put := by
  have hq : a / b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self a b) ha
  have hm : b * (a / b) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_div_le a b) ha
  simp only [op, opBody, Op.price, Op.eval, limbs_eq_one ha, limbs_eq_one hb, limbs_eq_one hq,
    limbs_eq_one hm, limbs_eq_one (Nat.lt_of_le_of_lt (Nat.sub_le a _) ha), Nat.mul_one,
    Nat.max_self]

theorem op_and_lt (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    op .bitwiseAnd a b = 2 * fetch + 1 + put := by
  simp only [op, opBody, Op.price, Op.eval, limbs_eq_one ha, limbs_eq_one hb,
    limbs_eq_one (Nat.lt_of_le_of_lt Nat.and_le_left ha), Nat.max_self]

theorem op_xor_lt (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    op .bitwiseXor a b = 2 * fetch + 1 + put := by
  simp only [op, opBody, Op.price, Op.eval, limbs_eq_one ha, limbs_eq_one hb,
    limbs_eq_one (Nat.xor_lt_two_pow ha hb), Nat.max_self]

theorem op_or_lt (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    op .bitwiseOr a b = 2 * fetch + 3 + put := by
  have hx : a ^^^ b < 2 ^ 64 := Nat.xor_lt_two_pow ha hb
  have hn : a &&& b < 2 ^ 64 := Nat.lt_of_le_of_lt Nat.and_le_left ha
  simp only [op, opBody, Op.price, Op.eval, limbs_eq_one ha, limbs_eq_one hb, limbs_eq_one hx,
    limbs_eq_one hn, limbs_eq_one (Nat.xor_lt_two_pow hx hn), Nat.max_self]

theorem op_shiftRight_lt (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    op .shiftRight a b = 2 * fetch + 1 + put := by
  simp only [op, opBody, Op.price, Op.eval, limbs_eq_one ha, limbs_eq_one hb,
    limbs_eq_one (Nat.lt_of_le_of_lt (Nat.shiftRight_le a b) ha), Nat.max_self]

theorem op_shiftLeft_lt (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hab : a <<< b < 2 ^ 64) :
    op .shiftLeft a b = 2 * fetch + 1 + put := by
  simp only [op, opBody, Op.price, Op.eval, limbs_eq_one ha, limbs_eq_one hb, limbs_eq_one hab,
    Nat.max_self]

theorem op_equal_lt (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    op .equal a b = 2 * fetch + 4 + put := by
  simp only [op, opBody, Op.price, Op.eval, limbs_eq_one ha, limbs_eq_one hb,
    limbs_eq_one (Nat.xor_lt_two_pow ha hb), Nat.max_self]

theorem op_lessThan_lt (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    op .lessThan a b = 2 * fetch + 3 + put := by
  simp only [op, opBody, Op.price, limbs_eq_one ha, limbs_eq_one hb, Nat.min_self]

end Price

end

end LeanVM.Ram

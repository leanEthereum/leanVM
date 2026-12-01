module

public import LeanVM.Ram.Rules.CoreScalar
public import LeanVM.Ram.Rules.CoreCall
public import LeanVM.Ram.Rules.CoreData
import LeanVM.Ram.Lang.Rewrite

/-!
# Rules: words, `K`, bytes, `decide`

The compiler's rules on `UInt64`, `K` and `UInt8` (`wordLit` to `decideNot`). A word, a byte and an
element of `K` are numbers below `2^64`, one limb: a primitive on them costs at most `Price.word`
whatever their values (`Price.opBody_le_word`), so their rules have constant prices. A primitive on
numbers of any size costs `Price.op o a b` (`nat₂`).
-/

namespace LeanVM.Ram

open LeanVM.Ram.Lang (MachineValue MachineProgram Term PrimitiveOperation Includes encodeValue)
open LeanVM.CostMachine (Op limbs)
open LeanVM.Parameters (K)
open LeanVM.Protocol.Verifier (carryless)

@[expose] public section

namespace Price

/-- A primitive on words: both fetched, at most four limb operations (`opBody_le_word`), the
put. -/
def word : ℕ := 2 * fetch + 4 + put

/-- `K`'s product (`Rule.kMul`): six primitives on at most two limbs, the `let`. -/
def kMul : ℕ := 6 * word + letIn

theorem op_le_word {o : PrimitiveOperation} {a b : ℕ} (h : opBody o a b ≤ 4) :
    op o a b ≤ word := by
  unfold op word; omega

theorem limbs_le_two {x : ℕ} (h : x < 2 ^ 128) : limbs x ≤ 2 :=
  (LeanVM.Ram.Lang.limbs_le_iff (by omega)).2 h

/-- A primitive's own operations on two words, but `<<<`'s: at most four limb operations. -/
theorem opBody_le_word {o : PrimitiveOperation} {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (ho : o ≠ .shiftLeft) : opBody o a b ≤ 4 := by
  have one {x : ℕ} (h : x ≤ a) : limbs x = 1 := limbs_eq_one (by omega)
  have ha1 : limbs a = 1 := one le_rfl
  have hb1 : limbs b = 1 := limbs_eq_one hb
  have hx : a ^^^ b < 2 ^ 64 := Nat.xor_lt_two_pow ha hb
  have hand := one (x := a &&& b) Nat.and_le_left
  cases o with
  | shiftLeft => exact absurd rfl ho
  | bitwiseAnd => simp only [opBody, Op.price, Op.eval, ha1, hb1, hand]; omega
  | bitwiseXor | equal => simp only [opBody, Op.price, Op.eval, ha1, hb1, limbs_eq_one hx]; omega
  | bitwiseOr =>
    have h3 : limbs (a ^^^ b ^^^ a &&& b) = 1 :=
      limbs_eq_one (Nat.xor_lt_two_pow hx (Nat.lt_of_le_of_lt Nat.and_le_left ha))
    simp only [opBody, Op.price, Op.eval, ha1, hb1, hand, limbs_eq_one hx, h3]; omega
  | shiftRight =>
    simp only [opBody, Op.price, Op.eval, ha1, hb1, one (Nat.shiftRight_le a b)]; omega
  | add =>
    have := limbs_le_two (x := a + b) (by omega)
    simp only [opBody, Op.price, Op.eval, ha1, hb1]; omega
  | truncatedSubtract =>
    simp only [opBody, Op.price, Op.eval, ha1, hb1, one (Nat.sub_le a b)]; omega
  | multiply =>
    have := limbs_le_two (Nat.mul_lt_mul'' ha hb |>.trans_eq (by norm_num))
    simp only [opBody, Op.price, Op.eval, ha1, hb1]; omega
  | divide => simp only [opBody, Op.price, Op.eval, ha1, hb1, one (Nat.div_le_self a b)]; omega
  | modulo =>
    simp only [opBody, Op.price, Op.eval, ha1, hb1, one (Nat.div_le_self a b),
      one (Nat.mul_div_le a b), one (Nat.sub_le a (b * (a / b)))]; omega
  | carrylessMultiply =>
    have := limbs_le_two (Nat.lt_of_lt_of_le (LeanVM.Ram.Lang.carryless_lt ha hb)
      (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [opBody, Op.price, Op.eval, ha1, hb1]; omega
  | lessThan => simp only [opBody, Op.price, ha1, hb1]; omega
  | _ => simp only [opBody]; omega

/-- An operation on numbers of at most two limbs with such a result: at most four limb
operations. -/
theorem opPrice_le_four {o : Op} {a b : ℕ} (ha : a < 2 ^ 128) (hb : b < 2 ^ 128)
    (hr : o.eval a b < 2 ^ 128) : o.price a b ≤ 4 := by
  have := limbs_le_two ha
  have := limbs_le_two hb
  have := limbs_le_two hr
  have := Nat.mul_le_mul (limbs_le_two ha) (limbs_le_two hb)
  cases o <;> simp only [Op.price] <;> omega

end Price

namespace Rule

open LeanVM.Ram.Lang (enc_word enc_u8 enc_k enc_bool uint64_toNat_not u8_lt mulKNat mulKNat_eq
  mulKNat_lt)

variable {P : MachineProgram} {env : List MachineValue}

/-! ## Literals -/

theorem wordLit (x : UInt64) {n : ℕ} (hn : x.toNat = n) :
    Runs P env (.literal (.nat n)) (encodeValue x) 0 :=
  hn ▸ Runs.val _

theorem kLit (x : K) {n : ℕ} (hn : x.lane.toNat = n) :
    Runs P env (.literal (.nat n)) (encodeValue x) 0 :=
  hn ▸ Runs.val _

theorem u8Lit (x : UInt8) {n : ℕ} (hn : x.toNat = n) :
    Runs P env (.literal (.nat n)) (encodeValue x) 0 :=
  hn ▸ Runs.val _

/-! ## Primitives of two numbers -/

/-- A primitive of two numbers. -/
theorem nat₂ {o : PrimitiveOperation} {t u : Term} {x y : ℕ} {v : MachineValue} {c d : ℕ}
    (h : Runs P env t (.nat x) c) (hb : Runs P env u (.nat y) d)
    (ho : scalarResult o x y = some v) :
    Runs P env (.primitive o [t, u]) v (c + d + Price.op o x y) :=
  (Runs.op (RunsList.cons h (RunsList.cons hb RunsList.nil)) ho).of_eq (by omega)

/-- A primitive of two words, but `<<<`: at most `Price.word`. -/
theorem word₂ {o : PrimitiveOperation} {t u : Term} {x y : ℕ} {v : MachineValue} {c d : ℕ}
    (h : Runs P env t (.nat x) c) (hb : Runs P env u (.nat y) d) (hx : x < 2 ^ 64)
    (hy : y < 2 ^ 64) (ho : scalarResult o x y = some v) (hs : o ≠ .shiftLeft := by nofun) :
    Runs P env (.primitive o [t, u]) v (c + d + Price.word) :=
  (nat₂ h hb ho).mono (Nat.add_le_add_left (Price.op_le_word (Price.opBody_le_word hx hy hs)) _)

/-! ## Words -/

theorem wXor {t u : Term} {a b : UInt64} {c d : ℕ} (h : Runs P env t (encodeValue a) c)
    (hb : Runs P env u (encodeValue b) d) :
    Runs P env (.primitive .bitwiseXor [t, u]) (encodeValue (a ^^^ b)) (c + d + Price.word) :=
  word₂ h hb a.toNat_lt b.toNat_lt (by rw [enc_word, UInt64.toNat_xor]; rfl)

/-- `a - b` of words: `(a + (2^64 - b)) &&& (2^64 - 1)`. -/
theorem wSub {t u : Term} {a b : UInt64} {c d : ℕ} (h : Runs P env t (encodeValue a) c)
    (hb : Runs P env u (encodeValue b) d) :
    Runs P env (.primitive .bitwiseAnd [.primitive .add [t, .primitive .truncatedSubtract
        [.literal (.nat 18446744073709551616), u]], .literal (.nat 18446744073709551615)])
      (encodeValue (a - b))
      (c + (0 + d + Price.op .truncatedSubtract 18446744073709551616 b.toNat) +
        Price.op .add a.toNat (18446744073709551616 - b.toNat) + 0 +
        Price.op .bitwiseAnd (a.toNat + (18446744073709551616 - b.toNat)) 18446744073709551615) :=
  nat₂ (nat₂ h (nat₂ (Runs.val (.nat 18446744073709551616)) hb rfl) rfl)
    (Runs.val (.nat 18446744073709551615)) (by
      show some (MachineValue.nat _) = some (MachineValue.nat _)
      rw [UInt64.toNat_sub, show (18446744073709551615 : ℕ) = 2 ^ 64 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, Nat.add_comm])

theorem wAnd {t u : Term} {a b : UInt64} {c d : ℕ} (h : Runs P env t (encodeValue a) c)
    (hb : Runs P env u (encodeValue b) d) :
    Runs P env (.primitive .bitwiseAnd [t, u]) (encodeValue (a &&& b)) (c + d + Price.word) :=
  word₂ h hb a.toNat_lt b.toNat_lt (by rw [enc_word, UInt64.toNat_and]; rfl)

theorem wOr {t u : Term} {a b : UInt64} {c d : ℕ} (h : Runs P env t (encodeValue a) c)
    (hb : Runs P env u (encodeValue b) d) :
    Runs P env (.primitive .bitwiseOr [t, u]) (encodeValue (a ||| b)) (c + d + Price.word) :=
  word₂ h hb a.toNat_lt b.toNat_lt (by rw [enc_word, UInt64.toNat_or]; rfl)

/-- `~~~a`: `a ^^^ (2^64 - 1)`. -/
theorem wNot {t : Term} {a : UInt64} {c : ℕ} (h : Runs P env t (encodeValue a) c) :
    Runs P env (.primitive .bitwiseXor [t, .literal (.nat 18446744073709551615)])
      (encodeValue (~~~a)) (c + Price.word) :=
  (word₂ h (Runs.val _) a.toNat_lt (by decide)
    (by rw [enc_word, uint64_toNat_not]; rfl)).of_eq (by omega)

/-- `a <<< b`: `(a <<< (b &&& 63)) &&& (2^64 - 1)`. -/
theorem wShl {t u : Term} {a b : UInt64} {c d : ℕ} (h : Runs P env t (encodeValue a) c)
    (hb : Runs P env u (encodeValue b) d) :
    Runs P env (.primitive .bitwiseAnd [.primitive .shiftLeft [t, .primitive .bitwiseAnd
        [u, .literal (.nat 63)]], .literal (.nat 18446744073709551615)])
      (encodeValue (a <<< b)) (c + d + 3 * Price.word) := by
  have ha := a.toNat_lt
  have hs : b.toNat &&& 63 < 64 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hl : a.toNat <<< (b.toNat &&& 63) < 2 ^ 128 := by
    rw [Nat.shiftLeft_eq]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le ha
      (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt hs)) (Nat.two_pow_pos _)) (by norm_num)
  have hm := word₂ (o := .bitwiseAnd) hb (Runs.val (.nat 63)) b.toNat_lt (by decide) rfl
  have hv : scalarResult .bitwiseAnd (a.toNat <<< (b.toNat &&& 63)) 18446744073709551615 =
      some (encodeValue (a <<< b)) := by
    rw [enc_word, UInt64.toNat_shiftLeft]
    show some (MachineValue.nat _) = _
    rw [show (18446744073709551615 : ℕ) = 2 ^ 64 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show (63 : ℕ) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  refine (nat₂ (nat₂ (o := .shiftLeft) h hm rfl) (Runs.val _) hv).mono ?_
  have e1 := Price.op_le_word (o := .shiftLeft)
    (Price.opPrice_le_four (o := .shiftLeft) (by omega) (by omega) hl)
  have e2 := Price.op_le_word (o := .bitwiseAnd) (Price.opPrice_le_four (o := .and)
    (b := 18446744073709551615) hl (by decide)
    (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)))
  omega

/-- `a >>> b`: `a >>> (b &&& 63)`. -/
theorem wShr {t u : Term} {a b : UInt64} {c d : ℕ} (h : Runs P env t (encodeValue a) c)
    (hb : Runs P env u (encodeValue b) d) :
    Runs P env (.primitive .shiftRight [t, .primitive .bitwiseAnd [u, .literal (.nat 63)]])
      (encodeValue (a >>> b)) (c + d + 2 * Price.word) := by
  have hs : b.toNat &&& 63 < 64 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hm := word₂ (o := .bitwiseAnd) hb (Runs.val (.nat 63)) b.toNat_lt (by decide) rfl
  refine (word₂ h hm a.toNat_lt (by omega) ?_).of_eq (by omega)
  rw [enc_word, UInt64.toNat_shiftRight, show (63 : ℕ) = 2 ^ 6 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]; rfl

theorem wordLt {t u : Term} {a b : UInt64} {c d : ℕ} (h : Runs P env t (encodeValue a) c)
    (hb : Runs P env u (encodeValue b) d) :
    Runs P env (.primitive .lessThan [t, u]) (encodeValue (decide (a < b))) (c + d + Price.word) :=
  word₂ h hb a.toNat_lt b.toNat_lt (by simp [scalarResult, enc_bool, UInt64.lt_iff_toNat_lt])

theorem wordEq {t u : Term} {a b : UInt64} {c d : ℕ} (h : Runs P env t (encodeValue a) c)
    (hb : Runs P env u (encodeValue b) d) :
    Runs P env (.primitive .equal [t, u]) (encodeValue (decide (a = b))) (c + d + Price.word) :=
  word₂ h hb a.toNat_lt b.toNat_lt
    (by simp [scalarResult, enc_bool, MachineValue.ofBool, UInt64.toNat_inj])

theorem wordBEq {t u : Term} {a b : UInt64} {c d : ℕ} (h : Runs P env t (encodeValue a) c)
    (hb : Runs P env u (encodeValue b) d) :
    Runs P env (.primitive .equal [t, u]) (encodeValue (a == b)) (c + d + Price.word) :=
  word₂ h hb a.toNat_lt b.toNat_lt
    (by simp [scalarResult, enc_bool, MachineValue.ofBool, UInt64.toNat_inj])

/-- `UInt64.toNat`: the same number. -/
theorem wToNat {t : Term} {a : UInt64} {c : ℕ} (h : Runs P env t (encodeValue a) c) :
    Runs P env t (encodeValue a.toNat) c := h

/-- `n.toUInt64`: `n &&& (2^64 - 1)`. -/
theorem natToUInt64 {t : Term} {n : ℕ} {c : ℕ} (h : Runs P env t (encodeValue n) c) :
    Runs P env (.primitive .bitwiseAnd [t, .literal (.nat 18446744073709551615)])
      (encodeValue n.toUInt64) (c + Price.op .bitwiseAnd n 18446744073709551615) :=
  (nat₂ h (Runs.val _) (by
    rw [enc_word, Nat.toUInt64_eq, UInt64.toNat_ofNat']
    show some (MachineValue.nat _) = _
    rw [show (18446744073709551615 : ℕ) = 2 ^ 64 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod])).of_eq (by omega)

/-- `UInt64.ofNat n`: `n &&& (2^64 - 1)`. -/
theorem uint64OfNat {t : Term} {n : ℕ} {c : ℕ} (h : Runs P env t (encodeValue n) c) :
    Runs P env (.primitive .bitwiseAnd [t, .literal (.nat 18446744073709551615)])
      (encodeValue (UInt64.ofNat n)) (c + Price.op .bitwiseAnd n 18446744073709551615) :=
  natToUInt64 h

/-! ## `K` -/

/-- `K.lane`: the same number. -/
theorem kLane {t : Term} {a : K} {c : ℕ} (h : Runs P env t (encodeValue a) c) :
    Runs P env t (encodeValue a.lane) c := h

/-- `K.ofLane`: the same number. -/
theorem kOfLane {t : Term} {w : UInt64} {c : ℕ} (h : Runs P env t (encodeValue w) c) :
    Runs P env t (encodeValue (K.ofLane w)) c := h

theorem kAdd {t u : Term} {a b : K} {c d : ℕ} (h : Runs P env t (encodeValue a) c)
    (hb : Runs P env u (encodeValue b) d) :
    Runs P env (.primitive .bitwiseXor [t, u]) (encodeValue (a + b)) (c + d + Price.word) :=
  wXor (a := a.lane) (b := b.lane) h hb

theorem kSub {t u : Term} {a b : K} {c d : ℕ} (h : Runs P env t (encodeValue a) c)
    (hb : Runs P env u (encodeValue b) d) :
    Runs P env (.primitive .bitwiseXor [t, u]) (encodeValue (a - b)) (c + d + Price.word) :=
  wXor (a := a.lane) (b := b.lane) h hb

theorem kEq {t u : Term} {a b : K} {inst : Decidable (a = b)} {c d : ℕ}
    (h : Runs P env t (encodeValue a) c) (hb : Runs P env u (encodeValue b) d) :
    Runs P env (.primitive .equal [t, u]) (encodeValue (@decide (a = b) inst))
      (c + d + Price.word) := by
  have : @decide (a = b) inst = decide (a.lane = b.lane) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    exact ⟨fun e ↦ e ▸ rfl, fun e ↦ by
      rw [← show K.ofLane a.lane = a from rfl, ← show K.ofLane b.lane = b from rfl, e]⟩
  rw [this]
  exact wordEq (a := a.lane) (b := b.lane) h hb

theorem kBEq {t u : Term} {a b : K} {c d : ℕ} (h : Runs P env t (encodeValue a) c)
    (hb : Runs P env u (encodeValue b) d) :
    Runs P env (.primitive .equal [t, u]) (encodeValue (a == b)) (c + d + Price.word) := by
  have : (a == b) = (a.lane == b.lane) := by
    obtain ⟨x⟩ := a
    obtain ⟨y⟩ := b
    by_cases hxy : x = y
    · subst hxy; simp [K.lane]
    · have h1 : (⟨x⟩ : UInt64) ≠ ⟨y⟩ := fun e ↦ hxy (by cases e; rfl)
      have h2 : ((⟨x⟩ : K) == ⟨y⟩) = false := by
        show (x == y) = false
        simp [hxy]
      simp [K.lane, h1, h2]
  rw [this]
  exact wordBEq (a := a.lane) (b := b.lane) h hb

/-! ## The product in `K`

`mulKNat` (`Ram/Lang/FieldMul.lean`): the carry-less product `p` of the lanes, then Barrett's
reduction by the modulus `x^64 + x^4 + x^3 + x + 1` (`0x1000000000000001B`), every number of at
most two limbs. -/

/-- **`a * b` in `K`**, at a constant price. -/
theorem kMul {t u : Term} {a b : K} {c d : ℕ} (h : Runs P env t (encodeValue a) c)
    (hb : Runs P env u (encodeValue b) d) :
    Runs P env (.letIn (.primitive .carrylessMultiply [t, u])
      (.primitive .bitwiseXor [.position 0, .primitive .carrylessMultiply [.primitive .shiftRight
        [.primitive .carrylessMultiply [.primitive .shiftRight [.position 0, .literal (.nat 64)],
          .literal (.nat 0x1000000000000001B)], .literal (.nat 64)],
        .literal (.nat 0x1000000000000001B)]]))
      (encodeValue (a * b)) (c + d + Price.kMul) := by
  have hA := a.lane.toNat_lt
  have hB := b.lane.toNat_lt
  have hres := mulKNat_lt a b
  rw [enc_k, ← mulKNat_eq]
  rw [enc_k] at h hb
  generalize a.lane.toNat = A at *
  generalize b.lane.toNat = B at *
  have hp : carryless A B < 2 ^ 127 := LeanVM.Ram.Lang.carryless_lt (n := 64) (m := 64) hA hB
  have hM : (0x1000000000000001B : ℕ) < 2 ^ 65 := by norm_num
  have hv : Runs P (.nat (carryless A B) :: env) (.position 0) (.nat (carryless A B)) 0 :=
    Runs.var rfl
  have r1 := nat₂ (o := .shiftRight) hv (Runs.val (.nat 64)) rfl
  have r2 := nat₂ (o := .carrylessMultiply) r1 (Runs.val (.nat 0x1000000000000001B)) rfl
  have r3 := nat₂ (o := .shiftRight) r2 (Runs.val (.nat 64)) rfl
  have r4 := nat₂ (o := .carrylessMultiply) r3 (Runs.val (.nat 0x1000000000000001B)) rfl
  have r5 := nat₂ (o := .bitwiseXor) (v := .nat (mulKNat A B)) hv r4 rfl
  refine (Runs.letIn (word₂ (o := .carrylessMultiply) h hb hA hB rfl) r5).mono ?_
  generalize carryless A B = p at *
  generalize hx : p >>> 64 = x
  generalize hy : carryless x 0x1000000000000001B = y
  generalize hz : y >>> 64 = z
  generalize hw : carryless z 0x1000000000000001B = w
  have hx' : x < 2 ^ 63 := by omega
  have hy' : y < 2 ^ 127 := hy ▸ LeanVM.Ram.Lang.carryless_lt hx' hM
  have hz' : z < 2 ^ 63 := by omega
  have hw' : w < 2 ^ 127 := hw ▸ LeanVM.Ram.Lang.carryless_lt hz' hM
  have e1 := Price.opPrice_le_four (o := .shiftRight) (a := p) (b := 64) (by omega) (by norm_num)
    (by simp only [Op.eval]; omega)
  have e2 := Price.opPrice_le_four (o := .carrylessMultiply) (a := x) (b := 0x1000000000000001B)
    (by omega) (by omega) (by simp only [Op.eval]; omega)
  have e3 := Price.opPrice_le_four (o := .shiftRight) (a := y) (b := 64) (by omega) (by norm_num)
    (by simp only [Op.eval]; omega)
  have e4 := Price.opPrice_le_four (o := .carrylessMultiply) (a := z) (b := 0x1000000000000001B)
    (by omega) (by omega) (by simp only [Op.eval]; omega)
  have e5 := Price.opPrice_le_four (o := .xor) (a := p) (b := w) (by omega) (by omega)
    (Nat.xor_lt_two_pow (by omega) (by omega))
  simp only [Price.kMul, Price.op, Price.opBody, Price.word]
  omega

/-- The product in `K` as a function, compiled once: its body is
`kMul`'s code on the two arguments (`kMulBody`), and every product is a call of it (`kMulCall`). -/
def kMulFn (a b : K) : K := a * b

/-- `kMul`'s code on the arguments `0` and `1`. -/
def kMulBody : Term :=
  .letIn (.primitive .carrylessMultiply [.position 0, .position 1])
    (.primitive .bitwiseXor [.position 0, .primitive .carrylessMultiply [.primitive .shiftRight
      [.primitive .carrylessMultiply [.primitive .shiftRight [.position 0, .literal (.nat 64)],
        .literal (.nat 0x1000000000000001B)], .literal (.nat 64)],
      .literal (.nat 0x1000000000000001B)]])

theorem kMulBody_runs (a b : K) :
    Runs P [encodeValue a, encodeValue b] kMulBody (encodeValue (a * b)) Price.kMul :=
  (kMul (Runs.var rfl) (Runs.var rfl)).of_eq (by omega)

/-- **`a * b` in `K`**: a call of the product's body (`kMulBody`) at `j`, at a constant price. -/
theorem kMulCall {t u : Term} {a b : K} {c d j : ℕ} {body : Term} (hP : Includes P [(j, body)])
    (hbody : body = kMulBody) (h : Runs P env t (encodeValue a) c)
    (hb : Runs P env u (encodeValue b) d) :
    Runs P env (.call j [t, u]) (encodeValue (a * b))
      (c + d + (Price.kMul + Price.body) + Price.call 2) := by
  subst hbody
  exact (Runs.call (RunsList.cons h (RunsList.cons hb RunsList.nil))
    (RunsBody.intro (hP.get List.mem_cons_self) (kMulBody_runs a b))).of_eq rfl

/-! ## Bytes -/

theorem u8Xor {t u : Term} {a b : UInt8} {c d : ℕ} (h : Runs P env t (encodeValue a) c)
    (hb : Runs P env u (encodeValue b) d) :
    Runs P env (.primitive .bitwiseXor [t, u]) (encodeValue (a ^^^ b)) (c + d + Price.word) :=
  word₂ h hb (u8_lt a) (u8_lt b) (by rw [enc_u8, UInt8.toNat_xor]; rfl)

theorem u8And {t u : Term} {a b : UInt8} {c d : ℕ} (h : Runs P env t (encodeValue a) c)
    (hb : Runs P env u (encodeValue b) d) :
    Runs P env (.primitive .bitwiseAnd [t, u]) (encodeValue (a &&& b)) (c + d + Price.word) :=
  word₂ h hb (u8_lt a) (u8_lt b) (by rw [enc_u8, UInt8.toNat_and]; rfl)

theorem u8Or {t u : Term} {a b : UInt8} {c d : ℕ} (h : Runs P env t (encodeValue a) c)
    (hb : Runs P env u (encodeValue b) d) :
    Runs P env (.primitive .bitwiseOr [t, u]) (encodeValue (a ||| b)) (c + d + Price.word) :=
  word₂ h hb (u8_lt a) (u8_lt b) (by rw [enc_u8, UInt8.toNat_or]; rfl)

/-- A byte as a word: the same number. -/
theorem u8ToUInt64 {t : Term} {a : UInt8} {c : ℕ} (h : Runs P env t (encodeValue a) c) :
    Runs P env t (encodeValue a.toUInt64) c := by
  rw [enc_word, UInt8.toNat_toUInt64]; exact h

/-- A word's low byte: `&&& 255`. -/
theorem u64ToUInt8 {t : Term} {a : UInt64} {c : ℕ} (h : Runs P env t (encodeValue a) c) :
    Runs P env (.primitive .bitwiseAnd [t, .literal (.nat 255)]) (encodeValue a.toUInt8)
      (c + Price.word) :=
  (word₂ h (Runs.val _) a.toNat_lt (by decide) (by
    rw [enc_u8, UInt64.toNat_toUInt8]
    show some (MachineValue.nat _) = _
    rw [show (255 : ℕ) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod])).of_eq (by omega)

/-- A byte's number: the same number. -/
theorem uint8ToNat {t : Term} {x : UInt8} {c : ℕ} (h : Runs P env t (encodeValue x) c) :
    Runs P env t (encodeValue x.toNat) c := h

theorem uint8Eq {t u : Term} {a b : UInt8} {inst : Decidable (a = b)} {c d : ℕ}
    (h : Runs P env t (encodeValue a) c) (hb : Runs P env u (encodeValue b) d) :
    Runs P env (.primitive .equal [t, u]) (encodeValue (@decide (a = b) inst))
      (c + d + Price.word) :=
  word₂ h hb (u8_lt a) (u8_lt b) (by
    have : decide (a.toNat = b.toNat) = @decide (a = b) inst := by
      by_cases hab : a = b
      · simp [hab]
      · have : a.toNat ≠ b.toNat := fun e ↦ hab (UInt8.toNat_inj.1 e)
        simp [hab, this]
    simp only [scalarResult, enc_bool, this])

theorem u8Lt {t u : Term} {a b : UInt8} {inst : Decidable (a < b)} {c d : ℕ}
    (h : Runs P env t (encodeValue a) c) (hb : Runs P env u (encodeValue b) d) :
    Runs P env (.primitive .lessThan [t, u]) (encodeValue (@decide (a < b) inst))
      (c + d + Price.word) :=
  word₂ h hb (u8_lt a) (u8_lt b) (by
    have : decide (a.toNat < b.toNat) = @decide (a < b) inst := by
      by_cases hab : a < b
      · simp [hab, UInt8.lt_iff_toNat_lt.1 hab]
      · simp [hab, show ¬ a.toNat < b.toNat from fun e ↦ hab (UInt8.lt_iff_toNat_lt.2 e)]
    simp only [scalarResult, enc_bool, this])

/-! ## `decide` -/

/-- `decide (b = true)` is `b`. -/
theorem decideEqTrue {t : Term} {b : Bool} {c : ℕ} (h : Runs P env t (encodeValue b) c) :
    Runs P env t (encodeValue (decide (b = true))) c := by
  cases b <;> exact h

/-- `decide (p ∧ q)`, short-circuit. -/
theorem decideAnd {t u : Term} {p q : Prop} [Decidable p] [Decidable q]
    {inst : Decidable (p ∧ q)} {c d : ℕ} (h : Runs P env t (encodeValue (decide p)) c)
    (hq : p → Runs P env u (encodeValue (decide q)) d) :
    Runs P env (.case t [.constructor 0 [], u] [0, 0]) (encodeValue (@decide (p ∧ q) inst))
      (c + (if p then d else 0) + Price.case) := by
  by_cases hp : p
  · simpa [hp] using Runs.case (k := 1) (fs := []) (by simpa [hp] using h) rfl rfl (hq hp)
  · simpa [hp, enc_bool, MachineValue.ofBool] using
      Runs.case (k := 0) (fs := []) (by simpa [hp] using h) rfl rfl (Runs.tag (P := P) 0)

/-- `decide (p ∨ q)`, short-circuit. -/
theorem decideOr {t u : Term} {p q : Prop} [Decidable p] [Decidable q]
    {inst : Decidable (p ∨ q)} {c d : ℕ} (h : Runs P env t (encodeValue (decide p)) c)
    (hq : ¬p → Runs P env u (encodeValue (decide q)) d) :
    Runs P env (.case t [u, .constructor 1 []] [0, 0]) (encodeValue (@decide (p ∨ q) inst))
      (c + (if p then 0 else d) + Price.case) := by
  by_cases hp : p
  · simpa [hp, enc_bool, MachineValue.ofBool] using
      Runs.case (k := 1) (fs := []) (by simpa [hp] using h) rfl rfl (Runs.tag (P := P) 1)
  · simpa [hp] using Runs.case (k := 0) (fs := []) (by simpa [hp] using h) rfl rfl (hq hp)

/-- `decide ¬p`. -/
theorem decideNot {t : Term} {p : Prop} [Decidable p] {inst : Decidable ¬p} {c : ℕ}
    (h : Runs P env t (encodeValue (decide p)) c) :
    Runs P env (.case t [.constructor 1 [], .constructor 0 []] [0, 0])
      (encodeValue (@decide (¬p) inst)) (c + Price.case) := by
  by_cases hp : p
  · simpa [hp, enc_bool, MachineValue.ofBool] using
      Runs.case (k := 1) (fs := []) (by simpa [hp] using h) rfl rfl (Runs.tag (P := P) 0)
  · simpa [hp, enc_bool, MachineValue.ofBool] using
      Runs.case (k := 0) (fs := []) (by simpa [hp] using h) rfl rfl (Runs.tag (P := P) 1)

end Rule

end

end LeanVM.Ram

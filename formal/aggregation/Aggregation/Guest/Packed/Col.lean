/-
  Aggregation.Guest.Packed.Col

  Lane expressions: a scalar function of a few lanes, evaluated over whole columns at once.
-/

module

public import Aggregation.Guest.Packed.Lanes

/-!
# Lane expressions

A check that holds position by position is a scalar function of a few lanes: the position's fields
in some columns. `LExp` writes it once; `LExp.evalLane w x e` is its value on the lanes `x k`, of
`w` bits, and `LExp.evalCol w n X e` its value on every lane `i < n` of the columns `X k` at once,
a few operations on big numbers per node, which the kernel runs natively whatever `n`.

`evalCol_spec` says it, once for every expression: lane `i < n` of `evalCol w n X e` is `evalLane`
of the lanes `i` of the columns (`2 ≤ w`). A check `allOne w n X e` (every lane `1`) then holds
lane by lane (`allOne_spec`).

The nodes: a column's lane (`var`), a constant (`cst`), the bitwise `and`, `or`, `xor`, a right
shift within the lane (`shr`), the low bits (`low`), the comparison of the low `w - 1` bits (`le`,
`1` or `0`, by the guard bit of `b + 2^(w-1) - a`, no lane borrowing from the next), a choice
by the low bit of a condition (`ite`), and the sum and the guarded difference of the low `w - 1`
bits (`add`: `a + b`; `sub`: `a + 2^(w-1) - b`, whose low `w - 1` bits are `a - b` when `b ≤ a`,
`evalLane_sub`), which neither carry nor borrow across lanes.
-/

namespace LeanVM.Guest.Packed

@[expose] public section

/-- A lane expression over the lanes of columns `0, 1, …`. -/
inductive LExp where
  | var (k : ℕ)
  | cst (c : ℕ)
  | and (a b : LExp)
  | or (a b : LExp)
  | xor (a b : LExp)
  | shr (a : LExp) (o : ℕ)
  | low (a : LExp) (b : ℕ)
  | le (a b : LExp)
  | ite (c a b : LExp)
  | add (a b : LExp)
  | sub (a b : LExp)

namespace LExp

/-- The value of `e` on lanes `x k` of `w` bits. -/
def evalLane (w : ℕ) (x : ℕ → ℕ) : LExp → ℕ
  | var k => x k % 2 ^ w
  | cst c => c % 2 ^ w
  | and a b => evalLane w x a &&& evalLane w x b
  | or a b => evalLane w x a ||| evalLane w x b
  | xor a b => evalLane w x a ^^^ evalLane w x b
  | shr a o => evalLane w x a >>> o
  | low a b => evalLane w x a % 2 ^ b
  | le a b => if evalLane w x a % 2 ^ (w - 1) ≤ evalLane w x b % 2 ^ (w - 1) then 1 else 0
  | ite c a b => if evalLane w x c % 2 = 1 then evalLane w x a else evalLane w x b
  | add a b => evalLane w x a % 2 ^ (w - 1) + evalLane w x b % 2 ^ (w - 1)
  | sub a b => evalLane w x a % 2 ^ (w - 1) + 2 ^ (w - 1) - evalLane w x b % 2 ^ (w - 1)

/-- The value of `e` on the first `n` lanes of `w` bits of the columns `X k`, as one column. -/
def evalCol (w n : ℕ) (X : ℕ → ℕ) : LExp → ℕ
  | var k => Nat.land (X k) (Nat.sub (Nat.pow 2 (Nat.mul w n)) 1)
  | cst c => rep w n (Nat.mod c (Nat.pow 2 w))
  | and a b => Nat.land (evalCol w n X a) (evalCol w n X b)
  | or a b => Nat.lor (evalCol w n X a) (evalCol w n X b)
  | xor a b => Nat.xor (evalCol w n X a) (evalCol w n X b)
  | shr a o => Nat.land (Nat.shiftRight (evalCol w n X a) o) (rep w n (Nat.sub (Nat.pow 2 (Nat.sub w o)) 1))
  | low a b => Nat.land (evalCol w n X a) (rep w n (Nat.sub (Nat.pow 2 (Nat.min b w)) 1))
  | le a b =>
    Nat.land (Nat.shiftRight (Nat.sub (Nat.add (Nat.land (evalCol w n X b) (rep w n (Nat.sub (Nat.pow 2 (Nat.sub w 1)) 1)))
      (guard w n)) (Nat.land (evalCol w n X a) (rep w n (Nat.sub (Nat.pow 2 (Nat.sub w 1)) 1)))) (Nat.sub w 1)) (ones w n)
  | ite c a b =>
    Nat.lor (Nat.land (evalCol w n X a) (Nat.mul (Nat.land (evalCol w n X c) (ones w n)) (Nat.sub (Nat.pow 2 w) 1)))
      (Nat.land (evalCol w n X b)
        (Nat.xor (Nat.mul (Nat.land (evalCol w n X c) (ones w n)) (Nat.sub (Nat.pow 2 w) 1)) (Nat.sub (Nat.pow 2 (Nat.mul w n)) 1)))
  | add a b =>
    Nat.add (Nat.land (evalCol w n X a) (rep w n (Nat.sub (Nat.pow 2 (Nat.sub w 1)) 1)))
      (Nat.land (evalCol w n X b) (rep w n (Nat.sub (Nat.pow 2 (Nat.sub w 1)) 1)))
  | sub a b =>
    Nat.sub (Nat.add (Nat.land (evalCol w n X a) (rep w n (Nat.sub (Nat.pow 2 (Nat.sub w 1)) 1))) (guard w n))
      (Nat.land (evalCol w n X b) (rep w n (Nat.sub (Nat.pow 2 (Nat.sub w 1)) 1)))

end LExp

/-- **Every lane `i < n` of `e` over the columns `X` is `1`.** -/
def allOne (w n : ℕ) (X : ℕ → ℕ) (e : LExp) : Bool := Nat.beq (LExp.evalCol w n X e) (ones w n)

/-! ## Lanes of the operations -/

variable {w n i : ℕ}

theorem ite_lt {α : Type} (hi : i < n) (a b : α) : (if i < n then a else b) = a := by simp [hi]

theorem lane_lor (a b w i : ℕ) : lane (a ||| b) w i = lane a w i ||| lane b w i := by
  apply Nat.eq_of_testBit_eq; intro j
  simp only [testBit_lane, Nat.testBit_lor]; cases decide (j < w) <;> simp

theorem lane_all (hi : i < n) (x : ℕ) : lane (x &&& (2 ^ (w * n) - 1)) w i = lane x w i := by
  apply Nat.eq_of_testBit_eq; intro j
  simp only [testBit_lane, Nat.testBit_land, Nat.testBit_two_pow_sub_one]
  by_cases hj : j < w
  · simp [hj, (mul_add_lt_mul hj).2 hi]
  · simp [hj]

theorem lane_all_ones (hi : i < n) : lane (2 ^ (w * n) - 1) w i = 2 ^ w - 1 := by
  have := lane_all (w := w) hi (2 ^ (w * n) - 1)
  rw [Nat.and_self] at this
  rw [this]
  apply Nat.eq_of_testBit_eq; intro j
  simp only [testBit_lane, Nat.testBit_two_pow_sub_one]
  by_cases hj : j < w
  · simp [hj, (mul_add_lt_mul hj).2 hi]
  · simp [hj]

theorem rep_lt (hw : 0 < w) {c : ℕ} (hc : c < 2 ^ w) : rep w n c < 2 ^ (w * n) := by
  rw [rep_eq hw]; exact pack_lt fun _ _ ↦ hc

theorem ones_eq : ones w n = rep w n 1 := (Nat.mul_one _).symm

theorem lane_ones (hw : 0 < w) (hi : i < n) : lane (ones w n) w i = 1 := by
  rw [ones_eq, lane_rep hw (Nat.one_lt_two_pow (by omega)), ite_lt hi]

theorem ones_lt (hw : 0 < w) : ones w n < 2 ^ (w * n) := by
  rw [ones_eq]; exact rep_lt hw (Nat.one_lt_two_pow (by omega))

/-- A column is the `pack` of its lanes. -/
theorem eq_pack {x : ℕ} (h : x < 2 ^ (w * n)) : x = pack (lane x w) w n := (pack_lane h).symm

theorem lane_and_rep (hw : 0 < w) {c : ℕ} (hc : c < 2 ^ w) (hi : i < n) (x : ℕ) :
    lane (x &&& rep w n c) w i = lane x w i &&& c := by
  rw [lane_land, lane_rep hw hc, ite_lt hi]

/-- Bit `s` of lane `i`, as the lane of a shift masked by `ones`. -/
theorem lane_bit (hw : 0 < w) (hi : i < n) (x s : ℕ) :
    lane ((x >>> s) &&& ones w n) w i = if x.testBit (w * i + s) then 1 else 0 := by
  rw [ones_eq, lane_and_rep hw (Nat.one_lt_two_pow (by omega)) hi, Nat.and_one_is_mod]
  have h := testBit_lane (x >>> s) w i 0
  rw [Nat.testBit_shiftRight, decide_eq_true hw, Bool.true_and, Nat.add_zero, Nat.testBit_zero] at h
  rw [Nat.add_comm s] at h
  split_ifs with hb
  · rw [hb] at h; simpa using h
  · rw [Bool.not_eq_true] at hb; rw [hb] at h
    have := Nat.mod_two_eq_zero_or_one (lane (x >>> s) w i); simp at h; omega

/-- The column of differences of two columns whose lanes do not borrow. -/
theorem pack_sub {f g : ℕ → ℕ} (h : ∀ i < n, g i ≤ f i) :
    pack f w n - pack g w n = pack (fun i ↦ f i - g i) w n := by
  have : pack (fun i ↦ f i - g i) w n + pack g w n = pack f w n := by
    rw [pack_add]; exact pack_congr fun i hi ↦ Nat.sub_add_cancel (h i hi)
  omega

namespace LExp

theorem evalLane_lt (hw : 0 < w) (x : ℕ → ℕ) : ∀ e : LExp, evalLane w x e < 2 ^ w
  | var _ => Nat.mod_lt _ (Nat.two_pow_pos w)
  | cst _ => Nat.mod_lt _ (Nat.two_pow_pos w)
  | and _ b => Nat.and_lt_two_pow _ (evalLane_lt hw x b)
  | or a b => Nat.or_lt_two_pow (evalLane_lt hw x a) (evalLane_lt hw x b)
  | xor a b => Nat.xor_lt_two_pow (evalLane_lt hw x a) (evalLane_lt hw x b)
  | shr a _ => lt_of_le_of_lt (Nat.shiftRight_le _ _) (evalLane_lt hw x a)
  | low a _ => lt_of_le_of_lt (Nat.mod_le _ _) (evalLane_lt hw x a)
  | le _ _ => by
      show (if _ then 1 else 0) < _
      split_ifs <;> simp [hw.ne']
  | ite _ a b => by
      show (if _ then _ else _) < _
      split_ifs
      · exact evalLane_lt hw x a
      · exact evalLane_lt hw x b
  | add a b => by
      have h2 : 2 ^ w = 2 ^ (w - 1) + 2 ^ (w - 1) := by rw [← two_mul, ← pow_succ']; congr 1; omega
      show _ + _ < _
      have := Nat.mod_lt (evalLane w x a) (Nat.two_pow_pos (w - 1))
      have := Nat.mod_lt (evalLane w x b) (Nat.two_pow_pos (w - 1))
      omega
  | sub a _ => by
      have h2 : 2 ^ w = 2 ^ (w - 1) + 2 ^ (w - 1) := by rw [← two_mul, ← pow_succ']; congr 1; omega
      show _ + _ - _ < _
      have := Nat.mod_lt (evalLane w x a) (Nat.two_pow_pos (w - 1))
      omega

/-- Two columns' low `w - 1` bits, lane by lane. -/
theorem low_cols (hw : 2 ≤ w) {X : ℕ → ℕ} {a b : LExp}
    (iha : evalCol w n X a < 2 ^ (w * n) ∧ ∀ i < n, lane (evalCol w n X a) w i = evalLane w (fun k ↦ lane (X k) w i) a)
    (ihb : evalCol w n X b < 2 ^ (w * n) ∧ ∀ i < n, lane (evalCol w n X b) w i = evalLane w (fun k ↦ lane (X k) w i) b) :
    2 ^ (w - 1) - 1 < 2 ^ w ∧ evalCol w n X a &&& rep w n (2 ^ (w - 1) - 1) < 2 ^ (w * n) ∧
      evalCol w n X b &&& rep w n (2 ^ (w - 1) - 1) < 2 ^ (w * n) ∧
      (∀ i < n, lane (evalCol w n X a &&& rep w n (2 ^ (w - 1) - 1)) w i =
        evalLane w (fun k ↦ lane (X k) w i) a % 2 ^ (w - 1)) ∧
      ∀ i < n, lane (evalCol w n X b &&& rep w n (2 ^ (w - 1) - 1)) w i =
        evalLane w (fun k ↦ lane (X k) w i) b % 2 ^ (w - 1) := by
  have hw0 : 0 < w := by omega
  have hh : 2 ^ (w - 1) - 1 < 2 ^ w := lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) one_pos)
    (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _))
  exact ⟨hh, Nat.and_lt_two_pow _ (rep_lt hw0 hh), Nat.and_lt_two_pow _ (rep_lt hw0 hh),
    fun i hi ↦ by rw [lane_and_rep hw0 hh hi, iha.2 i hi, Nat.and_two_pow_sub_one_eq_mod],
    fun i hi ↦ by rw [lane_and_rep hw0 hh hi, ihb.2 i hi, Nat.and_two_pow_sub_one_eq_mod]⟩

/-- **A lane expression over columns, lane by lane.** -/
theorem evalCol_spec (hw : 2 ≤ w) (X : ℕ → ℕ) : ∀ e : LExp, evalCol w n X e < 2 ^ (w * n) ∧
    ∀ i < n, lane (evalCol w n X e) w i = evalLane w (fun k ↦ lane (X k) w i) e := by
  have hw0 : 0 < w := by omega
  have hall : (2 : ℕ) ^ (w * n) - 1 < 2 ^ (w * n) := Nat.sub_lt (Nat.two_pow_pos _) one_pos
  intro e
  induction e with
  | var k =>
    refine ⟨Nat.and_lt_two_pow _ hall, fun i hi ↦ ?_⟩
    show lane (X k &&& (2 ^ (w * n) - 1)) w i = _
    rw [lane_all hi, evalLane, Nat.mod_eq_of_lt (lane_lt _ _ _)]
  | cst c =>
    have hc : c % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
    exact ⟨rep_lt hw0 hc, fun i hi ↦ by
      show lane (rep w n (c % 2 ^ w)) w i = _; rw [lane_rep hw0 hc, ite_lt hi]; rfl⟩
  | and a b iha ihb =>
    exact ⟨Nat.and_lt_two_pow _ ihb.1, fun i hi ↦ by
      show lane (_ &&& _) w i = _; rw [lane_land, iha.2 i hi, ihb.2 i hi]; rfl⟩
  | or a b iha ihb =>
    exact ⟨Nat.or_lt_two_pow iha.1 ihb.1, fun i hi ↦ by
      show lane (_ ||| _) w i = _; rw [lane_lor, iha.2 i hi, ihb.2 i hi]; rfl⟩
  | xor a b iha ihb =>
    exact ⟨Nat.xor_lt_two_pow iha.1 ihb.1, fun i hi ↦ by
      show lane (_ ^^^ _) w i = _; rw [lane_xor, iha.2 i hi, ihb.2 i hi]; rfl⟩
  | shr a o iha =>
    have hm : 2 ^ (w - o) - 1 < 2 ^ w := lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) one_pos)
      (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _))
    refine ⟨Nat.and_lt_two_pow _ (rep_lt hw0 hm), fun i hi ↦ ?_⟩
    show lane ((evalCol w n X a >>> o) &&& rep w n (2 ^ (w - o) - 1)) w i = evalLane w _ a >>> o
    rw [lane_and_rep hw0 hm hi, ← iha.2 i hi]
    apply Nat.eq_of_testBit_eq; intro j
    simp only [Nat.testBit_land, Nat.testBit_two_pow_sub_one, testBit_lane, Nat.testBit_shiftRight]
    by_cases hj : j < w - o
    · have : j < w := by omega
      have : j + o < w := by omega
      have e : o + (w * i + j) = w * i + (j + o) := by omega
      simp [*, Nat.add_comm o j]
    · by_cases hj' : j + o < w
      · omega
      · simp [hj, hj', Nat.add_comm o j]
  | low a b iha =>
    have hm : 2 ^ (min b w) - 1 < 2 ^ w := lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) one_pos)
      (Nat.pow_le_pow_right (by omega) (Nat.min_le_right _ _))
    refine ⟨Nat.and_lt_two_pow _ (rep_lt hw0 hm), fun i hi ↦ ?_⟩
    show lane (evalCol w n X a &&& rep w n (2 ^ (min b w) - 1)) w i = evalLane w _ a % 2 ^ b
    rw [lane_and_rep hw0 hm hi, iha.2 i hi, Nat.and_two_pow_sub_one_eq_mod]
    have hl := evalLane_lt hw0 (fun k ↦ lane (X k) w i) a
    rcases Nat.le_total b w with h | h
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right h, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt (lt_of_lt_of_le hl (Nat.pow_le_pow_right (by omega) h))]
  | le a b iha ihb =>
    refine ⟨Nat.and_lt_two_pow _ (ones_lt hw0), fun i hi ↦ ?_⟩
    have hh : 2 ^ (w - 1) - 1 < 2 ^ w := lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) one_pos)
      (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _))
    have hp : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by omega) (by omega)
    set M := rep w n (2 ^ (w - 1) - 1)
    set A := evalCol w n X a &&& M
    set B := evalCol w n X b &&& M
    have hA : A < 2 ^ (w * n) := Nat.and_lt_two_pow _ (rep_lt hw0 hh)
    have hB : B < 2 ^ (w * n) := Nat.and_lt_two_pow _ (rep_lt hw0 hh)
    have lA : ∀ i < n, lane A w i = evalLane w (fun k ↦ lane (X k) w i) a % 2 ^ (w - 1) := fun i hi ↦ by
      rw [lane_and_rep hw0 hh hi, iha.2 i hi, Nat.and_two_pow_sub_one_eq_mod]
    have lB : ∀ i < n, lane B w i = evalLane w (fun k ↦ lane (X k) w i) b % 2 ^ (w - 1) := fun i hi ↦ by
      rw [lane_and_rep hw0 hh hi, ihb.2 i hi, Nat.and_two_pow_sub_one_eq_mod]
    have hlt : ∀ x, x % 2 ^ (w - 1) < 2 ^ (w - 1) := fun x ↦ Nat.mod_lt _ (Nat.two_pow_pos _)
    have hD : B + guard w n - A = pack (fun i ↦ lane B w i + 2 ^ (w - 1) - lane A w i) w n := by
      have e1 : B + guard w n = pack (fun i ↦ lane B w i + 2 ^ (w - 1)) w n := by
        conv_lhs => rw [eq_pack hB, guard_eq hw0]
        rw [pack_add]
      conv_lhs => rw [e1, eq_pack hA]
      rw [pack_sub]
      intro i hi; rw [lA i hi]; have := hlt (evalLane w (fun k ↦ lane (X k) w i) a); omega
    show lane (((B + guard w n - A) >>> (w - 1)) &&& ones w n) w i = _
    rw [lane_bit hw0 hi, evalLane]
    have hd : ∀ i < n, lane B w i + 2 ^ (w - 1) - lane A w i < 2 ^ w := fun i hi ↦ by
      rw [lA i hi, lB i hi]; have := hlt (evalLane w (fun k ↦ lane (X k) w i) b)
      have : 2 ^ w = 2 ^ (w - 1) + 2 ^ (w - 1) := by rw [← two_mul, ← pow_succ']; congr 1; omega
      omega
    have hb := testBit_lane (B + guard w n - A) w i (w - 1)
    rw [decide_eq_true (by omega : w - 1 < w), Bool.true_and, hD, lane_pack hd, ite_lt hi] at hb
    rw [hD, ← hb, lA i hi, lB i hi]
    set x := evalLane w (fun k ↦ lane (X k) w i) a % 2 ^ (w - 1)
    set y := evalLane w (fun k ↦ lane (X k) w i) b % 2 ^ (w - 1)
    have hx : x < 2 ^ (w - 1) := hlt _
    have hy : y < 2 ^ (w - 1) := hlt _
    have h2 : 2 ^ w = 2 ^ (w - 1) * 2 := by rw [← pow_succ]; congr 1; omega
    have key : (y + 2 ^ (w - 1) - x).testBit (w - 1) = decide (x ≤ y) := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      by_cases hxy : x ≤ y
      · have e : (y + 2 ^ (w - 1) - x) / 2 ^ (w - 1) = 1 := by
          exact Nat.div_eq_of_lt_le (by omega) (by omega)
        simp [e, hxy]
      · have e : (y + 2 ^ (w - 1) - x) / 2 ^ (w - 1) = 0 := Nat.div_eq_of_lt (by omega)
        simp [e, hxy]
    rw [key]; by_cases hxy : x ≤ y <;> simp [hxy]
  | ite c a b ihc iha ihb =>
    have hc : evalCol w n X c &&& ones w n < 2 ^ (w * n) := Nat.and_lt_two_pow _ (ones_lt hw0)
    have lc : ∀ i < n, lane (evalCol w n X c &&& ones w n) w i = evalLane w (fun k ↦ lane (X k) w i) c % 2 :=
      fun i hi ↦ by rw [ones_eq, lane_and_rep hw0 (Nat.one_lt_two_pow (by omega)) hi, ihc.2 i hi, Nat.and_one_is_mod]
    have hm : (evalCol w n X c &&& ones w n) * (2 ^ w - 1) =
        pack (fun i ↦ evalLane w (fun k ↦ lane (X k) w i) c % 2 * (2 ^ w - 1)) w n := by
      rw [eq_pack hc, pack_mul]; exact pack_congr fun i hi ↦ by rw [lc i hi]
    have hml : ∀ i < n, evalLane w (fun k ↦ lane (X k) w i) c % 2 * (2 ^ w - 1) < 2 ^ w := fun i _ ↦ by
      have := Nat.mod_two_eq_zero_or_one (evalLane w (fun k ↦ lane (X k) w i) c)
      rcases this with h | h <;> rw [h] <;> simp
    have hmlt : (evalCol w n X c &&& ones w n) * (2 ^ w - 1) < 2 ^ (w * n) := by rw [hm]; exact pack_lt hml
    refine ⟨Nat.or_lt_two_pow (Nat.and_lt_two_pow _ hmlt) (Nat.and_lt_two_pow _ (Nat.xor_lt_two_pow hmlt hall)),
      fun i hi ↦ ?_⟩
    show lane ((evalCol w n X a &&& ((evalCol w n X c &&& ones w n) * (2 ^ w - 1))) |||
      (evalCol w n X b &&& (((evalCol w n X c &&& ones w n) * (2 ^ w - 1)) ^^^ (2 ^ (w * n) - 1)))) w i = _
    rw [lane_lor, lane_land, lane_land, lane_xor, lane_all_ones hi, hm, lane_pack hml, ite_lt hi,
      iha.2 i hi, ihb.2 i hi, evalLane]
    have la := evalLane_lt hw0 (fun k ↦ lane (X k) w i) a
    have lb := evalLane_lt hw0 (fun k ↦ lane (X k) w i) b
    rcases Nat.mod_two_eq_zero_or_one (evalLane w (fun k ↦ lane (X k) w i) c) with h | h <;> rw [h]
    · simp [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt lb]
    · simp [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt la]
  | add a b iha ihb =>
    obtain ⟨-, hA, hB, lA, lB⟩ := low_cols hw iha ihb
    have hs : ∀ i < n, lane (evalCol w n X a &&& rep w n (2 ^ (w - 1) - 1)) w i +
        lane (evalCol w n X b &&& rep w n (2 ^ (w - 1) - 1)) w i < 2 ^ w := fun i hi ↦ by
      rw [lA i hi, lB i hi]; exact evalLane_lt hw0 _ (.add a b)
    have e : evalCol w n X (.add a b) = pack (fun i ↦ lane (evalCol w n X a &&& rep w n (2 ^ (w - 1) - 1)) w i +
        lane (evalCol w n X b &&& rep w n (2 ^ (w - 1) - 1)) w i) w n := by
      show (evalCol w n X a &&& rep w n (2 ^ (w - 1) - 1)) + (evalCol w n X b &&& rep w n (2 ^ (w - 1) - 1)) = _
      conv_lhs => rw [eq_pack hA, eq_pack hB]
      rw [pack_add]
    refine ⟨e ▸ pack_lt hs, fun i hi ↦ ?_⟩
    rw [e, lane_pack hs, ite_lt hi, lA i hi, lB i hi]; rfl
  | sub a b iha ihb =>
    obtain ⟨-, hA, hB, lA, lB⟩ := low_cols hw iha ihb
    have hlt : ∀ x, x % 2 ^ (w - 1) < 2 ^ (w - 1) := fun x ↦ Nat.mod_lt _ (Nat.two_pow_pos _)
    have hs : ∀ i < n, lane (evalCol w n X a &&& rep w n (2 ^ (w - 1) - 1)) w i + 2 ^ (w - 1) -
        lane (evalCol w n X b &&& rep w n (2 ^ (w - 1) - 1)) w i < 2 ^ w := fun i hi ↦ by
      rw [lA i hi, lB i hi]; exact evalLane_lt hw0 _ (.sub a b)
    have e : evalCol w n X (.sub a b) = pack (fun i ↦ lane (evalCol w n X a &&& rep w n (2 ^ (w - 1) - 1)) w i +
        2 ^ (w - 1) - lane (evalCol w n X b &&& rep w n (2 ^ (w - 1) - 1)) w i) w n := by
      show (evalCol w n X a &&& rep w n (2 ^ (w - 1) - 1)) + guard w n - (evalCol w n X b &&& rep w n (2 ^ (w - 1) - 1)) = _
      have e1 : (evalCol w n X a &&& rep w n (2 ^ (w - 1) - 1)) + guard w n =
          pack (fun i ↦ lane (evalCol w n X a &&& rep w n (2 ^ (w - 1) - 1)) w i + 2 ^ (w - 1)) w n := by
        conv_lhs => rw [eq_pack hA, guard_eq hw0]
        rw [pack_add]
      conv_lhs => rw [e1, eq_pack hB]
      rw [pack_sub]
      intro i hi; rw [lB i hi]; have := hlt (evalLane w (fun k ↦ lane (X k) w i) b); omega
    refine ⟨e ▸ pack_lt hs, fun i hi ↦ ?_⟩
    rw [e, lane_pack hs, ite_lt hi, lA i hi, lB i hi]; rfl

end LExp

namespace LExp

/-- **`sub` is the difference** of the low `w - 1` bits when it does not borrow: its low `w - 1`
bits are `a - b`, above them bit `w - 1`. -/
theorem evalLane_sub {x : ℕ → ℕ} {a b : LExp}
    (h : evalLane w x b % 2 ^ (w - 1) ≤ evalLane w x a % 2 ^ (w - 1)) :
    evalLane w x (.sub a b) = 2 ^ (w - 1) + (evalLane w x a % 2 ^ (w - 1) - evalLane w x b % 2 ^ (w - 1)) ∧
      evalLane w x (.sub a b) % 2 ^ (w - 1) = evalLane w x a % 2 ^ (w - 1) - evalLane w x b % 2 ^ (w - 1) := by
  have e : evalLane w x (.sub a b) = 2 ^ (w - 1) + (evalLane w x a % 2 ^ (w - 1) - evalLane w x b % 2 ^ (w - 1)) := by
    show _ + _ - _ = _; omega
  refine ⟨e, ?_⟩
  rw [e, Nat.add_mod_left, Nat.mod_eq_of_lt (by have := Nat.mod_lt (evalLane w x a) (Nat.two_pow_pos (w - 1)); omega)]

end LExp

/-- **Every lane of a check is `1`.** -/
theorem allOne_spec (hw : 2 ≤ w) {X : ℕ → ℕ} {e : LExp} (h : allOne w n X e = true) :
    ∀ i < n, LExp.evalLane w (fun k ↦ lane (X k) w i) e = 1 := fun i hi ↦ by
  rw [← (LExp.evalCol_spec hw X e).2 i hi, Nat.eq_of_beq_eq_true h, lane_ones (by omega) hi]

end
end LeanVM.Guest.Packed

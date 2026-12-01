module

public import X86.Sym.Facts
public import X86.Spec.Word
public import X86.Code.F.Field_clmul_low_9a83680f
public meta import X86.Code.F.Field_clmul_low_9a83680f
public meta import X86.Sym

/-!
# Pilot: `verifier::field::clmul_low`, a carry-less product by integer products

`clmul_low(a, b)` (`crates/verifier/src/field.rs`): the low 64 bits of the carry-less product, from sixteen integer
products of `a` and `b` split by their bit positions mod 4, each class product masked to its own positions.

Why the integer products give the parities: a class-`r` operand is `2^r` times a base-16 number whose digits are its
bits (`spread`), so a class product is `2^(r + s)` times the product of two such numbers, whose base-16 coefficients are
the convolution counts (`pmul`, `pmul_getD`), at most `m + 1` at digit `m` (`pmul_le`). Below digit 15 no coefficient
reaches 16, so no carry crosses a digit (`ev_div`), and bit `r + s + 4 n` is the count's parity: the carry-less product's
bit there.
-/

namespace X86.Pilot.ClmulLow

open X86.Sym X86.Code.F.Field_clmul_low_9a83680f

@[expose] public section

/-! ## Base-16 digit lists -/

/-- The number with these base-16 digits, least significant first (a digit may exceed 15). -/
def ev : List Nat → Nat
  | [] => 0
  | c :: cs => c + 16 * ev cs

/-- Digitwise sum. -/
def ladd : List Nat → List Nat → List Nat
  | [], v => v
  | a :: u, [] => a :: u
  | a :: u, b :: v => (a + b) :: ladd u v

/-- The product of two digit lists xs polynomials in 16. -/
def pmul (xs : List Nat) : List Nat → List Nat
  | [] => []
  | b :: bs => ladd (xs.map (b * ·)) (0 :: pmul xs bs)

/-- `Σ_{l ≤ n} f l`. -/
def sumTo (f : Nat → Nat) (n : Nat) : Nat := ((List.range n).map f).sum

/-- Coefficient `n` of the product: `Σ_{l ≤ n} bs[l] xs[n - l]`. -/
def cv (xs bs : List Nat) (n : Nat) : Nat := sumTo (fun l => bs.getD l 0 * xs.getD (n - l) 0) (n + 1)

theorem ev_ladd : ∀ u v, ev (ladd u v) = ev u + ev v
  | [], v => by simp [ladd, ev]
  | a :: u, [] => by simp [ladd, ev]
  | a :: u, b :: v => by simp only [ladd, ev, ev_ladd u v]; omega

theorem getD_ladd : ∀ u v n, (ladd u v).getD n 0 = u.getD n 0 + v.getD n 0
  | [], v, n => by simp only [ladd, List.getD_nil, Nat.zero_add]
  | a :: u, [], n => by simp only [ladd, List.getD_nil, Nat.add_zero]
  | a :: u, b :: v, 0 => by simp only [ladd, List.getD_cons_zero]
  | a :: u, b :: v, n + 1 => by simp only [ladd, List.getD_cons_succ]; exact getD_ladd u v n

theorem ev_map (b : Nat) : ∀ xs, ev (xs.map (b * ·)) = b * ev xs
  | [] => by simp [ev]
  | a :: xs => by simp only [List.map_cons, ev, ev_map b xs, Nat.mul_add, Nat.mul_left_comm]

theorem getD_map (b : Nat) : ∀ (xs : List Nat) (n : Nat), (xs.map (b * ·)).getD n 0 = b * xs.getD n 0
  | [], n => by simp only [List.map_nil, List.getD_nil, Nat.mul_zero]
  | a :: xs, 0 => by simp only [List.map_cons, List.getD_cons_zero]
  | a :: xs, n + 1 => by simp only [List.map_cons, List.getD_cons_succ]; exact getD_map b xs n

theorem ev_pmul (xs : List Nat) : ∀ bs, ev (pmul xs bs) = ev xs * ev bs
  | [] => by simp [pmul, ev]
  | b :: bs => by
    simp only [pmul, ev_ladd, ev_map, ev, ev_pmul xs bs, Nat.zero_add, Nat.mul_add]
    ac_rfl

theorem sumTo_succ (f : Nat → Nat) (n : Nat) : sumTo f (n + 1) = sumTo f n + f n := by
  simp [sumTo, List.range_succ]

theorem sumTo_shift (f : Nat → Nat) (n : Nat) : sumTo f (n + 1) = f 0 + sumTo (fun l => f (l + 1)) n := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo_succ, ih, sumTo_succ]; omega

theorem pmul_getD (xs : List Nat) : ∀ bs n, (pmul xs bs).getD n 0 = cv xs bs n
  | [], n => by
    simp only [pmul, List.getD_nil, cv, Nat.zero_mul]
    induction n with
    | zero => simp [sumTo]
    | succ n ih => rw [sumTo_succ, ← ih]
  | b :: bs, 0 => by
    rw [pmul, getD_ladd, getD_map, List.getD_cons_zero, Nat.add_zero, cv, sumTo_succ]
    simp only [sumTo, List.range_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.getD_cons_zero, Nat.sub_self]
  | b :: bs, n + 1 => by
    rw [pmul, getD_ladd, getD_map, List.getD_cons_succ, pmul_getD xs bs n, cv, cv,
      sumTo_shift (fun l => (b :: bs).getD l 0 * xs.getD (n + 1 - l) 0) (n + 1)]
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.sub_zero, Nat.add_sub_add_right]

theorem getD_le {l : List Nat} (h : ∀ x ∈ l, x ≤ 1) (n : Nat) : l.getD n 0 ≤ 1 := by
  rw [List.getD_eq_getElem?_getD]
  cases hn : l[n]? with
  | none => simp
  | some x => simpa using h x (List.mem_of_getElem? hn)

/-- A coefficient of the product of 0/1 digit lists is at most its index plus one. -/
theorem pmul_le {xs : List Nat} (has : ∀ x ∈ xs, x ≤ 1) : ∀ {bs : List Nat}, (∀ x ∈ bs, x ≤ 1) →
    ∀ n, (pmul xs bs).getD n 0 ≤ n + 1
  | [], _, n => by simp [pmul]
  | b :: bs, hbs, n => by
    have hb : b ≤ 1 := hbs b (by simp)
    have ha := getD_le has n
    have hm : b * xs.getD n 0 ≤ 1 := by
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
      · simp only [Nat.zero_mul]; omega
      · simp only [Nat.one_mul]; exact ha
    rw [pmul, getD_ladd, getD_map]
    cases n with
    | zero => simp only [List.getD_cons_zero, Nat.add_zero]; omega
    | succ n =>
      have := pmul_le has (bs := bs) (fun x hx => hbs x (by simp [hx])) n
      simp only [List.getD_cons_succ]
      omega

/-- **No carry crosses a digit below `n`**: digits up to 15 below `n` leave the digits from `n` on. -/
theorem ev_div : ∀ n cs, (∀ m < n, cs.getD m 0 ≤ 15) → ev cs / 16 ^ n = ev (cs.drop n)
  | 0, cs, _ => by simp
  | n + 1, [], _ => by simp [ev]
  | n + 1, c :: cs, h => by
    have hc : c ≤ 15 := by simpa using h 0 (by omega)
    have ih := ev_div n cs (fun m hm => by simpa using h (m + 1) (by omega))
    show (c + 16 * ev cs) / 16 ^ (n + 1) = ev (cs.drop n)
    rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, show (c + 16 * ev cs) / 16 = ev cs by omega, ih]

theorem ev_mod2 : ∀ l, ev l % 2 = l.getD 0 0 % 2
  | [] => by simp [ev]
  | c :: cs => by simp only [ev, List.getD_cons_zero]; omega

/-- Digit `n`'s parity, the digits below it at most 15. -/
theorem digit_parity {cs : List Nat} {n : Nat} (h : ∀ m < n, cs.getD m 0 ≤ 15) :
    ev cs / 16 ^ n % 2 = cs.getD n 0 % 2 := by
  rw [ev_div n cs h, ev_mod2, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop,
    Nat.add_zero]

theorem sumTo_add (f : Nat → Nat) (m : Nat) : ∀ k, sumTo f (m + k) = sumTo f m + sumTo (fun j => f (m + j)) k
  | 0 => by simp [sumTo]
  | k + 1 => by rw [← Nat.add_assoc, sumTo_succ, sumTo_add f m k, sumTo_succ]; omega

theorem sumTo_congr {f f' : Nat → Nat} : ∀ {n}, (∀ l < n, f l = f' l) → sumTo f n = sumTo f' n
  | 0, _ => rfl
  | n + 1, h => by rw [sumTo_succ, sumTo_succ, sumTo_congr (fun l hl => h l (by omega)), h n (by omega)]

theorem sumTo_zero : ∀ n, sumTo (fun _ => 0) n = 0
  | 0 => rfl
  | n + 1 => by rw [sumTo_succ, sumTo_zero n]

theorem sumTo_four (f : Nat → Nat) : ∀ k,
    sumTo f (4 * k) = sumTo (fun l => f (4 * l) + f (4 * l + 1) + f (4 * l + 2) + f (4 * l + 3)) k
  | 0 => rfl
  | k + 1 => by
    have e4 : sumTo f (4 * k + 4) = sumTo f (4 * k + 3) + f (4 * k + 3) := sumTo_succ f (4 * k + 3)
    have e3 : sumTo f (4 * k + 3) = sumTo f (4 * k + 2) + f (4 * k + 2) := sumTo_succ f (4 * k + 2)
    have e2 : sumTo f (4 * k + 2) = sumTo f (4 * k + 1) + f (4 * k + 1) := sumTo_succ f (4 * k + 1)
    have e1 : sumTo f (4 * k + 1) = sumTo f (4 * k) + f (4 * k) := sumTo_succ f (4 * k)
    rw [show 4 * (k + 1) = 4 * k + 4 by omega, sumTo_succ _ k, ← sumTo_four f k]
    omega

/-! ## The operands' classes -/

def mN (r : Nat) : Nat :=
  [1229782938247303441, 2459565876494606882, 4919131752989213764, 9838263505978427528].getD r 0

/-- `M0 << r`: the positions `r` mod 4. -/
def Mv (r : Nat) : BitVec 64 := BitVec.ofNat 64 (mN r)

theorem mask_bit : ∀ r < 4, ∀ i < 64, (Mv r).getLsbD i = decide (i % 4 = r) := by decide +kernel

/-- Class `r`'s bits of `a`, as base-16 digits. -/
def dig (a : BitVec 64) (r : Nat) : List Nat := (List.range 16).map fun k => (a.getLsbD (4 * k + r)).toNat

theorem dig_le (a : BitVec 64) (r : Nat) : ∀ x ∈ dig a r, x ≤ 1 := by
  intro x hx
  simp only [dig, List.mem_map] at hx
  obtain ⟨k, -, rfl⟩ := hx
  exact Bool.toNat_le _

theorem dig_length (a : BitVec 64) (r : Nat) : (dig a r).length = 16 := by simp [dig]

theorem dig_getD (a : BitVec 64) (r : Nat) {k : Nat} (hk : k < 16) :
    (dig a r).getD k 0 = (a.getLsbD (4 * k + r)).toNat := by
  rw [dig, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  rfl

theorem ar0 {c R : Nat} (hc : c ≤ 1) : (c + 16 * R) / 2 ^ 0 % 2 = c := by
  rw [Nat.pow_zero, Nat.div_one]; omega
theorem ar1 (c R : Nat) (hc : c ≤ 1) : (c + 16 * R) / 2 ^ 1 % 2 = 0 := by
  rw [Nat.pow_one]; omega
theorem ar2 (c R : Nat) (hc : c ≤ 1) : (c + 16 * R) / 2 ^ 2 % 2 = 0 := by
  rw [show (2 : Nat) ^ 2 = 4 from rfl]; omega
theorem ar3 (c R : Nat) (hc : c ≤ 1) : (c + 16 * R) / 2 ^ 3 % 2 = 0 := by
  rw [show (2 : Nat) ^ 3 = 8 from rfl]; omega

/-- A bit of class `r`'s base-16 number: the class bit at a digit's low position, else zero. -/
theorem bitZ (a : BitVec 64) (r : Nat) (q : Nat) :
    (ev (dig a r)).testBit q = (decide (q % 4 = 0 ∧ q / 4 < 16) && a.getLsbD (q + r)) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hq : q = 4 * (q / 4) + q % 4 := by omega
  have he4 : q % 4 < 4 := Nat.mod_lt _ (by decide)
  generalize q / 4 = n at hq
  generalize q % 4 = e at hq he4
  subst hq
  have hle : ∀ m < n, (dig a r).getD m 0 ≤ 15 := fun m _ => Nat.le_trans (getD_le (dig_le a r) m) (by decide)
  rw [Nat.pow_add, Nat.pow_mul, ← Nat.div_div_eq_div_mul, show (2 : Nat) ^ 4 = 16 from rfl, ev_div n _ hle]
  by_cases hn : n < 16
  · rw [List.drop_eq_getElem_cons (by rw [dig_length]; exact hn)]
    have hc : (dig a r)[n]'(by rw [dig_length]; exact hn) = (a.getLsbD (4 * n + r)).toNat := by
      rw [← dig_getD a r hn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]
      rfl
    simp only [ev, hc]
    generalize ev (List.drop (n + 1) (dig a r)) = R
    have hb := Bool.toNat_le (a.getLsbD (4 * n + r))
    rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3) with rfl | rfl | rfl | rfl
    · rw [ar0 hb, Nat.add_zero]
      cases a.getLsbD (4 * n + r) <;> simp [hn]
    · rw [ar1 _ _ hb]; simp
    · rw [ar2 _ _ hb]; simp
    · rw [ar3 _ _ hb]; simp
  · rw [List.drop_eq_nil_of_le (by rw [dig_length]; omega)]
    simp [ev, hn]

/-- **A class's bits, spread**: `a`'s class-`r` bits are `2^r` times its base-16 number. -/
theorem spread (a : BitVec 64) {r : Nat} (hr : r < 4) : (a &&& Mv r).toNat = ev (dig a r) * 2 ^ r := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [BitVec.testBit_toNat, BitVec.getLsbD_and, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, bitZ]
  by_cases hi : i < 64
  · rw [mask_bit r hr i hi]
    by_cases h1 : i % 4 = r
    · simp [h1, show r ≤ i by omega, show (i - r) % 4 = 0 by omega, show (i - r) / 4 < 16 by omega,
        show i - r + r = i by omega]
    · simp only [h1, decide_false, Bool.and_false]
      by_cases h2 : r ≤ i
      · simp [show ¬((i - r) % 4 = 0 ∧ (i - r) / 4 < 16) by omega]
      · simp [h2]
  · rw [BitVec.getLsbD_of_ge a i (by omega)]
    simp [show ¬((i - r) % 4 = 0 ∧ (i - r) / 4 < 16) by omega]

/-! ## A class product's bits -/

theorem prod_toNat (a b : BitVec 64) {r s : Nat} (hr : r < 4) (hs : s < 4) :
    ((a &&& Mv r) * (b &&& Mv s)).toNat = ev (pmul (dig a r) (dig b s)) * 2 ^ (r + s) % 2 ^ 64 := by
  rw [BitVec.toNat_mul, spread a hr, spread b hs, ev_pmul, Nat.pow_add, Nat.mul_mul_mul_comm]

theorem prod_bit (a b : BitVec 64) {r s p : Nat} (hr : r < 4) (hs : s < 4) (hp : p < 64) :
    ((a &&& Mv r) * (b &&& Mv s)).getLsbD p = (ev (pmul (dig a r) (dig b s)) * 2 ^ (r + s)).testBit p := by
  rw [← BitVec.testBit_toNat, prod_toNat a b hr hs, Nat.testBit_mod_two_pow, decide_eq_true hp, Bool.true_and]

theorem hi_bit (Z u n : Nat) : (Z * 2 ^ u).testBit (u + 4 * n) = decide (Z / 16 ^ n % 2 = 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, show u + 4 * n = 4 * n + u by omega, Nat.pow_add,
    Nat.mul_div_mul_right _ _ (Nat.two_pow_pos u), Nat.pow_mul]

theorem lo_bit (Z : Nat) {u p : Nat} (h : p < u) : (Z * 2 ^ u).testBit p = false := by
  rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
  simp [show ¬p ≥ u by omega]

/-! ## Parities of folds -/

theorem fold_acc (h : Nat → Bool) : ∀ (l : List Nat) (c : Bool),
    l.foldl (fun acc i => acc ^^ h i) c = (c ^^ l.foldl (fun acc i => acc ^^ h i) false)
  | [], c => by simp
  | x :: xs, c => by
    simp only [List.foldl_cons]
    rw [fold_acc h xs (c ^^ h x), fold_acc h xs (false ^^ h x)]
    cases c <;> cases h x <;> simp

theorem fold_parity (h : Nat → Bool) : ∀ l : List Nat,
    l.foldl (fun acc i => acc ^^ h i) false = decide ((l.map fun i => (h i).toNat).sum % 2 = 1)
  | [] => by simp
  | x :: xs => by
    rw [List.foldl_cons, fold_acc, fold_parity h xs, List.map_cons, List.sum_cons]
    generalize (xs.map fun i => (h i).toNat).sum = S
    cases h x <;> by_cases hS : S % 2 = 1 <;> simp [hS] <;> omega

theorem fold_xor (f g : Nat → Bool) : ∀ l : List Nat,
    l.foldl (fun acc i => acc ^^ (f i ^^ g i)) false =
      (l.foldl (fun acc i => acc ^^ f i) false ^^ l.foldl (fun acc i => acc ^^ g i) false)
  | [] => rfl
  | x :: xs => by
    simp only [List.foldl_cons]
    rw [fold_acc _ xs, fold_acc f xs, fold_acc g xs, fold_xor f g xs]
    generalize xs.foldl (fun acc i => acc ^^ f i) false = A
    generalize xs.foldl (fun acc i => acc ^^ g i) false = B
    cases A <;> cases B <;> cases f x <;> cases g x <;> rfl

/-- Pair `(i, p - i)` contributes to bit `p` of class `r` of `a` times class `s` of `b`. -/
def g (a b : BitVec 64) (r s p i : Nat) : Bool :=
  b.getLsbD i && decide (i % 4 = s) && decide (i ≤ p) && a.getLsbD (p - i) && decide ((p - i) % 4 = r)

/-- Bit `p` of the carry-less product of class `r` of `a` and class `s` of `b`. -/
def pairBit (a b : BitVec 64) (r s p : Nat) : Bool := (List.range 64).foldl (fun acc i => acc ^^ g a b r s p i) false

theorem g_off (a b : BitVec 64) {r s p l e : Nat} (h : (4 * l + e) % 4 ≠ s) : g a b r s p (4 * l + e) = false := by
  simp only [g, decide_eq_false h, Bool.and_false, Bool.false_and]

/-- Coefficient `n`'s term `l`, as a function of `l`. -/
def hT (a b : BitVec 64) (r s n l : Nat) : Nat := if l ≤ n then (dig b s).getD l 0 * (dig a r).getD (n - l) 0 else 0

theorem g_on (a b : BitVec 64) {r s n l : Nat} (hr : r < 4) (hs : s < 4) (hn : n < 16) :
    (g a b r s (r + s + 4 * n) (4 * l + s)).toNat = hT a b r s n l := by
  unfold g hT
  by_cases hl : l ≤ n
  · simp only [hl, ↓reduceIte, show (4 * l + s) % 4 = s by omega, show 4 * l + s ≤ r + s + 4 * n by omega,
      show r + s + 4 * n - (4 * l + s) = 4 * (n - l) + r by omega, show (4 * (n - l) + r) % 4 = r by omega,
      decide_true, Bool.and_true, dig_getD a r (show n - l < 16 by omega), dig_getD b s (show l < 16 by omega)]
    cases b.getLsbD (4 * l + s) <;> cases a.getLsbD (4 * (n - l) + r) <;> rfl
  · simp [hl, show ¬4 * l + s ≤ r + s + 4 * n by omega]

theorem quad (a b : BitVec 64) {r s n l : Nat} (hr : r < 4) (hs : s < 4) (hn : n < 16) :
    (g a b r s (r + s + 4 * n) (4 * l)).toNat + (g a b r s (r + s + 4 * n) (4 * l + 1)).toNat +
      (g a b r s (r + s + 4 * n) (4 * l + 2)).toNat + (g a b r s (r + s + 4 * n) (4 * l + 3)).toNat =
      hT a b r s n l := by
  have hon := g_on a b (l := l) hr hs hn
  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl | rfl
  · have hon' : (g a b r 0 (r + 0 + 4 * n) (4 * l)).toNat = hT a b r 0 n l := hon
    rw [hon', g_off a b (show (4 * l + 1) % 4 ≠ 0 by omega), g_off a b (show (4 * l + 2) % 4 ≠ 0 by omega),
      g_off a b (show (4 * l + 3) % 4 ≠ 0 by omega)]
    rfl
  · have h0 : g a b r 1 (r + 1 + 4 * n) (4 * l) = false :=
      g_off a b (r := r) (s := 1) (p := r + 1 + 4 * n) (l := l) (e := 0) (by omega)
    rw [h0, hon, g_off a b (show (4 * l + 2) % 4 ≠ 1 by omega), g_off a b (show (4 * l + 3) % 4 ≠ 1 by omega)]
    simp
  · have h0 : g a b r 2 (r + 2 + 4 * n) (4 * l) = false :=
      g_off a b (r := r) (s := 2) (p := r + 2 + 4 * n) (l := l) (e := 0) (by omega)
    rw [h0, hon, g_off a b (show (4 * l + 1) % 4 ≠ 2 by omega), g_off a b (show (4 * l + 3) % 4 ≠ 2 by omega)]
    simp
  · have h0 : g a b r 3 (r + 3 + 4 * n) (4 * l) = false :=
      g_off a b (r := r) (s := 3) (p := r + 3 + 4 * n) (l := l) (e := 0) (by omega)
    rw [h0, hon, g_off a b (show (4 * l + 1) % 4 ≠ 3 by omega), g_off a b (show (4 * l + 2) % 4 ≠ 3 by omega)]
    simp

/-- The carry-less bit at `r + s + 4 n`: coefficient `n`'s parity. -/
theorem pairBit_hi (a b : BitVec 64) {r s n : Nat} (hr : r < 4) (hs : s < 4) (hn : n < 16) :
    pairBit a b r s (r + s + 4 * n) = decide (cv (dig a r) (dig b s) n % 2 = 1) := by
  rw [pairBit, fold_parity]
  refine congrArg (fun x => decide (x % 2 = 1)) ?_
  show sumTo (fun i => (g a b r s (r + s + 4 * n) i).toNat) (4 * 16) = _
  have h1 : sumTo (hT a b r s n) 16 = sumTo (hT a b r s n) (n + 1) := by
    rw [show 16 = (n + 1) + (15 - n) by omega, sumTo_add,
      sumTo_congr (f := fun j => hT a b r s n (n + 1 + j)) (f' := fun _ => 0)
        (fun j _ => by simp only [hT, show ¬n + 1 + j ≤ n by omega, ↓reduceIte]), sumTo_zero, Nat.add_zero]
  rw [sumTo_four, sumTo_congr (f' := hT a b r s n) (fun l _ => quad a b hr hs hn), h1, cv]
  exact sumTo_congr fun l hl => by simp only [hT, show l ≤ n by omega, ↓reduceIte]

theorem pairBit_lo (a b : BitVec 64) {r s p : Nat} (h : p < r + s) : pairBit a b r s p = false := by
  rw [pairBit, fold_parity]
  have hz : ((List.range 64).map fun i => (g a b r s p i).toNat).sum = 0 := by
    show sumTo _ 64 = 0
    rw [sumTo_congr (f' := fun _ => 0) (fun i _ => ?_), sumTo_zero]
    unfold g
    by_cases h1 : i % 4 = s <;> by_cases h2 : i ≤ p <;> by_cases h3 : (p - i) % 4 = r <;> simp [h1, h2, h3]
    omega
  rw [hz]
  rfl

/-- **A class product's bit is the carry-less one**, at a position of its class. -/
theorem pair_eq (a b : BitVec 64) {r s p : Nat} (hr : r < 4) (hs : s < 4) (hp : p < 64) (ht : (r + s) % 4 = p % 4) :
    ((a &&& Mv r) * (b &&& Mv s)).getLsbD p = pairBit a b r s p := by
  rw [prod_bit a b hr hs hp]
  by_cases hu : r + s ≤ p
  · obtain ⟨n, rfl⟩ : ∃ n, p = r + s + 4 * n := ⟨(p - (r + s)) / 4, by omega⟩
    have hn : n < 16 := by omega
    rw [hi_bit, pairBit_hi a b hr hs hn, digit_parity (fun m hm => by
      have := pmul_le (dig_le a r) (dig_le b s) m; omega), pmul_getD]
  · rw [lo_bit _ (by omega), pairBit_lo a b (by omega)]

theorem pair_eq' (a b : BitVec 64) {r s p : Nat} (hr : r < 4) (hs : s < 4) (hp : p < 64)
    (ht : (r + s) % 4 = p % 4) : ((b &&& Mv s) * (a &&& Mv r)).getLsbD p = pairBit a b r s p := by
  rw [BitVec.mul_comm]
  exact pair_eq a b hr hs hp ht

/-! ## The carry-less product's bits -/

theorem clmul_fold (a b : BitVec 64) {p : Nat} (hp : p < 64) : ∀ (l : List Nat) (acc : BitVec 128),
    (l.foldl (fun acc i => if b.getLsbD i then acc ^^^ (a.setWidth 128 <<< i) else acc) acc).getLsbD p =
      l.foldl (fun c i => c ^^ (b.getLsbD i && decide (i ≤ p) && a.getLsbD (p - i))) (acc.getLsbD p)
  | [], _ => rfl
  | x :: xs, acc => by
    simp only [List.foldl_cons]
    rw [clmul_fold a b hp xs]
    refine congrArg (fun c => xs.foldl _ c) ?_
    cases hb : b.getLsbD x
    · simp
    · by_cases hx : x ≤ p
      · simp [show p < 128 by omega, show ¬p < x by omega, hx]
      · simp [show p < x by omega, hx]

theorem clmul_bit (a b : BitVec 64) {p : Nat} (hp : p < 64) :
    ((BitVec.clmul a b).extractLsb' 0 64).getLsbD p =
      (List.range 64).foldl (fun c i => c ^^ (b.getLsbD i && decide (i ≤ p) && a.getLsbD (p - i))) false := by
  rw [BitVec.getLsbD_extractLsb', decide_eq_true hp, Bool.true_and, Nat.zero_add, BitVec.clmul, clmul_fold a b hp,
    BitVec.getLsbD_zero]

/-- A pair `(p - i, i)` lies in exactly one class pair. -/
theorem decomp (a b : BitVec 64) (p i : Nat) :
    (b.getLsbD i && decide (i ≤ p) && a.getLsbD (p - i)) =
      (g a b 0 ((p % 4 + 4) % 4) p i ^^ (g a b 1 ((p % 4 + 3) % 4) p i ^^
        (g a b 2 ((p % 4 + 2) % 4) p i ^^ g a b 3 ((p % 4 + 1) % 4) p i))) := by
  unfold g
  by_cases hi : i ≤ p
  · rcases (by omega : (p - i) % 4 = 0 ∨ (p - i) % 4 = 1 ∨ (p - i) % 4 = 2 ∨ (p - i) % 4 = 3) with h | h | h | h
    · simp [hi, h, show i % 4 = (p % 4 + 4) % 4 by omega]
    · simp [hi, h, show i % 4 = (p % 4 + 3) % 4 by omega]
    · simp [hi, h, show i % 4 = (p % 4 + 2) % 4 by omega]
    · simp [hi, h, show i % 4 = (p % 4 + 1) % 4 by omega]
  · simp [hi]

theorem lowC_bit (a b : BitVec 64) {p : Nat} (hp : p < 64) :
    ((BitVec.clmul a b).extractLsb' 0 64).getLsbD p =
      (pairBit a b 0 ((p % 4 + 4) % 4) p ^^ (pairBit a b 1 ((p % 4 + 3) % 4) p ^^
        (pairBit a b 2 ((p % 4 + 2) % 4) p ^^ pairBit a b 3 ((p % 4 + 1) % 4) p))) := by
  rw [clmul_bit a b hp, show (fun c i => c ^^ (b.getLsbD i && decide (i ≤ p) && a.getLsbD (p - i))) =
    (fun c i => c ^^ (g a b 0 ((p % 4 + 4) % 4) p i ^^ (g a b 1 ((p % 4 + 3) % 4) p i ^^
      (g a b 2 ((p % 4 + 2) % 4) p i ^^ g a b 3 ((p % 4 + 1) % 4) p i)))) from
    funext fun c => funext fun i => by rw [decomp]]
  rw [fold_xor (fun i => g a b 0 ((p % 4 + 4) % 4) p i), fold_xor (fun i => g a b 1 ((p % 4 + 3) % 4) p i),
    fold_xor (fun i => g a b 2 ((p % 4 + 2) % 4) p i)]
  rfl

/-! ## The binary's function -/

/-- The binary's `clmul_low(a, b)`, its products in the binary's order. -/
def clr (a b : BitVec 64) : BitVec 64 :=
  ((((b &&& Mv 0) * (a &&& Mv 3) ^^^ (b &&& Mv 1) * (a &&& Mv 2)) ^^^
      ((b &&& Mv 2) * (a &&& Mv 1) ^^^ (a &&& Mv 0) * (b &&& Mv 3))) &&& Mv 3) |||
    (((((b &&& Mv 3) * (a &&& Mv 3) ^^^ (b &&& Mv 0) * (a &&& Mv 2)) ^^^
      ((b &&& Mv 1) * (a &&& Mv 1) ^^^ (b &&& Mv 2) * (a &&& Mv 0))) &&& Mv 2) |||
    (((((b &&& Mv 2) * (a &&& Mv 3) ^^^ (b &&& Mv 3) * (a &&& Mv 2)) ^^^
      ((b &&& Mv 0) * (a &&& Mv 1) ^^^ (b &&& Mv 1) * (a &&& Mv 0))) &&& Mv 1) |||
    ((((b &&& Mv 1) * (a &&& Mv 3) ^^^ (b &&& Mv 2) * (a &&& Mv 2)) ^^^
      ((b &&& Mv 3) * (a &&& Mv 1) ^^^ (b &&& Mv 0) * (a &&& Mv 0))) &&& Mv 0)))

section
variable (x0 x1 x2 x3 : BitVec 64) {p : Nat} (hp : p < 64)
include hp

theorem orBit0 (ht : p % 4 = 0) :
    ((x3 &&& Mv 3) ||| ((x2 &&& Mv 2) ||| ((x1 &&& Mv 1) ||| (x0 &&& Mv 0)))).getLsbD p = x0.getLsbD p := by
  simp [mask_bit 0 (by decide) p hp, mask_bit 1 (by decide) p hp, mask_bit 2 (by decide) p hp,
    mask_bit 3 (by decide) p hp, ht]
theorem orBit1 (ht : p % 4 = 1) :
    ((x3 &&& Mv 3) ||| ((x2 &&& Mv 2) ||| ((x1 &&& Mv 1) ||| (x0 &&& Mv 0)))).getLsbD p = x1.getLsbD p := by
  simp [mask_bit 0 (by decide) p hp, mask_bit 1 (by decide) p hp, mask_bit 2 (by decide) p hp,
    mask_bit 3 (by decide) p hp, ht]
theorem orBit2 (ht : p % 4 = 2) :
    ((x3 &&& Mv 3) ||| ((x2 &&& Mv 2) ||| ((x1 &&& Mv 1) ||| (x0 &&& Mv 0)))).getLsbD p = x2.getLsbD p := by
  simp [mask_bit 0 (by decide) p hp, mask_bit 1 (by decide) p hp, mask_bit 2 (by decide) p hp,
    mask_bit 3 (by decide) p hp, ht]
theorem orBit3 (ht : p % 4 = 3) :
    ((x3 &&& Mv 3) ||| ((x2 &&& Mv 2) ||| ((x1 &&& Mv 1) ||| (x0 &&& Mv 0)))).getLsbD p = x3.getLsbD p := by
  simp [mask_bit 0 (by decide) p hp, mask_bit 1 (by decide) p hp, mask_bit 2 (by decide) p hp,
    mask_bit 3 (by decide) p hp, ht]

end

/-- **The masked integer products are the carry-less product's low half.** -/
theorem clr_eq (a b : BitVec 64) : clr a b = (BitVec.clmul a b).extractLsb' 0 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro p hp
  rw [lowC_bit a b hp, clr]
  rcases (by omega : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3) with ht | ht | ht | ht
  · rw [orBit0 _ _ _ _ hp ht]
    simp only [BitVec.getLsbD_xor]
    rw [pair_eq' a b (r := 3) (s := 1) (by decide) (by decide) hp (by omega),
      pair_eq' a b (r := 2) (s := 2) (by decide) (by decide) hp (by omega),
      pair_eq' a b (r := 1) (s := 3) (by decide) (by decide) hp (by omega),
      pair_eq' a b (r := 0) (s := 0) (by decide) (by decide) hp (by omega), ht]
    cases pairBit a b 3 1 p <;> cases pairBit a b 2 2 p <;> cases pairBit a b 1 3 p <;> cases pairBit a b 0 0 p <;> rfl
  · rw [orBit1 _ _ _ _ hp ht]
    simp only [BitVec.getLsbD_xor]
    rw [pair_eq' a b (r := 3) (s := 2) (by decide) (by decide) hp (by omega),
      pair_eq' a b (r := 2) (s := 3) (by decide) (by decide) hp (by omega),
      pair_eq' a b (r := 1) (s := 0) (by decide) (by decide) hp (by omega),
      pair_eq' a b (r := 0) (s := 1) (by decide) (by decide) hp (by omega), ht]
    cases pairBit a b 3 2 p <;> cases pairBit a b 2 3 p <;> cases pairBit a b 1 0 p <;> cases pairBit a b 0 1 p <;> rfl
  · rw [orBit2 _ _ _ _ hp ht]
    simp only [BitVec.getLsbD_xor]
    rw [pair_eq' a b (r := 3) (s := 3) (by decide) (by decide) hp (by omega),
      pair_eq' a b (r := 2) (s := 0) (by decide) (by decide) hp (by omega),
      pair_eq' a b (r := 1) (s := 1) (by decide) (by decide) hp (by omega),
      pair_eq' a b (r := 0) (s := 2) (by decide) (by decide) hp (by omega), ht]
    cases pairBit a b 3 3 p <;> cases pairBit a b 2 0 p <;> cases pairBit a b 1 1 p <;> cases pairBit a b 0 2 p <;> rfl
  · rw [orBit3 _ _ _ _ hp ht]
    simp only [BitVec.getLsbD_xor]
    rw [pair_eq' a b (r := 3) (s := 0) (by decide) (by decide) hp (by omega),
      pair_eq' a b (r := 2) (s := 1) (by decide) (by decide) hp (by omega),
      pair_eq' a b (r := 1) (s := 2) (by decide) (by decide) hp (by omega),
      pair_eq a b (r := 0) (s := 3) (by decide) (by decide) hp (by omega), ht]
    cases pairBit a b 3 0 p <;> cases pairBit a b 2 1 p <;> cases pairBit a b 1 2 p <;> cases pairBit a b 0 3 p <;> rfl

/-! ## The walk -/

def aS (r : Nat) : Sym := .bin .and .W64 (.reg .rdi) (.lit (mN r))
def bS (s : Nat) : Sym := .bin .and .W64 (.reg .rsi) (.lit (mN s))
def mulS (x y : Sym) : Sym := .bin .mul .W64 x y
def xorS (x y : Sym) : Sym := .bin .xor .W64 x y
def andM (x : Sym) (t : Nat) : Sym := .bin .and .W64 x (.lit (mN t))
def orS (x y : Sym) : Sym := .bin .or .W64 x y

/-- The binary's result. -/
def clS : Sym :=
  orS (andM (xorS (xorS (mulS (bS 0) (aS 3)) (mulS (bS 1) (aS 2))) (xorS (mulS (bS 2) (aS 1)) (mulS (aS 0) (bS 3)))) 3)
    (orS (andM (xorS (xorS (mulS (bS 3) (aS 3)) (mulS (bS 0) (aS 2))) (xorS (mulS (bS 1) (aS 1)) (mulS (bS 2) (aS 0))))
      2)
    (orS (andM (xorS (xorS (mulS (bS 2) (aS 3)) (mulS (bS 3) (aS 2))) (xorS (mulS (bS 0) (aS 1)) (mulS (bS 1) (aS 0))))
      1)
    (andM (xorS (xorS (mulS (bS 1) (aS 3)) (mulS (bS 2) (aS 2))) (xorS (mulS (bS 3) (aS 1)) (mulS (bS 0) (aS 0)))) 0)))

/-- The pushes and the return address (region 0, from RSP - 48). -/
def SA : SState := init [56] [(.rsp, .ptr 0 48)]

sym_walk wA := run code jumps [] 0 SA

theorem wA_ok : (wA.S0.reg .rax == some clS && wA.S0.reg .rsp == some (.ptr 0 56) && csOk wA.S0 &&
    writesWithin wA.S0 [(0, 0, 48)] && wA.S0.regions == [56]) = true := by decide +kernel

theorem clS_eval [Labels] (E : Env) : clS.eval E = clr ((Sym.reg .rdi).eval E) ((Sym.reg .rsi).eval E) := by
  simp only [clS, aS, bS, mulS, xorS, andM, orS, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rfl

section
variable [XHostV]

/-- The pushes' slots, below RSP. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 48

/-- The precondition: the pushes' slots and the return address data memory, not wrapping. -/
structure Pre (m : MachineData) : Prop where
  kMap : Mapped m.dmem (F m) 56
  kNw : NoWrap (F m) 56

/-- The postcondition: the low half of the carry-less product of RDI and RSI; every byte but the pushes' kept; the
callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  m'.regs.get64 .rax = (BitVec.clmul (m.regs.get64 .rdi) (m.regs.get64 .rsi)).extractLsb' 0 64 ∧
    SameOutside m.dmem m'.dmem (InRange (F m) 48) ∧ Saved m m'

/-- **The contract**: placed anywhere, `clmul_low` returns the low half of the carry-less product. -/
theorem spec {k : Nat} (hp : Placed code k) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have hF : F m + BitVec.ofNat 64 48 = rspOf m := BitVec.sub_add_cancel _ _
  let E := Env.ofMachine m [(F m, 56)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.kMap, hpre.kNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SA m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 48).trans hF).symm, trivial⟩ trivial trivial trivial
  have hok := wA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hax, hsp⟩, hcs⟩, hww⟩, hr⟩ := hok
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st ⟨hm', _, hpc⟩ => .done _ ?_, trivial⟩
  have hf : SameOutside m.dmem st.data.dmem (InRange (F m) 48) := by
    have h := hm'.sameOutside_range hwf hww (r := 0) (sz := 56) (lo := 0) (hi := 48) rfl (hpre.kNw.mono (by decide))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hpc' : st.pc = Int64.ofBitVec ((Sym.load 0 48 8).eval E) := hpc
  refine ⟨?_, (hm'.regs .rsp _ hsp).trans ((eval_ptr rfl 56).trans
    (by rw [← hF, BitVec.add_assoc, ← BitVec.ofNat_add])), ?_, hf, hm'.calleeSaved hcs, hm'.kept hwf, hm'.df⟩
  · rw [hpc', show (Sym.load 0 48 8).eval E = E.load 0 48 8 from rfl, load_eq (r := 0) rfl hpre.kMap (by decide), hF]
    rfl
  · rw [hm'.regs .rax _ hax, clS_eval, clr_eq]
    rfl

end

end

end X86.Pilot.ClmulLow

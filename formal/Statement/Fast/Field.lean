/-
  Statement.Fast.Field

  `K`'s product four bits at a time, proved equal to the carry-less loop it replaces and swapped
  in for compilation by `@[csimp]`.

  Proved `@[csimp]` fast forms of the statement's definitions; the gate checks this file holds
  nothing else.
-/

module

public import Statement.FieldK

/-!
# The compiled fields

`K.mul` multiplies bit by bit (`K.clmul`, 64 steps). `K.mulFast` reads the smaller factor four
bits at a time (`K.mulNibbles`), from the top of the shortest of its low nibble, halfword, word or
whole lane that holds it: the accumulator moves up a nibble, then adds the shifted copies of the
other factor the nibble's bits select; a factor `0` or `1` masks the other (`K.mul_eq_mulFast`).
The proof reads both on 128-bit vectors: `clmulWide` is `K.clmul` there (`wide_clmul`), splitting
off the low nibble (`clmulWide_nibble`) is one step of `K.mulNibbles`, and the product commutes
(`clmulWide_comm`).

A `@[csimp]` lemma acts where code is compiled after it: `Statement.FieldK` defines `K.mul` alone,
and `Statement.Field`, which imports this module, defines everything that multiplies.
-/

namespace LeanVM.Fast.Field

open LeanVM.Parameters

@[expose] public section

/-! ## `K`'s product, four bits at a time -/

/-- The product `a·b` reduced, from the top of `a`'s low `k` nibbles, `s = 4·k`: the 128-bit
accumulator `(hi, lo)` moves up four bits, then adds `b·x^j` (`b`, `(b1h, b1l)`, ...) for each set
bit `j` of the next nibble. -/
def K.mulNibbles (a b b1h b1l b2h b2l b3h b3l : UInt64) :
    Nat → UInt64 → UInt64 → UInt64 → UInt64
  | 0, _, hi, lo => K.reduce hi lo
  | k + 1, s, hi, lo =>
    let s := s - 4
    let n := a >>> s
    let hi := (hi <<< 4) ||| (lo >>> 60)
    let lo := lo <<< 4
    let lo := if n &&& 1 = 0 then lo else lo ^^^ b
    let hi := if n &&& 2 = 0 then hi else hi ^^^ b1h
    let lo := if n &&& 2 = 0 then lo else lo ^^^ b1l
    let hi := if n &&& 4 = 0 then hi else hi ^^^ b2h
    let lo := if n &&& 4 = 0 then lo else lo ^^^ b2l
    let hi := if n &&& 8 = 0 then hi else hi ^^^ b3h
    let lo := if n &&& 8 = 0 then lo else lo ^^^ b3l
    K.mulNibbles a b b1h b1l b2h b2l b3h b3l k s hi lo

/-- `a·b` reduced: `b` masked if `a` is `0` or `1`, else `a` read from the top of the shortest of
its low nibble, halfword, word or whole lane that holds it. -/
@[inline] def K.mulFrom (a b : UInt64) : UInt64 :=
  let run (k : Nat) (s : UInt64) :=
    K.mulNibbles a b (b >>> 63) (b <<< 1) (b >>> 62) (b <<< 2) (b >>> 61) (b <<< 3) k s 0 0
  if a >>> 1 = 0 then b &&& (0 - a)
  else if a >>> 4 = 0 then run 1 4
  else if a >>> 16 = 0 then run 4 16
  else if a >>> 32 = 0 then run 8 32
  else run 16 64

/-- `K.mul`, the smaller word read four bits at a time. -/
def K.mulFast (a b : K) : K :=
  ⟨if a.lane ≤ b.lane then K.mulFrom a.lane b.lane else K.mulFrom b.lane a.lane⟩

/-! ### On 128-bit vectors -/

/-- The 128-bit word `hi·x^64 + lo`. -/
def wide (hi lo : UInt64) : BitVec 128 := hi.toBitVec ++ lo.toBitVec

/-- `K.clmul` on 128-bit vectors: `acc` plus `a`'s low `n` bits times `b`. -/
def clmulWide : Nat → BitVec 64 → BitVec 128 → BitVec 128 → BitVec 128
  | 0, _, _, acc => acc
  | n + 1, a, b, acc => clmulWide n (a >>> 1) (b <<< 1) (if a.getLsbD 0 then acc ^^^ b else acc)

theorem getLsbD_wide (h l : UInt64) (i : Nat) :
    (wide h l).getLsbD i = if i < 64 then l.toBitVec.getLsbD i else h.toBitVec.getLsbD (i - 64) :=
  BitVec.getLsbD_append

theorem wide_inj {h l h' l' : UInt64} (e : wide h l = wide h' l') : h = h' ∧ l = l' := by
  constructor <;> apply UInt64.toBitVec_inj.mp <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · simpa [getLsbD_wide, show ¬i + 64 < 64 by omega] using congrArg (·.getLsbD (i + 64)) e
  · simpa [getLsbD_wide, hi] using congrArg (·.getLsbD i) e

theorem wide_xor (h l h' l' : UInt64) : wide (h ^^^ h') (l ^^^ l') = wide h l ^^^ wide h' l' := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [getLsbD_wide, BitVec.getLsbD_xor, UInt64.toBitVec_xor]
  split <;> rfl

theorem wide_zero : wide 0 0 = 0 := rfl

/-- The accumulator moved up `j` bits, `0 < j < 64`. -/
theorem wide_shiftLeft (hi lo s t : UInt64) {j : Nat} (hs : s.toNat = 64 - j) (ht : t.toNat = j)
    (h0 : 0 < j) (h : j < 64) :
    wide ((hi <<< t) ||| (lo >>> s)) (lo <<< t) = wide hi lo <<< j := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hs' : s.toNat % 64 = 64 - j := by omega
  have ht' : t.toNat % 64 = j := by omega
  simp only [getLsbD_wide, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or, UInt64.toBitVec_or,
    UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight]
  simp [hs', ht']
  by_cases h1 : i < 64
  · simp [h1, hi, show i - j < 64 by omega]
  · rw [show 64 - j + (i - 64) = i - j by omega, show i - 64 - j = i - j - 64 by omega]
    by_cases h2 : i - j < 64
    · simp [h1, hi, h2, show i - 64 < j by omega, show ¬i < j by omega]
    · simp [h1, hi, h2, show ¬i - 64 < j by omega, show ¬i < j by omega,
        show i - 64 < 64 by omega, BitVec.getLsbD_of_ge lo.toBitVec (i - j) (by omega)]

/-- A word masked by `0 - (a &&& 1)`: kept if `a`'s bit `0` is set, else zero. -/
theorem and_mask (x a : UInt64) :
    x &&& (0 - (a &&& 1)) = if a.toBitVec.getLsbD 0 then x else 0 := by
  have h1 : a &&& 1 = if a.toBitVec.getLsbD 0 then 1 else 0 := by
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    split <;> rename_i h <;> cases i <;> simp_all
  rw [h1]
  split
  · apply UInt64.toBitVec_inj.mp
    rw [UInt64.toBitVec_and, show (0 - 1 : UInt64).toBitVec = BitVec.allOnes 64 by decide,
      BitVec.and_allOnes]
  · simp

/-- A nibble's bit `j` as a test. -/
theorem and_eq_zero_iff (n m : UInt64) {j : Nat} (hj : j < 64)
    (hm : m.toBitVec = BitVec.ofNat 64 (2 ^ j)) : n &&& m = 0 ↔ n.toBitVec.getLsbD j = false := by
  rw [← UInt64.toBitVec_inj]
  have hb (i : Nat) : m.toBitVec.getLsbD i = decide (i = j) := by
    rw [hm, BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
    by_cases e : i = j
    · subst e; simp [hj]
    · simp [e, Ne.symm e]
  constructor
  · intro h
    simpa [hb] using congrArg (·.getLsbD j) h
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    by_cases e : i = j
    · subst e; simp [hb, h]
    · simp [hb, e]

theorem clmulWide_zero_left (n : Nat) (b acc : BitVec 128) : clmulWide n 0 b acc = acc := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [clmulWide, show (0 : BitVec 64) >>> 1 = 0 by simp]
    simpa using ih _

/-- The accumulator adds. -/
theorem clmulWide_acc (n : Nat) (a : BitVec 64) (b acc : BitVec 128) :
    clmulWide n a b acc = acc ^^^ clmulWide n a b 0 := by
  induction n generalizing a b acc with
  | zero => simp [clmulWide]
  | succ n ih =>
    simp only [clmulWide]
    rw [ih, ih (acc := if a.getLsbD 0 then 0 ^^^ b else 0)]
    split <;> simp [BitVec.xor_assoc]

/-- `n + k` steps: `n`, then `k` from the state they leave. -/
theorem clmulWide_add (n k : Nat) (a : BitVec 64) (b acc : BitVec 128) :
    clmulWide (n + k) a b acc = clmulWide k (a >>> n) (b <<< n) (clmulWide n a b acc) := by
  induction n generalizing a b acc with
  | zero => simp [clmulWide]
  | succ n ih =>
    rw [Nat.add_right_comm, clmulWide, ih, clmulWide, Nat.add_comm n 1, BitVec.shiftRight_add,
      BitVec.shiftLeft_add]

/-- The product by `b·x^s` is the product by `b`, moved up `s` bits. -/
theorem clmulWide_shiftLeft (n : Nat) (a : BitVec 64) (b : BitVec 128) (s : Nat) :
    clmulWide n a (b <<< s) 0 = clmulWide n a b 0 <<< s := by
  induction n generalizing a b with
  | zero => simp [clmulWide]
  | succ n ih =>
    simp only [clmulWide]
    rw [clmulWide_acc, clmulWide_acc n _ (b <<< 1), ← BitVec.shiftLeft_add,
      Nat.add_comm, BitVec.shiftLeft_add, ih]
    split <;> simp [BitVec.shiftLeft_xor_distrib]

/-- **The low nibble split off**: the product by `y` is the product by `y >>> 4`, moved up a
nibble, plus four steps of the low nibble. -/
theorem clmulWide_nibble (y : BitVec 64) (b : BitVec 128) :
    clmulWide 64 y b 0 = clmulWide 4 y b (clmulWide 64 (y >>> 4) b 0 <<< 4) := by
  have h60 : clmulWide 64 (y >>> 4) b 0 = clmulWide 60 (y >>> 4) b 0 := by
    have h := (clmulWide_add 60 4 (y >>> 4) b 0 : clmulWide 64 (y >>> 4) b 0 = _)
    rw [h, ← BitVec.shiftRight_add,
      show y >>> (4 + 60) = 0 from BitVec.eq_of_getLsbD_eq fun _ _ ↦ by simp, clmulWide_zero_left]
  rw [(clmulWide_add 4 60 y b 0 : clmulWide 64 y b 0 = _), clmulWide_acc,
    clmulWide_shiftLeft, h60, clmulWide_acc 4 y b (clmulWide 60 (y >>> 4) b 0 <<< 4),
    BitVec.xor_comm]

theorem clmulWide_zero_right (n : Nat) (a : BitVec 64) : clmulWide n a 0 0 = 0 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [clmulWide]
    simpa using ih (a >>> 1)

/-- The product is additive in `b`. -/
theorem clmulWide_xor_right (n : Nat) (a : BitVec 64) (b b' : BitVec 128) :
    clmulWide n a (b ^^^ b') 0 = clmulWide n a b 0 ^^^ clmulWide n a b' 0 := by
  induction n generalizing a b b' with
  | zero => simp [clmulWide]
  | succ n ih =>
    simp only [clmulWide]
    rw [clmulWide_acc, clmulWide_acc n _ (b <<< 1), clmulWide_acc n _ (b' <<< 1),
      BitVec.shiftLeft_xor_distrib, ih]
    split <;> (try simp only [BitVec.zero_xor, BitVec.xor_zero]) <;> ac_rfl

/-- The product by one: `a`'s low `n` bits. -/
theorem getLsbD_clmulWide_one (n : Nat) (a : BitVec 64) (k : Nat) :
    (clmulWide n a 1 0).getLsbD k = (decide (k < n) && a.getLsbD k) := by
  induction n generalizing a k with
  | zero => simp [clmulWide]
  | succ n ih =>
    simp only [clmulWide]
    rw [clmulWide_acc, clmulWide_shiftLeft, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft]
    cases k with
    | zero => cases a.getLsbD 0 <;> simp
    | succ j =>
      rw [show j + 1 - 1 = j by omega, ih, BitVec.getLsbD_ushiftRight]
      cases a.getLsbD 0 <;> simp [Nat.add_comm 1 j] <;> exact fun _ h ↦ by
        have := BitVec.lt_of_getLsbD h; omega

/-- **The product commutes**, `b` of at most `n` bits. -/
theorem clmulWide_comm (a b : UInt64) :
    ∀ n, b.toBitVec >>> n = 0 →
      clmulWide 64 a.toBitVec (wide 0 b) 0 = clmulWide n b.toBitVec (wide 0 a) 0
  | 0, h => by
    rw [show b = 0 from UInt64.toBitVec_inj.mp (by simpa using h), wide_zero,
      clmulWide_zero_right]
    rfl
  | n + 1, h => by
    have hb : wide 0 b =
        (if b.toBitVec.getLsbD 0 then (1 : BitVec 128) else 0) ^^^ wide 0 (b >>> 1) <<< 1 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, getLsbD_wide]
      cases i with
      | zero => cases b.toBitVec.getLsbD 0 <;> simp
      | succ j =>
        by_cases hj : j + 1 < 64
        · cases b.toBitVec.getLsbD 0 <;> simp [Nat.add_comm 1 j, hj, hi, show j < 64 by omega]
        · cases b.toBitVec.getLsbD 0 <;>
            simp [Nat.add_comm 1 j, hj, BitVec.getLsbD_of_ge b.toBitVec (j + 1) (by omega)]
    have h1 : (b >>> 1).toBitVec >>> n = 0 := by
      simpa [← BitVec.shiftRight_add, Nat.add_comm] using h
    have ha : clmulWide 64 a.toBitVec 1 0 = wide 0 a := by
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      rw [getLsbD_clmulWide_one, getLsbD_wide]
      by_cases hi : i < 64 <;> simp [hi]
    rw [hb, clmulWide_xor_right, clmulWide_shiftLeft, clmulWide_comm a (b >>> 1) n h1]
    conv => rhs; rw [clmulWide, clmulWide_acc, clmulWide_shiftLeft]
    have hz : clmulWide 64 a.toBitVec 0#128 0#128 = 0#128 := clmulWide_zero_right _ _
    have h1 : clmulWide 64 a.toBitVec 1#128 0#128 = wide 0 a := ha
    cases b.toBitVec.getLsbD 0 <;> simp [h1, hz]

/-- `b·x^j`, `0 < j < 64`. -/
theorem wide_shiftLeft_zero (b s t : UInt64) {j : Nat} (hs : s.toNat = 64 - j)
    (ht : t.toNat = j) (h0 : 0 < j) (h : j < 64) : wide (b >>> s) (b <<< t) = wide 0 b <<< j := by
  simpa using wide_shiftLeft 0 b s t hs ht h0 h

theorem wide_ite (c : Prop) [Decidable c] (h l bh bl : UInt64) :
    wide (if c then h else h ^^^ bh) (if c then l else l ^^^ bl) =
      if c then wide h l else wide h l ^^^ wide bh bl := by
  split <;> simp [wide_xor]

theorem wide_ite_lo (c : Prop) [Decidable c] (h l bl : UInt64) :
    wide h (if c then l else l ^^^ bl) = if c then wide h l else wide h l ^^^ wide 0 bl := by
  split <;> simp [← wide_xor]

/-- `K.clmul` is `clmulWide` on 128-bit words. -/
theorem wide_clmul (n : Nat) (a bhi blo hi lo : UInt64) :
    wide (K.clmul n a bhi blo hi lo).1 (K.clmul n a bhi blo hi lo).2 =
      clmulWide n a.toBitVec (wide bhi blo) (wide hi lo) := by
  induction n generalizing a bhi blo hi lo with
  | zero => rfl
  | succ n ih =>
    rw [K.clmul, ih, clmulWide, and_mask, and_mask,
      wide_shiftLeft bhi blo 63 1 (j := 1) rfl rfl (by omega) (by omega)]
    congr 1
    by_cases hc : a.toBitVec[0] = true <;> simp [hc, wide_xor]

/-- **`K.mulNibbles` from `k` nibbles**: with the accumulator the product by `a`'s nibbles from
`k` on, it ends at the reduced product `p` of `a` and `b`. -/
theorem mulNibbles_eq (a b : UInt64) (p : UInt64 × UInt64)
    (hp : wide p.1 p.2 = clmulWide 64 a.toBitVec (wide 0 b) 0) :
    ∀ (k : Nat) (s hi lo : UInt64), k ≤ 16 → s.toNat = 4 * k →
      wide hi lo = clmulWide 64 (a.toBitVec >>> (4 * k)) (wide 0 b) 0 →
      K.mulNibbles a b (b >>> 63) (b <<< 1) (b >>> 62) (b <<< 2) (b >>> 61) (b <<< 3) k s hi lo =
        K.reduce p.1 p.2
  | 0, s, hi, lo, _, _, h => by
    obtain ⟨h1, h2⟩ := wide_inj (h.trans (by simpa using hp.symm))
    rw [K.mulNibbles, h1, h2]
  | k + 1, s, hi, lo, hk, hs, h => by
    have hs4 : (s - 4).toNat = 4 * k := by simp [UInt64.toNat_sub]; omega
    have hy : (a >>> (s - 4)).toBitVec = a.toBitVec >>> (4 * k) := by
      rw [UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.toNat_umod,
        UInt64.toNat_toBitVec, hs4, show (64 : BitVec 64).toNat = 64 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    rw [K.mulNibbles]
    apply mulNibbles_eq a b p hp k (s - 4) _ _ (by omega) hs4
    rw [← hy, clmulWide_nibble, hy, ← BitVec.shiftRight_add, show 4 * k + 4 = 4 * (k + 1) by omega,
      ← h, ← wide_shiftLeft hi lo 60 4 (j := 4) rfl rfl (by omega) (by omega)]
    generalize (hi <<< 4) ||| (lo >>> 60) = H
    generalize lo <<< 4 = L
    generalize a >>> (s - 4) = n at *
    rw [wide_ite, wide_ite, wide_ite, wide_ite_lo, ← hy,
      wide_shiftLeft_zero b 63 1 (j := 1) rfl rfl (by omega) (by omega),
      wide_shiftLeft_zero b 62 2 (j := 2) rfl rfl (by omega) (by omega),
      wide_shiftLeft_zero b 61 3 (j := 3) rfl rfl (by omega) (by omega)]
    have c0 : n &&& 1 = 0 ↔ n.toBitVec.getLsbD 0 = false :=
      and_eq_zero_iff n 1 (by omega) (by decide)
    have c1 : n &&& 2 = 0 ↔ n.toBitVec.getLsbD 1 = false :=
      and_eq_zero_iff n 2 (by omega) (by decide)
    have c2 : n &&& 4 = 0 ↔ n.toBitVec.getLsbD 2 = false :=
      and_eq_zero_iff n 4 (by omega) (by decide)
    have c3 : n &&& 8 = 0 ↔ n.toBitVec.getLsbD 3 = false :=
      and_eq_zero_iff n 8 (by omega) (by decide)
    simp only [c0, c1, c2, c3, clmulWide, BitVec.getLsbD_ushiftRight, ← BitVec.shiftLeft_add]
    cases n.toBitVec.getLsbD 0 <;> cases n.toBitVec.getLsbD 1 <;> cases n.toBitVec.getLsbD 2 <;>
      cases n.toBitVec.getLsbD 3 <;> simp

/-- `K.mulFrom a b` is the reduced product `p` of `a` and `b`. -/
theorem mulFrom_eq (a b : UInt64) (p : UInt64 × UInt64)
    (hp : wide p.1 p.2 = clmulWide 64 a.toBitVec (wide 0 b) 0) :
    K.mulFrom a b = K.reduce p.1 p.2 := by
  have run (k : Nat) (s : UInt64) (hk : k ≤ 16) (hs : s.toNat = 4 * k)
      (ha : a.toBitVec >>> (4 * k) = 0) :
      K.mulNibbles a b (b >>> 63) (b <<< 1) (b >>> 62) (b <<< 2) (b >>> 61) (b <<< 3) k s 0 0 =
        K.reduce p.1 p.2 :=
    mulNibbles_eq a b p hp k s 0 0 hk hs (by rw [ha, clmulWide_zero_left, wide_zero])
  have shr (j : UInt64) (k : Nat) (hj : j.toNat = 4 * k) (hk : 4 * k < 64) (h : a >>> j = 0) :
      a.toBitVec >>> (4 * k) = 0 := by
    have := congrArg UInt64.toBitVec h
    rwa [UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.toNat_umod,
      UInt64.toNat_toBitVec, hj, show (64 : BitVec 64).toNat = 64 from rfl,
      Nat.mod_eq_of_lt hk] at this
  unfold K.mulFrom
  split
  · rename_i h
    have h2 : a.toNat < 2 := by
      have := congrArg UInt64.toNat h
      simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow] at this
      omega
    obtain rfl | rfl : a = 0 ∨ a = 1 := by
      rcases (show a.toNat = 0 ∨ a.toNat = 1 by omega) with h' | h'
      · exact .inl (UInt64.toNat_inj.mp h')
      · exact .inr (UInt64.toNat_inj.mp h')
    · rw [show (0 : UInt64).toBitVec = 0 from rfl, clmulWide_zero_left, ← wide_zero] at hp
      obtain ⟨h1, h2⟩ := wide_inj hp
      show b &&& (0 - 0) = _
      rw [h1, h2]
      simp [K.reduce, K.tailLow, K.tailHigh]
    · have hp' : wide p.1 p.2 = wide 0 b := by
        rw [hp, (clmulWide_add 1 63 _ _ 0 : clmulWide 64 _ _ 0 = _),
          show (1 : UInt64).toBitVec >>> 1 = 0 by decide, clmulWide_zero_left]
        simp [clmulWide]
      obtain ⟨h1, h2⟩ := wide_inj hp'
      show b &&& (0 - 1) = _
      rw [h1, h2]
      simp [K.reduce, K.tailLow, K.tailHigh]
  split
  · exact run 1 4 (by omega) rfl (shr 4 1 rfl (by omega) ‹_›)
  split
  · exact run 4 16 (by omega) rfl (shr 16 4 rfl (by omega) ‹_›)
  split
  · exact run 8 32 (by omega) rfl (shr 32 8 rfl (by omega) ‹_›)
  · exact run 16 64 (by omega) rfl (BitVec.eq_of_getLsbD_eq fun _ _ ↦ by simp)

/-- **`K.mulFast` is `K.mul`**, and compiles in its place. -/
@[csimp] theorem K.mul_eq_mulFast : @K.mul = @K.mulFast := by
  funext a b
  have hp := wide_clmul 64 a.lane 0 b.lane 0 0
  rw [wide_zero] at hp
  refine congrArg K.ofLane ?_
  split
  · exact (mulFrom_eq _ _ _ hp).symm
  · refine (mulFrom_eq _ _ _ (hp.trans (clmulWide_comm _ _ 64 ?_))).symm
    exact BitVec.eq_of_getLsbD_eq fun _ _ ↦ by simp

end

end LeanVM.Fast.Field


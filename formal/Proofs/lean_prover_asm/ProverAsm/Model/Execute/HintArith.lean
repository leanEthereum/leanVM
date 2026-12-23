module

public import Spec.Prover.Execute

/-!
# The hints' integer arithmetic

The hints of `cpu/execute.rs` (`execute.rs:1004-1211`) compute on bits with `|||`, `<<<`, `>>>`
and `&&&`, where `LeanVM.Prover.Exec.runHint` uses `+`, `%`, `/` and `Nat.testBit`. This module
proves the two agree, on `Nat`, independently of the memory:

* `orFold_eq_addFold`: `log2_ceil`'s word, bit `j` set by `w ||| 1 <<< j`, is the statement's,
  where it adds `2^j`;
* `limbBit_eq`: `word_bit` (`execute.rs:233`), bit `j % 64` of limb `j / 64`, is bit `j` of
  `wordNat`;
* `windowFold_eq`: a window assembled bit by bit is `(n >>> o) % 2^width`;
* `shiftRight_and_one`, `and_mask`: `n >>> j &&& 1` is bit `j`, and `&&& (2^d - 1)` is `% 2^d`;
* `ofK_ofLane_toNat`: the word of the lane `0` or `1` is `bitWord`.
-/

namespace ProverAsm.Model.Execute

open LeanVM.Parameters LeanVM.Prover

@[expose] public section

/-- Bits shifted above `x < 2^n` are disjoint from it: `|||` is `+`. -/
private theorem or_shiftLeft_eq_add {x n : Nat} (a : Nat) (h : x < 2 ^ n) :
    x ||| a <<< n = x + a <<< n := by
  rw [Nat.shiftLeft_eq, Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt h, Nat.add_comm]

/-- A lane has no bit from `64` on. -/
private theorem testBit_lane {x : UInt64} {i : Nat} (h : 64 ≤ i) : x.toNat.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toNat_lt (Nat.pow_le_pow_right (by decide) h))

/-- A fold that sets bit `j` of an accumulator below `2^j` adds `2^j`: `log2_ceil`'s word, built
with `|||`, is the statement's, built with `+`. -/
theorem orFold_eq_addFold (c : Nat → Prop) [DecidablePred c] (n : Nat) :
    (List.range n).foldl (fun w j ↦ if c j then w else w ||| 1 <<< j) 0 =
      (List.range n).foldl (fun w j ↦ if c j then w else w + 2 ^ j) 0 := by
  -- Both folds stay below `2^n`, so the bit `2^n` they may set next is free.
  suffices h : ∀ n, (List.range n).foldl (fun w j ↦ if c j then w else w ||| 1 <<< j) 0 =
      (List.range n).foldl (fun w j ↦ if c j then w else w + 2 ^ j) 0 ∧
      (List.range n).foldl (fun w j ↦ if c j then w else w + 2 ^ j) 0 < 2 ^ n from (h n).1
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨heq, hlt⟩ := ih
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, heq]
    split
    · exact ⟨rfl, by omega⟩
    · rw [or_shiftLeft_eq_add 1 hlt, Nat.one_shiftLeft, Nat.pow_succ]
      exact ⟨rfl, by omega⟩

/-- `n >>> j % 2` is bit `j` of `n`. -/
theorem shiftRight_mod_two (n j : Nat) : n >>> j % 2 = (n.testBit j).toNat := by
  rw [Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]

/-- `n >>> j &&& 1` is bit `j` of `n` (`hint_decompose_bits_exponent`'s bits). -/
theorem shiftRight_and_one (n j : Nat) : n >>> j &&& 1 = (n.testBit j).toNat := by
  rw [Nat.and_one_is_mod, shiftRight_mod_two]

/-- `&&& (2^d - 1)` is `% 2^d` (`hint_decompose_digits_exponent`'s digits). -/
theorem and_mask (n d : Nat) : n &&& 2 ^ d - 1 = n % 2 ^ d := Nat.and_two_pow_sub_one_eq_mod n d

/-- The word of the lane `0` or `1` is `bitWord`. -/
theorem ofK_ofLane_toNat (b : Bool) : ofK (K.ofLane (UInt64.ofNat b.toNat)) = Exec.bitWord b := by
  cases b <;> rfl

/-- `wordNat` is the three lanes side by side. -/
theorem wordNat_eq_or (w : E) : Exec.wordNat w =
    w.c0.lane.toNat ||| w.c1.lane.toNat <<< 64 ||| w.c2.lane.toNat <<< 128 := by
  have h0 := w.c0.lane.toNat_lt
  rw [or_shiftLeft_eq_add _ h0, or_shiftLeft_eq_add]
  · simp only [Exec.wordNat, E.limb, Nat.shiftLeft_eq]
    simp
    omega
  · have h1 := w.c1.lane.toNat_lt
    rw [Nat.shiftLeft_eq]
    omega

/-- Bit `j` of a word read limb by limb, as `word_bit` reads it (`execute.rs:233`): bit `j % 64`
of limb `j / 64`, and `0` past the third. It is bit `j` of `wordNat`. -/
theorem limbBit_eq (w : E) (j : Nat) :
    ([w.c0, w.c1, w.c2].getD (j / 64) 0).lane.toNat >>> (j % 64) % 2 =
      ((Exec.wordNat w).testBit j).toNat := by
  rw [shiftRight_mod_two, wordNat_eq_or]
  congr 1
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
  rcases (by omega : j / 64 = 0 ∨ j / 64 = 1 ∨ j / 64 = 2 ∨ 3 ≤ j / 64) with h | h | h | h
  · simp [h, Nat.mod_eq_of_lt (by omega : j < 64), decide_eq_false (by omega : ¬64 ≤ j),
      decide_eq_false (by omega : ¬128 ≤ j)]
  · simp [h, testBit_lane (by omega : 64 ≤ j), decide_eq_false (by omega : ¬128 ≤ j),
      (by omega : j - 64 = j % 64), (by omega : 64 ≤ j)]
  · simp [h, testBit_lane (by omega : 64 ≤ j), testBit_lane (by omega : 64 ≤ j - 64),
      (by omega : j - 128 = j % 64), (by omega : 64 ≤ j), (by omega : 128 ≤ j)]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
    simp [testBit_lane (by omega : 64 ≤ j), testBit_lane (by omega : 64 ≤ j - 64),
      testBit_lane (by omega : 64 ≤ j - 128)]
    exact Nat.zero_testBit _

/-- A window of `width` bits of `n` from bit `o`, assembled bit by bit with `|||`
(`execute.rs:1157`), is `(n >>> o) % 2^width`. -/
theorem windowFold_eq (n o width : Nat) :
    (List.range width).foldl (fun acc j ↦ acc ||| (n >>> (o + j) % 2) <<< j) 0 =
      (n >>> o) % 2 ^ width := by
  induction width with
  | zero => simp [Nat.mod_one]
  | succ w ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      or_shiftLeft_eq_add _ (Nat.mod_lt _ (Nat.two_pow_pos w)), Nat.mod_pow_succ,
      Nat.shiftRight_add, Nat.shiftRight_eq_div_pow (n >>> o) w, Nat.shiftLeft_eq, Nat.mul_comm]

end

end ProverAsm.Model.Execute

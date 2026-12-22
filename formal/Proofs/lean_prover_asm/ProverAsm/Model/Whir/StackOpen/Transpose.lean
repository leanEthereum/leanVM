module

public import ProverAsm.Model.Whir.StackOpen.Bits
public import ProverAsm.Model.Whir.StackOpen.Project
public import Common.KBits
public import ProverAsm.Model.Whir.StackOpen.Full

/-!
# The transpose of a ring's sums

A ring's sums `σ_i = Σ_x bit_i(word_x)·e_x` over a block's words (`rowFold`, summed over blocks)
are its `192` terms after `transpose_s_hat`: `transposeSHat_sum`, entry `w` is
`Σ_x word_x·bit_w(e_x)`. Both sides are sums of bits, `F_2`-linear: bit `i` of entry `w` is bit `w`
of `σ_i` (`testBit_transposeSHat`), and bit `w` of a sum is the parity of the summands' bits.
-/

@[expose] public section

namespace ProverAsm.Model.Whir.StackOpen

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier

/-! ## Setting bits -/

/-- The number whose bit `i < m` is `b i`. -/
theorem foldl_bits (b : Nat → Bool) : ∀ m,
    (List.range m).foldl (fun acc i ↦ if b i then acc + 2 ^ i else acc) 0 < 2 ^ m ∧
      ∀ i, ((List.range m).foldl (fun acc i ↦ if b i then acc + 2 ^ i else acc) 0).testBit i =
        (decide (i < m) && b i)
  | 0 => ⟨by simp, fun i ↦ by simp⟩
  | m + 1 => by
    obtain ⟨hlt, hbit⟩ := foldl_bits b m
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range m).foldl _ 0 = N at hlt hbit
    by_cases hb : b m = true
    · rw [ite_eq_left hb]
      refine ⟨by rw [pow_succ]; omega, fun i ↦ ?_⟩
      rw [Nat.add_comm]
      rcases Nat.lt_trichotomy i m with h | rfl | h
      · rw [Nat.testBit_two_pow_add_gt h, hbit]; simp [h, show i < m + 1 by omega]
      · rw [Nat.testBit_two_pow_add_eq, hbit]; simp [hb]
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 2 ^ m + N < 2 ^ (m + 1) by
          rw [pow_succ]; omega) (Nat.pow_le_pow_right (by norm_num) h))]
        simp [show ¬ i < m + 1 by omega]
    · rw [ite_eq_right hb]
      refine ⟨lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega)), fun i ↦ ?_⟩
      rw [hbit]
      by_cases him : i = m
      · subst him; simp [hb]
      · simp only [show (i < m) ↔ (i < m + 1) by omega]

/-- **Bit `i` of entry `w` of `transpose_s_hat`** is bit `w` of `σ_i`. -/
theorem testBit_transposeSHat (sigma : Array E) (w i : Nat) (hw : w < degreeE) (hi : i < 64) :
    ((transposeSHat sigma).getD w 0).lane.toNat.testBit i = eBit (sigma.getD i 0) w := by
  have hn := foldl_bits (fun i ↦ eBit (sigma.getD i 0) w) 64
  simp only [Array.getD_eq_getD_getElem?] at hn
  simp only [transposeSHat, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hw, dite_true,
    Option.getD_some, K.ofBits]
  rw [UInt64.toNat_ofNat_of_lt' hn.1, hn.2 i]
  simp [hi]

/-! ## Sums of bits -/

/-- Bit `i` of a `K` word, in `ZMod 2`. -/
def kBitHom (i : Nat) : K →+ ZMod 2 where
  toFun a := if a.lane.toNat.testBit i then 1 else 0
  map_zero' := by simp
  map_add' a b := by
    simp only [K.lane_add, UInt64.toNat_xor, Nat.testBit_xor]
    cases a.lane.toNat.testBit i <;> cases b.lane.toNat.testBit i <;> decide

theorem bool_of_zmod (b1 b2 : Bool) (h : (if b1 then (1 : ZMod 2) else 0) = if b2 then 1 else 0) :
    b1 = b2 := by
  cases b1 <;> cases b2 <;> first | rfl | exact absurd h (by decide)

theorem ofK_sum {ι : Type} (s : Finset ι) (f : ι → K) : ofK (∑ x ∈ s, f x) = ∑ x ∈ s, ofK (f x) :=
  map_sum ofKHom f s

/-- **A ring's sums, transposed**: with `σ_i = Σ_x bit_i(word_x)·e_x`, entry `w` of
`transpose_s_hat σ` is `Σ_x word_x·bit_w(e_x)`. -/
theorem transposeSHat_sum (n : Nat) (word : Nat → K) (e : Nat → E) (w : Nat) (hw : w < degreeE) :
    ofK ((transposeSHat (Array.ofFn (n := rows) fun i ↦
        ∑ x ∈ Finset.range n, if (word x).lane.toNat.testBit i.val then e x else 0)).getD w 0) =
      ∑ x ∈ Finset.range n, ofK (word x) * (if eBit (e x) w then 1 else 0) := by
  have hrhs : ∑ x ∈ Finset.range n, ofK (word x) * (if eBit (e x) w then 1 else 0) =
      ofK (∑ x ∈ Finset.range n, if eBit (e x) w then word x else 0) := by
    rw [ofK_sum]
    apply Finset.sum_congr rfl
    intro x _
    split <;> simp [ofK_zero']
  rw [hrhs]
  apply congrArg ofK
  apply K.ext
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [← K.testBit_lane_toNat, ← K.testBit_lane_toNat, testBit_transposeSHat _ _ _ hw hi]
  apply bool_of_zmod
  have h1 := map_sum (eBitHom w)
    (fun x ↦ if (word x).lane.toNat.testBit i then e x else 0) (Finset.range n)
  have h2 := map_sum (kBitHom i) (fun x ↦ if eBit (e x) w then word x else 0) (Finset.range n)
  have hsig : (Array.ofFn (n := rows) fun i ↦
      ∑ x ∈ Finset.range n, if (word x).lane.toNat.testBit i.val then e x else 0).getD i 0 =
      ∑ x ∈ Finset.range n, if (word x).lane.toNat.testBit i then e x else 0 := by
    simp [Array.getD_eq_getD_getElem?, rows, hi]
  rw [hsig]
  change eBitHom w _ = kBitHom i _
  rw [h1, h2]
  apply Finset.sum_congr rfl
  intro x _
  by_cases ht : (word x).lane.toNat.testBit i <;> by_cases he : eBit (e x) w <;>
    simp [ht, he, eBitHom_apply, kBitHom, eBit_zero]

end ProverAsm.Model.Whir.StackOpen

end

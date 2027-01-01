/-
  LeanVM.Guest.B1.Sig.SpLayerDigits

  `sp_layer`'s digits: the dispatches' arms, their sum, the encoding's bytes and the counter.
-/

module

public import LeanVM.Guest.B1.Sig.SpLayerValues
public import LeanVM.Guest.B1.Sig.SpRows
public import LeanVM.Guest.B1.Sig.SpTop
import LeanVM.Parameters.Field
import LeanVM.Parameters.Generator
public import LeanVM.Core.Value.Bits
import LeanVM.Core.Value.Tower
import LeanVM.Core.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Data.List.GetD
import Mathlib.Algebra.BigOperators.Intervals

/-!
# `sp_layer`'s digits

`sp_layer` dispatches its 40 digits one at a time. Digit `i`'s dispatch takes the arm of its
hinted exponent (`dispatch_arm`): the arm walks chain `i` from the digit and adds the digit's
nibble to the encoding's word, its byte `i / 2`, the high nibble at an even `i` (`sl_enc_bytes`: the
encoding's 20 bytes are the digits' pairs). The range checks' product of the digits' words is the
target's, so the digits sum to it (`slProdTerm_eval`, `sl_digit_sum`).

The encoding row hashes the signed value and the counter the signature carries, and its output's
nibbles, the encoding's, are the digits leanSPHINCS derives (`sl_digits_sound`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Core.Value.Keccak LeanVM.Protocol.KeccakHash
open Sphincs.OverPermutation (digits)
open HashSig (HashInput)

@[expose] public section

variable {rd : Reader} {ρ : LName → E}

/-! ## A digit's dispatch -/

/-- An arm's commands: its chain and its encoding. -/
theorem sl_digit_eqs {i v : ℕ} (h : Cmd.SatList rd ρ (slDigit i v)) :
    Cmd.SatList rd ρ (slChain i v) ∧ ρ (.encd i) = (encodeTerm .encd slEncConst i v).eval ρ := by
  simp only [slDigit, Cmd.satList_append, Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat,
    Tm.eval] at h
  exact h

/-! ## The digit sum

The digits `d i` below are any numbers below `16` the digits' words are `g^(d i)` at: the dispatches'
arms (`spDigit`) for soundness, the honest digits for completeness. -/

theorem spTargetW_eq : spTargetW = gen ^ Sphincs.targetSum := (Value.gen_pow_eq_ofK _).symm

/-- **The product after digit `i`** is `g` to the sum of the digits so far, when the product before it is. -/
theorem slProdTerm_eval {d : ℕ → ℕ} (hg : ∀ i < spV, ρ (.dig i) = gen ^ d i) {i : ℕ} (hi : i < spV)
    (hp : i - 1 ≠ 0 → ρ (.prod (i - 1)) = gen ^ ∑ j ∈ Finset.range i, d j) :
    (slProdTerm i).eval ρ = gen ^ ∑ j ∈ Finset.range (i + 1), d j := by
  rw [Finset.sum_range_succ, pow_add, slProdTerm]
  rcases i with _ | _ | i
  · rw [Finset.sum_range_zero, pow_zero, one_mul]
    exact hg 0 hi
  · rw [Finset.sum_range_one, ← hg 0 (by omega), ← hg 1 hi]
    rfl
  · rw [← hp (by omega), ← hg _ hi]
    rfl

/-- **The digits sum to the target**. -/
theorem sl_digit_sum {d : ℕ → ℕ} (hk : ∀ i < spV, d i < 16) (hg : ∀ i < spV, ρ (.dig i) = gen ^ d i)
    (hp : ∀ i < spV, i ≠ 0 → ρ (.prod i) = (slProdTerm i).eval ρ) (ht : ρ (.prod (spV - 1)) = spTargetW) :
    ∑ i ∈ Finset.range spV, d i = Sphincs.targetSum := by
  have hP : ∀ i, i < spV → i ≠ 0 → ρ (.prod i) = gen ^ ∑ j ∈ Finset.range (i + 1), d j := by
    intro i
    induction i with
    | zero => exact fun _ h => absurd rfl h
    | succ i ih => exact fun hi _ => (hp _ hi (by omega)).trans (slProdTerm_eval hg hi fun h => ih (by omega) h)
  have h := (hP (spV - 1) (by decide) (by decide)).symm.trans (ht.trans spTargetW_eq)
  have hle : ∑ i ∈ Finset.range spV, d i ≤ spV * 15 := by
    simpa using Finset.sum_le_sum fun i hi => Nat.le_of_lt_succ (hk i (Finset.mem_range.mp hi))
  have hV : spV * 15 ≤ 600 := by decide
  exact Value.gen_pow_inj (by show ∑ i ∈ Finset.range spV, d i < _; omega) (by decide) h

/-! ## The encoding's word -/

theorem slEncConst_zero (i : ℕ) : slEncConst i 0 = 0 := Nat.zero_mul _

theorem sum_range_pairs {M : Type} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ j ∈ Finset.range (2 * n), f j = ∑ g ∈ Finset.range n, (f (2 * g) + f (2 * g + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, add_assoc]

/-- Two digits' constants are their byte's. -/
theorem slEncConst_pair (g : ℕ) {a b : ℕ} (hb : b < 16) :
    wordN (slEncConst (2 * g) a) + wordN (slEncConst (2 * g + 1) b) = Value.eOfNat192 ((16 * a + b) * 2 ^ (8 * g)) := by
  have e0 : slEncConst (2 * g) a = 2 ^ (8 * g) * (2 ^ 4 * a) := by
    rw [slEncConst, show 2 * g / 2 = g by omega, show 2 * g % 2 = 0 by omega, pow_add]
    ring
  have e1 : slEncConst (2 * g + 1) b = 2 ^ (8 * g) * b := by
    rw [slEncConst, show (2 * g + 1) / 2 = g by omega, show (2 * g + 1) % 2 = 1 by omega]
    ring
  rw [e0, e1, wordN_add, ← mul_two_pow_xor, Value.two_pow_mul_xor hb, wordN_eq, Nat.mul_comm]
  norm_num

/-- **The encoding's word is the digits' pairs' bytes**. -/
theorem sl_enc_bytes {d : ℕ → ℕ} (hk : ∀ i < spV, d i < 16)
    (henc : ∀ i < spV, ρ (.encd i) = (encodeTerm .encd slEncConst i (d i)).eval ρ) :
    ρ (.encd (spV - 1)) =
      valueWord ((List.range 20).map fun j => UInt8.ofNat (16 * d (2 * j) + d (2 * j + 1))) := by
  have hV : ∀ g < 20, 2 * g < spV ∧ 2 * g + 1 < spV := fun g hg => by simp only [spV]; omega
  refine digest_word (v := fun g => 16 * d (2 * g) + d (2 * g + 1)) (fun g hg => ?_) ?_
  · have := hk _ (hV g hg).1
    have := hk _ (hV g hg).2
    show 16 * d (2 * g) + d (2 * g + 1) < 256
    omega
  · rw [encodeTerm_sum slEncConst_zero henc _ (by decide), show spV - 1 + 1 = 2 * 20 from rfl, sum_range_pairs]
    exact Finset.sum_congr rfl fun g hg => slEncConst_pair g (hk _ (hV g (Finset.mem_range.mp hg)).2)

/-- Nibble `i` of the digits' pairs is digit `i`. -/
theorem nibble_pairs {d : ℕ → ℕ} (hk : ∀ i < spV, d i < 16) {i : ℕ} (hi : i < 40) :
    nibble ((List.range 20).map fun j => UInt8.ofNat (16 * d (2 * j) + d (2 * j + 1))) i = d i := by
  have h0 := hk (2 * (i / 2)) (by simp only [spV]; omega)
  have h1 := hk (2 * (i / 2) + 1) (by simp only [spV]; omega)
  have hb : (((List.range 20).map fun j => UInt8.ofNat (16 * d (2 * j) + d (2 * j + 1))).getD (i / 2) 0).toNat =
      16 * d (2 * (i / 2)) + d (2 * (i / 2) + 1) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    simp only [Option.map_some, Option.getD_some, UInt8.toNat_ofNat']
    omega
  unfold nibble
  rw [hb]
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · rw [ite_eq_left h]
    have e : 2 * (i / 2) = i := by omega
    rw [e] at h0 h1 ⊢
    omega
  · rw [ite_eq_right (by omega)]
    have e : 2 * (i / 2) + 1 = i := by omega
    rw [e] at h1 ⊢
    omega

theorem list_sum_range (f : ℕ → ℕ) : ∀ n, ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, list_sum_range f n, Finset.sum_range_succ]
    simp

/-! ## The encoding row -/

/-- **The digits are the dispatches'**: with the call's words `P ‖ ADRS` and its counter below `2^32`, the
digits leanSPHINCS derives from the signed value and the signature's counter are the arms the dispatches
take, they sum to the target, and each arm's chain holds. -/
theorem sl_digits_sound (hs : Cmd.SatList rd ρ spLayerRef.body) (hctr : ∃ n < 2 ^ 32, ρ .ctr = word n 0)
    {P : HashInput} {l tree leaf : ℕ} (hc : HashWords (ρ .c0) (ρ .t) P l tree leaf) :
    Id.run (digits (m := Id) keccakF1600 P l tree leaf (wordValue (ρ .m))
        (spCounterBytes (ρ .ctr))) = (List.range spV).map (spDigit ρ) ∧
      ((List.range spV).map (spDigit ρ)).sum = Sphincs.targetSum ∧
      ∀ i < spV, spDigit ρ i < 16 ∧ Cmd.SatList rd ρ (slChain i (spDigit ρ i)) := by
  simp only [spLayerRef, Cmd.satList_append, Cmd.satList_cons, Cmd.satList_nil, and_true] at hs
  obtain ⟨⟨⟨⟨henc, hrng⟩, htgt⟩, hdig⟩, -⟩ := hs
  simp only [slRanges, Cmd.satList_unroll, Cmd.satList_cons] at hrng
  simp only [slDigits, Cmd.satList_append, Cmd.satList_unroll, Cmd.satList_cons, Cmd.satList_nil,
    and_true] at hdig
  replace htgt : ρ (.prod (spV - 1)) = spTargetW := htgt
  obtain ⟨harms, he⟩ := hdig
  replace he : ρ .enc = ρ (.encd (spV - 1)) := he
  have hprod : ∀ i < spV, i ≠ 0 → ρ (.prod i) = (slProdTerm i).eval ρ := by
    intro i hi h0
    have := (hrng i (Nat.zero_le _) hi).2
    rw [ite_eq_right h0] at this
    exact this.1
  have harm := fun i (h : i < spV) => dispatch_arm (ρ := ρ) (by decide) (harms i (Nat.zero_le _) h)
  have heqs := fun i (h : i < spV) => sl_digit_eqs (harm i h).2.2
  have hk : ∀ i < spV, spDigit ρ i < 16 := fun i h => (harm i h).1
  have hg : ∀ i < spV, ρ (.dig i) = gen ^ spDigit ρ i := fun i h =>
    (harm i h).2.1.trans (Value.gen_pow_eq_ofK _).symm
  have hlen := length_spCounterBytes (ρ .ctr)
  have hlenM : (wordValue (ρ .m)).length = 20 := length_wordValue _
  have hpl : ((List.range 20).map fun j => UInt8.ofNat (16 * spDigit ρ (2 * j) + spDigit ρ (2 * j + 1))).length =
      20 := by simp
  have henc' : (thRow (lv .c0) (.add (lv .t) (cn spEncType)) (kn 0) (lv .m) (.add (lv .ctr) (kn (2 ^ 32))) (kn 0)
      [lv .enc] 0).Sat rd ρ := henc
  have hrow := ((thEnc_iff (y := .add (lv .ctr) (kn (2 ^ 32))) hlen (sl_counter hctr).2).mp henc').2.2
  simp only [Tm.eval, show word 0 0 = 0 by decide +kernel] at hrow
  have ho := congrArg wordValue (hrow.symm.trans (he.trans (sl_enc_bytes hk fun i h => (heqs i h).2)))
  rw [wordValue_valueWord (length_kstep _ _), wordValue_valueWord hpl, (sl_rowE hc).2, kstep] at ho
  refine ⟨?_, (list_sum_range _ _).trans (sl_digit_sum hk hg hprod htgt), fun i h => ⟨hk i h, (heqs i h).1⟩⟩
  rw [sp_digits_nibbles l tree leaf (by simp [hc.len, hlenM, hlen])]
  simp only [List.append_assoc] at ho ⊢
  rw [ho]
  show (List.range 40).map _ = (List.range 40).map _
  exact List.map_congr_left fun i hi => nibble_pairs hk (List.mem_range.mp hi)

end
end LeanVM.Guest.B1.Sig

/-
  LeanVM.Guest.B1.Sig.SpLayerDigits

  `sp_layer`'s digits: the dispatches' arms, their sum, the encoding's bytes and the counter.
-/

module

public import LeanVM.Guest.B1.Sig.SharedSpl
public import LeanVM.Guest.B1.Sig.SpRows
public import LeanVM.Guest.B1.Sig.SpTop
import LeanVM.Parameters.Field
import LeanVM.Parameters.Generator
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
hinted exponent (`sl_digit_arm`): the arm walks chain `i` from the digit and adds the digit's
nibble to the encoding's word, its byte `i / 2`, the high nibble at an even `i` (`sl_enc_bytes`: the
encoding's 20 bytes are the digits' pairs). The range checks' product of the digits' words is the
target's, so the digits sum to it (`sl_prod_eval`, `sl_digit_sum`).

The encoding row hashes the signed value and the counter the signature carries, and its output's
nibbles, the encoding's, are the digits leanSPHINCS derives (`sl_digits_sound`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Core.Value.Keccak LeanVM.Protocol.KeccakHash

@[expose] public section

variable {rd : Reader} {ρ : LName → E}

/-! ## A digit's dispatch -/

/-- **A digit's dispatch takes the arm of its digit**, below `16`: the digit's word is `g^v`. -/
theorem sl_digit_arm {i : ℕ}
    (h : Cmd.Sat rd ρ (.match_ (lv (.dig i)) ((List.range 16).map (slDigit i)))) :
    spDigit ρ i < 16 ∧ ρ (.dig i) = ofK (addressOfIndex (spDigit ρ i)) ∧
      Cmd.SatList rd ρ (slDigit i (spDigit ρ i)) := by
  obtain ⟨j, hj, e, hs⟩ := (Cmd.satArms_iff 0 _).mp h
  simp only [List.length_map, List.length_range] at hj
  simp only [Tm.eval, Nat.zero_add] at e
  have hk : spDigit ρ i = j := logG_eq hj (by norm_num) e
  rw [hk]
  exact ⟨hj, e, by simpa using hs⟩

/-- An arm's commands: its chain and its encoding. -/
theorem sl_digit_eqs {i v : ℕ} (h : Cmd.SatList rd ρ (slDigit i v)) :
    Cmd.SatList rd ρ (slChain i v) ∧ ρ (.encd i) = (slEncTerm i v).eval ρ := by
  simp only [slDigit, Cmd.satList_append, Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat,
    Tm.eval] at h
  exact h

/-! ## The digit sum

The digits `d i` below are any numbers below `16` the digits' words are `g^(d i)` at: the dispatches'
arms (`spDigit`) for soundness, the honest digits for completeness. -/

/-- `g^s` for a digit `s`. -/
theorem sl_word_pow (s : ℕ) (hs : s < 16) : word (2 ^ s) 0 = ofK (addressOfIndex s) := by
  interval_cases s <;> decide +kernel

/-- The target sum in the exponent. -/
theorem spTargetW_eq_addr : spTargetW = ofK (addressOfIndex 375) := by decide +kernel

/-- **The products**: after digit `i`, the product's term is `g` to the sum of the digits so far. -/
theorem sl_prod_eval {d : ℕ → ℕ} (hg : ∀ i < spV, ρ (.dig i) = ofK (addressOfIndex (d i)))
    (hp : ∀ i < spV, i ≠ 0 → ρ (.prod i) = (slProdTerm i).eval ρ) :
    ∀ i < spV, (slProdTerm i).eval ρ = ofK (addressOfIndex ((List.range (i + 1)).map d).sum) := by
  intro i hi
  induction i with
  | zero =>
    rw [show ((List.range (0 + 1)).map d).sum = d 0 by simp]
    simpa [slProdTerm, Tm.eval] using hg 0 hi
  | succ i ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    have hd := hg (i + 1) hi
    have hprev : (if i + 1 = 1 then lv (.dig 0) else lv (.prod i) : Tm LName).eval ρ =
        ofK (addressOfIndex ((List.range (i + 1)).map d).sum) := by
      by_cases h0 : i = 0
      · subst h0
        simp only [Nat.zero_add, ↓reduceIte, Tm.eval]
        rw [hg 0 (by omega)]
        simp
      · rw [ite_eq_right (by omega), ← ih (by omega)]
        exact hp i (by omega) h0
    simp only [slProdTerm, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Tm.eval] at hprev ⊢
    rw [hprev, hd, ← ofK_mul, ← pow_add]

/-- A sum of `n` digits below `16` is at most `15 n`. -/
theorem sum_digits_le {d : ℕ → ℕ} (hd : ∀ i < spV, d i < 16) :
    ∀ n ≤ spV, ((List.range n).map d).sum ≤ 15 * n
  | 0, _ => by simp
  | n + 1, hn => by
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have := sum_digits_le hd n (by omega)
    have := hd n (by omega)
    omega

/-- **The digits sum to the target**, `375`. -/
theorem sl_digit_sum {d : ℕ → ℕ} (hk : ∀ i < spV, d i < 16)
    (hg : ∀ i < spV, ρ (.dig i) = ofK (addressOfIndex (d i)))
    (hp : ∀ i < spV, i ≠ 0 → ρ (.prod i) = (slProdTerm i).eval ρ)
    (ht : ρ (.prod (spV - 1)) = spTargetW) :
    ((List.range spV).map d).sum = Sphincs.targetSum := by
  have h : ofK (addressOfIndex ((List.range (spV - 1 + 1)).map d).sum) = ofK (addressOfIndex 375) := by
    rw [← spTargetW_eq_addr, ← ht, hp (spV - 1) (by decide) (by decide),
      sl_prod_eval hg hp (spV - 1) (by decide)]
  rw [show spV - 1 + 1 = spV from rfl] at h
  have hle := sum_digits_le hk spV le_rfl
  have hV : 15 * spV ≤ 600 := by decide
  have e := gpow_injOn (by simp only [Set.mem_Iio]; omega) (by simp only [Set.mem_Iio]; omega)
    (ofK_injective h)
  rw [show Sphincs.targetSum = 375 from rfl]
  exact e

/-! ## The encoding's word -/

/-- **An encoding's word after digit `i`** is the sum of the digits' constants. -/
theorem sl_encd_sum {d : ℕ → ℕ} (henc : ∀ i < spV, ρ (.encd i) = (slEncTerm i (d i)).eval ρ) :
    ∀ i < spV, ρ (.encd i) = ∑ j ∈ Finset.range (i + 1), wordN (slEncConst j (d j)) := by
  intro i hi
  induction i with
  | zero =>
    rw [henc 0 hi, Finset.sum_range_one]
    rfl
  | succ i ih =>
    rw [henc (i + 1) hi, Finset.sum_range_succ, ← ih (by omega), slEncTerm, ite_eq_right (by omega), Nat.add_sub_cancel]
    split
    · next h =>
      rw [h, show slEncConst (i + 1) 0 = 0 by simp [slEncConst], show wordN 0 = 0 from rfl, add_zero]
      rfl
    · rfl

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
  rw [e0, e1, wordN_add, xor_mul_two_pow, Value.two_pow_mul_xor hb, wordN_eq, Nat.mul_comm]
  norm_num

/-- **The encoding's word is the digits' pairs' bytes**. -/
theorem sl_enc_bytes {d : ℕ → ℕ} (hk : ∀ i < spV, d i < 16)
    (henc : ∀ i < spV, ρ (.encd i) = (slEncTerm i (d i)).eval ρ) :
    ρ (.encd (spV - 1)) =
      valueWord ((List.range 20).map fun j => UInt8.ofNat (16 * d (2 * j) + d (2 * j + 1))) := by
  have hV : ∀ g < 20, 2 * g < spV ∧ 2 * g + 1 < spV := fun g hg => by simp only [spV]; omega
  refine digest_word (v := fun g => 16 * d (2 * g) + d (2 * g + 1)) (fun g hg => ?_) ?_
  · have := hk _ (hV g hg).1
    have := hk _ (hV g hg).2
    show 16 * d (2 * g) + d (2 * g + 1) < 256
    omega
  · rw [sl_encd_sum henc _ (by decide), show spV - 1 + 1 = 2 * 20 from rfl, sum_range_pairs]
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

/-! ## The encoding row -/

/-- **The digits are the dispatches'**: with the call's words `P ‖ ADRS` and its counter below `2^32`, the
digits leanSPHINCS derives from the signed value and the signature's counter are the arms the dispatches
take, they sum to the target, and each arm's chain holds. -/
theorem sl_digits_sound (hs : Cmd.SatList rd ρ spLayerRef.body) (hctr : ∃ n < 2 ^ 32, ρ .ctr = word n 0)
    {P : HashSig.HashInput} {l tree leaf : ℕ} (hc : SpCells (ρ .c0) (ρ .t) P l tree leaf) :
    Id.run (Sphincs.OverPermutation.digits (m := Id) keccakF1600 P l tree leaf (wordValue (ρ .m))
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
  have harm := fun i (h : i < spV) => sl_digit_arm (rd := rd) (ρ := ρ) (harms i (Nat.zero_le _) h)
  have heqs := fun i (h : i < spV) => sl_digit_eqs (harm i h).2.2
  have hk := fun i (h : i < spV) => (harm i h).1
  have hg := fun i (h : i < spV) => (harm i h).2.1
  have hlen := length_spCounterBytes (ρ .ctr)
  have hlenM : (wordValue (ρ .m)).length = 20 := length_wordValue _
  have hpl : ((List.range 20).map fun j => UInt8.ofNat (16 * spDigit ρ (2 * j) + spDigit ρ (2 * j + 1))).length =
      20 := by simp
  have henc' : (thRow (lv .c0) (.add (lv .t) (cn spEncType)) (kn 0) (lv .m) (.add (lv .ctr) (kn (2 ^ 32))) (kn 0)
      [lv .enc] 0).Sat rd ρ := henc
  have hrow := ((thEnc_iff (y := .add (lv .ctr) (kn (2 ^ 32))) hlen (spl_counter hctr)).mp henc').2.2
  simp only [Tm.eval, show word 0 0 = 0 by decide +kernel] at hrow
  have ho := congrArg wordValue (hrow.symm.trans (he.trans (sl_enc_bytes hk fun i h => (heqs i h).2)))
  rw [wordValue_valueWord (length_kstep _ _), wordValue_valueWord hpl, sl_preE hc, kstep] at ho
  refine ⟨?_, sl_digit_sum hk hg hprod htgt, fun i h => ⟨hk i h, (heqs i h).1⟩⟩
  rw [sp_digits_nibbles l tree leaf (by simp [hc.len, hlenM, hlen])]
  simp only [List.append_assoc] at ho ⊢
  rw [ho]
  show (List.range 40).map _ = (List.range 40).map _
  exact List.map_congr_left fun i hi => nibble_pairs hk (List.mem_range.mp hi)

end
end LeanVM.Guest.B1.Sig

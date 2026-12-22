/-
  LeanVM.Guest.B1.Sig.SpLayerDigits

  `sp_layer`'s digits: the dispatches' arms, their sum, the encoding's bytes and the counter.
-/

module

public import LeanVM.Guest.B1.Sig.SharedSpl
public import LeanVM.Guest.B1.Sig.SpRows
import LeanVM.Parameters.Field
import LeanVM.Parameters.Generator
import LeanVM.Guest.Value.Tower
import LeanVM.Guest.CoreLemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Data.List.GetD

/-!
# `sp_layer`'s digits

`sp_layer` dispatches its 40 digits one at a time. Digit `i`'s dispatch takes the arm of its
hinted exponent (`sl_digit_arm`): the arm walks chain `i` from the digit and adds the digit's
nibble to the encoding's cell, its byte `i / 2`, the high nibble at an even `i` (`sl_enc_bytes`: the
encoding's 20 bytes are the digits' pairs). The range checks' product of the digits' words is the
target's, so the digits sum to it (`sl_prod_eval`, `sl_digit_sum`).

The counter's four bytes go through the window table (`SlBytes`, the premise `sl_counter` reads),
so the encoding row hashes the signed value and the counter the signature carries, and its output's
nibbles, the encoding's, are the digits leanSPHINCS derives (`sl_digits_sound`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash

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
  interval_cases s <;> native_decide

/-- The target sum in the exponent. -/
theorem spTargetW_eq_addr : spTargetW = ofK (addressOfIndex 375) := by native_decide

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
    rw [← spTargetW_eq_addr, ← ht, hp (spV - 1) (by native_decide) (by native_decide),
      sl_prod_eval hg hp (spV - 1) (by native_decide)]
  rw [show spV - 1 + 1 = spV from rfl] at h
  have hle := sum_digits_le hk spV le_rfl
  have hV : 15 * spV ≤ 600 := by native_decide
  have e := gpow_injOn (by simp only [Set.mem_Iio]; omega) (by simp only [Set.mem_Iio]; omega)
    (ofK_injective h)
  rw [show Sphincs.targetSum = 375 from rfl]
  exact e

/-! ## The encoding's bytes -/

/-- Byte `t < 16` of a word: its limb `t / 8`'s byte `t mod 8`. -/
def eB (w : E) (t : ℕ) : UInt8 := byteOf (w.limb (if t < 8 then 0 else 1)).lane (t % 8)

theorem toBytes_eB (w : E) : (cellBytes w) = (List.range 16).map (eB w) := rfl

theorem eB_add (a b : E) (t : ℕ) : eB (a + b) t = eB a t ^^^ eB b t := by
  unfold eB
  rw [limb_add]
  exact byteOf_xor _ _ _

/-- **The bytes of a number's word** (`wordN`). -/
theorem eB_wordN (n : ℕ) {t : ℕ} (ht : t < 16) : eB (wordN n) t = UInt8.ofNat (n / 256 ^ t) := by
  apply UInt8.toNat_inj.mp
  unfold eB
  rw [byteOf_toNat _ _ (Nat.mod_lt _ (by norm_num)), UInt8.toNat_ofNat']
  simp only [wordN, word]
  interval_cases t <;> simp <;> omega

/-- Byte `t` of a byte `u` placed at byte `m`. -/
theorem byte_place_nat {u m t : ℕ} (hu : u < 256) :
    u * 256 ^ m / 256 ^ t % 256 = if t = m then u else 0 := by
  rcases lt_trichotomy t m with h | h | h
  · rw [ite_eq_right (by omega), show m = t + (m - t - 1) + 1 by omega, pow_succ, pow_add,
      show u * (256 ^ t * 256 ^ (m - t - 1) * 256) = 256 ^ t * (u * 256 ^ (m - t - 1) * 256) by ring,
      Nat.mul_div_cancel_left _ (by positivity), Nat.mul_mod_left]
  · subst h
    rw [ite_eq_left rfl, Nat.mul_div_cancel _ (by positivity), Nat.mod_eq_of_lt hu]
  · rw [ite_eq_right (by omega), Nat.div_eq_of_lt, Nat.zero_mod]
    calc u * 256 ^ m < 256 * 256 ^ m := Nat.mul_lt_mul_of_pos_right hu (by positivity)
      _ = 256 ^ (m + 1) := by ring
      _ ≤ 256 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The nibble of digit `i` at `v`: `16 v` at an even `i`, `v` at an odd one. -/
def slNib (i v : ℕ) : ℕ := v * 2 ^ (4 * (1 - i % 2))

theorem slNib_lt {i v : ℕ} (hv : v < 16) : slNib i v < 256 := by
  unfold slNib
  rcases Nat.mod_two_eq_zero_or_one i with h | h <;> rw [h] <;> omega

theorem slEncConst_eq (i v : ℕ) : slEncConst i v = slNib i v * 256 ^ (i / 2 % 16) := by
  rw [slEncConst, slNib, pow_add, show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]
  ring

/-- **A digit's constant, byte by byte**: its nibble at byte `i / 2 mod 16`. -/
theorem eB_slEncConst {i v t : ℕ} (hv : v < 16) (ht : t < 16) :
    eB (wordN (slEncConst i v)) t = UInt8.ofNat (if t = i / 2 % 16 then slNib i v else 0) := by
  rw [eB_wordN _ ht, slEncConst_eq, ← byte_place_nat (slNib_lt hv)]
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofNat']
  rw [show (2 : ℕ) ^ 8 = 256 from rfl, Nat.mod_mod]

/-- Two nibbles' byte. -/
theorem nibbles_xor : ∀ a < 16, ∀ b < 16, UInt8.ofNat (16 * a) ^^^ UInt8.ofNat b = UInt8.ofNat (16 * a + b) := by
  native_decide

/-- A digit's term past its cell's first: the cell before plus the digit's constant. -/
theorem slEncTerm_step {i v : ℕ} (h0 : slEncFirst i = false) :
    (slEncTerm i v).eval ρ = ρ (.encd (i - 1)) + wordN (slEncConst i v) := by
  unfold slEncTerm
  rw [ite_eq_right (by simp [h0])]
  by_cases hv : v = 0
  · subst hv
    rw [ite_eq_left rfl]
    show ρ (.encd (i - 1)) = ρ (.encd (i - 1)) + wordN (slEncConst i 0)
    rw [show slEncConst i 0 = 0 by simp [slEncConst]]
    exact (add_zero _).symm
  · rw [ite_eq_right hv]; rfl

/-- The byte `t` of an encoding cell from digit `s0` after digit `s0 + n`: the high nibble of digit
`s0 + 2 t` and the low one of digit `s0 + 2 t + 1`, those met so far. -/
def encByte (d : ℕ → ℕ) (s0 n t : ℕ) : ℕ :=
  (if 2 * t ≤ n then 16 * d (s0 + 2 * t) else 0) + (if 2 * t + 1 ≤ n then d (s0 + 2 * t + 1) else 0)

/-- **An encoding cell, byte by byte**: from its first digit `s0` (`0` or `2 SP_CELL_GROUPS`), after
`n` more, each byte holds its two digits' nibbles. -/
theorem sl_enc_cell {d : ℕ → ℕ} (hk : ∀ i < spV, d i < 16)
    (henc : ∀ i < spV, ρ (.encd i) = (slEncTerm i (d i)).eval ρ)
    {s0 : ℕ} (hs0 : s0 = 0 ∨ s0 = 32) {N : ℕ} (hN : s0 + N ≤ 40) (hN32 : N ≤ 32) :
    ∀ n < N, ∀ t < 16, eB (ρ (.encd (s0 + n))) t = UInt8.ofNat (encByte d s0 n t) := by
  have hV : spV = 40 := rfl
  have hpos : ∀ n, n < 32 → (s0 + n) / 2 % 16 = n / 2 := by
    intro n hn; rcases hs0 with rfl | rfl <;> omega
  intro n hn
  induction n with
  | zero =>
    intro t ht
    have hf : slEncFirst s0 = true := by rcases hs0 with rfl | rfl <;> rfl
    have hs : s0 % 2 = 0 ∧ s0 / 2 % 16 = 0 := by rcases hs0 with rfl | rfl <;> native_decide
    simp only [Nat.add_zero]
    rw [henc s0 (by omega)]
    simp only [slEncTerm, hf, ↓reduceIte, Tm.eval]
    rw [eB_slEncConst (hk s0 (by omega)) ht, hs.2]
    unfold encByte slNib
    rw [hs.1]
    by_cases e : t = 0
    · subst e
      rw [ite_eq_left rfl, ite_eq_left (by omega), ite_eq_right (by omega), Nat.mul_zero, Nat.add_zero,
        Nat.add_zero]
      congr 1
      ring
    · rw [ite_eq_right e, ite_eq_right (by omega), ite_eq_right (by omega)]
  | succ n ih =>
    intro t ht
    have hf : slEncFirst (s0 + (n + 1)) = false := by
      simp only [slEncFirst, spLoDigits, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      rcases hs0 with rfl | rfl <;> constructor <;> omega
    rw [henc (s0 + (n + 1)) (by omega), slEncTerm_step hf, show s0 + (n + 1) - 1 = s0 + n by omega,
      eB_add, ih (by omega) t ht, eB_slEncConst (hk _ (by omega)) ht, hpos (n + 1) (by omega)]
    have hd := hk (s0 + (n + 1)) (by omega)
    unfold encByte slNib
    by_cases e : t = (n + 1) / 2
    · rcases Nat.even_or_odd (n + 1) with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hs : (s0 + (n + 1)) % 2 = 0 := by rcases hs0 with rfl | rfl <;> omega
        rw [ite_eq_left e, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
          ite_eq_right (by omega), hs, show s0 + 2 * t = s0 + (n + 1) by omega, Nat.zero_add,
          Nat.add_zero, show 4 * (1 - 0) = 4 from rfl, show d (s0 + (n + 1)) * 2 ^ 4 = 16 * d (s0 + (n + 1)) by ring]
        exact UInt8.zero_xor
      · have hs : (s0 + (n + 1)) % 2 = 1 := by rcases hs0 with rfl | rfl <;> omega
        rw [ite_eq_left e, ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
          ite_eq_left (by omega), hs, show s0 + 2 * t + 1 = s0 + (n + 1) by omega, Nat.add_zero,
          show 4 * (1 - 1) = 0 from rfl, pow_zero, Nat.mul_one]
        exact nibbles_xor _ (hk _ (by omega)) _ hd
    · rw [ite_eq_right e, show UInt8.ofNat 0 = 0 from rfl, UInt8.xor_zero]
      congr 2
      · exact if_congr (by omega) rfl rfl
      · exact if_congr (by omega) rfl rfl

/-- **The encoding's 20 bytes are the digits' pairs**: the low cell after digit `31`, the high cell
after digit `39`. -/
theorem sl_enc_bytes {d : ℕ → ℕ} (hk : ∀ i < spV, d i < 16)
    (henc : ∀ i < spV, ρ (.encd i) = (slEncTerm i (d i)).eval ρ) :
    slotValue (ρ (.encd 31)) (ρ (.encd 39)) =
      (List.range 20).map fun j => UInt8.ofNat (16 * d (2 * j) + d (2 * j + 1)) := by
  have lo : ∀ t < 16, eB (ρ (.encd 31)) t = UInt8.ofNat (encByte d 0 31 t) :=
    sl_enc_cell hk henc (s0 := 0) (.inl rfl) (N := 32) (by native_decide) le_rfl 31 (by omega)
  have hi : ∀ t < 16, eB (ρ (.encd 39)) t = UInt8.ofNat (encByte d 32 7 t) :=
    sl_enc_cell hk henc (s0 := 32) (.inr rfl) (N := 8) (by native_decide) (by omega) 7 (by omega)
  have e1 : (K.toBytes ((ρ (.encd 39)).limb 0)).take 4 = (List.range 4).map (eB (ρ (.encd 39))) := by
    rw [K.toBytes, wordBytes_eq_map, ← List.map_take, List.take_range, show min 4 8 = 4 from rfl]
    refine List.map_congr_left fun t ht => ?_
    have ht := List.mem_range.mp ht
    simp only [eB, show t < 8 by omega, ↓reduceIte, Nat.mod_eq_of_lt (show t < 8 by omega)]
  rw [slotValue_eq]
  show cellBytes (ρ (.encd 31)) ++ (K.toBytes ((ρ (.encd 39)).limb 0)).take 4 = _
  rw [e1, toBytes_eB, show (20 : ℕ) = 16 + 4 from rfl, List.range_add, List.map_append, List.map_map]
  congr 1
  · refine List.map_congr_left fun t ht => ?_
    have ht := List.mem_range.mp ht
    rw [lo t ht]
    unfold encByte
    rw [ite_eq_left (by omega), ite_eq_left (by omega), Nat.zero_add]
  · refine List.map_congr_left fun t ht => ?_
    have ht := List.mem_range.mp ht
    simp only [Function.comp_apply]
    rw [hi t (by omega)]
    unfold encByte
    rw [ite_eq_left (by omega), ite_eq_left (by omega), show 2 * (16 + t) = 32 + 2 * t by ring]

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

/-! ## The counter and the encoding row -/

/-- **The counter's bytes**: each byte read through the window table is the one its exponent
spells. -/
def SlBytes (ρ : LName → E) : Prop :=
  ∀ j < 4, logG (ρ (.ctr j)) 256 < 256 ∧ ρ (.cbyte j) = word (logG (ρ (.ctr j)) 256) 0

/-- **The counter slot** holds the counter's four bytes, as the signature carries them, and the
padding. -/
theorem sl_counter (hB : SlBytes ρ) :
    slotValue (slCounter.eval ρ + word (2 ^ 32) 0) (word 0 0) = spCounterBytes ρ ++ 1 :: List.replicate 15 0 := by
  have h0 := hB 0 (by omega)
  have h1 := hB 1 (by omega)
  have h2 := hB 2 (by omega)
  have h3 := hB 3 (by omega)
  simp only [slCounter, Tm.eval, h0.2, h1.2, h2.2, h3.2, gk]
  rw [spl_counter_slot h0.1 h1.1 h2.1 h3.1]
  rfl

/-- **The digits are the dispatches'**: with the encoding row's prefix `P ‖ ADRS(encoding)`, the
digits leanSPHINCS derives from the signed value `M` and the signature's counter are the arms the
dispatches take, they sum to the target, and each arm's chain holds. -/
theorem sl_digits_sound (hB : SlBytes ρ) (hs : Cmd.SatList rd ρ spLayerRef.body) {P : HashSig.HashInput}
    (hP : P.length = 20) {l tree leaf : ℕ}
    (hpre : thPre (ρ .c0) ((slT spEncType).eval ρ) ((lv .kp).eval ρ) =
      P ++ HashSig.address l tree Sphincs.OverPermutation.AddressType.encoding leaf) :
    Id.run (Sphincs.OverPermutation.digits (m := Id) keccakF1600 P l tree leaf (slotValue (ρ (.m 0)) (ρ (.m 1)))
        (spCounterBytes ρ)) = (List.range spV).map (spDigit ρ) ∧
      ((List.range spV).map (spDigit ρ)).sum = Sphincs.targetSum ∧
      ∀ i < spV, spDigit ρ i < 16 ∧ Cmd.SatList rd ρ (slChain i (spDigit ρ i)) := by
  simp only [spLayerRef, Cmd.satList_append, Cmd.satList_cons, Cmd.satList_nil, and_true] at hs
  obtain ⟨⟨⟨⟨⟨-, henc⟩, hrng⟩, htgt⟩, hdig⟩, -⟩ := hs
  simp only [slRanges, Cmd.satList_unroll, Cmd.satList_cons] at hrng
  simp only [slDigits, Cmd.satList_append, Cmd.satList_unroll, Cmd.satList_cons, Cmd.satList_nil,
    and_true, Cmd.Sat, Tm.eval] at hdig
  replace htgt : ρ (.prod (spV - 1)) = spTargetW := htgt
  obtain ⟨harms, he0, he1⟩ := hdig
  have hprod : ∀ i < spV, i ≠ 0 → ρ (.prod i) = (slProdTerm i).eval ρ := by
    intro i hi h0
    have := (hrng i (Nat.zero_le _) hi).2
    rw [ite_eq_right h0] at this
    exact this.1
  have harm := fun i (h : i < spV) => sl_digit_arm (rd := rd) (ρ := ρ) (harms i (Nat.zero_le _) h)
  have heqs := fun i (h : i < spV) => sl_digit_eqs (harm i h).2.2
  have hk := fun i (h : i < spV) => (harm i h).1
  have hg := fun i (h : i < spV) => (harm i h).2.1
  have hbytes' := sl_enc_bytes hk fun i h => (heqs i h).2
  have hctr := sl_counter hB
  have hlen : (spCounterBytes ρ).length = 4 := by simp [spCounterBytes]
  have he0' : ρ (.enc 0) = ρ (.encd 31) := he0
  have he1' : ρ (.enc 1) = ρ (.encd 39) := he1
  have hrow : slotValue (ρ (.encd 31)) (ρ (.encd 39)) = kstep (P ++ HashSig.address l tree
      Sphincs.OverPermutation.AddressType.encoding leaf) (slotValue (ρ (.m 0)) (ρ (.m 1)) ++ spCounterBytes ρ) := by
    rw [← he0', ← he1', ← hpre]
    exact th_enc (c := 0) hlen hctr henc.2.2
  have hlenM : (slotValue (ρ (.m 0)) (ρ (.m 1))).length = 20 := length_slotValue _ _
  refine ⟨?_, sl_digit_sum hk hg hprod htgt, fun i h => ⟨hk i h, (heqs i h).1⟩⟩
  rw [sp_digits_nibbles l tree leaf (by simp [hP, hlenM, hlen])]
  have ho : outputValue (keccakF1600 (xorRate zeroState (padBlock (P ++ HashSig.address l tree
      Sphincs.OverPermutation.AddressType.encoding leaf ++ slotValue (ρ (.m 0)) (ρ (.m 1)) ++ spCounterBytes ρ)))) =
      (List.range 20).map fun j => UInt8.ofNat (16 * spDigit ρ (2 * j) + spDigit ρ (2 * j + 1)) := by
    rw [← hbytes', hrow, kstep]
    simp only [List.append_assoc]
  rw [ho]
  show (List.range 40).map _ = (List.range 40).map _
  exact List.map_congr_left fun i hi => nibble_pairs hk (List.mem_range.mp hi)

end
end LeanVM.Guest.B1.Sig

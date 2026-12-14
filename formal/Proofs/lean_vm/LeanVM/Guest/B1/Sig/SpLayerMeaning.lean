/-
  LeanVM.Guest.B1.Sig.SpLayerMeaning

  `sp_layer`'s meaning: its digits' dispatches spell the encoding and sum to the target.
-/

module

public import LeanVM.Guest.B1.Sig.SpLayerRef
public import LeanVM.Guest.B1.Sig.SphincsSig
public import LeanVM.Semantics.KeccakBytes
public import LeanVM.Guest.B1.Sig.ByteValue
public import LeanVM.Guest.B1.Sig.SpRows
public import LeanVM.Guest.B1.Sig.SpValues
public import LeanVM.Guest.B1.Sig.WotsChain
public import LeanVM.Guest.B1.Sig.ThPre
public import LeanVM.Guest.B1.Sig.KeyGrid
public import LeanVM.Guest.B1.Sig.SphincsVerify
import LeanVM.Parameters.Field
import LeanVM.Parameters.Generator
import LeanVM.Guest.Value.Tower
import LeanVM.Guest.CoreLemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Data.List.GetD

/-!
# `sp_layer`, its meaning

`sp_layer` dispatches its 36 digits one at a time. Digit `i`'s dispatch takes the arm of its
hinted exponent (`sl_digit_arm`): the arm walks chain `i` from the digit, multiplies the product by
`g^v` (`sl_prod_eval`, so the digits sum to the target, `sl_digit_sum`) and adds the digit's
nibble to the encoding's cell, its byte `i / 2`, the high nibble at an even `i` (`sl_enc_bytes`: the
encoding's 18 bytes are the digits' pairs).

The counter's four bytes go through the window table (`sl_counter`), so the encoding row hashes the
signed value and the counter the signature carries, and its output's nibbles, the encoding's, are
the digits leanSPHINCS derives (`sl_digits_sound`). From its digit each chain reaches its end in
the key's grid (`sl_chain_end`, over `wotsChain_sound`), so the layer's WOTS+C signature reaches
the tweakable hash of the grid's 36 values (`sl_wots_ends`). The rows' prefixes are `P` and the
addresses when the call's cells are the layer's (`SpLayerCells`, `sl_preE`, `sl_preC`, `sl_prePk`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash

@[expose] public section

variable {rd : Reader} {ρ : LName → E}

/-! ## A digit's dispatch -/

/-- **A digit's dispatch takes the arm of its digit**, below `16`. -/
theorem sl_digit_arm {i : ℕ}
    (h : Cmd.Sat rd ρ (.match_ (lv (.dig i)) ((List.range 16).map (slDigit i)))) :
    spDigit ρ i < 16 ∧ Cmd.SatList rd ρ (slDigit i (spDigit ρ i)) := by
  obtain ⟨j, hj, e, hs⟩ := (Cmd.satArms_iff 0 _).mp h
  simp only [List.length_map, List.length_range] at hj
  simp only [Tm.eval, Nat.zero_add] at e
  have hk : spDigit ρ i = j := logG_eq hj (by norm_num) e
  rw [hk]
  exact ⟨hj, by simpa using hs⟩

/-- An arm's commands: its chain, its encoding and its product. -/
theorem sl_digit_eqs {i v : ℕ} (h : Cmd.SatList rd ρ (slDigit i v)) :
    Cmd.SatList rd ρ (wotsChain (lv .c0) (slT 0) (slSlot i v) slSt i v spSteps) ∧
      ρ (.prod i) = (slProdTerm i v).eval ρ ∧ ρ (.encd i) = (slEncTerm i v).eval ρ := by
  simp only [slDigit, Cmd.satList_append, Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat,
    Tm.eval] at h
  exact ⟨h.1, h.2.2, h.2.1⟩

/-! ## The digit sum

The digits `d i` below are any numbers below `16` the arms' equations hold at: the dispatches' arms
(`spDigit`) for soundness, the honest digits for completeness. -/

/-- `g^s` for a digit `s`. -/
theorem sl_word_pow (s : ℕ) (hs : s < 16) : word (2 ^ s) 0 = ofK (addressOfIndex s) := by
  interval_cases s <;> decide +kernel

/-- The target sum in the exponent. -/
theorem spTargetW_eq_addr : spTargetW = ofK (addressOfIndex 340) := by decide +kernel

/-- **The products**: after digit `i`, `g` to the sum of the digits so far. -/
theorem sl_prod_eval {d : ℕ → ℕ} (hk : ∀ i < spV, d i < 16)
    (hp : ∀ i < spV, ρ (.prod i) = (slProdTerm i (d i)).eval ρ) :
    ∀ i < spV, ρ (.prod i) = ofK (addressOfIndex ((List.range (i + 1)).map d).sum) := by
  intro i hi
  induction i with
  | zero =>
    rw [hp 0 hi, show ((List.range (0 + 1)).map d).sum = d 0 by simp]
    exact sl_word_pow _ (hk 0 hi)
  | succ i ih =>
    rw [hp (i + 1) hi, List.range_succ, List.map_append, List.sum_append]
    simp only [slProdTerm, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    split
    · rename_i h0
      rw [h0, Nat.add_zero]
      exact ih (by omega)
    · simp only [Tm.eval]
      rw [ih (by omega), sl_word_pow _ (hk (i + 1) hi), ← ofK_mul, ← pow_add]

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

/-- **The digits sum to the target**, `340`. -/
theorem sl_digit_sum {d : ℕ → ℕ} (hk : ∀ i < spV, d i < 16)
    (hp : ∀ i < spV, ρ (.prod i) = (slProdTerm i (d i)).eval ρ)
    (ht : ρ (.prod (spV - 1)) = spTargetW) :
    ((List.range spV).map d).sum = Sphincs.targetSum := by
  have h := (sl_prod_eval hk hp (spV - 1) (by decide)).symm.trans (ht.trans spTargetW_eq_addr)
  rw [show spV - 1 + 1 = spV from rfl] at h
  have hle := sum_digits_le hk spV le_rfl
  have hV : 15 * spV ≤ 540 := by decide
  have e := gpow_injOn (by simp only [Set.mem_Iio]; omega) (by simp only [Set.mem_Iio]; omega)
    (ofK_injective h)
  rw [show Sphincs.targetSum = 340 from rfl]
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
  decide +kernel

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
    {s0 : ℕ} (hs0 : s0 = 0 ∨ s0 = 32) {N : ℕ} (hN : s0 + N ≤ 36) (hN32 : N ≤ 32) :
    ∀ n < N, ∀ t < 16, eB (ρ (.encd (s0 + n))) t = UInt8.ofNat (encByte d s0 n t) := by
  have hV : spV = 36 := rfl
  have hpos : ∀ n, n < 32 → (s0 + n) / 2 % 16 = n / 2 := by
    intro n hn; rcases hs0 with rfl | rfl <;> omega
  intro n hn
  induction n with
  | zero =>
    intro t ht
    have hf : slEncFirst s0 = true := by rcases hs0 with rfl | rfl <;> rfl
    have hs : s0 % 2 = 0 ∧ s0 / 2 % 16 = 0 := by rcases hs0 with rfl | rfl <;> decide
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

/-- **The encoding's 18 bytes are the digits' pairs**: the low cell after digit `31`, the high cell
after digit `35`. -/
theorem sl_enc_bytes {d : ℕ → ℕ} (hk : ∀ i < spV, d i < 16)
    (henc : ∀ i < spV, ρ (.encd i) = (slEncTerm i (d i)).eval ρ) :
    slotValue (ρ (.encd 31)) (ρ (.encd 35)) =
      (List.range 18).map fun j => UInt8.ofNat (16 * d (2 * j) + d (2 * j + 1)) := by
  have lo : ∀ t < 16, eB (ρ (.encd 31)) t = UInt8.ofNat (encByte d 0 31 t) :=
    sl_enc_cell hk henc (s0 := 0) (.inl rfl) (N := 32) (by decide) le_rfl 31 (by omega)
  have hi : ∀ t < 16, eB (ρ (.encd 35)) t = UInt8.ofNat (encByte d 32 3 t) :=
    sl_enc_cell hk henc (s0 := 32) (.inr rfl) (N := 4) (by decide) (by omega) 3 (by omega)
  rw [slotValue, placedBytes_cellBytes, toBytes_eB, toBytes_eB, Fin.val_zero, Nat.mul_zero, List.drop_zero,
    show (18 : ℕ) = 16 + 2 from rfl, List.take_add, List.take_left' (by simp), List.drop_left' (by simp),
    ← List.map_take, List.take_range, show min 2 16 = 2 from rfl, List.range_add, List.map_append,
    List.map_map]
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

/-! ## The counter and the encoding row -/

/-- **The counter slot** holds the counter's four bytes, as the signature carries them, and the
padding: each byte read through the window table is the one its exponent spells. -/
theorem sl_counter (hr : ImageReader rd) (hb : ByteBits rd (ρ .bb))
    (hs : Cmd.SatList rd ρ (unroll 0 4 slByte)) :
    slotValue (slCounter.eval ρ + word (2 ^ 32) 0) (word 0 0) = spCounterBytes ρ ++ 1 :: List.replicate 13 0 := by
  rw [Cmd.satList_unroll] at hs
  have hJ : ∀ j < 4, logG (ρ (.ctr j)) 256 < 256 ∧ ρ (.cbyte j) = word (logG (ρ (.ctr j)) 256) 0 :=
    fun j hj => by
      have h := hs j (Nat.zero_le _) hj
      simp only [slByte, Cmd.satList_cons, Cmd.satList_nil, and_true] at h
      exact byte_value_sound (bb := lv .bb) hr hb h.1 h.2
  have hlen : (spCounterBytes ρ).length = 4 := by simp [spCounterBytes]
  have hget : ∀ j < 4, logG (ρ (.ctr j)) 256 = ((spCounterBytes ρ).getD j 0).toNat := fun j hj => by
    rw [spCounterBytes, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
    simp only [Option.map_some, Option.getD_some, Nat.toUInt8, UInt8.toNat_ofNat']
    exact (Nat.mod_eq_of_lt (lt_of_lt_of_le (hJ j hj).1 (by norm_num))).symm
  rw [← counter_slot _ hlen, word_zero]
  simp only [slCounter, Tm.eval, (hJ 0 (by omega)).2, (hJ 1 (by omega)).2, (hJ 2 (by omega)).2,
    (hJ 3 (by omega)).2, hget 0 (by omega), hget 1 (by omega), hget 2 (by omega), hget 3 (by omega)]
  rfl

/-- Nibble `i` of the digits' pairs is digit `i`. -/
theorem nibble_pairs {d : ℕ → ℕ} (hk : ∀ i < spV, d i < 16) {i : ℕ} (hi : i < 36) :
    nibble ((List.range 18).map fun j => UInt8.ofNat (16 * d (2 * j) + d (2 * j + 1))) i = d i := by
  have h0 := hk (2 * (i / 2)) (by simp only [spV]; omega)
  have h1 := hk (2 * (i / 2) + 1) (by simp only [spV]; omega)
  have hb : (((List.range 18).map fun j => UInt8.ofNat (16 * d (2 * j) + d (2 * j + 1))).getD (i / 2) 0).toNat =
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

/-- **The digits are the dispatches'**: with the encoding row's prefix `P ‖ ADRS(encoding)`, the
digits leanSPHINCS derives from the signed value `M` and the signature's counter are the arms the
dispatches take, they sum to the target, and each arm's chain holds. -/
theorem sl_digits_sound (hr : ImageReader rd) (hb : ByteBits rd (ρ .bb))
    (hs : Cmd.SatList rd ρ spLayerRef.body) {P : HashSig.HashInput} (hP : P.length = 18) {l tree leaf : ℕ}
    (hpre : thPre (ρ .c0) ((slT spEncType).eval ρ) (word 0 0) =
      P ++ HashSig.address l tree Sphincs.OverPermutation.AddressType.encoding leaf) :
    Id.run (Sphincs.OverPermutation.digits (m := Id) keccakF1600 P l tree leaf (slotValue (ρ (.m 0)) (ρ (.m 1)))
        (spCounterBytes ρ)) = (List.range spV).map (spDigit ρ) ∧
      ((List.range spV).map (spDigit ρ)).sum = Sphincs.targetSum ∧
      ∀ i < spV, spDigit ρ i < 16 ∧
        Cmd.SatList rd ρ (wotsChain (lv .c0) (slT 0) (slSlot i (spDigit ρ i)) slSt i (spDigit ρ i)
          spSteps) := by
  simp only [spLayerRef, Cmd.satList_append, Cmd.satList_cons, Cmd.satList_nil, and_true] at hs
  obtain ⟨⟨⟨⟨hbytes, henc, -⟩, -⟩, hdig⟩, -⟩ := hs
  simp only [slDigits, Cmd.satList_append, Cmd.satList_unroll, Cmd.satList_cons, Cmd.satList_nil,
    and_true, Cmd.Sat, Tm.eval] at hdig
  obtain ⟨harms, he0, he1, hprod⟩ := hdig
  have harm := fun i (h : i < spV) => sl_digit_arm (rd := rd) (ρ := ρ) (harms i (Nat.zero_le _) h)
  have heqs := fun i (h : i < spV) => sl_digit_eqs (harm i h).2
  have hk := fun i (h : i < spV) => (harm i h).1
  have hbytes' := sl_enc_bytes hk fun i h => (heqs i h).2.2
  have hctr := sl_counter hr hb hbytes
  have hlen : (spCounterBytes ρ).length = 4 := by simp [spCounterBytes]
  have he0' : ρ (.enc 0) = ρ (.encd 31) := he0
  have he1' : ρ (.enc 1) = ρ (.encd 35) := he1
  have hrow : slotValue (ρ (.encd 31)) (ρ (.encd 35)) = kstep (P ++ HashSig.address l tree
      Sphincs.OverPermutation.AddressType.encoding leaf) (slotValue (ρ (.m 0)) (ρ (.m 1)) ++ spCounterBytes ρ) := by
    rw [← he0', ← he1', ← hpre]
    exact th_enc_sat (c0 := lv .c0) (t := slT spEncType) (x0 := lv (.m 0)) (x1 := lv (.m 1))
      (y0 := .add slCounter (kn (2 ^ 32))) (y1 := kn 0) (o0 := lv (.enc 0)) (o1 := lv (.enc 1)) (c := 0)
      hlen hctr henc
  have hlenM : (slotValue (ρ (.m 0)) (ρ (.m 1))).length = 18 := length_slotValue _ _
  refine ⟨?_, sl_digit_sum hk (fun i h => (heqs i h).2.1) hprod, fun i h => ⟨hk i h, (heqs i h).1⟩⟩
  rw [sp_digits_nibbles l tree leaf (by simp [hP, hlenM, hlen])]
  have ho : outputValue (keccakF1600 (xorRate zeroState (padBlock (P ++ HashSig.address l tree
      Sphincs.OverPermutation.AddressType.encoding leaf ++ slotValue (ρ (.m 0)) (ρ (.m 1)) ++ spCounterBytes ρ)))) =
      (List.range 18).map fun j => UInt8.ofNat (16 * spDigit ρ (2 * j) + spDigit ρ (2 * j + 1)) := by
    rw [← hbytes', hrow, kstep]
    simp only [List.append_assoc]
  rw [ho]
  show (List.range 36).map _ = (List.range 36).map _
  exact List.map_congr_left fun i hi => nibble_pairs hk (List.mem_range.mp hi)

/-! ## The chains -/

theorem mapM_id {α β : Type} (f : α → Id β) : ∀ l : List α, Id.run (l.mapM f) = l.map fun a => Id.run (f a)
  | [] => rfl
  | a :: l => by
    rw [List.mapM_cons, List.map_cons, ← mapM_id f l]
    rfl

/-- A walk reads its prefixes only at the steps it takes. -/
theorem kWalk_congr {f g : ℕ → List UInt8} :
    ∀ (d n : ℕ) (x : List UInt8), (∀ j, d ≤ j → j < d + n → f j = g j) → kWalk f d n x = kWalk g d n x
  | _, 0, _, _ => rfl
  | d, n + 1, x, h => by
    rw [kWalk, kWalk, h d le_rfl (by omega)]
    exact kWalk_congr (d + 1) n _ fun j h1 h2 => h j (by omega) (by omega)

/-- **A chain reaches its end in the grid**: from the value the signature carries at its digit,
chain `i` (its steps' prefixes `P ‖ ADRS(chain i, step j)`) reaches grid value `i`, through its rows
below digit `15`, as the value itself at it. -/
theorem sl_chain_end {P : HashSig.HashInput} (hP : P.length = 18) {l tree leaf i : ℕ}
    (hpre : ∀ j < spSteps, chainPre (ρ .c0) ((slT 0).eval ρ) i j =
      P ++ HashSig.address l tree Sphincs.OverPermutation.AddressType.chain leaf i j)
    (hk : spDigit ρ i < 16)
    (hs : Cmd.SatList rd ρ (wotsChain (lv .c0) (slT 0) (slSlot i (spDigit ρ i)) slSt i
      (spDigit ρ i) spSteps)) :
    Id.run (Sphincs.OverPermutation.chain (m := Id) keccakF1600 P l tree leaf i (spChainValue ρ i) (spDigit ρ i) 15) =
      gridValue (fun k => (slSt k).eval ρ) i := by
  unfold spChainValue
  by_cases h15 : spDigit ρ i = 15
  · rw [ite_eq_left h15, h15]
    rfl
  · rw [ite_eq_right h15]
    have hd : spDigit ρ i < spSteps := by simp only [spSteps]; omega
    have hw := wotsChain_sound hd hs
    have e := sp_chain_kWalk hP l tree leaf i (15 - spDigit ρ i) (spDigit ρ i)
      (slotValue (ρ (.start (2 * i))) (ρ (.start (2 * i + 1)))) (length_slotValue _ _)
    rw [show spDigit ρ i + (15 - spDigit ρ i) = 15 by omega] at e
    rw [e]
    show _ = gridAt slSt ρ i
    rw [hw]
    exact kWalk_congr _ _ _ fun j _ h2 => (hpre j (by simp only [spSteps]; omega)).symm

/-- **The layer's WOTS+C signature reaches the hash of the grid's values**: with the encoding's and
the chains' prefixes, the counter encodes the signed value and each chain reaches its grid value. -/
theorem sl_wots_ends (hr : ImageReader rd) (hb : ByteBits rd (ρ .bb))
    (hs : Cmd.SatList rd ρ spLayerRef.body) {P : HashSig.HashInput} (hP : P.length = 18) {l tree leaf : ℕ}
    (hpreE : thPre (ρ .c0) ((slT spEncType).eval ρ) (word 0 0) =
      P ++ HashSig.address l tree Sphincs.OverPermutation.AddressType.encoding leaf)
    (hpreC : ∀ i < spV, ∀ j < spSteps, chainPre (ρ .c0) ((slT 0).eval ρ) i j =
      P ++ HashSig.address l tree Sphincs.OverPermutation.AddressType.chain leaf i j) :
    Id.run (Sphincs.OverPermutation.wotsPublicKeyFromSignature (m := Id) keccakF1600 P l tree leaf
        (slotValue (ρ (.m 0)) (ρ (.m 1))) (spCounterBytes ρ ++ spChainBytes ρ)) =
      some (Id.run (Sphincs.OverPermutation.tweakableHash (m := Id) keccakF1600 P
        (HashSig.address l tree Sphincs.OverPermutation.AddressType.wotsPublicKey leaf)
        ((List.range spV).flatMap fun i => gridValue (fun k => (slSt k).eval ρ) i))) := by
  obtain ⟨hdig, hsum, harm⟩ := sl_digits_sound hr hb hs hP hpreE
  have hlen : (spCounterBytes ρ).length = 4 := by simp [spCounterBytes]
  have hchunks : Sphincs.OverPermutation.chunks (spChainBytes ρ) Sphincs.OverPermutation.valueBytes = (List.range spV).map (spChainValue ρ) :=
    chunks_flatMap (by decide) (length_spChainValue ρ) _
  have hends : Id.run (((List.range spV).map fun i => (spChainValue ρ i, i)).mapM fun (value, i) =>
      Sphincs.OverPermutation.chain (m := Id) keccakF1600 P l tree leaf i value (((List.range spV).map (spDigit ρ)).getD i 0)
        (Sphincs.chainLength - 1)) = (List.range spV).map fun i => gridValue (fun k => (slSt k).eval ρ) i := by
    rw [mapM_id, List.map_map]
    refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.mp hi
    have hgd : ((List.range spV).map (spDigit ρ)).getD i 0 = spDigit ρ i := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl
    show Id.run (Sphincs.OverPermutation.chain (m := Id) keccakF1600 P l tree leaf i (spChainValue ρ i) _ 15) = _
    rw [hgd]
    exact sl_chain_end hP (hpreC i hi) (harm i hi).1 (harm i hi).2
  have hflat : ((List.range spV).map fun i => gridValue (fun k => (slSt k).eval ρ) i).flatten =
      (List.range spV).flatMap fun i => gridValue (fun k => (slSt k).eval ρ) i := by
    rw [List.flatMap_def]
  rw [← hflat, ← hends, ← zipIdx_map_range, ← hchunks]
  unfold Sphincs.OverPermutation.wotsPublicKeyFromSignature
  rw [List.take_left' hlen, List.drop_left' hlen]
  simp only [Id.run_bind, Id.run_map, hdig, hsum, ne_eq, not_true_eq_false, ↓reduceIte]

/-! ## The layer's cells -/

/-- **A layer's cells**: `c0` is `EP0`, `P`'s first 16 bytes; `ep1`'s low limb holds `P`'s last two
bytes and the layer, its high limb zero; `key` is a word of `K` whose low limb, with an address type
`t` at byte `3`, spells the tree and the leaf. -/
structure SpLayerCells (ρ : LName → E) (P : HashSig.HashInput) (l tree leaf : ℕ) : Prop where
  c0 : cellBytes (ρ .c0) = P.take 16
  ep : K.toBytes ((ρ .ep1).limb 0) = P.drop 16 ++ HashSig.bigEndian 1 l ++ List.replicate 5 0
  epHi : (ρ .ep1).limb 1 = 0
  key : IsInK (ρ .key)
  treeLt : tree < 2 ^ 24
  keyT : ∀ t < 256, K.toBytes ((ρ .key).limb 0 + K.ofBits (t * 2 ^ 24)) =
    HashSig.bigEndian 3 tree ++ HashSig.bigEndian 1 t ++ HashSig.bigEndian 4 leaf

theorem y_mul_ofLimbs (t : K) : word 0 1 * E.ofLimbs t 0 0 = E.ofLimbs 0 t 0 := by
  rw [show word 0 1 = y from rfl, mul_comm, Value.ofLimbs_mul_y, add_zero]

/-- **A T cell**, `ep1 + y (key + T)` with the key in `K`. -/
theorem slT_eval (hk : IsInK (ρ .key)) (T : ℕ) :
    (slT T).eval ρ = ρ .ep1 + E.ofLimbs 0 ((ρ .key).limb 0 + K.ofBits T) 0 := by
  have hk' : ρ .key = E.ofLimbs ((ρ .key).limb 0) 0 0 := by
    rw [← ofK_eq_ofLimbs]; exact eq_ofK_limb hk
  have hX : (if T = 0 then lv .key else .add (lv .key) (kn T) : Tm LName).eval ρ =
      E.ofLimbs ((ρ .key).limb 0 + K.ofBits T) 0 0 := by
    split
    · rename_i h
      subst h
      show ρ .key = _
      rw [show K.ofBits 0 = 0 from rfl, add_zero]
      exact hk'
    · show ρ .key + E.ofLimbs (K.ofBits T) (K.ofBits 0) (K.ofBits 0) = _
      nth_rewrite 1 [hk']
      show E.ofLimbs ((ρ .key).limb 0 + K.ofBits T) (0 + K.ofBits 0) (0 + K.ofBits 0) = _
      rw [show K.ofBits 0 = 0 from rfl, add_zero]
  have e : (slT T).eval ρ = ρ .ep1 + word 0 1 * (if T = 0 then lv .key else .add (lv .key) (kn T) : Tm LName).eval ρ :=
    rfl
  rw [e, hX, y_mul_ofLimbs]

/-- A T cell's top limb is zero when `ep1`'s is. -/
theorem slT_limb2 (hep : (ρ .ep1).limb 2 = 0) (hk : IsInK (ρ .key)) (T : ℕ) : ((slT T).eval ρ).limb 2 = 0 := by
  rw [slT_eval hk, limb_add, hep, Value.ofLimbs_limb2, add_zero]

/-- **A T cell's limbs**: `ep1`'s low limb, then the key's low limb with the type `T`. -/
theorem slT_limbs {P : HashSig.HashInput} {l tree leaf : ℕ} (hc : SpLayerCells ρ P l tree leaf) (T : ℕ) :
    ((slT T).eval ρ).limb 0 = (ρ .ep1).limb 0 ∧
      ((slT T).eval ρ).limb 1 = (ρ .key).limb 0 + K.ofBits T := by
  rw [slT_eval hc.key, limb_add, limb_add]
  simp [hc.epHi]

/-- The encoding row's prefix: `P ‖ ADRS(layer, tree, encoding, leaf)`. -/
theorem sl_preE {P : HashSig.HashInput} {l tree leaf : ℕ} (hc : SpLayerCells ρ P l tree leaf) :
    thPre (ρ .c0) ((slT spEncType).eval ρ) (word 0 0) =
      P ++ HashSig.address l tree Sphincs.OverPermutation.AddressType.encoding leaf := by
  obtain ⟨h0, h1⟩ := slT_limbs hc spEncType
  exact thPre_address hc.treeLt hc.c0 (by rw [h0]; exact hc.ep)
    (by rw [h1]; exact hc.keyT 7 (by norm_num)) (by decide)

/-- The key's first row's prefix: `P ‖ ADRS(layer, tree, WOTS_PK, leaf)`. -/
theorem sl_prePk {P : HashSig.HashInput} {l tree leaf : ℕ} (hc : SpLayerCells ρ P l tree leaf) :
    thPre (ρ .c0) ((slT spPkType).eval ρ) (word 0 0) =
      P ++ HashSig.address l tree Sphincs.OverPermutation.AddressType.wotsPublicKey leaf := by
  obtain ⟨h0, h1⟩ := slT_limbs hc spPkType
  exact thPre_address hc.treeLt hc.c0 (by rw [h0]; exact hc.ep)
    (by rw [h1]; exact hc.keyT 1 (by norm_num)) (by decide)

/-- Chain `i`'s step `j`'s prefix: `P ‖ ADRS(layer, tree, chain, leaf, i, j)`. -/
theorem sl_preC {P : HashSig.HashInput} {l tree leaf : ℕ} (hc : SpLayerCells ρ P l tree leaf) {i j : ℕ}
    (hi : i < 256) (hj : j < 256) :
    chainPre (ρ .c0) ((slT 0).eval ρ) i j = P ++ HashSig.address l tree Sphincs.OverPermutation.AddressType.chain leaf i j := by
  obtain ⟨h0, h1⟩ := slT_limbs hc 0
  have hk := hc.keyT 0 (by norm_num)
  rw [Nat.zero_mul] at hk
  exact thPre_address hc.treeLt hc.c0 (by rw [h0]; exact hc.ep) (by rw [h1]; exact hk)
    (toBytes_chainAddr hi hj)

/-! ## The key -/

/-- The key's rows are `key_blocks`' five blocks, then the last. -/
theorem slKey_eq : slKey = keyBlocks (lv .c0) (slT spPkType) slSt slS (spBlocks - 1) ++ [slKeyLast] := by
  rfl

/-- `key_blocks`' `n` blocks read the grid below `17 (n - 1) / 2 + 7` only. -/
theorem keyBlocks_congr {X : Type} {c0 t : Tm X} {grid grid' state : ℕ → Tm X} {n : ℕ}
    (h : ∀ k < 17 * (n - 1) / 2 + 7, grid k = grid' k) :
    keyBlocks c0 t grid state n = keyBlocks c0 t grid' state n := by
  unfold keyBlocks
  refine List.map_congr_left fun b hb => ?_
  have hb := List.mem_range.mp hb
  unfold keyBlock keyBlockIns
  split
  · rw [List.map_congr_left (g := grid') fun k hk => h k (by have := List.mem_range.mp hk; omega)]
  · rw [List.map_congr_left (g := fun j => Tm.add (grid' (17 * b / 2 - 2 + j)) (state (13 * (b - 1) + j)))
      fun j hj => by have := List.mem_range.mp hj; rw [h _ (by omega)]]

/-- The key's cells past `EP0` and `tpk` as terms (`otsKeyCells`): the grid's, then the padding. -/
def slKeyGrid (k : ℕ) : Tm LName :=
  if k < spStreamCells then slSt k else .const (otsPad.getD (k - spStreamCells) 0)

/-- `y` times a word of `K` has a zero low limb. -/
theorem yW_mul_limb0 {x : E} (hx : IsInK x) : (yW * x).limb 0 = (word 0 0).limb 0 := by
  rw [eq_ofK_limb hx, ofK_eq_ofLimbs, show yW = word 0 1 from rfl, y_mul_ofLimbs]
  rfl

/-- The grid's first cell `y·lane` with `lane` in `K` has a zero low limb. -/
theorem slSt_zero_limb (hlane : IsInK (ρ .lane)) : ((slSt 0).eval ρ).limb 0 = (word 0 0).limb 0 :=
  yW_mul_limb0 hlane

/-- **The key's slot**: `key_blocks`' rows and the last, over the grid whose first cell is `y·lane`
with `lane` in `K`, write the truncated hash of the key row's prefix and the grid's 36 values. -/
theorem sl_key (hs : Cmd.SatList rd ρ slKey) (hlane : IsInK (ρ .lane)) :
    slotValue (ρ (.leaf 0)) (ρ (.leaf 1)) =
      kHash (thPre (ρ .c0) ((slT spPkType).eval ρ) (word 0 0) ++
        (List.range spV).flatMap (gridValue fun k => (slSt k).eval ρ)) := by
  have h6 : spBlocks = 6 := rfl
  have h41 : spStreamCells = 41 := rfl
  have e : keyBlocks (lv .c0) (slT spPkType) slSt slS (spBlocks - 1) =
      keyBlocks (lv .c0) (slT spPkType) slKeyGrid slS (spBlocks - 1) :=
    keyBlocks_congr fun k hk => by rw [slKeyGrid, ite_eq_left (by omega)]
  rw [slKey_eq, e] at hs
  simp only [Cmd.satList_append, Cmd.satList_cons, Cmd.satList_nil, and_true] at hs
  obtain ⟨hblocks, hlast⟩ := hs
  set st : ℕ → E := fun k => (slSt k).eval ρ with hst
  have hG : ∀ k < 17 * (spBlocks - 1) / 2 + 7, (otsKeyCells st).getD k 0 = (slKeyGrid k).eval ρ := by
    intro k hk
    unfold slKeyGrid otsKeyCells
    by_cases hk41 : k < spStreamCells
    · rw [ite_eq_left hk41, List.getD_append _ _ _ _ (by simp; omega), getD_map_range st (by omega)]
    · rw [ite_eq_right hk41, List.getD_append_right _ _ _ _ (by simp; omega)]
      simp only [List.length_map, List.length_range, h41]
      rfl
  have hLin : KeyIns ((lv .c0).eval ρ :: (slT spPkType).eval ρ :: otsKeyCells st)
      (fun c => (slS (13 * (spBlocks - 1 - 1) + c)).eval ρ) (spBlocks - 1) (slKeyLastIns.map (Tm.eval ρ)) := by
    refine ⟨fun c hc => ?_, fun c hc => ?_, fun j => ?_⟩
    · rcases c with ⟨c, hc13⟩
      simp only at hc
      interval_cases c <;> first | rfl | exact add_comm _ _ | exact (zero_add _).symm
    · rcases c with ⟨c, hc13⟩
      simp only at hc
      interval_cases c <;> rfl
    · fin_cases j <;> rfl
  have h := keyRows_sound (rd := rd) (ρ := ρ) (c0 := lv .c0) (t := slT spPkType) (grid := slKeyGrid)
    (state := slS) (G := otsKeyCells st) (n := spBlocks - 1) (by decide) hG hblocks
    (fl := .mk { odd := true, outTwo := true, place := some 0 }) (insL := slKeyLastIns.map (Tm.eval ρ))
    (o0 := ρ (.leaf 0)) (o1 := ρ (.leaf 1)) rfl rfl rfl hlast.2.2 hLin
  have hB : (thPre ((lv .c0).eval ρ) ((slT spPkType).eval ρ) (st 0) ++
      (List.range 36).flatMap (gridValue st)).length / rate + 1 = 6 := by
    rw [List.length_append, length_thPre, length_flatMap_range (length_gridValue st)]
    rfl
  rw [show spBlocks - 1 + 1 = 6 from rfl, keyHash (otsKey_input _ _ st) hB] at h
  have hpre : thPre ((lv .c0).eval ρ) ((slT spPkType).eval ρ) (st 0) =
      thPre (ρ .c0) ((slT spPkType).eval ρ) (word 0 0) := by
    unfold thPre
    rw [slSt_zero_limb hlane]
    rfl
  rw [hpre] at h
  exact h

/-- **`sp_layer` is sound**: when the call's cells are layer `l`'s at `(tree, leaf)` under `P`, the
layer's WOTS+C signature (the counter and the chains' values the call reads) on the signed slot
reaches the leaf's slot the call returns. -/
theorem sl_sound (hr : ImageReader rd) (hb : ByteBits rd (ρ .bb)) (hs : Cmd.SatList rd ρ spLayerRef.body)
    {P : HashSig.HashInput} (hP : P.length = 18) {l tree leaf : ℕ} (hc : SpLayerCells ρ P l tree leaf) :
    Id.run (Sphincs.OverPermutation.wotsPublicKeyFromSignature (m := Id) keccakF1600 P l tree leaf
        (slotValue (ρ (.m 0)) (ρ (.m 1))) (spCounterBytes ρ ++ spChainBytes ρ)) =
      some (slotValue (ρ (.leaf 0)) (ρ (.leaf 1))) := by
  have h36 : spV = 36 := rfl
  have h15 : spSteps = 15 := rfl
  rw [sl_wots_ends hr hb hs hP (sl_preE hc) fun i hi j hj => sl_preC hc (by omega) (by omega)]
  simp only [spLayerRef, Cmd.satList_append, Cmd.satList_cons, Cmd.satList_nil, and_true] at hs
  obtain ⟨⟨⟨⟨-, -, hinK⟩, -⟩, -⟩, hkey⟩ := hs
  rw [sl_key hkey hinK.1, sl_prePk hc]
  rfl

end
end LeanVM.Guest.B1.Sig

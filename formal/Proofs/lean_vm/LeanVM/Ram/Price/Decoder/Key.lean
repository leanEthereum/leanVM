module

public import LeanVM.Ram.Price.Decoder.Lanes
public import LeanVM.Guest.DecodeR.Decode

/-!
# The fast decoder's prices: the entry map's keys

A key's digits are packed in base `keyBase = 2^64 + 1`, the most significant first: a packing of
`s` digits is below `keyBase^s`, at most `s + 4` limbs (`keyBase_pow_le`), and each digit pushed
multiplies it by the base, a price linear in its limbs, so a key's packing is quadratic in its
words.

* **The replay's key** (`entryAddrR`, `Guest/DecodeR/Decode.lean`): a word, three digits, pushed
  `420 + 9s` onto `s` digits (`pushWord.priceModel_le`), the packing below `keyBase^(s + 3n)`
  (`packWordsR_lt`); the compiled key is bounded in `LinkReplay.lean`.
* **The readers' key** (`callAddr`, a call's key as a list): its digits (`keyDigits`, three a
  word), packed (`packF`, `186 + 3s` a digit), below `2^(64(3w+7))` for a key of `w ≤ 84` words
  (`callAddr_lt`); the readers' frame lookup is bounded in `LinkRead.lean`.
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Core LeanVM.Ram LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Located
open LeanVM.CostMachine (Op limbs)

@[expose] public section

/-! ## Packings' sizes -/

theorem keyBase_pos : 1 < keyBase := by unfold keyBase; omega

theorem lt_keyBase {x : ℕ} (h : x < 2 ^ 64) : x < keyBase := by unfold keyBase; omega

/-- A packing of `s ≤ 256` digits has at most `s + 4` limbs. -/
theorem keyBase_pow_le {s : ℕ} (hs : s ≤ 256) : keyBase ^ s ≤ 2 ^ (64 * (s + 4)) :=
  calc keyBase ^ s ≤ (2 ^ 65) ^ s := Nat.pow_le_pow_left (by unfold keyBase; omega) s
    _ = 2 ^ (65 * s) := by rw [← pow_mul]
    _ ≤ 2 ^ (64 * (s + 4)) := Nat.pow_le_pow_right (by omega) (by omega)

/-- A digit pushed onto `s` digits. -/
theorem push_lt {x y s : ℕ} (hx : x < keyBase) (hy : y < keyBase ^ s) :
    y * keyBase + x < keyBase ^ (s + 1) :=
  calc y * keyBase + x < (y + 1) * keyBase := by rw [Nat.succ_mul]; omega
    _ ≤ keyBase ^ s * keyBase := Nat.mul_le_mul_right _ hy
    _ = keyBase ^ (s + 1) := (pow_succ _ _).symm

/-- Shifted by a tag, one limb more. -/
theorem mul256_lt {k e : ℕ} (h : k < 2 ^ (64 * e)) : k * 256 + 255 < 2 ^ (64 * (e + 1)) := by
  rw [show 64 * (e + 1) = 64 * e + 64 by ring, pow_add]
  have h1 : (k + 1) * 256 ≤ 2 ^ (64 * e) * 256 := Nat.mul_le_mul_right _ h
  have h2 : 2 ^ (64 * e) * 256 ≤ 2 ^ (64 * e) * 2 ^ 64 := Nat.mul_le_mul_left _ (by norm_num)
  rw [Nat.succ_mul] at h1
  omega

theorem mul_keyBase_lt {y s : ℕ} (hy : y < keyBase ^ s) : y * keyBase < keyBase ^ (s + 1) :=
  Nat.lt_of_le_of_lt (Nat.le_add_right _ 0) (push_lt (by unfold keyBase; omega) hy)

theorem pow_le_pow_keyBase {s t : ℕ} (h : s ≤ t) : keyBase ^ s ≤ keyBase ^ t :=
  Nat.pow_le_pow_right (by unfold keyBase; omega) h

/-- One digit pushed onto `s`, the values below `2^(64(s+5))`: `36 + 3(s + 5)`. -/
theorem pushDigit_le {acc x s : ℕ} (hx : x < keyBase) (hacc : acc < keyBase ^ s)
    (hs : s + 1 ≤ 256) :
    Price.op .multiply acc keyBase + Price.op .add (acc * keyBase) x ≤ 36 + 3 * (s + 5) := by
  have hP : keyBase ^ (s + 1) ≤ 2 ^ (64 * (s + 5)) := keyBase_pow_le hs
  have h1 := (mul_keyBase_lt hacc).trans_le hP
  have h2 := (push_lt hx hacc).trans_le hP
  have h0 := (hacc.trans_le (pow_le_pow_keyBase (Nat.le_succ s))).trans_le hP
  have hx1 : x < keyBase ^ (s + 1) :=
    hx.trans_le (by simpa using pow_le_pow_keyBase (show 1 ≤ s + 1 by omega))
  have m1 := Glue.op_mul_le_limbs (a := acc) (b := keyBase) (m := s + 5) (by omega) h0
    (by unfold keyBase; omega) h1
  have m2 := Glue.op_add_le_limbs (a := acc * keyBase) (b := x) (m := s + 5) (by omega)
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h2) (hx1.trans_le hP) h2
  clear hP h1 h2 h0 hx1
  simp only [Glue.values] at m1 m2
  omega

/-! ## The replay's key -/

/-- **`pushWord acc w`**: the word's three limbs and their lanes, three digits pushed. -/
def pushWord.priceModel (acc : ℕ) (w : E) : ℕ :=
  3 * Price.field + 3 * (Price.call 1 + laneCode.priceModel) +
    Price.op .multiply acc keyBase + Price.op .add (acc * keyBase) (laneCode (w.limb 0)) +
    Price.op .multiply (acc * keyBase + laneCode (w.limb 0)) keyBase +
    Price.op .add ((acc * keyBase + laneCode (w.limb 0)) * keyBase) (laneCode (w.limb 1)) +
    Price.op .multiply ((acc * keyBase + laneCode (w.limb 0)) * keyBase + laneCode (w.limb 1))
      keyBase +
    Price.op .add (((acc * keyBase + laneCode (w.limb 0)) * keyBase + laneCode (w.limb 1)) *
      keyBase) (laneCode (w.limb 2)) +
    Price.body

theorem laneCode_lt (x : K) : laneCode x < keyBase := lt_keyBase (UInt64.toNat_lt_size _)

/-- **A word pushed onto `s` digits: at most `420 + 9s`**, the packing then `s + 3` digits. -/
theorem pushWord.priceModel_le {acc s : ℕ} (w : E) (hacc : acc < keyBase ^ s)
    (hs : s + 3 ≤ 256) :
    pushWord.priceModel acc w ≤ 420 + 9 * s ∧ pushWord acc w < keyBase ^ (s + 3) := by
  have h0 := push_lt (laneCode_lt (w.limb 0)) hacc
  have h1 := push_lt (laneCode_lt (w.limb 1)) h0
  have p1 := pushDigit_le (laneCode_lt (w.limb 0)) hacc (by omega)
  have p2 := pushDigit_le (laneCode_lt (w.limb 1)) h0 (by omega)
  have p3 := pushDigit_le (laneCode_lt (w.limb 2)) h1 (by omega)
  refine ⟨?_, push_lt (laneCode_lt (w.limb 2)) h1⟩
  unfold pushWord.priceModel
  simp only [laneCode.priceModel, Glue.values] at p1 p2 p3 ⊢
  omega

/-- **`n` words packed onto `s` digits: `s + 3n` digits.** -/
theorem packWordsR_lt (d : Dict) {κ : ℕ} (L : MemoryImage κ) :
    ∀ (n : ℕ) (a : K) (acc s : ℕ), acc < keyBase ^ s → s + 3 * n ≤ 256 →
      (packWordsR d L a n acc).1 < keyBase ^ (s + 3 * n)
  | 0, a, acc, s, h, _ => by simpa [packWordsR] using h
  | n + 1, a, acc, s, h, hs => by
    have hv := (pushWord.priceModel_le (wordR d L a) h (by omega)).2
    rw [packWordsR, show s + 3 * (n + 1) = s + 3 + 3 * n by omega]
    exact packWordsR_lt d L n _ _ (s + 3) hv (by omega)

/-! ## The readers' key -/

/-- **`codeDigits ps`**: per code its three lanes consed. -/
def codeDigits.priceModel : List (ℕ × ℕ × ℕ) → ℕ
  | [] => Glue.listE
  | _ :: ps => codeDigits.priceModel ps + Price.case + Price.fields 2 + 5 * Price.field +
      3 * Price.ctor 2 + Price.call 1 + Price.body

theorem codeDigits.priceModel_eq : ∀ ps, codeDigits.priceModel ps = 312 * ps.length + 54
  | [] => by simp only [codeDigits.priceModel, Glue.values, List.length_nil]
  | _ :: ps => by
    rw [codeDigits.priceModel, codeDigits.priceModel_eq ps, List.length_cons]
    simp only [Glue.values]; omega

theorem length_codeDigits : ∀ ps : List (ℕ × ℕ × ℕ), (codeDigits ps).length = 3 * ps.length
  | [] => rfl
  | _ :: ps => by
    simp only [codeDigits, List.length_cons, length_codeDigits ps]; omega

theorem length_keyDigits (k : CallKey) :
    (keyDigits k).length = 3 * (k.2.1.length + k.2.2.length) + 2 := by
  simp only [keyDigits, List.length_cons, List.length_append, length_codeDigits]; omega

/-- A key the map tells apart has digits below the base. -/
theorem keyDigits_lt {k : CallKey} (hk : KeyOk k) : ∀ x ∈ keyDigits k, x < keyBase := by
  intro x hx
  rw [keyDigits, List.mem_cons, List.mem_append, List.mem_cons] at hx
  have hl := lt_of_mem_codeDigits (M := 2 ^ 64) (ps := k.2.1)
    fun p hp ↦ hk.2 p (List.mem_append_left _ hp)
  have hr := lt_of_mem_codeDigits (M := 2 ^ 64) (ps := k.2.2)
    fun p hp ↦ hk.2 p (List.mem_append_right _ hp)
  unfold keyBase
  rcases hx with rfl | hx | rfl | hx
  · exact hk.1.trans (by omega)
  · exact (hl x hx).trans (by omega)
  · exact Nat.lt_succ_self _
  · exact (hr x hx).trans (by omega)

/-- **`packF keyBase acc xs`**: per digit the `case`, the product by the base and the sum, the
recursive call. -/
def packF.priceModel : ℕ → List ℕ → ℕ
  | _, [] => Glue.listE
  | acc, x :: xs => Price.case + Price.fields 2 + Price.op .multiply acc keyBase +
      Price.op .add (acc * keyBase) x + Price.call 3 + packF.priceModel (acc * keyBase + x) xs +
      Price.body

/-- **`n` digits packed onto `s`: `186 + 3s` a digit, `2` a digit squared**, the packing then
`s + n` digits. -/
theorem packF.priceModel_le : ∀ (xs : List ℕ) (acc s : ℕ), acc < keyBase ^ s →
    (∀ x ∈ xs, x < keyBase) → s + xs.length ≤ 256 →
      packF.priceModel acc xs ≤ (186 + 3 * s) * xs.length + 2 * (xs.length * xs.length) + 54 ∧
        packF keyBase acc xs < keyBase ^ (s + xs.length)
  | [], acc, s, h, _, _ => ⟨by simp only [packF.priceModel, Glue.values]; omega, h⟩
  | x :: xs, acc, s, h, hx, hs => by
    rw [List.length_cons] at hs ⊢
    have hd := pushDigit_le (hx x List.mem_cons_self) h (by omega)
    obtain ⟨ih, ihv⟩ := packF.priceModel_le xs (acc * keyBase + x) (s + 1)
      (push_lt (hx x List.mem_cons_self) h) (fun y hy ↦ hx y (List.mem_cons_of_mem _ hy))
      (by omega)
    refine ⟨?_, by rw [packF]; rwa [show s + (xs.length + 1) = s + 1 + xs.length by omega]⟩
    generalize xs.length = n at *
    have e1 : (186 + 3 * (s + 1)) * n = 189 * n + 3 * (s * n) := by ring
    have e2 : (186 + 3 * s) * (n + 1) = 186 * n + 186 + 3 * (s * n) + 3 * s := by ring
    have e3 : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by ring
    rw [packF.priceModel]
    simp only [Glue.values] at ih hd ⊢
    omega

/-- The key's number of a key of `w ≤ 84` words, its digits `3w + 2`: below `2^(64(3w+7))`. -/
theorem callAddr_lt {k : CallKey} (hk : KeyOk k) (hw : k.2.1.length + k.2.2.length ≤ 84) :
    packF keyBase 1 (keyDigits k) < 2 ^ (64 * (3 * (k.2.1.length + k.2.2.length) + 7)) := by
  have := (packF.priceModel_le (keyDigits k) 1 1 (by rw [pow_one]; exact keyBase_pos)
    (keyDigits_lt hk) (by rw [length_keyDigits]; omega)).2
  rw [length_keyDigits] at this
  exact Nat.lt_of_lt_of_le this ((keyBase_pow_le (by omega)).trans
    (Nat.pow_le_pow_right (by omega) (by omega)))

/-- The entry map's key of a key of `w ≤ 84` words, plus one, has at most `3w + 8` limbs. -/
theorem limbs_callAddr_le {k : CallKey} (hk : KeyOk k) (hw : k.2.1.length + k.2.2.length ≤ 84) :
    limbs (callAddr k + 1) ≤ 3 * (k.2.1.length + k.2.2.length) + 8 := by
  have hl := callAddr_lt hk hw
  generalize k.2.1.length + k.2.2.length = w at *
  apply Price.limbs_le (m := 3 * w + 7 + 1) (by omega)
  rw [callAddr, tagKey_eq (by decide)]
  exact Nat.lt_of_le_of_lt (by unfold tagEntries; omega) (mul256_lt hl)

end

end LeanVM.Guest.DecodeR

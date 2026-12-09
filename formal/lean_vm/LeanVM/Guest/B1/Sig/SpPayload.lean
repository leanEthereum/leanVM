/-
  LeanVM.Guest.B1.Sig.SpPayload

  A payload of 18-byte values laid end to end from byte `2` of its cells (`value_cell`), as the
  number its bytes spell.
-/

module

public import LeanVM.Guest.B1.Sig.SpWotsSem
public import LeanVM.Guest.B1.Sig.SpBytes
import LeanVM.Guest.B1.Sig.SpWotsBridge

/-!
# The payload of values

Value `i` of a payload lies at byte `2 + 18 i` of its cells, so at cell `(2 + 18 i) / 16`, its
window at byte `(2 + 2 i) % 16` (`valueCellE`, the windows `wcell ((1 + i) % 8)`). Its part of the
payload's number is `spPart w i = w i · 2^(16 + 144 i)`.

* `valueCellE_eq`: cell `r` of the payload is the cell of bits `128 r` on of the sum of the parts;
* `cellsNat_payload`: the payload's `m` cells, as a number, are that sum, when it is below
  `2^(128 m)`.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Value

@[expose] public section

/-- Value `i`'s part of a payload's number: `w i` at byte `2 + 18 i`. -/
def spPart (w : ℕ → ℕ) (i : ℕ) : ℕ := w i * 2 ^ (16 + 144 * i)

/-- The cell value `i` starts in. -/
def spCellOf (i : ℕ) : ℕ := (2 + 18 * i) / 16

theorem spPart_lt {w : ℕ → ℕ} {i : ℕ} (hw : w i < 2 ^ 144) :
    spPart w i < 2 ^ (16 + 144 * i + 144) := by
  rw [spPart, pow_add (2 : ℕ) (16 + 144 * i) 144, mul_comm (2 ^ (16 + 144 * i))]
  exact Nat.mul_lt_mul_of_pos_right hw (by positivity)

/-- The sum of the first `n` parts, by `xor`: they hold disjoint bits. -/
theorem sum_spPart_xor (w : ℕ → ℕ) (hw : ∀ i, w i < 2 ^ 144) :
    ∀ n, ∑ i ∈ Finset.range n, spPart w i < 2 ^ (16 + 144 * n) ∧
      ∑ i ∈ Finset.range (n + 1), spPart w i =
        spPart w n ^^^ ∑ i ∈ Finset.range n, spPart w i
  | 0 => ⟨by simp, by simp⟩
  | n + 1 => by
    obtain ⟨h1, -⟩ := sum_spPart_xor w hw n
    have hlt : ∑ i ∈ Finset.range (n + 1), spPart w i < 2 ^ (16 + 144 * (n + 1)) := by
      rw [Finset.sum_range_succ]
      have := spPart_lt (w := w) (i := n) (hw n)
      have h2 : (2 : ℕ) ^ (16 + 144 * n) ≤ 2 ^ (16 + 144 * n + 144) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [show 16 + 144 * (n + 1) = 16 + 144 * n + 144 by ring]
      -- the part is a multiple of `2^(16 + 144 n)` below `2^(16 + 144 n + 144)`
      have hm : spPart w n + 2 ^ (16 + 144 * n) ≤ 2 ^ (16 + 144 * n + 144) := by
        rw [spPart, pow_add (2 : ℕ) (16 + 144 * n) 144,
          show w n * 2 ^ (16 + 144 * n) + 2 ^ (16 + 144 * n) = (w n + 1) * 2 ^ (16 + 144 * n) by ring,
          mul_comm (2 ^ (16 + 144 * n))]
        exact Nat.mul_le_mul_right _ (hw n)
      omega
    refine ⟨hlt, ?_⟩
    rw [Finset.sum_range_succ (n := n + 1), spPart, mul_comm (w (n + 1)), two_pow_mul_xor hlt,
      add_comm]

/-- **`eOfNat128` of a shift of the parts' sum** is the sum of the parts' shifts. -/
theorem eOfNat128_sum_spPart (w : ℕ → ℕ) (hw : ∀ i, w i < 2 ^ 144) (t : ℕ) :
    ∀ n, eOfNat128 ((∑ i ∈ Finset.range n, spPart w i) / 2 ^ t) =
      ∑ i ∈ Finset.range n, eOfNat128 (spPart w i / 2 ^ t)
  | 0 => by
    simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_div]
    rfl
  | n + 1 => by
    rw [(sum_spPart_xor w hw n).2, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib,
      eOfNat128_xor, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      eOfNat128_sum_spPart w hw t n, Finset.sum_range_succ, add_comm]

/-- **A part, cut at cell `r`**: its window's first cell at its own cell, its second at the next,
zero elsewhere. -/
theorem eOfNat128_spPart (w : ℕ → ℕ) (hw : ∀ i, w i < 2 ^ 144) (i r : ℕ) :
    eOfNat128 (spPart w i / 2 ^ (128 * r)) =
      if r = spCellOf i then wcell ((1 + i) % 8) (w i) 0
      else if r = spCellOf i + 1 then wcell ((1 + i) % 8) (w i) 1 else 0 := by
  have hc : 16 + 144 * i = 128 * spCellOf i + 16 * ((1 + i) % 8) := by
    simp only [spCellOf]; omega
  have hpart : spPart w i = w i * 2 ^ (16 * ((1 + i) % 8)) * 2 ^ (128 * spCellOf i) := by
    rw [spPart, hc, pow_add]; ring
  have hk : (1 + i) % 8 ≤ 7 := by omega
  have hwin : w i * 2 ^ (16 * ((1 + i) % 8)) < 2 ^ (128 * 2) := by
    calc w i * 2 ^ (16 * ((1 + i) % 8)) < 2 ^ 144 * 2 ^ (16 * ((1 + i) % 8)) :=
          Nat.mul_lt_mul_of_pos_right (hw i) (by positivity)
      _ = 2 ^ (144 + 16 * ((1 + i) % 8)) := by rw [pow_add]
      _ ≤ 2 ^ (128 * 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  split_ifs with h0 h1
  · rw [h0, hpart, Nat.mul_div_cancel _ (by positivity), wcell]
    simp
  · rw [h1, hpart, show 128 * (spCellOf i + 1) = 128 * spCellOf i + 128 * 1 by ring, pow_add,
      ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by positivity), wcell]
  · by_cases hlt : r < spCellOf i
    · obtain ⟨d, hd⟩ : ∃ d, spCellOf i = r + 1 + d := ⟨spCellOf i - r - 1, by omega⟩
      rw [hpart, hd, show 128 * (r + 1 + d) = 128 * r + 128 * (1 + d) by ring, pow_add,
        show ∀ A C : ℕ, A * (2 ^ (128 * r) * C) / 2 ^ (128 * r) = A * C from fun A C => by
          rw [mul_comm (2 ^ (128 * r)) C, ← mul_assoc, Nat.mul_div_cancel _ (by positivity)],
        ← eOfNat128_mod,
        show ∀ A : ℕ, A * 2 ^ (128 * (1 + d)) = A * 2 ^ (128 * d) * 2 ^ 128 from fun A => by
          rw [show 128 * (1 + d) = 128 * d + 128 by ring, pow_add, mul_assoc],
        Nat.mul_mod_left]
      rfl
    · have hgt : spCellOf i + 2 ≤ r := by omega
      rw [Nat.div_eq_of_lt]
      · rfl
      · rw [hpart]
        calc w i * 2 ^ (16 * ((1 + i) % 8)) * 2 ^ (128 * spCellOf i)
            < 2 ^ (128 * 2) * 2 ^ (128 * spCellOf i) :=
              Nat.mul_lt_mul_of_pos_right hwin (by positivity)
          _ = 2 ^ (128 * (spCellOf i + 2)) := by rw [← pow_add]; ring_nf
          _ ≤ 2 ^ (128 * r) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **Cell `r` of a payload of `n` values** is the cell of bits `128 r` on of the parts' sum. -/
theorem valueCellE_eq (w : ℕ → ℕ) (hw : ∀ i, w i < 2 ^ 144) {n r : ℕ} (hn : 0 < n)
    (hr : 16 * r < 2 + 18 * n) :
    valueCellE (fun i j => wcell ((1 + i) % 8) (w i) j) n r =
      eOfNat128 ((∑ i ∈ Finset.range n, spPart w i) / 2 ^ (128 * r)) := by
  rw [eOfNat128_sum_spPart w hw, Finset.sum_congr rfl fun i _ => eOfNat128_spPart w hw i r]
  -- at most one value starts in the cell, and at most one ends in it
  have zero : ∀ b, spCellOf b ≠ r → spCellOf b + 1 ≠ r →
      (if r = spCellOf b then wcell ((1 + b) % 8) (w b) 0
        else if r = spCellOf b + 1 then wcell ((1 + b) % 8) (w b) 1 else 0) = 0 := by
    intro b h1 h2
    rw [ite_eq_right (Ne.symm h1), ite_eq_right (Ne.symm h2)]
  have head : ∀ b, spCellOf b = r →
      (if r = spCellOf b then wcell ((1 + b) % 8) (w b) 0
        else if r = spCellOf b + 1 then wcell ((1 + b) % 8) (w b) 1 else 0) =
        wcell ((1 + b) % 8) (w b) 0 := fun b h => ite_eq_left h.symm
  have tail : ∀ b, spCellOf b + 1 = r →
      (if r = spCellOf b then wcell ((1 + b) % 8) (w b) 0
        else if r = spCellOf b + 1 then wcell ((1 + b) % 8) (w b) 1 else 0) =
        wcell ((1 + b) % 8) (w b) 1 := fun b h => by
    rw [ite_eq_right (by omega), ite_eq_left h.symm]
  unfold valueCellE
  split_ifs with h0 h1 h2 h3
  · -- `r = 0`: value `0` starts here
    rw [Finset.sum_eq_single 0 (fun b hb hne => zero b (by simp [spCellOf] at hb ⊢; omega)
      (by rw [show r = 0 by omega]; exact Nat.succ_ne_zero _)) (fun h => absurd (Finset.mem_range.mpr (by omega)) h),
      head 0 (by simp [spCellOf]; omega)]
  · -- past the last value: the last one ends here
    rw [Finset.sum_eq_single ((16 * r + 15) / 18 - 1) (fun b hb hne => zero b
        (by simp [spCellOf] at hb ⊢; omega) (by simp [spCellOf] at hb ⊢; omega))
      (fun h => absurd (Finset.mem_range.mpr (by omega)) h),
      tail _ (by simp [spCellOf]; omega)]
  · rw [Finset.sum_eq_single ((16 * r + 15) / 18 - 1) (fun b hb hne => zero b
        (by simp [spCellOf] at hb ⊢; omega) (by simp [spCellOf] at hb ⊢; omega))
      (fun h => absurd (Finset.mem_range.mpr (by omega)) h),
      tail _ (by simp [spCellOf]; omega)]
  · rw [Finset.sum_eq_single ((16 * r + 15) / 18) (fun b hb hne => zero b
        (by simp [spCellOf] at hb ⊢; omega) (by simp [spCellOf] at hb ⊢; omega))
      (fun h => absurd (Finset.mem_range.mpr (by omega)) h),
      head _ (by simp [spCellOf]; omega)]
  · rw [Finset.sum_eq_add ((16 * r + 15) / 18 - 1) ((16 * r + 15) / 18) (by omega)
      (fun b hb hne => zero b (by simp [spCellOf] at hb ⊢; omega) (by simp [spCellOf] at hb ⊢; omega))
      (fun h => absurd (Finset.mem_range.mpr (by omega)) h)
      (fun h => absurd (Finset.mem_range.mpr (by omega)) h),
      tail _ (by simp [spCellOf]; omega), head _ (by simp [spCellOf]; omega)]

/-- **Cells of bits `128 r` on, as a number**: the number below `2^(128 m)` itself. -/
theorem cellsNat_shifts (S : ℕ) : ∀ m, S < 2 ^ (128 * m) →
    cellsNat ((List.range m).map fun r => eOfNat128 (S / 2 ^ (128 * r))) = S
  | 0, h => by simp at h; simp [cellsNat, h]
  | m + 1, h => by
    rw [List.range_succ_eq_map, List.map_cons, cellsNat, List.map_map]
    have e : ((fun r => eOfNat128 (S / 2 ^ (128 * r))) ∘ Nat.succ) =
        fun r => eOfNat128 (S / 2 ^ 128 / 2 ^ (128 * r)) := by
      funext r
      show eOfNat128 (S / 2 ^ (128 * (r + 1))) = eOfNat128 (S / 2 ^ 128 / 2 ^ (128 * r))
      rw [Nat.div_div_eq_div_mul, ← pow_add, show 128 * (r + 1) = 128 + 128 * r by ring]
    rw [e, cellsNat_shifts (S / 2 ^ 128) m (by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      exact lt_of_lt_of_le h (le_of_eq (by ring_nf))), ← eOfNat128_mod, mul_zero, pow_zero,
      Nat.div_one, cellNat_eOfNat128 (Nat.mod_lt _ (by positivity)), Nat.mod_add_div]

private theorem sum_lt (w : ℕ → ℕ) (hw : ∀ i, w i < 2 ^ 144) : ∀ n,
    ∑ i ∈ Finset.range n, w i * 2 ^ (144 * i) < 2 ^ (144 * n)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, show 144 * (n + 1) = 144 * n + 144 by ring, pow_add]
    have h1 := sum_lt w hw n
    have h2 : w n * 2 ^ (144 * n) + 2 ^ (144 * n) ≤ 2 ^ (144 * n) * 2 ^ 144 := by
      rw [show w n * 2 ^ (144 * n) + 2 ^ (144 * n) = (w n + 1) * 2 ^ (144 * n) by ring,
        mul_comm (2 ^ (144 * n))]
      exact Nat.mul_le_mul_right _ (hw n)
    omega

/-- **The bytes of `n` values end to end** are those of their number, value `i` at `2^(144 i)`. -/
theorem flatMap_leBytes (w : ℕ → ℕ) (hw : ∀ i, w i < 2 ^ 144) : ∀ n,
    ((List.range n).map w).flatMap (fun v => leBytes v 18) =
      leBytes (∑ i ∈ Finset.range n, w i * 2 ^ (144 * i)) (18 * n)
  | 0 => by simp [leBytes]
  | n + 1 => by
    have hs : ∑ i ∈ Finset.range n, w i * 2 ^ (144 * i) < 256 ^ (18 * n) := by
      rw [show (256 : ℕ) ^ (18 * n) = 2 ^ (144 * n) by rw [pow_mul, pow_mul]; norm_num]
      exact sum_lt w hw n
    rw [List.range_succ, List.map_append, List.flatMap_append, flatMap_leBytes w hw n,
      List.map_singleton, List.flatMap_singleton, Finset.sum_range_succ,
      show 18 * (n + 1) = 18 * n + 18 by ring,
      show w n * 2 ^ (144 * n) = 256 ^ (18 * n) * w n by
        rw [show (256 : ℕ) ^ (18 * n) = 2 ^ (144 * n) by rw [pow_mul, pow_mul]; norm_num, mul_comm],
      leBytes_add_mul _ _ _ _ hs]

/-- `digestsPayload` of `n` values below `2^144` is the bytes of their number. -/
theorem digestsPayload_eq {n : ℕ} (w : ℕ → ℕ) (hw : ∀ i, w i < 2 ^ 144) :
    Sphincs.digestsPayload (fun i : Fin n => (BitVec.ofNat 144 (w i) : Sphincs.Digest)) =
      leBytes (∑ i ∈ Finset.range n, w i * 2 ^ (144 * i)) (18 * n) := by
  unfold Sphincs.digestsPayload
  have e : (List.ofFn fun i : Fin n => (BitVec.ofNat 144 (w i) : Sphincs.Digest)) =
      (List.range n).map fun i => (BitVec.ofNat 144 (w i) : Sphincs.Digest) :=
    List.ext_getElem (by simp) fun j _ _ => by simp
  rw [← flatMap_leBytes w hw n, List.flatMap_map]
  refine (congrArg (List.flatMap (HashSig.littleEndianBytes 18)) e).trans ?_
  rw [List.flatMap_map]
  refine List.flatMap_congr fun i _ => ?_
  rw [bytesLE_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hw i)]

end
end LeanVM.Guest.B1.Sig

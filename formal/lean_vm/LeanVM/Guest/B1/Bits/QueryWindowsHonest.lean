/-
  LeanVM.Guest.B1.Bits.QueryWindowsHonest

  The honest values of `decode_query_windows`: its windows, positions and rest windows as the
  word's bits, and the reconstruction they make.
-/

module

public import LeanVM.Guest.B1.Bits.QueryWindows
public import LeanVM.Guest.Word

/-!
# `decode_query_windows`' honest values (`guests/lean_ethereum.py`)

On a word `w`, the honest run hints each window as `g^n`, `n` the window's bits of the word
(`WindowsExp`, Interp's `execHint`: `n = Σ_{j<width} 2^j·bit(start + j)`, the word's integer
shifted and cut). So:

* position `j` is `qwPosOf d w j` (its `d` bits from `j·d`), its window `i`
  `qwVal d cd (qwPosOf d w j) i` (`qwVal_path`, `qwVal_cap`: six path bits, then the cap leaf's
  index), and the `wins` run holds `qwRunW`, the positions' windows in order (`qwRunList`, `128 / d · qwN` words);
* rest window `r` is `qwRestOf d w r`, the bits `qwRestWin d r` of the word;
* the digits on tiles of an integer sum back to it (`tS_digits`): a position's windows to the
  position (`qw_pos_tS`), the positions and rest windows to the word (`qw_recon`).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Digits on tiles -/

/-- **An integer's digits on the tiles `s` sum back to it**, modulo the tiles' end. -/
theorem tS_digits {s v : ℕ → ℕ} {X m : ℕ} (h0 : s 0 = 0) (hs : ∀ t < m, s t ≤ s (t + 1))
    (hv : ∀ t < m, v t = (X >>> s t) % 2 ^ (s (t + 1) - s t)) :
    ∀ n ≤ m, tS s v n = X % 2 ^ s n
  | 0, _ => by simp [tS, h0, Nat.mod_one]
  | n + 1, hn => by
    rw [tS_succ, tS_digits h0 hs hv n (by omega), hv n (by omega), Nat.shiftRight_eq_div_pow]
    have : 2 ^ s (n + 1) = 2 ^ s n * 2 ^ (s (n + 1) - s n) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (hs n (by omega))]
    rw [this, Nat.mod_mul]

theorem qw_eToNat_lt (x : E) : eToNat x < 2 ^ 128 := by
  have h := eToNat_eOfNat128 (eToNat x)
  rw [eOfNat128_eToNat] at h
  rw [h]; exact Nat.mod_lt _ (by positivity)

/-! ## A position's windows -/

theorem qwVal_lt (d cd q i : ℕ) : qwVal d cd q i < 2 ^ (qwWin d cd i).2 :=
  Nat.mod_lt _ (by positivity)

/-- A path window is six bits of the position. -/
theorem qwVal_path {d cd i : ℕ} (hi : i < qwNp d cd) (q : ℕ) :
    qwVal d cd q i = q / 64 ^ i % 64 := by
  have h : qwWin d cd i = (6 * i, 6) := by rw [qwWin, ite_neg' (by omega)]
  rw [qwVal, h]
  show q >>> (6 * i) % 2 ^ 6 = q / 64 ^ i % 64
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul]
  rfl

/-- The last window is the cap leaf's index, the position's bits above its path. -/
theorem qwVal_cap {d cd q : ℕ} (hcd : cd ≤ d) (hq : q < 2 ^ d) :
    qwVal d cd q (qwNp d cd) = q / 2 ^ (d - cd) := by
  have h : qwWin d cd (qwNp d cd) = (d - cd, cd) := by rw [qwWin, ite_pos' rfl]
  rw [qwVal, h]
  show q >>> (d - cd) % 2 ^ cd = q / 2 ^ (d - cd)
  rw [Nat.shiftRight_eq_div_pow]
  refine Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (by positivity)).mpr ?_)
  rwa [← Nat.pow_add, Nat.add_sub_cancel' hcd]

theorem qwVal_tile {d cd : ℕ} (hs : QwShape d cd) {i : ℕ} (hi : i < qwN d cd) (q : ℕ) :
    qwVal d cd q i = (q >>> qwOff d cd i) % 2 ^ (qwOff d cd (i + 1) - qwOff d cd i) := by
  obtain ⟨-, -, he, -⟩ := hs.2.2.2.2.2.1 i hi
  rw [qwVal, ← he, qwOff_lt hi, Nat.add_sub_cancel_left]

/-- **A position's windows sum back to it.** -/
theorem qw_pos_tS {d cd : ℕ} (hs : QwShape d cd) {q : ℕ} (hq : q < 2 ^ d) :
    tS (qwOff d cd) (qwVal d cd q) (qwN d cd) = q := by
  rw [tS_digits hs.2.2.2.1 (fun t ht ↦ by obtain ⟨-, -, he, -⟩ := hs.2.2.2.2.2.1 t ht; omega)
    (fun t ht ↦ qwVal_tile hs ht q) _ le_rfl, qwOff_top, Nat.mod_eq_of_lt hq]

theorem qwPosOf_lt (d : ℕ) (w : E) (j : ℕ) : qwPosOf d w j < 2 ^ d := Nat.mod_lt _ (by positivity)

/-! ## The honest run -/

/-- Rest window `r`'s value of the word. -/
def qwRestOf (d : ℕ) (w : E) (r : ℕ) : ℕ := (eToNat w >>> (qwRestWin d r).1) % 2 ^ (qwRestWin d r).2

theorem qwRestOf_lt (d : ℕ) (w : E) (r : ℕ) : qwRestOf d w r < 2 ^ (qwRestWin d r).2 :=
  Nat.mod_lt _ (by positivity)

/-- Word `x` of the `wins` run: window `x % qwN` of position `x / qwN`. -/
def qwRunW (d cd : ℕ) (w : E) (x : ℕ) : E :=
  gen ^ qwVal d cd (qwPosOf d w (x / qwN d cd)) (x % qwN d cd)

/-- The `wins` run of the honest run: the positions' windows, `128 / d · qwN` words. -/
def qwRunList (d cd : ℕ) (w : E) : List E := (List.range (128 / d * qwN d cd)).map (qwRunW d cd w)

theorem qwRunW_at {d cd : ℕ} (w : E) {j i : ℕ} (hi : i < qwN d cd) :
    qwRunW d cd w (j * qwN d cd + i) = gen ^ qwVal d cd (qwPosOf d w j) i := by
  have hN : 0 < qwN d cd := by omega
  have e1 : (j * qwN d cd + i) / qwN d cd = j := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hi, Nat.zero_add]
  have e2 : (j * qwN d cd + i) % qwN d cd = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  rw [qwRunW, e1, e2]

/-! ## The word from its digits -/

/-- Digit `t` of the reconstruction: a position, then a rest window. -/
def qwDigit (d : ℕ) (w : E) (t : ℕ) : ℕ :=
  if t < 128 / d then qwPosOf d w t else qwRestOf d w (t - 128 / d)

/-- **The positions and the rest windows sum back to the word.** -/
theorem qw_recon {d cd : ℕ} (hs : QwShape d cd) (w : E) :
    tS (qwTop d) (qwDigit d w) (128 / d + qwRestN d) = eToNat w := by
  have hd14 := hs.1
  have hper : 128 / d * d ≤ 128 := Nat.div_mul_le_self 128 d
  set N := 128 / d
  have htop : ∀ t ≤ N, qwTop d t = t * d := fun t ht ↦ by
    unfold qwTop
    split_ifs with h
    · rfl
    · rw [show t = N by omega, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
      exact Nat.min_eq_right hper
  have hrw := hs.2.2.2.2.2.2.1
  have hmono : ∀ t < N + qwRestN d, qwTop d t ≤ qwTop d (t + 1) := fun t ht ↦ by
    by_cases h : t < N
    · rw [htop t h.le, htop (t + 1) h]; exact Nat.mul_le_mul_right _ (by omega)
    · obtain ⟨e1, e2, -⟩ := hrw (t - N) (by omega)
      rw [show N + (t - N) = t by omega] at e1 e2
      omega
  have h0 : qwTop d 0 = 0 := by rw [htop 0 (Nat.zero_le _), Nat.zero_mul]
  rw [tS_digits h0 hmono (fun t ht ↦ ?_) _ le_rfl, hs.2.2.2.2.2.2.2, Nat.mod_eq_of_lt (qw_eToNat_lt w)]
  by_cases h : t < N
  · rw [htop t h.le, htop (t + 1) h, show (t + 1) * d - t * d = d by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]]
    simp only [qwDigit, N, h, ↓reduceIte, qwPosOf]
  · obtain ⟨e1, e2, -⟩ := hrw (t - N) (by omega)
    rw [show N + (t - N) = t by omega] at e1 e2
    rw [← e1, ← e2, Nat.add_sub_cancel_left]
    simp only [qwDigit, N, h, ↓reduceIte, qwRestOf]

/-! ## The hints as the interpreter computes them -/

end
end LeanVM.Guest.B1

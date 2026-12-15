/-
  LeanVM.Guest.B1.Sig.XmssHonestEnc

  The codeword's encoding cells at the honest words: the number after each group, and the two cells
  that hold the digest.
-/

module

public import LeanVM.Guest.B1.Sig.XmssHonestWords
public import LeanVM.Guest.B1.Sig.Addr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.List.GetD

/-!
# The encoding, honestly

Group `g` of the guest's dispatch adds the digest's byte `g` at its place to the cell the groups
before it began (`encTerm`). The number after group `g` is `encN D g`, the little-endian number
of the digest's bytes from the cell's first up to byte `g` (`encBytes`); the cells after groups `15`
and `19` hold the digest.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value
  LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash

@[expose] public section

theorem leNat_append_single (l : List UInt8) (b : UInt8) :
    leNat (l ++ [b]) = leNat l + 256 ^ l.length * b.toNat := by
  induction l with
  | nil => simp [leNat]
  | cons a l ih =>
    simp only [leNat, List.foldr_cons, List.cons_append, List.length_cons] at ih ⊢
    rw [ih, pow_succ]
    ring

theorem leNat_lt (l : List UInt8) : leNat l < 256 ^ l.length := by
  induction l with
  | nil => simp [leNat]
  | cons a l ih =>
    simp only [leNat, List.foldr_cons, List.length_cons] at ih ⊢
    have := a.toNat_lt
    rw [pow_succ]
    generalize 256 ^ l.length = P at *
    omega

theorem leBytes_succ (n k : ℕ) : leBytes n (k + 1) = UInt8.ofNat n :: leBytes (n / 256) k := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  cases i with
  | zero => simp [getElem_leBytes]
  | succ i => simp [getElem_leBytes, Nat.div_div_eq_div_mul, pow_succ']

theorem leBytes_leNat (l : List UInt8) : leBytes (leNat l) l.length = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [leNat, List.foldr_cons, List.length_cons] at ih ⊢
    rw [leBytes_succ, Nat.add_mul_div_left _ _ (by norm_num), show a.toNat / 256 = 0 by
      have := a.toNat_lt; omega, zero_add, ih]
    simp

theorem length_encBytes {D : List UInt8} {g : ℕ} (hg : g < D.length) :
    (encBytes D g).length = g % 16 + 1 := by
  simp only [encBytes, List.length_drop, List.length_take]
  omega

theorem encBytes_start {D : List UInt8} {g : ℕ} (hg : g < D.length) (h : g % 16 = 0) :
    encBytes D g = [D.getD g 0] := by
  apply List.ext_getElem
  · rw [length_encBytes hg]; simp [h]
  · intro i h1 h2
    have hi : i = 0 := by simp at h2; omega
    subst hi
    simp only [encBytes, List.getElem_drop, List.getElem_take, List.getElem_singleton]
    rw [List.getD_eq_getElem _ _ hg]
    congr 1
    omega

theorem encBytes_succ {D : List UInt8} {g : ℕ} (hg : g + 1 < D.length) (h : (g + 1) % 16 ≠ 0) :
    encBytes D (g + 1) = encBytes D g ++ [D.getD (g + 1) 0] := by
  have e : 16 * ((g + 1) / 16) = 16 * (g / 16) := by omega
  unfold encBytes
  rw [e, List.take_add_one (l := D) (i := g + 1), List.getElem?_eq_getElem hg,
    List.drop_append_of_le_length (by simp; omega)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg]

theorem encN_start {D : List UInt8} {g : ℕ} (hg : g < D.length) (h : g % 16 = 0) :
    encN D g = (D.getD g 0).toNat := by
  simp [encN, encBytes_start hg h, leNat]

theorem encN_step {D : List UInt8} {g : ℕ} (hg : g + 1 < D.length) (h : (g + 1) % 16 ≠ 0) :
    encN D (g + 1) = encN D g + (D.getD (g + 1) 0).toNat * 2 ^ (8 * ((g + 1) % 16)) := by
  have hl := length_encBytes (D := D) (g := g) (by omega)
  have e : g % 16 + 1 = (g + 1) % 16 := by omega
  rw [encN, encBytes_succ hg h, leNat_append_single, hl, e, show 256 = 2 ^ 8 from rfl, ← pow_mul]
  simp only [encN]
  ring

theorem encN_lt {D : List UInt8} {g : ℕ} (hg : g < D.length) : encN D g < 256 ^ (g % 16 + 1) := by
  have := leNat_lt (encBytes D g)
  rwa [length_encBytes hg] at this

/-- **The digest's cells**: the encodings after groups `15` and `19` hold the digest at byte `0`. -/
theorem placedBytes_enc {D : List UInt8} (hD : D.length = 20) :
    placedBytes 0 [wordN (encN D 15), wordN (encN D 19)] = D := by
  have h15 : encBytes D 15 = D.take 16 := by simp [encBytes]
  have h19 : encBytes D 19 = D.drop 16 := by
    simp only [encBytes]
    rw [List.take_of_length_le (by omega)]
  have l15 : (encBytes D 15).length = 16 := by rw [h15]; simp [hD]
  have l19 : (encBytes D 19).length = 4 := by rw [h19]; simp [hD]
  have b15 : encN D 15 < 2 ^ 128 := by
    have := leNat_lt (encBytes D 15)
    rw [l15] at this
    norm_num at this
    exact this
  have b19 : encN D 19 < 256 ^ 4 := by
    have := leNat_lt (encBytes D 19)
    rwa [l19] at this
  have c15 : leBytes (encN D 15) 16 = D.take 16 := by
    have := leBytes_leNat (encBytes D 15)
    rwa [l15, h15] at this
  have c19 : leBytes (encN D 19) 16 = D.drop 16 ++ List.replicate 12 0 := by
    have e4 : leBytes (encN D 19) 4 = D.drop 16 := by
      have := leBytes_leNat (encBytes D 19)
      rw [l19] at this
      rw [encN, this, h19]
    have hz : encN D 19 / 256 ^ 4 = 0 := Nat.div_eq_of_lt b19
    have := leBytes_append (encN D 19) 4 12
    rw [e4, hz, leBytes_zero] at this
    exact this.symm
  have b19' : encN D 19 < 2 ^ 128 := by
    have : (256 : ℕ) ^ 4 < 2 ^ 128 := by norm_num
    omega
  rw [placedBytes_cellBytes]
  simp only [cellsBytes_cons, cellsBytes_nil, List.append_nil, cellBytes_wordN b15, cellBytes_wordN b19',
    c15, c19]
  simp only [Fin.val_zero, Nat.mul_zero, List.drop_zero, keccakValueBytes]
  rw [← List.append_assoc (D.take 16), List.take_append_drop]
  exact List.take_left' hD

end
end LeanVM.Guest.B1.Sig

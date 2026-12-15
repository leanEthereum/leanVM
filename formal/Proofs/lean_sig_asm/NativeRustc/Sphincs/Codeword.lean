module

public import NativeRustc.Sphincs.Address

/-!
# `digits` and `codeword` are the statement's

A byte of the statement's big-endian number `ofBigEndian` of a byte string is the byte
(`ofBigEndian_div_mod`); the statement's `v` digits of a 32-byte hash (`base2b`) are `digits`'
nibbles (`digits_eq_hash`), so the codeword test is the statement's (`codeword_eq`).
-/

@[expose] public section

namespace NativeRustc.Sphincs

open NativeRustc.Keccak Native.Keccak

/-! ## The big-endian number of bytes -/

private theorem foldl_shift (b : List UInt8) : ∀ v : Nat,
    b.foldl (fun a x ↦ 256 * a + x.toNat) v =
      v * 256 ^ b.length + b.foldl (fun a x ↦ 256 * a + x.toNat) 0 := by
  induction b with
  | nil => simp
  | cons x b ih =>
    intro v
    rw [List.foldl_cons, List.foldl_cons, ih, ih (0 * 256 + x.toNat), List.length_cons, pow_succ]
    ring

theorem ofBigEndian_append (a b : List UInt8) :
    _root_.HashSig.ofBigEndian (a ++ b) =
      _root_.HashSig.ofBigEndian a * 256 ^ b.length + _root_.HashSig.ofBigEndian b := by
  simp only [_root_.HashSig.ofBigEndian, List.foldl_append]
  exact foldl_shift b _

theorem ofBigEndian_cons (x : UInt8) (b : List UInt8) :
    _root_.HashSig.ofBigEndian (x :: b) = x.toNat * 256 ^ b.length + _root_.HashSig.ofBigEndian b := by
  have := ofBigEndian_append [x] b
  simpa [_root_.HashSig.ofBigEndian] using this

theorem ofBigEndian_lt (b : List UInt8) : _root_.HashSig.ofBigEndian b < 256 ^ b.length := by
  induction b with
  | nil => simp [_root_.HashSig.ofBigEndian]
  | cons x b ih =>
    rw [ofBigEndian_cons, List.length_cons, pow_succ]
    have := x.toNat_lt
    have h256 : x.toNat ≤ 255 := by omega
    nlinarith [(by positivity : 0 < 256 ^ b.length)]

/-- **Byte `q` of `ofBigEndian e`**: the number divided by `256 ^ (L - 1 - q)`, modulo 256. -/
theorem ofBigEndian_div_mod (e : List UInt8) {L q : Nat} (hL : e.length = L) (hq : q < e.length) :
    _root_.HashSig.ofBigEndian e / 256 ^ (L - 1 - q) % 256 = e[q].toNat := by
  subst hL
  have hdrop : e.drop q = e[q] :: e.drop (q + 1) := List.drop_eq_getElem_cons hq
  have hlen : (e.drop (q + 1)).length = e.length - 1 - q := by simp; omega
  have hN : _root_.HashSig.ofBigEndian e =
      (_root_.HashSig.ofBigEndian (e.take q) * 256 + e[q].toNat) * 256 ^ (e.length - 1 - q) +
        _root_.HashSig.ofBigEndian (e.drop (q + 1)) := by
    conv_lhs => rw [← List.take_append_drop q e, hdrop]
    rw [ofBigEndian_append, ofBigEndian_cons, hlen, List.length_cons, hlen, pow_succ]
    ring
  have hB := ofBigEndian_lt (e.drop (q + 1))
  rw [hlen] at hB
  have hP : 0 < 256 ^ (e.length - 1 - q) := by positivity
  rw [hN, Nat.mul_comm _ (256 ^ _), Nat.mul_add_div hP, Nat.div_eq_of_lt hB, Nat.add_zero]
  have := e[q].toNat_lt
  omega

/-! ## The digits -/

/-- A nibble of a byte: `(b >> s) & 15` for `s = 4 - 4 r`. -/
theorem nibble_toNat (b : UInt8) (r : Nat) (hr : r < 2) :
    ((b >>> (4 - 4 * r).toUInt8) &&& 15).toNat = b.toNat / 2 ^ (4 - 4 * r) % 16 := by
  have h15 : ∀ n : Nat, n &&& 15 = n % 16 := fun n ↦ Nat.and_two_pow_sub_one_eq_mod n 4
  interval_cases r <;>
    simp [UInt8.toNat_and, UInt8.toNat_shiftRight, Nat.toUInt8, UInt8.toNat_ofNat, h15, Nat.shiftRight_eq_div_pow]

/-- **The statement's digit `i`** of a 32-byte hash, as a nibble of byte `i / 2`. -/
theorem digit_eq (h : List UInt8) (hh : h.length = 32) {i : Nat} (hi : i < 40) :
    _root_.Sphincs.toNat h / 2 ^ (256 - 4 * (i + 1)) % 16 =
      ((digits h)[i]'(by simp [digits]; omega)).toNat := by
  have hb := ofBigEndian_div_mod h hh (q := i / 2) (by omega)
  rw [show 32 - 1 - i / 2 = 31 - i / 2 by omega] at hb
  have hs : 256 - 4 * (i + 1) = 8 * (31 - i / 2) + (4 - 4 * (i % 2)) := by omega
  simp only [digits, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show i / 2 < h.length by omega), Option.getD_some]
  rw [nibble_toNat _ _ (Nat.mod_lt _ (by omega)), ← hb, hs, pow_add, pow_mul,
    ← Nat.div_div_eq_div_mul]
  have h256 : (2 : Nat) ^ 8 = 256 := rfl
  rw [h256]
  generalize _root_.HashSig.ofBigEndian h / 256 ^ (31 - i / 2) = X
  rcases Nat.mod_two_eq_zero_or_one i with h2 | h2
  · rw [h2]; simp; omega
  · rw [h2]; simp

/-- **The statement's digits** of a 32-byte hash, its first 36 digits of 4 bits, are `digits`'
nibbles. -/
theorem digits_eq_hash (h : List UInt8) (hh : h.length = 32) :
    (List.range 40).map (fun i ↦ _root_.Sphincs.toNat h / 2 ^ (256 - 4 * (i + 1)) % 16) =
      (digits h).map UInt8.toNat := by
  apply List.ext_getElem (by simp [digits])
  intro i h1 h2
  have hi : i < 40 := by simpa using h1
  simp only [List.getElem_map, List.getElem_range]
  exact digit_eq h hh hi

/-- **`codeword` is the statement's test** that the digits sum to `T`. -/
theorem codeword_eq (h : List UInt8) (hh : h.length = 32) :
    codeword h = if ((List.range 40).map fun i ↦
        _root_.Sphincs.toNat h / 2 ^ (256 - 4 * (i + 1)) % 16).sum = _root_.Sphincs.targetSum
      then some (digits h) else none := by
  rw [digits_eq_hash h hh, codeword]
  rfl

end NativeRustc.Sphincs

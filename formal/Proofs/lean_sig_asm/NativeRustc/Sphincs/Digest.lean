module

public import NativeRustc.Sphincs.Codeword

/-!
# `h_msg` and `digest_fields` are the statement's message digest

`h_msg` hashes the statement's 132 bytes (`hMsg_eq`); `digest_fields` reads the statement's index
and FORS leaves from the digest (`messageDigest_eq`).
-/

@[expose] public section

namespace NativeRustc.Sphincs

open NativeRustc.Keccak Native.Keccak

/-- `h_msg`'s input is the statement's. -/
theorem hMsg_eq (R P root msg : List UInt8) :
    hMsg R P root msg =
      hashBytes (_root_.Sphincs.messageDigestInput R P root msg) := by
  simp only [hMsg, digestInput, frame, context, _root_.Sphincs.messageDigestInput,
    _root_.Sphincs.messageFrame, _root_.Sphincs.contextString]
  rfl

theorem length_hMsg (R P root msg : List UInt8) : (hMsg R P root msg).length = 32 :=
  length_hashBytes _

/-! ## Machine words -/

/-- `e & ((1 << h) - 1)` is `e mod 2^h`. -/
theorem toNat_and_mask (e : UInt64) {h : Nat} (hh : h < 64) :
    (e &&& ((1 <<< h.toUInt64) - 1)).toNat = e.toNat % 2 ^ h := by
  have hp : 2 ^ h < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hh
  have h1 : ((1 : UInt64) <<< h.toUInt64).toNat = 2 ^ h := by
    rw [UInt64.toNat_shiftLeft, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : h < 2 ^ 64), Nat.mod_eq_of_lt hh]
    simp only [UInt64.reduceToNat, Nat.one_mul]
    exact Nat.mod_eq_of_lt hp
  have hle : (1 : UInt64) ≤ 1 <<< h.toUInt64 := by
    rw [UInt64.le_iff_toNat_le, h1]
    exact Nat.one_le_two_pow
  rw [UInt64.toNat_and, UInt64.toNat_sub_of_le _ _ hle, h1, show (1 : UInt64).toNat = 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

/-- `v << 8 | b` in a `u64` that does not overflow. -/
theorem shift_or_byte (v : UInt64) (b : UInt8) (hv : v.toNat < 2 ^ 56) :
    (v <<< 8 ||| b.toUInt64).toNat = 256 * v.toNat + b.toNat := by
  have hb : b.toNat < 2 ^ 8 := b.toNat_lt
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64]
  simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.or_comm, lor_eq_add hb (Dvd.intro_left _ rfl)]
  omega

/-- Bytes folded into a `u64`, most significant first, are their big-endian number. -/
theorem foldl_shift_or (bytes : List UInt8) : ∀ v : UInt64, (v.toNat + 1) * 256 ^ bytes.length ≤ 2 ^ 64 →
    (bytes.foldl (fun (v : UInt64) b ↦ v <<< 8 ||| b.toUInt64) v).toNat =
      v.toNat * 256 ^ bytes.length + _root_.HashSig.ofBigEndian bytes := by
  induction bytes with
  | nil => intro v _; simp [_root_.HashSig.ofBigEndian]
  | cons x b ih =>
    intro v hv
    rw [List.length_cons, pow_succ] at hv
    have hx := x.toNat_lt
    have hv56 : v.toNat < 2 ^ 56 := by
      have : 0 < 256 ^ b.length := by positivity
      nlinarith
    rw [List.foldl_cons, ih, shift_or_byte v x hv56, toNat_cons, List.length_cons, pow_succ]
    · ring
    · rw [shift_or_byte v x hv56]
      nlinarith

/-- `digest_fields`' `int`: the number of at most seven bytes, cut to `bits` bits. -/
theorem digestInt_toNat (bytes : List UInt8) (hl : bytes.length ≤ 7) {bits : Nat} (hb : bits < 64) :
    (digestInt bytes bits).toNat = _root_.HashSig.ofBigEndian bytes % 2 ^ bits := by
  rw [digestInt, toNat_and_mask _ hb, foldl_shift_or bytes 0 (by
    have : 256 ^ bytes.length ≤ 256 ^ 7 := Nat.pow_le_pow_right (by omega) hl
    simp only [UInt64.toNat_zero]
    omega)]
  simp

/-! ## The index -/

theorem toNat_three (a b c : UInt8) :
    _root_.HashSig.ofBigEndian [a, b, c] = (a.toNat * 256 + b.toNat) * 256 + c.toNat := by
  simp only [_root_.HashSig.ofBigEndian, List.foldl_cons, List.foldl_nil]
  ring

/-- **`digest_fields`' index** is the statement's. -/
theorem digestFields_index (d : List UInt8) (hd : d.length = 32) :
    (digestFields d).1.toNat =
      _root_.HashSig.ofBigEndian ((d.drop 20).take 3) % 2 ^ 23 * 2 ^ 5 + (d.getD 23 0).toNat % 2 ^ 5 := by
  have h3 : slice d 20 3 = (d.drop 20).take 3 := rfl
  have hs1 : slice d 23 1 = [d[23]'(by omega)] := by
    apply List.ext_getElem (by simp [slice]; omega)
    intro i h1 h2
    have : i = 0 := by simpa using h2
    subst this
    simp [slice]
  have hl3 : ((d.drop 20).take 3).length = 3 := by simp; omega
  have htree := digestInt_toNat (slice d 20 3) (by simp [slice]) (bits := 23) (by omega)
  have hleaf := digestInt_toNat (slice d 23 1) (by simp [slice]) (bits := 5) (by omega)
  have hb : (d.getD 23 0) = d[23]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  rw [digestFields]
  simp only
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, htree, hleaf, hb, h3]
  simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftLeft_eq]
  have hl : _root_.HashSig.ofBigEndian (slice d 23 1) = d[23].toNat := by
    rw [hs1]
    simp [_root_.HashSig.ofBigEndian]
  rw [hl, Nat.mod_eq_of_lt (by
      have := Nat.mod_lt (_root_.HashSig.ofBigEndian ((d.drop 20).take 3)) (show 0 < 2 ^ 23 by positivity)
      omega), Nat.or_comm,
    lor_eq_add (n := 5) (Nat.mod_lt _ (by positivity)) (Dvd.intro_left _ rfl)]
  omega

/-! ## The FORS leaves -/

/-- `v << 1 | b` for a bit `b`. -/
theorem shift_or_bit (v : Nat) {b : Nat} (hb : b < 2) : v <<< 1 ||| b = 2 * v + b := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt (by simpa using hb), Nat.shiftLeft_eq]
  ring

/-- Bits of `N` from position `B` down, folded in, most significant first. -/
theorem foldl_bits (N B : Nat) : ∀ n, n ≤ B + 1 →
    (List.range n).foldl (fun v j ↦ 2 * v + N / 2 ^ (B - j) % 2) 0 = N / 2 ^ (B + 1 - n) % 2 ^ n
  | 0, _ => by rw [List.range_zero, List.foldl_nil, Nat.sub_zero, pow_zero, Nat.mod_one]
  | n + 1, h => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      foldl_bits N B n (by omega), show B + 1 - (n + 1) = B - n by omega,
      show B + 1 - n = (B - n) + 1 by omega, pow_succ 2 (B - n), pow_succ' 2 n,
      ← Nat.div_div_eq_div_mul, Nat.mod_mul (a := 2) (b := 2 ^ n), Nat.add_comm]

/-- A bit of a byte. -/
theorem bit_toNat (b : UInt8) {k : Nat} (hk : k < 8) :
    ((b >>> k.toUInt8) &&& 1).toNat = b.toNat / 2 ^ k % 2 := by
  interval_cases k <;>
    simp [UInt8.toNat_and, UInt8.toNat_shiftRight, Nat.toUInt8, UInt8.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]

theorem byte_bit (X : Nat) {s : Nat} (hs : s < 8) : X % 256 / 2 ^ s % 2 = X / 2 ^ s % 2 := by
  interval_cases s <;> omega

/-- **`digest_fields`' `bit`** `p` is bit `p` of the statement's number of the first 20 bytes. -/
theorem digestBit_eq (d : List UInt8) (hd : d.length = 32) {p : Nat} (hp : p < 160) :
    digestBit d p = _root_.HashSig.ofBigEndian (d.take 20) / 2 ^ (159 - p) % 2 := by
  have hb := toNat_div_mod (d.take 20) (L := 20) (by simp; omega) (q := p / 8) (by simp; omega)
  rw [List.getElem_take] at hb
  have hs : 159 - p = 8 * (20 - 1 - p / 8) + (7 - p % 8) := by omega
  rw [digestBit, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
    bit_toNat _ (by omega : 7 - p % 8 < 8), hs, pow_add, pow_mul, ← Nat.div_div_eq_div_mul,
    show (2 : Nat) ^ 8 = 256 from rfl, ← hb, byte_bit _ (by omega)]

/-- **`digest_fields`' FORS leaves** are the statement's. -/
theorem digestFields_leaves (d : List UInt8) (hd : d.length = 32) :
    (digestFields d).2 = (List.range 16).map fun c ↦
      _root_.HashSig.ofBigEndian (d.take 20) / 2 ^ (160 - 10 * (c + 1)) % 2 ^ 10 := by
  apply List.ext_getElem (by simp [digestFields])
  intro c h1 h2
  have hc : c < 16 := by simpa using h2
  simp only [digestFields, List.getElem_map, List.getElem_range]
  have hbit : ∀ j, j < 10 → digestBit d (10 * c + j) =
      _root_.HashSig.ofBigEndian (d.take 20) / 2 ^ ((159 - 10 * c) - j) % 2 := fun j hj ↦ by
    rw [digestBit_eq d hd (by omega), show 159 - (10 * c + j) = 159 - 10 * c - j by omega]
  rw [List.foldl_ext _ (fun v j ↦ 2 * v + _root_.HashSig.ofBigEndian (d.take 20) / 2 ^ ((159 - 10 * c) - j) % 2) 0 ?_]
  · rw [foldl_bits _ _ 10 (by omega), show 159 - 10 * c + 1 - 10 = 160 - 10 * (c + 1) by omega]
  · intro v j hj
    rw [List.mem_range] at hj
    rw [hbit j hj, shift_or_bit _ (Nat.mod_lt _ (by omega))]

/-- **`digest_fields` of `h_msg`** is the statement's message digest. -/
theorem messageDigest_eq (R P root msg : List UInt8) :
    Id.run (_root_.Sphincs.messageDigest (m := Id) LeanVM.Semantics.keccakF1600 R P root msg) =
      ((digestFields (hMsg R P root msg)).1.toNat, (digestFields (hMsg R P root msg)).2) := by
  have hl := length_hMsg R P root msg
  rw [digestFields_index _ hl, digestFields_leaves _ hl, hMsg_eq]
  rfl

end NativeRustc.Sphincs

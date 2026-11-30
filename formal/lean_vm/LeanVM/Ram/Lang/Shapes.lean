module

public import EthLib.Cryptography.Hash.Keccak
public import Mathlib.Tactic.NormNum

/-!
# Two lanes and bytes as one number, for the compiler

A leanXMSS digest, parameter or randomizer is EthLib's two lanes (`Lanes2`), which the machine
encodes as the number `lo + 2^64 · hi` of their `16` little-endian bytes. A compiled reader builds
them from that number (`lanes2OfFin`, `Rule.lanes2OfFin`) and a compiled encoder reads it back
(`lanes2Nat`, `Rule.lanes2Nat`), each the same machine value. A leanSPHINCS digest, `PK.seed` or
randomizer is EthLib's bytes, which the machine encodes as their little-endian number, built by
`bytesOfFin` and read back by `bytesNat` (`Rule.bytesOfFin`, `Rule.bytesNat`).
-/

@[expose] public section

namespace LeanVM.Ram.Lang

open EthLib.Cryptography.Hash.Keccak (Lanes2)

/-- Two lanes from the number they make. -/
def lanes2OfFin (i : Fin (2 ^ 128)) : Lanes2 :=
  ⟨i.val.toUInt64, (i.val / 2 ^ 64).toUInt64⟩

/-- The number two lanes make, `lo + 2^64 · hi`. -/
def lanes2Nat (w : Lanes2) : ℕ := w.lo.toNat + 2 ^ 64 * w.hi.toNat

theorem lanes2Nat_lanes2OfFin (i : Fin (2 ^ 128)) : lanes2Nat (lanes2OfFin i) = i.val := by
  have hi := i.isLt
  have h1 : i.val / 2 ^ 64 < 2 ^ 64 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    calc i.val < 2 ^ 128 := hi
      _ = 2 ^ 64 * 2 ^ 64 := by norm_num
  simp only [lanes2Nat, lanes2OfFin, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h1]
  have := Nat.mod_add_div i.val (2 ^ 64)
  omega

/-- `n` bytes from the number they encode, least significant first. -/
def bytesOfFin {n : ℕ} (i : Fin (2 ^ (8 * n))) : Vector UInt8 n :=
  Vector.ofFn fun k ↦ UInt8.ofBitVec ((BitVec.ofFin i).extractLsb' (8 * k.val) 8)

/-- The number bytes encode, least significant first. -/
def bytesNat {n : ℕ} (v : Vector UInt8 n) : ℕ := v.toList.foldr (fun b acc ↦ b.toNat + 256 * acc) 0

theorem foldr_ofFn_bytes (n x : ℕ) :
    (List.ofFn (n := n) fun k ↦ (x / 256 ^ k.val % 256)).foldr (fun b acc ↦ b + 256 * acc) 0 =
      x % 256 ^ n := by
  induction n generalizing x with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [List.ofFn_succ, List.foldr_cons]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ, pow_succ']
    have : ∀ k : Fin n, x / (256 * 256 ^ k.val) % 256 = x / 256 / 256 ^ k.val % 256 := fun k ↦ by
      rw [Nat.div_div_eq_div_mul]
    simp only [this]
    rw [ih, Nat.mod_mul]

/-- The bytes of `i`, read back as a little-endian number, are `i`. -/
theorem bytesNat_bytesOfFin {n : ℕ} (i : Fin (2 ^ (8 * n))) : bytesNat (bytesOfFin i) = i.val := by
  have h : (bytesOfFin i).toList.map UInt8.toNat =
      List.ofFn (n := n) fun k ↦ (i.val / 256 ^ k.val % 256) := by
    simp only [bytesOfFin, Vector.toList_ofFn, List.map_ofFn]
    congr 1
    funext k
    simp [Nat.shiftRight_eq_div_pow, pow_mul]
  have e := foldr_ofFn_bytes n i.val
  rw [← h, List.foldr_map] at e
  rw [bytesNat, e, Nat.mod_eq_of_lt]
  calc i.val < 2 ^ (8 * n) := i.isLt
    _ = 256 ^ n := by rw [pow_mul]; norm_num

/-- The number of a list of bytes, least significant first, is below `256` to its length. -/
theorem foldr_bytes_lt : ∀ l : List UInt8,
    l.foldr (fun b acc ↦ b.toNat + 256 * acc) 0 < 256 ^ l.length
  | [] => by simp
  | b :: l => by
    have hb := b.toNat_lt
    have ih := foldr_bytes_lt l
    simp only [List.foldr_cons, List.length_cons, pow_succ]
    omega

/-- Byte `k` of the number of a list of bytes is the list's entry `k`. -/
theorem foldr_bytes_digit : ∀ (l : List UInt8) (k : ℕ) (hk : k < l.length),
    l.foldr (fun b acc ↦ b.toNat + 256 * acc) 0 / 256 ^ k % 256 = l[k].toNat
  | [], _, hk => absurd hk (by simp)
  | b :: l, 0, _ => by
    have hb := b.toNat_lt
    simp only [List.foldr_cons, pow_zero, Nat.div_one, List.getElem_cons_zero]
    omega
  | b :: l, k + 1, hk => by
    have hb := b.toNat_lt
    have ih := foldr_bytes_digit l k (by simpa using hk)
    simp only [List.foldr_cons, List.getElem_cons_succ, pow_succ', ← Nat.div_div_eq_div_mul]
    rw [show (b.toNat + 256 * l.foldr (fun b acc ↦ b.toNat + 256 * acc) 0) / 256 =
      l.foldr (fun b acc ↦ b.toNat + 256 * acc) 0 by omega]
    exact ih

theorem bytesNat_lt {n : ℕ} (v : Vector UInt8 n) : bytesNat v < 2 ^ (8 * n) := by
  have h := foldr_bytes_lt v.toList
  rw [Vector.length_toList] at h
  rw [bytesNat, pow_mul]
  simpa using h

/-- The bytes of the number bytes encode are those bytes. -/
theorem bytesOfFin_bytesNat {n : ℕ} (v : Vector UInt8 n) :
    bytesOfFin ⟨bytesNat v, bytesNat_lt v⟩ = v := by
  apply Vector.ext
  intro k hk
  apply UInt8.toNat_inj.mp
  have hd := foldr_bytes_digit v.toList k (by simpa using hk)
  simp only [Vector.getElem_toList] at hd
  rw [← hd]
  simp [bytesOfFin, bytesNat, Nat.shiftRight_eq_div_pow, pow_mul]

end LeanVM.Ram.Lang

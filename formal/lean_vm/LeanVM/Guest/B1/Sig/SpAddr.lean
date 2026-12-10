/-
  LeanVM.Guest.B1.Sig.SpAddr

  The prefix of a leanSPHINCS hash row: `PK.seed ‖ ADRSc` as the lanes a fresh odd row reads from
  its first three message cells and its immediate.
-/

module

public import LeanVM.Guest.B1.Sig.KRow
public import Statement.LeanSphincs
import LeanVM.Parameters.Field
import LeanVM.Parameters.Generator
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.Value.Tower
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# The prefix of a leanSPHINCS hash row

Every addressed hash of leanSPHINCS hashes `PK.seed ‖ ADRS ‖ payload`, a 40-byte prefix
(`Sphincs.address`, 22 bytes). A row reads it as five lanes (`RowPrefix`): `PK.seed`'s 18 bytes
from the claim's cells `QP0 = (·, P[0…8))` and `QP1 = (P[8…16), P[16…18) + x^16 l)`, the layer `l`
at lane `2`'s byte `2`; lane `3`, bytes `5…7` of the tree, the type and the key pair, read big
endian from the number `x^32 (x^8 τ + type) + e` (`kp`, `lane3_kp`); lane `4`, the two words read
big endian from `x^32 w_2 + w_3` (`rowPrefix_sp`, for a tree below `2^24`), from a shifted window
cell (`lane4_shift`) or the immediate alone (`lane4_plain`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.Value.Keccak

@[expose] public section

theorem byteOf_ofNat_byte2 {L : ℕ} (hL : L < 256) {k : ℕ} (hk : k < 8) :
    byteOf (UInt64.ofNat (2 ^ 16 * L)) k = if k = 2 then UInt8.ofNat L else 0 := by
  apply UInt8.toNat_inj.mp
  rw [byteOf_toNat _ _ hk]
  interval_cases k <;> simp [UInt8.toNat_ofNat] <;> omega

/-- **A leanSPHINCS row's prefix**: `PK.seed` in cells `0` and `1`, the layer added at lane `2`'s
byte `2`, and the address's number fields read big endian at lanes `3` and `4`, a tree below
`2^24`. -/
theorem rowPrefix_sp {f : KeccakFlags} {cells : Fin 13 → E} {imm : K} {P : List UInt8}
    {layer tree type keyPair w2 w3 : ℕ} (hP : P.length = 18) (h00 : (cells 0).limb 0 = 0)
    (h0 : ((cells 0).limb 1).lane = littleEndianLane P 0)
    (h1 : ((cells 1).limb 0).lane = littleEndianLane P 1)
    (h2 : ((cells 1).limb 1).lane = littleEndianLane P 2 ^^^ UInt64.ofNat (2 ^ 16 * layer))
    (hl : layer < 256) (ht : tree < 2 ^ 24) (hty : type < 256) (hkp : keyPair < 2 ^ 32)
    (hw2 : w2 < 2 ^ 32) (hw3 : w3 < 2 ^ 32)
    (h3 : lane3 f cells = byteSwap (UInt64.ofNat (2 ^ 40 * tree + 2 ^ 32 * type + keyPair)))
    (h4 : lane4 f cells imm = byteSwap (UInt64.ofNat (2 ^ 32 * w2 + w3))) :
    RowPrefix f cells imm (P ++ Sphincs.address layer tree type keyPair w2 w3) := by
  have hlen : (P ++ Sphincs.address layer tree type keyPair w2 w3).length = 40 := by
    simp [hP, Sphincs.address, Sphincs.bigEndian]
  refine ⟨hlen, h00, ?_, ?_, ?_, ?_, ?_⟩ <;>
    [rw [h0]; rw [h1]; rw [h2]; rw [h3]; rw [h4]] <;>
    apply eq_of_bytes <;> intro k hk <;>
    simp only [byteOf_byteSwap _ hk, byteOf_leLane _ _ hk, byteOf_xor, byteOf_ofNat_byte2 hl hk] <;>
    interval_cases k <;>
    simp [hP, Sphincs.address, Sphincs.bigEndian]
  all_goals
    apply UInt8.toNat_inj.mp
    simp [byteOf_toNat, UInt8.toNat_ofNat]
    omega

/-- **A node address read under a shift**: a window cell's high limb `x^a · w` plus the immediate
`x^b · y`, divided by `x^b`, is the word `2^(a - b) w + y`, all below `x^64`. -/
theorem shift_word {a b w y : ℕ} (hab : b ≤ a) (hb : b < 64) (hy : y < 2 ^ (a - b))
    (hs : 2 ^ b * (2 ^ (a - b) * w + y) < 2 ^ 64) :
    (K.ofBits (2 ^ a * w) + K.ofBits (2 ^ b * y)) * K.inv (g ^ b) =
      K.ofBits (2 ^ (a - b) * w + y) := by
  have ha : 2 ^ a * w = 2 ^ b * (2 ^ (a - b) * w) := by
    rw [← Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
  have h1 : 2 ^ b * (2 ^ (a - b) * w) < 2 ^ 64 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) hs
  have h2 : 2 ^ b * y < 2 ^ 64 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) hs
  have e : K.ofBits (2 ^ a * w) + K.ofBits (2 ^ b * y) = g ^ b * K.ofBits (2 ^ (a - b) * w + y) := by
    rw [ha, ← LeanVM.Guest.Value.ofBits_two_pow_mul h1, ← LeanVM.Guest.Value.ofBits_two_pow_mul h2,
      ← mul_add, ← K.ofBits_xor, LeanVM.Guest.Value.two_pow_mul_xor hy,
      LeanVM.Guest.Value.g_pow_eq_ofBits hb]
  rw [e, show K.inv (g ^ b) = (g ^ b)⁻¹ from rfl, mul_comm, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ g_ne_zero), one_mul]

/-- Lane `3` under `kp` of a cell whose low limb is the number `N`. -/
theorem lane3_kp {f : KeccakFlags} (hk : f.kp = true) {cells : Fin 13 → E} {N : ℕ}
    (hc : (cells 2).limb 0 = K.ofBits N) : lane3 f cells = byteSwap (UInt64.ofNat N) := by
  simp [lane3, hk, hc, K.ofBits]

/-- Lane `4` under a shift `s`: the window cell's high limb `x^8 w` and the immediate
`x^(8 - s) y`, `y` below `2^s`, give the word `2^s w + y`. -/
theorem lane4_shift {f : KeccakFlags} {s : Fin 8} (hsh : f.shift = some s) {cells : Fin 13 → E}
    {imm : K} {w y : ℕ} (hc : (cells 2).limb 1 = K.ofBits (2 ^ 8 * w))
    (himm : imm = K.ofBits (2 ^ (8 - s.val) * y)) (hy : y < 2 ^ s.val)
    (hs : 2 ^ (8 - s.val) * (2 ^ s.val * w + y) < 2 ^ 64) :
    lane4 f cells imm = byteSwap (UInt64.ofNat (2 ^ s.val * w + y)) := by
  have hsv := s.isLt
  have e := shift_word (a := 8) (b := 8 - s.val) (w := w) (y := y) (by omega) (by omega)
    (by rwa [show 8 - (8 - s.val) = s.val by omega])
    (by rwa [show 8 - (8 - s.val) = s.val by omega])
  rw [show 8 - (8 - s.val) = s.val by omega] at e
  simp only [lane4, hsh, hc, himm, e]
  rfl

/-- Byte `k` of `x^24 w_2 + x^56 w_3` is byte `7 - k` of `x^32 w_2 + w_3`, two bytes. -/
private theorem byte_words {w2 w3 k : ℕ} (hw2 : w2 < 256) (hw3 : w3 < 256) (hk : k < 8) :
    (2 ^ 32 * w2 + w3) / 2 ^ (8 * (7 - k)) % 256 = (w2 * 2 ^ 24 + w3 * 2 ^ 56) / 2 ^ (8 * k) % 256 := by
  interval_cases k <;> simp only [Nat.reduceMul, Nat.reduceSub, Nat.reducePow, Nat.pow_zero, Nat.div_one]
  · rw [Nat.div_eq_of_lt (by omega)]; omega
  · rw [Nat.div_eq_of_lt (by omega),
      Nat.div_eq_of_lt_le (k := w2 * 65536 + w3 * 281474976710656) (by omega) (by omega)]; omega
  · rw [Nat.div_eq_of_lt (by omega),
      Nat.div_eq_of_lt_le (k := w2 * 256 + w3 * 1099511627776) (by omega) (by omega)]; omega
  · rw [Nat.div_eq_of_lt_le (k := w2) (by omega) (by omega),
      Nat.div_eq_of_lt_le (k := w2 + w3 * 4294967296) (by omega) (by omega)]; omega
  · rw [Nat.div_eq_of_lt_le (k := w2 * 256) (by omega) (by omega),
      Nat.div_eq_of_lt_le (k := w3 * 16777216) (by omega) (by omega)]; omega
  · rw [Nat.div_eq_of_lt_le (k := w2 * 65536) (by omega) (by omega),
      Nat.div_eq_of_lt_le (k := w3 * 65536) (by omega) (by omega)]; omega
  · rw [Nat.div_eq_of_lt_le (k := w2 * 16777216) (by omega) (by omega),
      Nat.div_eq_of_lt_le (k := w3 * 256) (by omega) (by omega)]; omega
  · rw [Nat.div_eq_of_lt_le (k := w3) (by omega) (by omega)]; omega

/-- Lane `4` without a shift, the cell's high limb zero: the immediate `2^24 w_2 + 2^56 w_3` of a
chain step is the two words `w_2`, `w_3` read big endian. -/
theorem lane4_plain {f : KeccakFlags} (hsh : f.shift = none) {cells : Fin 13 → E} {w2 w3 : ℕ}
    (hc : (cells 2).limb 1 = 0) (hw2 : w2 < 256) (hw3 : w3 < 256) :
    lane4 f cells (K.ofBits (w2 * 2 ^ 24 + w3 * 2 ^ 56)) =
      byteSwap (UInt64.ofNat (2 ^ 32 * w2 + w3)) := by
  simp only [lane4, hsh, hc, zero_add]
  apply eq_of_bytes; intro k hk
  rw [byteOf_byteSwap _ hk, show (K.ofBits (w2 * 2 ^ 24 + w3 * 2 ^ 56)).lane =
    UInt64.ofNat (w2 * 2 ^ 24 + w3 * 2 ^ 56) from rfl]
  apply UInt8.toNat_inj.mp
  rw [byteOf_toNat _ _ hk, byteOf_toNat _ _ (by omega)]
  simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show 2 ^ 32 * w2 + w3 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show w2 * 2 ^ 24 + w3 * 2 ^ 56 < 2 ^ 64 by omega)]
  exact (byte_words hw2 hw3 hk).symm

end
end LeanVM.Guest.B1.Sig

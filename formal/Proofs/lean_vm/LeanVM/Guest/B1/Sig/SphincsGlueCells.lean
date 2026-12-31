/-
  LeanVM.Guest.B1.Sig.SphincsGlueCells

  The hashes' words `0` and `1` in `verify_lean_sphincs` as bytes of `P ‖ ADRS`, from the hint and the
  index's pins.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsMdBits
public import LeanVM.Guest.B1.Sig.SphincsDigest
public import LeanVM.Guest.B1.Sig.SharedSpp
import LeanVM.Core.Value.Tower
import Mathlib.Tactic.IntervalCases

/-!
# The hashes' words

The hint's words `h[0..5]` are `P` (`spHint`), and the hashes' word `0` (`spC0`) is `P`'s first sixteen
bytes. Layer `l`'s word `1` is `h[4]` plus the layer, the tree and, but for a path's rows, the key pair
(`sp_hx_pins` gives its limbs), at the layer's position `Sphincs.position` of the index the windows spell
(`spIndexOf`). So both are the words `SpCells` asks: of a layer's key, and for the bottom one of FORS
(`spg_key_cells`), and of a layer's path (`spg_tree_cells`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Core.Value.Keccak

@[expose] public section

variable {rd : Reader} {ρ : SphName → E}

/-! ## Numbers' bytes -/

/-- The four bytes of a number below `2^32`, as the pieces of `spBeTree`. -/
theorem spg_bytes4 {x : ℕ} (hx : x < 2 ^ 32) :
    ∃ x0 x1 x2 x3 : ℕ, x0 < 256 ∧ x1 < 256 ∧ x2 < 256 ∧ x3 < 256 ∧ x = x0 + 256 * x1 + 65536 * x2 + 16777216 * x3 :=
  ⟨x % 256, x / 256 % 256, x / 65536 % 256, x / 16777216, by omega, by omega, by omega, by omega, by omega⟩

theorem spg_leBytes4 {L : ℕ} (hL : L < 256) : leBytes L 4 = [UInt8.ofNat L, 0, 0, 0] := by
  refine List.ext_getElem (by simp) fun k hk _ => ?_
  rw [getElem_leBytes]
  simp only [length_leBytes] at hk
  apply UInt8.toNat_inj.mp
  rw [toNat_uint8_ofNat]
  interval_cases k <;> simp <;> omega

theorem spg_hiBytes {t0 t1 t2 t3 c : ℕ} (h0 : t0 < 256) (h1 : t1 < 256) (h2 : t2 < 256) (h3 : t3 < 256) :
    leBytes (t3 * 2 ^ 8 + t2 * 2 ^ 16 + t1 * 2 ^ 24 + t0 * 2 ^ 32 + 2 ^ 56 * c) 8 =
      [0, UInt8.ofNat t3, UInt8.ofNat t2, UInt8.ofNat t1, UInt8.ofNat t0, 0, 0, UInt8.ofNat c] := by
  refine List.ext_getElem (by simp) fun k hk _ => ?_
  rw [getElem_leBytes]
  simp only [length_leBytes] at hk
  apply UInt8.toNat_inj.mp
  rw [toNat_uint8_ofNat]
  interval_cases k <;> simp <;> omega

theorem spg_be8 {t0 t1 t2 t3 : ℕ} (h0 : t0 < 256) (h1 : t1 < 256) (h2 : t2 < 256) (h3 : t3 < 256) :
    HashSig.bigEndian 8 (t0 + 256 * t1 + 65536 * t2 + 16777216 * t3) =
      [0, 0, 0, 0, UInt8.ofNat t3, UInt8.ofNat t2, UInt8.ofNat t1, UInt8.ofNat t0] := by
  rw [show ∀ x, HashSig.bigEndian 8 x = [(x / 256 ^ 7).toUInt8, (x / 256 ^ 6).toUInt8, (x / 256 ^ 5).toUInt8,
    (x / 256 ^ 4).toUInt8, (x / 256 ^ 3).toUInt8, (x / 256 ^ 2).toUInt8, (x / 256 ^ 1).toUInt8,
    (x / 256 ^ 0).toUInt8] from fun _ => rfl]
  refine List.ext_getElem (by simp) fun k hk _ => ?_
  apply UInt8.toNat_inj.mp
  simp only [List.length_cons, List.length_nil] at hk
  interval_cases k <;> simp [Nat.toUInt8] <;> omega

/-- A word of three numbers below `2^64` is their number's. -/
theorem word_eq_wordN3 {a b c : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hc : c < 2 ^ 64) :
    word a b c = wordN (a + 256 ^ 8 * (b + 256 ^ 8 * c)) := by
  unfold wordN
  congr 1 <;> norm_num <;> omega

/-- **Word `1` of a hash**, its type byte zero: `P`'s last four bytes `p4`, the layer `L`, the tree and the
key pair `leaf`. -/
theorem spg_word1 {p4 L tree leaf : ℕ} (hp : p4 < 2 ^ 32) (hL : L < 256) (ht : tree < 2 ^ 32)
    (hl : leaf < 2 ^ 24) :
    WordHolds 18 (word (p4 + 2 ^ 32 * L) (spMid tree leaf) (kpNum leaf)) ∧
      firstBytes 18 (word (p4 + 2 ^ 32 * L) (spMid tree leaf) (kpNum leaf)) =
        leBytes p4 4 ++ HashSig.bigEndian 1 L ++ HashSig.bigEndian 8 tree ++ 0 :: HashSig.bigEndian 4 leaf := by
  obtain ⟨t0, t1, t2, t3, h0, h1, h2, h3, rfl⟩ := spg_bytes4 ht
  have hc : leaf / 2 ^ 16 % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have hT : spBeTree (t0 + 256 * t1 + 65536 * t2 + 16777216 * t3) =
      t3 * 2 ^ 8 + t2 * 2 ^ 16 + t1 * 2 ^ 24 + t0 * 2 ^ 32 := by unfold spBeTree; omega
  have hM : spMid (t0 + 256 * t1 + 65536 * t2 + 16777216 * t3) leaf =
      t3 * 2 ^ 8 + t2 * 2 ^ 16 + t1 * 2 ^ 24 + t0 * 2 ^ 32 + 2 ^ 56 * (leaf / 2 ^ 16 % 256) := by
    rw [spMid, hT, sp_xor_add_of_lt (s := 56) (by omega) (Nat.dvd_mul_left _ _), Nat.mul_comm (2 ^ 56)]
  have hk := kpNum_lt leaf
  have hkb : leBytes (kpNum leaf) 2 = [UInt8.ofNat (leaf / 2 ^ 8 % 256), UInt8.ofNat (leaf % 256)] := by
    rw [show 2 = 1 + 1 from rfl, kpNum, show 2 ^ 8 * (leaf % 2 ^ 8) = 256 ^ 1 * (leaf % 2 ^ 8) from rfl,
      leBytes_add_mul _ _ _ _ (by norm_num; omega), leBytes_one, leBytes_one]
    rfl
  have hbe : HashSig.bigEndian 4 leaf = [0, UInt8.ofNat (leaf / 2 ^ 16 % 256), UInt8.ofNat (leaf / 2 ^ 8 % 256),
      UInt8.ofNat (leaf % 256)] := by
    rw [bigEndian_four, Nat.div_eq_of_lt (by omega : leaf < 256 ^ 3)]
    simp only [List.cons.injEq, and_true, Nat.toUInt8]
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;> simp only [toNat_uint8_ofNat] <;> norm_num
  have hML : spMid (t0 + 256 * t1 + 65536 * t2 + 16777216 * t3) leaf < 2 ^ 64 := by rw [hM]; omega
  rw [word_eq_wordN3 (by omega) hML (by omega)]
  refine ⟨wordHolds_wordN (by norm_num) (by norm_num; omega), ?_⟩
  rw [firstBytes_wordN _ (by norm_num), show 18 = 8 + (8 + 2) from rfl,
    leBytes_add_mul _ _ _ _ (by norm_num; omega), leBytes_add_mul _ _ _ _ (by norm_num; omega), leBytes_pack32 hp,
    spg_leBytes4 hL, hM, spg_hiBytes h0 h1 h2 h3, hkb, hbe, spg_be8 h0 h1 h2 h3, bigEndian_one]
  simp [Nat.toUInt8]

/-! ## The hashes' words -/

/-- **The hashes' words** `0` and `1` spell `P ‖ ADRS`, its type byte zero, when word `1` is `h[4]` plus the
layer, the tree and the key pair. -/
theorem spg_cells (hs : Cmd.SatList rd ρ sphincsRef) {t : E} {l tree leaf : ℕ} (hl : l < 3) (ht : tree < 2 ^ 32)
    (hleaf : leaf < 2 ^ 24) (e : t = ρ (.h 4) + word (2 ^ 32 * l) (spMid tree leaf) (kpNum leaf)) :
    SpCells (spC0.eval ρ) t (spHint ρ).pBytes l tree leaf := by
  obtain ⟨ho, hw, -⟩ := sp_hint hs
  have hp := ho.p 4 (by decide)
  have h1 : t = word ((spHint ρ).p 4 + 2 ^ 32 * l) (spMid tree leaf) (kpNum leaf) := by
    rw [e, show ρ (.h 4) = _ from hw.p 4 (by decide), spw_add_top,
      sp_xor_add_of_lt (s := 32) hp (Nat.dvd_mul_right _ _), Nat.zero_xor, Nat.zero_xor]
  obtain ⟨hh, hb⟩ := spg_word1 (L := l) hp (by omega) ht hleaf
  rw [h1]
  exact ⟨length_pBytes _, hw.gc0_holds ho, hw.gc0_bytes ho, hh, by rw [hb, pBytes_drop]⟩

/-- The layers' positions in an index below `2^30`: their trees and leaves are small. -/
theorem spg_position_lt {I l : ℕ} (hI : I < 2 ^ 30) (hl : l < 3) :
    (Sphincs.position I l).1 < 2 ^ 32 ∧ (Sphincs.position I l).2 < 2 ^ 24 := by
  interval_cases l
  · rw [sp_position0]; constructor <;> omega
  · rw [sp_position1]; constructor <;> omega
  · rw [sp_position2 hI]; constructor <;> omega

/-- **A layer's key's words** `0` and `1`, at the layer's position in the index the windows spell. -/
theorem spg_key_cells (hs : Cmd.SatList rd ρ sphincsRef) {l : ℕ} (hl : l < 3) :
    SpCells (spC0.eval ρ) ((spTk l).eval ρ) (spHint ρ).pBytes l (Sphincs.position (spIndexOf ρ) l).1
      (Sphincs.position (spIndexOf ρ) l).2 := by
  obtain ⟨hI, -, hk⟩ := sp_hx_pins (sp_ref_parts hs).2.2.2.1
  obtain ⟨h1, h2⟩ := spg_position_lt hI hl
  exact spg_cells hs hl h1 h2 (hk l hl)

/-- **A layer's path's words** `0` and `1`, its key pair zero. -/
theorem spg_tree_cells (hs : Cmd.SatList rd ρ sphincsRef) {l : ℕ} (hl : l < 3) :
    SpCells (spC0.eval ρ) ((spTb l).eval ρ) (spHint ρ).pBytes l (Sphincs.position (spIndexOf ρ) l).1 0 := by
  obtain ⟨hI, ht, -⟩ := sp_hx_pins (sp_ref_parts hs).2.2.2.1
  refine spg_cells hs hl (spg_position_lt hI hl).1 (by norm_num) ?_
  rw [spMid_small _ (by norm_num), show kpNum 0 = 0 from rfl]
  by_cases h2 : l = 2
  · subst h2
    rw [sp_position2 hI, spTb, ite_eq_left rfl, show (2 : ℕ) ^ 32 * 2 = 2 ^ 33 by norm_num]
    show ρ (.h 4) + word (2 ^ 33) 0 = ρ (.h 4) + word (2 ^ 33) (spBeTree 0)
    rw [show spBeTree 0 = 0 from rfl]
  · rw [spTb, ite_eq_right h2]
    exact ht l (by omega)

end
end LeanVM.Guest.B1.Sig

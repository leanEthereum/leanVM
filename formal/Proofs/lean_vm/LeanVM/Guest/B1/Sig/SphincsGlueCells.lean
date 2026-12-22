/-
  LeanVM.Guest.B1.Sig.SphincsGlueCells

  The cells of `verify_lean_sphincs` as bytes of `P ‖ ADRS`: `EP0`, the T cells of the layers and
  of FORS, the key pairs' cells, from the hint and the index's pins.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsMdBits
public import LeanVM.Guest.B1.Sig.SphincsDigest
public import LeanVM.Guest.B1.Sig.SharedSpl
public import LeanVM.Guest.B1.Sig.SharedSpp
public import LeanVM.Guest.B1.Sig.SphincsFors
import LeanVM.Guest.Value.Tower
import Mathlib.Tactic.IntervalCases

/-!
# The cells as bytes

The hint's words `h[0..5]` are `P` (`spHint`), the hashes' cell `0` (`spC0`) is `P`'s first sixteen
bytes. Layer `l`'s T cell `spTc l` is `h[4]` plus the layer and the tree's bytes and, for the top
layer, the leaf's third byte (`sp_hx_pins` gives its words), the key pair's cell `spKp l` the leaf's
last two bytes. These are the conditions of `SpLayerCells` (a layer's call), `SpTCell` (a path's
rows) and `SpForsAddr` (FORS's rows), for the layer's position `Sphincs.position` of the index the
windows spell (`spIndexOf`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value.Keccak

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

/-- **A T cell's two limbs' bytes**: `p4` (the last four bytes of `P`), the layer `L`, the tree's
eight bytes, a zero type byte and the key pair's first two bytes, here `0` and `c`. -/
theorem spg_tbytes {p4 L tree c : ℕ} (hp : p4 < 2 ^ 32) (hL : L < 256) (ht : tree < 2 ^ 32)
    (hc : c < 256) :
    cellBytes (cellOf (p4 + 2 ^ 32 * L) (spBeTree tree + 2 ^ 56 * c)) =
      leBytes p4 4 ++ HashSig.bigEndian 1 L ++ HashSig.bigEndian 8 tree ++ [0, 0, UInt8.ofNat c] := by
  obtain ⟨t0, t1, t2, t3, h0, h1, h2, h3, rfl⟩ := spg_bytes4 ht
  have hA : p4 + 2 ^ 32 * L < 2 ^ 64 := by omega
  have hB : spBeTree (t0 + 256 * t1 + 65536 * t2 + 16777216 * t3) + 2 ^ 56 * c < 2 ^ 64 := by
    unfold spBeTree; omega
  rw [cellBytes_cellOf hA hB, leBytes_pack32 hp, spg_leBytes4 hL, spg_be8 h0 h1 h2 h3,
    show spBeTree (t0 + 256 * t1 + 65536 * t2 + 16777216 * t3) = t3 * 2 ^ 8 + t2 * 2 ^ 16 + t1 * 2 ^ 24 +
      t0 * 2 ^ 32 by unfold spBeTree; omega, spg_hiBytes h0 h1 h2 h3, spl_bigEndian_one]
  simp

theorem spg_take2 {leaf : ℕ} (h : leaf < 2 ^ 24) :
    (HashSig.bigEndian 4 leaf).take 2 = [0, UInt8.ofNat (leaf / 2 ^ 16 % 256)] := by
  show [(leaf / 256 ^ 3).toUInt8, (leaf / 256 ^ 2).toUInt8] = _
  rw [Nat.div_eq_of_lt (by omega : leaf < 256 ^ 3)]
  apply List.ext_getElem (by simp)
  intro k hk _
  apply UInt8.toNat_inj.mp
  simp only [List.length_cons, List.length_nil] at hk
  interval_cases k <;> simp [Nat.toUInt8]

theorem spg_drop2 (leaf : ℕ) :
    (HashSig.bigEndian 4 leaf).drop 2 = [UInt8.ofNat (leaf / 256 % 256), UInt8.ofNat (leaf % 256)] := by
  show [(leaf / 256 ^ 1).toUInt8, (leaf / 256 ^ 0).toUInt8] = _
  apply List.ext_getElem (by simp)
  intro k hk _
  apply UInt8.toNat_inj.mp
  simp only [List.length_cons, List.length_nil] at hk
  interval_cases k <;> simp [Nat.toUInt8]

/-- **A key pair's cell**: the word `a + 256 b` of two bytes holds them in its first two bytes. -/
theorem spg_kpBytes {N a b : ℕ} (ha : a < 256) (hb : b < 256) (hN : N = a + 256 * b) :
    (cellBytes (word N 0)).take 10 = [UInt8.ofNat a, UInt8.ofNat b] ++ List.replicate 8 0 := by
  have hl : N < 2 ^ 64 := by omega
  rw [show word N 0 = cellOf N 0 from rfl, cellBytes_cellOf hl (by omega), List.take_append,
    List.take_of_length_le (by simp)]
  have e0 : leBytes N 8 = [UInt8.ofNat a, UInt8.ofNat b, 0, 0, 0, 0, 0, 0] := by
    refine List.ext_getElem (by simp) fun k hk _ => ?_
    rw [getElem_leBytes]
    simp only [length_leBytes] at hk
    apply UInt8.toNat_inj.mp
    rw [toNat_uint8_ofNat]
    interval_cases k <;> simp <;> omega
  have e1 : leBytes 0 8 = List.replicate 8 0 := by native_decide
  rw [e0, e1]
  simp [List.replicate_succ]

/-! ## The hint's bytes -/

theorem spg_pBytes_take (h : Hint) : h.pBytes.take 16 =
    leBytes (h.p 0) 4 ++ leBytes (h.p 1) 4 ++ leBytes (h.p 2) 4 ++ leBytes (h.p 3) 4 := by
  simp only [Hint.pBytes]
  exact List.take_left' (by simp)

/-- **`EP0`**, the hashes' first cell, is `P`'s first sixteen bytes. -/
theorem spg_c0 (hs : Cmd.SatList rd ρ sphincsRef) :
    cellBytes (spC0.eval ρ) = (spHint ρ).pBytes.take 16 := by
  obtain ⟨ho, hw, -⟩ := sp_hint hs
  have e : spC0.eval ρ = cellOf ((spHint ρ).p 0 + 2 ^ 32 * (spHint ρ).p 1)
      ((spHint ρ).p 2 + 2 ^ 32 * (spHint ρ).p 3) := by
    simp only [spC0, spH, sv, gk, kn, Tm.eval, yW_eq]
    rw [hw.pack_p ho (i := 0) (j := 1) (by native_decide) (by native_decide),
      hw.pack_p ho (i := 2) (j := 3) (by native_decide) (by native_decide), pack_y]
  have a := ho.p 0 (by native_decide)
  have b := ho.p 1 (by native_decide)
  have c := ho.p 2 (by native_decide)
  have d := ho.p 3 (by native_decide)
  rw [e, cellBytes_cellOf (by omega) (by omega), spg_pBytes_take, leBytes_pack32 a, leBytes_pack32 c]
  simp only [List.append_assoc]

/-! ## The T cells -/

/-- **A layer's T cell as bytes**: `h[4]` (`p4`), the layer, the tree's eight bytes, a zero type byte
and the key pair's first two bytes, at the layer's position in the index. -/
theorem spg_tc_bytes {I p4 l : ℕ} (hI : I < 2 ^ 30) (hp : p4 < 2 ^ 32) (hl : l < 3) :
    cellBytes (word p4 0 + word (spTcLo l) (spTcHi I l)) =
      leBytes p4 4 ++ HashSig.bigEndian 1 l ++ HashSig.bigEndian 8 (Sphincs.position I l).1 ++
        0 :: (HashSig.bigEndian 4 (Sphincs.position I l).2).take 2 := by
  interval_cases l
  · have p0 := sp_position0 I
    have e : word p4 0 + word (spTcLo 0) (spTcHi I 0) =
        cellOf (p4 + 2 ^ 32 * 0) (spBeTree (I / 2 ^ 5) + 2 ^ 56 * 0) := by
      unfold spTcLo spTcHi
      rw [ite_eq_left (by norm_num), ite_eq_left (by norm_num), p0, spw_add]
      simp [cellOf, word, K.ofBits_zero]
    rw [e, spg_tbytes hp (by norm_num) (by omega) (by norm_num), p0, spg_take2 (by omega)]
    have : I % 32 / 65536 % 256 = 0 := by omega
    simp [this]
  · have p1 := sp_position1 I
    have e : word p4 0 + word (spTcLo 1) (spTcHi I 1) =
        cellOf (p4 + 2 ^ 32 * 1) (spBeTree (I / 2 ^ 10) + 2 ^ 56 * 0) := by
      unfold spTcLo spTcHi
      rw [ite_eq_right (by norm_num), ite_eq_left (by norm_num), p1, spw_add,
        show p4 ^^^ 2 ^ (31 + 1) = p4 + 2 ^ 32 * 1 by
          rw [Nat.xor_comm, ← two_pow_add_eq_xor (i := 32) (by omega)]; omega]
      simp [cellOf, word, K.ofBits_zero]
    rw [e, spg_tbytes hp (by norm_num) (by omega) (by norm_num), p1, spg_take2 (by omega)]
    have : I / 32 % 32 / 65536 % 256 = 0 := by omega
    simp [this]
  · have p2 := sp_position2 hI
    have e : word p4 0 + word (spTcLo 2) (spTcHi I 2) =
        cellOf (p4 + 2 ^ 32 * 2) (spBeTree 0 + 2 ^ 56 * (I / 2 ^ 10 / 2 ^ 16 % 256)) := by
      unfold spTcLo spTcHi
      rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), p2, spw_add,
        show p4 ^^^ 2 ^ (31 + 2) = p4 + 2 ^ 32 * 2 by
          rw [Nat.xor_comm, ← two_pow_add_eq_xor (i := 33) (by omega)]; omega]
      simp [cellOf, word, spBeTree, K.ofBits_zero, Nat.mul_comm]
    rw [e, spg_tbytes hp (by norm_num) (by norm_num) (by omega), p2, spg_take2 (by omega)]

/-- The window table's address types, as the numbers the constants add at byte `13`. -/
theorem spTreeType_eq_addressType : spTreeType = Sphincs.OverPermutation.AddressType.tree * 2 ^ 104 := by
  simp only [spTreeType, Sphincs.OverPermutation.AddressType.tree]
  native_decide

theorem spForsType_eq_addressType : spForsType = Sphincs.OverPermutation.AddressType.forsTree * 2 ^ 104 := by
  simp only [spForsType, Sphincs.OverPermutation.AddressType.forsTree]
  native_decide

theorem spRootsType_eq_addressType : spRootsType = Sphincs.OverPermutation.AddressType.forsRoots * 2 ^ 104 := by
  simp only [spRootsType, Sphincs.OverPermutation.AddressType.forsRoots]
  native_decide

/-- **A T cell plus a type constant**: the type's byte at `13`. -/
theorem spg_T_ty {x : E} {A X : List UInt8} {ty : ℕ} (hA : A.length = 13) (hX : X.length = 2)
    (hty : ty < 256) (h : cellBytes x = A ++ 0 :: X) :
    cellBytes (x + wordN (ty * 2 ^ 104)) = A ++ HashSig.bigEndian 1 ty ++ X := by
  rw [spl_cellBytes_type hA hX hty h, spl_bigEndian_one]
  simp

/-- **A layer's T cell as bytes** of `P ‖ ADRS`: the layer, the tree and the key pair's first two
bytes, at the layer's position in the index the windows spell. -/
theorem spg_tc (hs : Cmd.SatList rd ρ sphincsRef) {l : ℕ} (hl : l < 3) :
    cellBytes ((spTc l).eval ρ) = (spHint ρ).pBytes.drop 16 ++ HashSig.bigEndian 1 l ++
      HashSig.bigEndian 8 (Sphincs.position (spIndexOf ρ) l).1 ++
      0 :: (HashSig.bigEndian 4 (Sphincs.position (spIndexOf ρ) l).2).take 2 := by
  obtain ⟨ho, hw, -⟩ := sp_hint hs
  obtain ⟨hI, -, -, ht, -⟩ := sp_hx_pins (sp_ref_parts hs).2.2.2.1
  rw [ht l hl, pBytes_drop, hw.p 4 (by native_decide)]
  exact spg_tc_bytes hI (ho.p 4 (by native_decide)) hl

theorem spg_take2_small {leaf : ℕ} (h : leaf < 32) : (HashSig.bigEndian 4 leaf).take 2 = [0, 0] := by
  rw [spg_take2 (by omega), show leaf / 2 ^ 16 % 256 = 0 by omega]
  rfl

theorem spg_leaf_lt {I l : ℕ} (hl : l < 2) : (Sphincs.position I l).2 < 32 := by
  interval_cases l
  · rw [sp_position0]; omega
  · rw [sp_position1]; omega

/-- **A path's T cell**: `P ‖ ADRS` of the layer's tree, of type `TREE`, its key pair's bytes zero. -/
theorem spg_tl (hs : Cmd.SatList rd ρ sphincsRef) {l : ℕ} (hl : l < 3) :
    cellBytes ((spTl l).eval ρ) = (spHint ρ).pBytes.drop 16 ++ HashSig.bigEndian 1 l ++
      HashSig.bigEndian 8 (Sphincs.position (spIndexOf ρ) l).1 ++ HashSig.bigEndian 1 Sphincs.OverPermutation.AddressType.tree ++
      [0, 0] := by
  obtain ⟨ho, hw, -⟩ := sp_hint hs
  obtain ⟨hI, -⟩ := sp_hx_pins (sp_ref_parts hs).2.2.2.1
  have hlen : ((spHint ρ).pBytes.drop 16 ++ HashSig.bigEndian 1 l ++
      HashSig.bigEndian 8 (Sphincs.position (spIndexOf ρ) l).1).length = 13 := by
    simp [length_pBytes, HashSig.bigEndian]
  by_cases h2 : l = 2
  · subst h2
    have p2 := sp_position2 hI
    have hx : cellBytes (ρ (.h 4) + word (2 ^ 33) 0) = (spHint ρ).pBytes.drop 16 ++ HashSig.bigEndian 1 2 ++
        HashSig.bigEndian 8 (Sphincs.position (spIndexOf ρ) 2).1 ++ 0 :: [0, 0] := by
      have e : ρ (.h 4) + word (2 ^ 33) 0 = cellOf ((spHint ρ).p 4 + 2 ^ 32 * 2) (spBeTree 0 + 2 ^ 56 * 0) := by
        rw [hw.p 4 (by native_decide), spw_add,
          show (spHint ρ).p 4 ^^^ 2 ^ 33 = (spHint ρ).p 4 + 2 ^ 32 * 2 by
            rw [Nat.xor_comm, ← two_pow_add_eq_xor (i := 33) (by have := ho.p 4 (by native_decide); omega)]; omega]
        simp [cellOf, word, spBeTree, K.ofBits_zero]
      rw [e, spg_tbytes (ho.p 4 (by native_decide)) (by norm_num) (by norm_num) (by norm_num), pBytes_drop, p2]
      simp
    have h := spg_T_ty (ty := Sphincs.OverPermutation.AddressType.tree) hlen rfl (by native_decide) hx
    simp only [spTl, ite_true, Tm.eval, spH, sv, kn, cn, spTreeType_eq_addressType]
    exact h
  · have h := spg_T_ty (x := (spTc l).eval ρ) (ty := Sphincs.OverPermutation.AddressType.tree)
      (A := (spHint ρ).pBytes.drop 16 ++ HashSig.bigEndian 1 l ++
        HashSig.bigEndian 8 (Sphincs.position (spIndexOf ρ) l).1) (X := [0, 0]) hlen rfl (by native_decide)
      (by rw [spg_tc hs hl, spg_take2_small (spg_leaf_lt (by omega))])
    simp only [spTl, h2, ite_false, Tm.eval, cn, spTreeType_eq_addressType]
    exact h

/-- **A key pair's cell** holds the leaf's last two bytes: its first ten bytes. -/
theorem spg_kp (hs : Cmd.SatList rd ρ sphincsRef) {l : ℕ} (hl : l < 3) :
    (cellBytes ((spKp l).eval ρ)).take 10 =
      (HashSig.bigEndian 4 (Sphincs.position (spIndexOf ρ) l).2).drop 2 ++ List.replicate 8 0 := by
  obtain ⟨hI, -, -, -, hk⟩ := sp_hx_pins (sp_ref_parts hs).2.2.2.1
  rw [hk l hl, spg_drop2]
  by_cases h2 : l = 2
  · subst h2
    rw [sp_position2 hI]
    exact spg_kpBytes (by omega) (by omega) (by unfold spKpNum; rw [ite_eq_right (by norm_num), sp_position2 hI]; omega)
  · have := spg_leaf_lt (I := spIndexOf ρ) (l := l) (by omega)
    refine spg_kpBytes (by omega) (by omega) ?_
    unfold spKpNum
    rw [ite_eq_left (by omega)]
    omega

/-- **FORS's cells** are `P ‖ ADRS` of the tree and key pair at the index's bottom position. -/
theorem spg_forsAddr (hs : Cmd.SatList rd ρ sphincsRef) :
    SpForsAddr ρ (spHint ρ).pBytes (Sphincs.position (spIndexOf ρ) 0).1 (Sphincs.position (spIndexOf ρ) 0).2 := by
  obtain ⟨hI, -, -, -, hk⟩ := sp_hx_pins (sp_ref_parts hs).2.2.2.1
  have hlen : ((spHint ρ).pBytes.drop 16 ++ HashSig.bigEndian 1 0 ++
      HashSig.bigEndian 8 (Sphincs.position (spIndexOf ρ) 0).1).length = 13 := by
    simp [length_pBytes, HashSig.bigEndian]
  have hleaf := spg_leaf_lt (I := spIndexOf ρ) (l := 0) (by omega)
  have ht := spg_tc hs (l := 0) (by omega)
  rw [spg_take2_small hleaf] at ht
  refine ⟨length_pBytes _, hleaf, spg_c0 hs, ?_, ?_, ?_⟩
  · have := spg_T_ty (ty := Sphincs.OverPermutation.AddressType.forsTree) hlen rfl (by native_decide) ht
    simp only [spTf, Tm.eval, cn, spForsType_eq_addressType]
    rw [this, spg_take2_small hleaf]
  · have := spg_T_ty (ty := Sphincs.OverPermutation.AddressType.forsRoots) hlen rfl (by native_decide) ht
    simp only [spTr, Tm.eval, cn, spRootsType_eq_addressType]
    rw [this, spg_take2_small hleaf]
  · rw [hk 0 (by norm_num)]
    unfold spKpNum
    rw [ite_eq_left (by norm_num)]
    rw [Nat.mul_comm]

/-- **A layer's call's cells** are `P ‖ ADRS` of the layer's tree and key pair, when its arguments
are the hashes' cell `0`, the layer's T cell and its key pair's cell. -/
theorem spg_layerCells (hs : Cmd.SatList rd ρ sphincsRef) {l : ℕ} (hl : l < 3) {ρ' : LName → E}
    (hc0 : ρ' .c0 = spC0.eval ρ) (ht : ρ' .t = (spTc l).eval ρ) (hkp : ρ' .kp = (spKp l).eval ρ) :
    SpLayerCells ρ' (spHint ρ).pBytes l (Sphincs.position (spIndexOf ρ) l).1
      (Sphincs.position (spIndexOf ρ) l).2 :=
  ⟨length_pBytes _, by rw [hc0]; exact spg_c0 hs, by rw [ht]; exact spg_tc hs hl,
    by rw [hkp]; exact spg_kp hs hl⟩

/-- **A path's cells** are `P ‖ ADRS` of the layer's tree. -/
theorem spg_tcell (hs : Cmd.SatList rd ρ sphincsRef) {l : ℕ} (hl : l < 3) :
    SpTCell (spC0.eval ρ) ((spTl l).eval ρ) (spHint ρ).pBytes l (Sphincs.position (spIndexOf ρ) l).1 :=
  ⟨spg_c0 hs, spg_tl hs hl⟩

end
end LeanVM.Guest.B1.Sig

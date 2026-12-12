/-
  LeanVM.Guest.B1.Sig.ClaimCanon

  A raw signature's canonical claim rows (`canonical_claim`, `verify_lean_xmss`,
  `verify_lean_sphincs`): the claim cells they pin are a claim's.
-/

module

public import LeanVM.Guest.B1.Sig.ClaimCanonDefs
public import LeanVM.Guest.Core
public import Statement.LeanVmGuestProver
public import LeanVM.Guest.B1.Main.ClaimParse
import LeanVM.Guest.Value.KeccakLayout
public import LeanVM.Guest.Value.KeccakSponge
import LeanVM.Guest.Value.KeccakInj
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.Value.Tower
public import LeanVM.Semantics.KeccakBytes
public import LeanVM.Parameters.Field
import Common.Codec
import Common.Lanes
import Mathlib.Tactic.IntervalCases

/-!
# Canonical claim cells

For a raw signature the guest hints its claim's cells `c[0..8]` and the pieces `c[8..]` the rows
of `canonical_claim` and its callers read; the claim's cells are `c[0], c[1], c[2] + c[15], c[3],
…, c[7]` (`canonCells`), from which the check writes the claim (`lxRaw`, `spRaw`). Two `out_all` rows writing the same cells read the same input (V1 even with `val`,
Q1 odd), so `c[2]` and `c[3]`'s low bytes copy `P`; value reads range check the pieces; `c[4]`,
`c[5]` (leanXMSS) and `c[7]` are rebuilt from them and the claim's constant bytes.

* `lx_canon_claim`, `sp_canon_claim`: the rows and the rebuilds make `canonCells` a claim's.

An honest claim's hint passes them (`ClaimCanonHonest.lean`).

Everything is byte by byte (`cellByte`): a claim's cells are the bytes of its key and message and
constant bytes (`lx_cellByte`, `sp_cellByte`), so cells are a claim's exactly when their bytes have
that shape (`LxShape`, `SpShape`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak

@[expose] public section

/-! ## Bytes -/

section Bytes

theorem word00 : word 0 0 = 0 := rfl

theorem kAddSelf (a : K) : a + a = 0 := by
  change K.ofLane (a.lane ^^^ a.lane) = K.ofLane 0
  rw [UInt64.xor_self]

theorem cellByte_eq (x : E) {r : ℕ} (hr : r < 16) :
    cellByte x r = if r < 8 then byteOf x.c0.lane r else byteOf x.c1.lane (r - 8) := by
  unfold cellByte
  split_ifs with h
  · rw [show (⟨r / 8 % 2, by omega⟩ : Fin 3) = 0 from Fin.ext (by simp; omega), Nat.mod_eq_of_lt h]
    exact LeanVM.RpmVcv.wordBytes_getD _ _ h
  · rw [show (⟨r / 8 % 2, by omega⟩ : Fin 3) = 1 from Fin.ext (by simp; omega),
      show r % 8 = r - 8 by omega]
    exact LeanVM.RpmVcv.wordBytes_getD _ _ (by omega)

theorem cellByte_lo (x : E) {r : ℕ} (hr : r < 8) : cellByte x r = byteOf x.c0.lane r := by
  rw [cellByte_eq x (by omega)]; simp [hr]

theorem cellByte_hi (x : E) {r : ℕ} (h8 : 8 ≤ r) (hr : r < 16) :
    cellByte x r = byteOf x.c1.lane (r - 8) := by
  rw [cellByte_eq x hr]; simp [show ¬r < 8 by omega]

theorem eq_of_cellByte {x y : E} (hx : x.limb 2 = 0) (hy : y.limb 2 = 0)
    (h : ∀ r < 16, cellByte x r = cellByte y r) : x = y := by
  have h0 : x.c0.lane = y.c0.lane := eq_of_bytes fun k hk ↦ by
    rw [← cellByte_lo x hk, ← cellByte_lo y hk]; exact h k (by omega)
  have h1 : x.c1.lane = y.c1.lane := eq_of_bytes fun k hk ↦ by
    have := h (k + 8) (by omega)
    rwa [cellByte_hi x (by omega) (by omega), cellByte_hi y (by omega) (by omega), Nat.add_sub_cancel]
      at this
  obtain ⟨⟨a⟩, ⟨b⟩, c⟩ := x
  obtain ⟨⟨a'⟩, ⟨b'⟩, c'⟩ := y
  simp_all

theorem byteOf_shl16 (w : UInt64) {k : ℕ} (hk : k < 8) :
    byteOf (w <<< 16) k = if 2 ≤ k then byteOf w (k - 2) else 0 := by
  simpa using byteOf_shiftLeft' w 16 (by decide) (by decide) hk

theorem byteOf_shl32 (w : UInt64) {k : ℕ} (hk : k < 8) :
    byteOf (w <<< 32) k = if 4 ≤ k then byteOf w (k - 4) else 0 := by
  simpa using byteOf_shiftLeft' w 32 (by decide) (by decide) hk

theorem byteOf_shr16 (w : UInt64) {k : ℕ} (hk : k < 8) :
    byteOf (w >>> 16) k = if k + 2 < 8 then byteOf w (k + 2) else 0 := by
  simpa using byteOf_shiftRight' w 16 (by decide) (by decide) hk

theorem byteOf_shr32 (w : UInt64) {k : ℕ} (hk : k < 8) :
    byteOf (w >>> 32) k = if k + 4 < 8 then byteOf w (k + 4) else 0 := by
  simpa using byteOf_shiftRight' w 32 (by decide) (by decide) hk

theorem byteOf_shr48 (w : UInt64) {k : ℕ} (hk : k < 8) :
    byteOf (w >>> 48) k = if k + 6 < 8 then byteOf w (k + 6) else 0 := by
  simpa using byteOf_shiftRight' w 48 (by decide) (by decide) hk

/-- A slot tail's bytes past its first two are zero. -/
theorem byteOf_tail {w : UInt64} (h : w >>> 16 = 0) {k : ℕ} (h2 : 2 ≤ k) (hk : k < 8) :
    byteOf w k = 0 := by
  have := byteOf_shr16 w (k := k - 2) (by omega)
  rw [h, byteOf_zero, show k - 2 + 2 = k by omega] at this
  simpa [hk] using this.symm

/-- A value read's cell 4's high limb has zero low bytes. -/
theorem byteOf_lo32 {w : UInt64} (h : w &&& 0xFFFFFFFF = 0) {k : ℕ} (hk : k < 4) :
    byteOf w k = 0 := by
  have := congrArg (byteOf · k) h
  simp only [byteOf_and, byteOf_zero] at this
  interval_cases k <;> simpa using this

theorem byteOf_ff (k : ℕ) (hk : k < 8) :
    byteOf 0xffff k = if k < 2 then 255 else 0 := by
  interval_cases k <;> simp

theorem byteOf_ffffffff (k : ℕ) (hk : k < 8) :
    byteOf 0xffffffff k = if k < 4 then 255 else 0 := by
  interval_cases k <;> simp

end Bytes

/-! ## Products by the rows' constants -/

section Products

private theorem ofBits_toNat (w : UInt64) : K.ofBits w.toNat = K.ofLane w := by
  simp [K.ofBits]

/-- `x^s` times a word of `K` below `2^(64 - s)`. -/
theorem mul_x_pow {a : E} {s : ℕ} (hs : s < 64) (h1 : a.c1 = 0) (h2 : a.c2 = 0)
    (h0 : a.c0.lane.toNat < 2 ^ (64 - s)) :
    a * word (2 ^ s) 0 = E.ofLimbs (K.ofLane (a.c0.lane <<< s.toUInt64)) 0 0 := by
  obtain ⟨⟨w⟩, a1, a2⟩ := a
  simp only at h0 h1 h2 ⊢
  subst h1 h2
  have hm : 2 ^ s * w.toNat < 2 ^ 64 := by
    calc 2 ^ s * w.toNat < 2 ^ s * 2 ^ (64 - s) := Nat.mul_lt_mul_of_pos_left h0 (by positivity)
      _ = 2 ^ 64 := by rw [← pow_add]; congr 1; omega
  have hk : K.ofLane w * K.ofBits (2 ^ s) = K.ofLane (w <<< s.toUInt64) := by
    rw [mul_comm, ← ofBits_toNat w, ofBits_two_pow_mul hm, ← ofBits_toNat (w <<< _)]
    congr 1
    rw [UInt64.toNat_shiftLeft, Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega),
      Nat.mod_eq_of_lt hs, Nat.shiftLeft_eq, mul_comm, Nat.mod_eq_of_lt (by rwa [mul_comm])]
  rw [show (⟨⟨w⟩, 0, 0⟩ : E) = ofK (K.ofLane w) from rfl, show word (2 ^ s) 0 = ofK (K.ofBits (2 ^ s)) from rfl,
    ← ofK_mul, hk, ofK_eq_ofLimbs]

/-- `y⁻¹ = y² + 1`. -/
theorem yInvW_eq : yInvW = y⁻¹ := by rw [Value.y_inv]; decide

/-- `y`. -/
theorem yTowerW_eq : yTowerW = y := by rw [Value.y_eq]; decide

/-- `(0, a, 0) · y⁻¹ = a`. -/
theorem mul_yInvW {a : E} (h0 : a.c0 = 0) (h2 : a.c2 = 0) : a * yInvW = E.ofLimbs a.c1 0 0 := by
  obtain ⟨a0, a1, a2⟩ := a
  simp only at h0 h2
  subst h0 h2
  rw [yInvW_eq, show (⟨0, a1, 0⟩ : E) = E.ofLimbs 0 a1 0 from rfl, Value.ofLimbs_mul_y_inv, zero_add]

/-- `a · y = (0, a, 0)` for `a` in `K`. -/
theorem mul_yTowerW {a : E} (h1 : a.c1 = 0) (h2 : a.c2 = 0) : a * yTowerW = E.ofLimbs 0 a.c0 0 := by
  obtain ⟨a0, a1, a2⟩ := a
  simp only at h1 h2
  subst h1 h2
  rw [yTowerW_eq, show (⟨a0, 0, 0⟩ : E) = E.ofLimbs a0 0 0 from rfl, Value.ofLimbs_mul_y, add_zero]

/-- `HI32_X16`'s limbs: `x^-16 · y⁻¹`. -/
private theorem hi32x16W_eq : hi32x16W = y⁻¹ * ofK hi32x16W.c0 := by
  rw [Value.y_inv, ofK_eq_ofLimbs, mul_limbs]; decide
private theorem hi32x16W_inv : K.ofBits (2 ^ 16) * hi32x16W.c0 = 1 := by decide

/-- `(0, x^16 t, 0) · HI32_X16 = t`: a value read's cell 4 brought down to bit 16. -/
theorem mul_hi32x16W {a : E} (h0 : a.c0 = 0) (h2 : a.c2 = 0) (h16 : a.c1.lane.toNat % 2 ^ 16 = 0) :
    a * hi32x16W = E.ofLimbs (K.ofLane (a.c1.lane >>> 16)) 0 0 := by
  set t := a.c1.lane.toNat / 2 ^ 16
  have ht : a.c1.lane.toNat = 2 ^ 16 * t := by omega
  have hlt : 2 ^ 16 * t < 2 ^ 64 := ht ▸ a.c1.lane.toNat_lt
  have ha : a.c1 = K.ofBits (2 ^ 16) * K.ofBits t := by
    rw [ofBits_two_pow_mul hlt, ← ht, ofBits_toNat]
  have hs : K.ofBits t = K.ofLane (a.c1.lane >>> 16) := by
    rw [← ofBits_toNat]
    congr 1
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  have hp : a.c1 * hi32x16W.c0 = K.ofLane (a.c1.lane >>> 16) := by
    calc a.c1 * hi32x16W.c0 = K.ofBits t * (K.ofBits (2 ^ 16) * hi32x16W.c0) := by rw [ha]; ring
      _ = _ := by rw [hi32x16W_inv, mul_one, hs]
  rw [hi32x16W_eq, ← mul_assoc, ← yInvW_eq, mul_yInvW h0 h2, Value.ofLimbs_mul_ofK, hp, zero_mul]

end Products

/-! ## A claim's cells, byte by byte -/

section Template

private theorem getD_app (l l' : List UInt8) (j : ℕ) :
    (l ++ l').getD j 0 = if j < l.length then l.getD j 0 else l'.getD (j - l.length) 0 := by
  split_ifs with h
  · exact getD_append_left' h
  · exact getD_append_right' (by omega)

private theorem getD_rep (n j : ℕ) : (List.replicate n (0 : UInt8)).getD j 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl

theorem byteOf_leLane (B : List UInt8) (l : ℕ) {k : ℕ} (hk : k < 8) :
    byteOf (littleEndianLane B l) k = B.getD (8 * l + k) 0 := by
  rw [← LeanVM.RpmVcv.wordBytes_leLane_getD B l k hk, LeanVM.RpmVcv.wordBytes_getD _ _ hk]
  rfl

/-- Byte `r` of two lanes of bytes as a cell. -/
theorem cellByte_lanes (B : List UInt8) (l l' : ℕ) {r : ℕ} (hr : r < 16) :
    cellByte (E.ofLimbs (K.ofLane (littleEndianLane B l)) (K.ofLane (littleEndianLane B l')) 0) r =
      if r < 8 then B.getD (8 * l + r) 0 else B.getD (8 * l' + (r - 8)) 0 := by
  rw [cellByte_eq _ hr]
  split_ifs with h
  · exact byteOf_leLane B l h
  · exact byteOf_leLane B l' (by omega)

/-- **A claim's cells, byte by byte** (`Node.packedClaimCells`): cells `0` and `1` `p`'s bytes,
cells `2` to `4` the block's from byte `16`, cells `5` to `7` its bytes from lane `m`. -/
theorem packed_cellByte (p x : List UInt8) (m : ℕ) (hp : p.length = 18) (hx : x.length < rate)
    {a r : ℕ} (ha : a < 8) (hr : r < 16) :
    cellByte ((Node.packedClaimCells p x m).getD a 0) r =
      if a < 2 then p.getD (16 * a + r) 0
      else if a < 5 then (padBlock x).getD (16 * a - 16 + r) 0
      else (padBlock x).getD (8 * m + 16 * (a - 5) + r) 0 := by
  have h3 : (0 : K) = K.ofLane (littleEndianLane p 3) := by
    show K.ofLane 0 = _
    congr 1
    exact (eq_of_bytes fun k hk ↦ by
      simp [byteOf_leLane p 3 hk, List.getElem?_eq_none (show p.length ≤ 24 + k by omega)]).symm
  have hb : (if x.length < rate then padBlock x else x) = padBlock x := ite_eq_left_of_eq_true _ _ (eq_true hx)
  interval_cases a <;>
    simp only [Node.packedClaimCells, hb, List.getD_cons_zero, List.getD_cons_succ] <;>
    first
    | (rw [cellByte_lanes _ _ _ hr]; split_ifs <;> first | omega | rfl | (congr 1; omega))
    | (rw [show E.ofLimbs (K.ofLane (littleEndianLane p 2)) 0 0 =
          E.ofLimbs (K.ofLane (littleEndianLane p 2)) (K.ofLane (littleEndianLane p 3)) 0 by rw [← h3],
        cellByte_lanes _ _ _ hr]; split_ifs <;> first | omega | rfl | (congr 1; omega))

/-- leanXMSS's framing before the message: `0`, `len(ctx)`, `ctx`. -/
def lxFrame : List UInt8 := [0, UInt8.ofNat LeanXmss.context.length] ++ LeanXmss.context

/-- **leanXMSS's claim block**, byte `j`, from its `P`, root and message bytes. -/
def lxBlk (P R M : ℕ → UInt8) (j : ℕ) : UInt8 :=
  (if j < 18 then 0 else if j < 36 then P (j - 18) else if j < 54 then R (j - 36)
    else if j < 82 then lxFrame.getD (j - 54) 0 else if j < 118 then M (j - 82) else 0) ^^^
    (if j = 122 then 1 else 0) ^^^ (if j = 135 then 0x80 else 0)

/-- leanSPHINCS's framing before the message. -/
def spFrame : List UInt8 := Sphincs.messageFrame

/-- **leanSPHINCS's claim block**, byte `j`. -/
def spBlk (P R M : ℕ → UInt8) (j : ℕ) : UInt8 :=
  (if j < 18 then 0 else if j < 36 then P (j - 18) else if j < 54 then R (j - 36)
    else if j < 96 then spFrame.getD (j - 54) 0 else if j < 132 then M (j - 96) else 0) ^^^
    (if j = 132 then 1 else 0) ^^^ (if j = 135 then 0x80 else 0)

private theorem le18_zero : HashSig.littleEndianBytes 18 0 = List.replicate 18 0 := by decide
private theorem be4_zero : HashSig.bigEndian 4 0 = List.replicate 4 0 := by decide
private theorem length_lxFrame : lxFrame.length = 28 := by decide
private theorem length_spFrame : spFrame.length = 42 := by decide

set_option linter.unusedSimpArgs false in
theorem lx_block (f : LeanXmss.PublicKeyFields) (M : HashSig.Message) (j : ℕ) :
    (padBlock (LeanXmss.digestInput 0 f.parameter f.root M ⟨0, by decide⟩)).getD j 0 =
      lxBlk (fun k ↦ (HashSig.littleEndianBytes 18 f.parameter).getD k 0)
        (fun k ↦ (HashSig.littleEndianBytes 18 f.root).getD k 0) (fun k ↦ M.bytes.toList.getD k 0) j := by
  have hx : LeanXmss.digestInput 0 f.parameter f.root M ⟨0, by decide⟩ =
      List.replicate 18 0 ++ (HashSig.littleEndianBytes 18 f.parameter ++
        (HashSig.littleEndianBytes 18 f.root ++ (lxFrame ++ (M.bytes.toList ++ List.replicate 4 0)))) := by
    simp only [LeanXmss.digestInput, LeanXmss.framedMessage, lxFrame, List.append_assoc]
    rfl
  have l1 : (HashSig.littleEndianBytes 18 f.parameter).length = 18 := HashSig.length_littleEndianBytes _ _
  have l2 : (HashSig.littleEndianBytes 18 f.root).length = 18 := HashSig.length_littleEndianBytes _ _
  have l3 : M.bytes.toList.length = 36 := by simp
  have hl : (LeanXmss.digestInput 0 f.parameter f.root M ⟨0, by decide⟩).length = 122 := by
    rw [hx]; simp [length_lxFrame, l1, l2]
  by_cases hj : j < 136
  · rw [getD_padBlock _ (by rw [hl]; decide) (by rw [rate]; exact hj), hl, hx]
    clear hx hl
    simp only [getD_app, List.length_replicate, l1, l2, l3, length_lxFrame, getD_rep, lxBlk, rate,
      Nat.sub_sub, Nat.reduceAdd, Nat.reduceSub]
    rcases (show (j < 18) ∨ (18 ≤ j ∧ j < 36) ∨ (36 ≤ j ∧ j < 54) ∨ (54 ≤ j ∧ j < 82) ∨ (82 ≤ j ∧ j < 118) ∨ (118 ≤ j) by omega) with h | h | h | h | h | h
    · simp only [show (j < 18) = True by simp only [eq_iff_iff, iff_true, iff_false]; omega, ↓reduceIte]
      by_cases h1 : j = 122 <;> by_cases h2 : j = 135 <;> first | omega | simp [h1, h2]
    · simp only [show (j < 18) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j - 18 < 18) = True by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j < 36) = True by simp only [eq_iff_iff, iff_true, iff_false]; omega, ↓reduceIte]
      by_cases h1 : j = 122 <;> by_cases h2 : j = 135 <;> first | omega | simp [h1, h2]
    · simp only [show (j < 18) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j - 18 < 18) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j - 36 < 18) = True by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j < 36) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j < 54) = True by simp only [eq_iff_iff, iff_true, iff_false]; omega, ↓reduceIte]
      by_cases h1 : j = 122 <;> by_cases h2 : j = 135 <;> first | omega | simp [h1, h2]
    · simp only [show (j < 18) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j - 18 < 18) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j - 36 < 18) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j - 54 < 28) = True by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j < 36) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j < 54) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j < 82) = True by simp only [eq_iff_iff, iff_true, iff_false]; omega, ↓reduceIte]
      by_cases h1 : j = 122 <;> by_cases h2 : j = 135 <;> first | omega | simp [h1, h2]
    · simp only [show (j < 18) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j - 18 < 18) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j - 36 < 18) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j - 54 < 28) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j - 82 < 36) = True by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j < 36) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j < 54) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j < 82) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j < 118) = True by simp only [eq_iff_iff, iff_true, iff_false]; omega, ↓reduceIte]
      by_cases h1 : j = 122 <;> by_cases h2 : j = 135 <;> first | omega | simp [h1, h2]
    · simp only [show (j < 18) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j - 18 < 18) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j - 36 < 18) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j - 54 < 28) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j - 82 < 36) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j < 36) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j < 54) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j < 82) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j < 118) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, ↓reduceIte]
      by_cases h1 : j = 122 <;> by_cases h2 : j = 135 <;> first | omega | simp [h1, h2]
  · rw [getD_of_length_le (by rw [length_padBlock _ (by rw [hl]; decide)]; rw [rate]; omega)]
    simp only [lxBlk]
    split_ifs <;> first | omega | rfl

set_option linter.unusedSimpArgs false in
theorem sp_block (pk : List UInt8) (M : List UInt8) (hpk : pk.length = 36) (hM : M.length = 36) (j : ℕ) :
    (padBlock (Sphincs.messageDigestInput (List.replicate 18 0) (pk.take 18) (pk.drop 18) M)).getD j 0 =
      spBlk (fun k ↦ (pk.take 18).getD k 0) (fun k ↦ (pk.drop 18).getD k 0) (fun k ↦ M.getD k 0) j := by
  have hx : Sphincs.messageDigestInput (List.replicate 18 0) (pk.take 18) (pk.drop 18) M =
      List.replicate 18 0 ++ (pk.take 18 ++ (pk.drop 18 ++ (spFrame ++ M))) := by
    simp only [Sphincs.messageDigestInput, spFrame, List.append_assoc]
  have hl : (Sphincs.messageDigestInput (List.replicate 18 0) (pk.take 18) (pk.drop 18) M).length = 132 := by
    rw [hx]; simp [length_spFrame, hpk, hM]
  by_cases hj : j < 136
  · rw [getD_padBlock _ (by rw [hl]; decide) (by rw [rate]; exact hj), hl, hx]
    have l1 : (pk.take 18).length = 18 := by simp [hpk]
    have l2 : (pk.drop 18).length = 18 := by simp [hpk]
    clear hx hl
    simp only [getD_app, List.length_replicate, l1, l2, hM, length_spFrame, getD_rep, spBlk, rate,
      Nat.sub_sub, Nat.reduceAdd, Nat.reduceSub]
    rcases (show (j < 18) ∨ (18 ≤ j ∧ j < 36) ∨ (36 ≤ j ∧ j < 54) ∨ (54 ≤ j ∧ j < 96) ∨ (96 ≤ j ∧ j < 132) ∨ (132 ≤ j) by omega) with h | h | h | h | h | h
    · simp only [show (j < 18) = True by simp only [eq_iff_iff, iff_true, iff_false]; omega, ↓reduceIte]
      by_cases h1 : j = 132 <;> by_cases h2 : j = 135 <;> first | omega | simp [h1, h2]
    · simp only [show (j < 18) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j - 18 < 18) = True by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j < 36) = True by simp only [eq_iff_iff, iff_true, iff_false]; omega, ↓reduceIte]
      by_cases h1 : j = 132 <;> by_cases h2 : j = 135 <;> first | omega | simp [h1, h2]
    · simp only [show (j < 18) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j - 18 < 18) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j - 36 < 18) = True by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j < 36) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j < 54) = True by simp only [eq_iff_iff, iff_true, iff_false]; omega, ↓reduceIte]
      by_cases h1 : j = 132 <;> by_cases h2 : j = 135 <;> first | omega | simp [h1, h2]
    · simp only [show (j < 18) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j - 18 < 18) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j - 36 < 18) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j - 54 < 42) = True by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j < 36) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j < 54) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j < 96) = True by simp only [eq_iff_iff, iff_true, iff_false]; omega, ↓reduceIte]
      by_cases h1 : j = 132 <;> by_cases h2 : j = 135 <;> first | omega | simp [h1, h2]
    · simp only [show (j < 18) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j - 18 < 18) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j - 36 < 18) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j - 54 < 42) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j - 96 < 36) = True by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j < 36) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j < 54) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j < 96) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j < 132) = True by simp only [eq_iff_iff, iff_true, iff_false]; omega, ↓reduceIte]
      by_cases h1 : j = 132 <;> by_cases h2 : j = 135 <;> first | omega | simp [h1, h2]
    · simp only [show (j < 18) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j - 18 < 18) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j - 36 < 18) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j - 54 < 42) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j - 96 < 36) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j < 36) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j < 54) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j < 96) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, show (j < 132) = False by simp only [eq_iff_iff, iff_true, iff_false]; omega, ↓reduceIte]
      rw [getD_of_length_le (show M.length ≤ j - 96 by omega)]
      by_cases h1 : j = 132 <;> by_cases h2 : j = 135 <;> first | omega | simp [h1, h2]
  · rw [getD_of_length_le (by rw [length_padBlock _ (by rw [hl]; decide)]; rw [rate]; omega)]
    simp only [spBlk]
    split_ifs <;> first | omega | rfl

end Template

/-! ## A claim's cells and their shape -/

section Claims

/-- **A leanXMSS claim's cells' byte `i`** (cell `i / 16`, byte `i % 16`), from its `P`, root and
message bytes: `P` at bytes `0` to `18`, then the block from its byte `16` at byte `32`, from its
byte `80` at byte `80`. -/
def lxTpl (P R M : ℕ → UInt8) (i : ℕ) : UInt8 :=
  if i < 18 then P i else if i < 32 then 0 else if i < 80 then lxBlk P R M (i - 16) else lxBlk P R M i

/-- **A leanSPHINCS claim's cells' byte `i`**: the block from its byte `96` at byte `80`. -/
def spTpl (P R M : ℕ → UInt8) (i : ℕ) : UInt8 :=
  if i < 18 then P i else if i < 32 then 0 else if i < 80 then spBlk P R M (i - 16) else spBlk P R M (i + 16)

theorem length_lxIn (f : LeanXmss.PublicKeyFields) (M : HashSig.Message) :
    (LeanXmss.digestInput 0 f.parameter f.root M ⟨0, by decide⟩).length = 122 := by
  have l18 : ∀ v : BitVec (8 * 18), (HashSig.littleEndianBytes 18 v).length = 18 :=
    fun v ↦ HashSig.length_littleEndianBytes 18 v
  simp [LeanXmss.digestInput, LeanXmss.framedMessage, LeanXmss.context, l18,
    HashSig.length_littleEndianBytes_digest, HashSig.bigEndian]

theorem lx_cellByte (cl : Node.LeanXmssClaim) {a r : ℕ} (ha : a < 8) (hr : r < 16) :
    cellByte (cl.cells.getD a 0) r =
      lxTpl (fun k ↦ (HashSig.littleEndianBytes 18 cl.1.fields.parameter).getD k 0)
        (fun k ↦ (HashSig.littleEndianBytes 18 cl.1.fields.root).getD k 0) (fun k ↦ cl.2.bytes.toList.getD k 0)
        (16 * a + r) := by
  have hp : (HashSig.littleEndianBytes 18 cl.1.fields.parameter).length = 18 := HashSig.length_littleEndianBytes _ _
  rw [Node.LeanXmssClaim.cells, packed_cellByte _ _ _ hp (by rw [length_lxIn]; decide) ha hr, lx_block, lx_block]
  unfold lxTpl
  interval_cases a <;> split_ifs <;> first | omega | rfl | (congr 1; omega) | exact getD_of_length_le (by omega)

theorem sp_cellByte (cl : Node.LeanSphincsClaim) {a r : ℕ} (ha : a < 8) (hr : r < 16) :
    cellByte (cl.cells.getD a 0) r =
      spTpl (fun k ↦ (cl.1.bytes.toList.take 18).getD k 0) (fun k ↦ (cl.1.bytes.toList.drop 18).getD k 0)
        (fun k ↦ cl.2.bytes.toList.getD k 0) (16 * a + r) := by
  have hp : (cl.1.bytes.toList.take 18).length = 18 := by simp
  have hl : (Sphincs.messageDigestInput (List.replicate 18 0) (cl.1.bytes.toList.take 18)
      (cl.1.bytes.toList.drop 18) cl.2.bytes.toList).length = 132 := by
    simp [Sphincs.messageDigestInput, Sphincs.messageFrame, Sphincs.contextString]
  rw [Node.LeanSphincsClaim.cells, packed_cellByte _ _ _ hp (by rw [hl]; decide) ha hr, sp_block _ _ (by simp) (by simp),
    sp_block _ _ (by simp) (by simp)]
  unfold spTpl
  interval_cases a <;> split_ifs <;> first | omega | rfl | (congr 1; omega) | exact getD_of_length_le (by omega)

/-- leanXMSS's constant bytes: the block of zero data. -/
def lxBlk0 : ℕ → UInt8 := lxBlk (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)

/-- leanSPHINCS's constant bytes. -/
def spBlk0 : ℕ → UInt8 := spBlk (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)

/-- **`P`'s copies in claim cells** `h0` to `h3`: `h1`'s bytes past `P`'s last two zero; `h2` two zero
bytes then `P[0..14]`; `h3`'s bytes `0` to `3` `P[14..18]`. -/
def PShape (h0 h1 h2 h3 : E) : Prop :=
  (∀ r, 2 ≤ r → r < 16 → cellByte h1 r = 0) ∧
  (∀ r < 16, cellByte h2 r = if r < 2 then 0 else cellByte h0 (r - 2)) ∧
  (∀ r < 4, cellByte h3 r = if r < 2 then cellByte h0 (14 + r) else cellByte h1 (r - 2))

/-- **The shape of a leanXMSS claim's cells**: `PShape`, and FRAME's and the padding's bytes in cells
`4`, `5` and `7`. -/
def LxShape (h0 h1 h2 h3 h4 h5 h7 : E) : Prop :=
  PShape h0 h1 h2 h3 ∧ (∀ r, 6 ≤ r → r < 16 → cellByte h4 r = lxBlk0 (48 + r)) ∧
    (∀ r < 2, cellByte h5 r = lxBlk0 (80 + r)) ∧ (∀ r, 6 ≤ r → r < 16 → cellByte h7 r = lxBlk0 (112 + r))

/-- **The shape of a leanSPHINCS claim's cells**: `PShape`, and FRAME's and the padding's bytes in
cells `4` and `7`. -/
def SpShape (h0 h1 h2 h3 h4 h7 : E) : Prop :=
  PShape h0 h1 h2 h3 ∧ (∀ r, 6 ≤ r → r < 16 → cellByte h4 r = spBlk0 (48 + r)) ∧
    (∀ r, 4 ≤ r → r < 16 → cellByte h7 r = spBlk0 (128 + r))

/-! The guest's constant cells are the claims' constant bytes. -/

theorem lxD3Frame_byte : ∀ r < 16, cellByte lxD3Frame r = if r < 6 then 0 else lxBlk0 (48 + r) := by decide
theorem lxM0Frame_byte : ∀ r < 16, cellByte lxM0Frame r = if r < 2 then lxBlk0 (80 + r) else 0 := by decide
theorem lxPad7_byte : ∀ r < 16, cellByte lxPad7 r = if r < 6 then 0 else lxBlk0 (112 + r) := by decide
theorem spD3Frame_byte : ∀ r < 16, cellByte spD3Frame r = if r < 6 then 0 else spBlk0 (48 + r) := by decide
theorem spPad7_byte : ∀ r < 16, cellByte spPad7 r = if r < 4 then 0 else spBlk0 (128 + r) := by decide

private theorem bytesVector_toList' {n : ℕ} {L : List UInt8} (h : L.length = n) :
    (Node.bytesVector n L).toList = L := by
  apply List.ext_getElem (by simp [h])
  intro i _ h2
  simp [Node.bytesVector, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem cellsBytesRange_getD (H : List E) {a b k : ℕ} (hk : k < b - a) :
    (Node.cellsBytesRange H a b).getD k 0 = cellByte (H.getD ((a + k) / 16) 0) ((a + k) % 16) := by
  have h1 : (Node.cellsBytesRange H a b).getD k 0 = (cellsBytes H).getD (a + k) 0 := by
    simp only [Node.cellsBytesRange, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hk,
      ↓reduceIte]
    rfl
  rw [h1, getD_cellsBytes]

private theorem length_cellsBytesRange {H : List E} (hl : H.length = 8) {a b : ℕ} (hb : b ≤ 128) :
    (Node.cellsBytesRange H a b).length = b - a := by
  have : (H.flatMap fun c ↦ K.toBytes (c.limb 0) ++ K.toBytes (c.limb 1)).length = 128 := by
    rw [show (H.flatMap fun c ↦ K.toBytes (c.limb 0) ++ K.toBytes (c.limb 1)) = cellsBytes H from rfl,
      length_cellsBytes, hl]
  simp only [Node.cellsBytesRange, List.length_take, List.length_drop, this]
  omega

theorem lx_ofCells_data {H : List E} (hl : H.length = 8) :
    HashSig.littleEndianBytes 18 (Node.LeanXmssClaim.ofCells H).1.fields.parameter = Node.cellsBytesRange H 0 18 ∧
    HashSig.littleEndianBytes 18 (Node.LeanXmssClaim.ofCells H).1.fields.root = Node.cellsBytesRange H 52 70 ∧
    (Node.LeanXmssClaim.ofCells H).2.bytes.toList = Node.cellsBytesRange H 82 118 := by
  have l1 := length_cellsBytesRange hl (a := 0) (b := 18) (by omega)
  have l2 := length_cellsBytesRange hl (a := 52) (b := 70) (by omega)
  have l3 := length_cellsBytesRange hl (a := 82) (b := 118) (by omega)
  have hv := bytesVector_toList' (n := 36)
    (L := Node.cellsBytesRange H 52 70 ++ Node.cellsBytesRange H 0 18) (by simp [l1, l2])
  refine ⟨?_, ?_, bytesVector_toList' l3⟩
  · simp only [Node.LeanXmssClaim.ofCells, LeanXmss.PublicKey.fields, hv, List.drop_left' l2]
    exact HashSig.littleEndianBytes_ofLittleEndianBytes l1
  · simp only [Node.LeanXmssClaim.ofCells, LeanXmss.PublicKey.fields, hv, List.take_left' l2]
    exact HashSig.littleEndianBytes_ofLittleEndianBytes l2

theorem sp_ofCells_data {H : List E} (hl : H.length = 8) :
    (Node.LeanSphincsClaim.ofCells H).1.bytes.toList.take 18 = Node.cellsBytesRange H 0 18 ∧
    (Node.LeanSphincsClaim.ofCells H).1.bytes.toList.drop 18 = Node.cellsBytesRange H 52 70 ∧
    (Node.LeanSphincsClaim.ofCells H).2.bytes.toList = Node.cellsBytesRange H 80 116 := by
  have l1 := length_cellsBytesRange hl (a := 0) (b := 18) (by omega)
  have l2 := length_cellsBytesRange hl (a := 52) (b := 70) (by omega)
  have l3 := length_cellsBytesRange hl (a := 80) (b := 116) (by omega)
  have hv := bytesVector_toList' (n := 36)
    (L := Node.cellsBytesRange H 0 18 ++ Node.cellsBytesRange H 52 70) (by simp [l1, l2])
  refine ⟨?_, ?_, bytesVector_toList' l3⟩
  · simp only [Node.LeanSphincsClaim.ofCells, hv, List.take_left' l1]
  · simp only [Node.LeanSphincsClaim.ofCells, hv, List.drop_left' l1]

private theorem getElem_eq_getD (L : List E) {n : ℕ} (h : n < L.length) : L[n] = L.getD n 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- A word of a list whose words have zero top limbs has a zero top limb. -/
theorem limb2_getD {L : List E} (h : ∀ c ∈ L, c.limb 2 = 0) (a : ℕ) : (L.getD a 0).limb 2 = 0 := by
  rw [List.getD_eq_getElem?_getD]
  cases hx : L[a]? with
  | none => exact limb_zero 2
  | some c => exact h c (List.mem_of_getElem? hx)

/-- A claim's cells have zero top limbs. -/
theorem packedClaimCells_limb2 (p x : List UInt8) (m : ℕ) : ∀ c ∈ Node.packedClaimCells p x m, c.limb 2 = 0 := by
  simp [Node.packedClaimCells]

/-- **Cells of a leanXMSS claim's shape are a claim's**: the claim read from them has them as its
cells. -/
theorem lx_of_shape {h0 h1 h2 h3 h4 h5 h6 h7 : E} (hs : LxShape h0 h1 h2 h3 h4 h5 h7)
    (ht : ∀ c ∈ [h0, h1, h2, h3, h4, h5, h6, h7], c.limb 2 = 0) :
    (Node.LeanXmssClaim.ofCells [h0, h1, h2, h3, h4, h5, h6, h7]).cells = [h0, h1, h2, h3, h4, h5, h6, h7] := by
  obtain ⟨⟨s1, s2, s3⟩, s4, s5, s7⟩ := hs
  obtain ⟨dP, dR, dM⟩ := lx_ofCells_data (H := [h0, h1, h2, h3, h4, h5, h6, h7]) rfl
  apply List.ext_getElem (by simp [Node.LeanXmssClaim.cells, Node.packedClaimCells])
  intro a h1' h2'
  rw [getElem_eq_getD _ h1', getElem_eq_getD _ h2']
  refine eq_of_cellByte (limb2_getD (packedClaimCells_limb2 _ _ _) a) (limb2_getD ht a) fun r hr => ?_
  have ha : a < 8 := by simpa using h2'
  rw [lx_cellByte _ ha hr, dP, dR, dM]
  have eP : ∀ k < 18, (Node.cellsBytesRange [h0, h1, h2, h3, h4, h5, h6, h7] 0 18).getD k 0 =
      cellByte ([h0, h1, h2, h3, h4, h5, h6, h7].getD ((0 + k) / 16) 0) ((0 + k) % 16) := fun k hk ↦ cellsBytesRange_getD _ (by omega)
  have eR : ∀ k < 18, (Node.cellsBytesRange [h0, h1, h2, h3, h4, h5, h6, h7] 52 70).getD k 0 =
      cellByte ([h0, h1, h2, h3, h4, h5, h6, h7].getD ((52 + k) / 16) 0) ((52 + k) % 16) := fun k hk ↦ cellsBytesRange_getD _ (by omega)
  have eM : ∀ k < 36, (Node.cellsBytesRange [h0, h1, h2, h3, h4, h5, h6, h7] 82 118).getD k 0 =
      cellByte ([h0, h1, h2, h3, h4, h5, h6, h7].getD ((82 + k) / 16) 0) ((82 + k) % 16) := fun k hk ↦ cellsBytesRange_getD _ (by omega)
  interval_cases a <;> interval_cases r <;>
    simp [-List.getD_eq_getElem?_getD, List.getD_cons_succ, List.getD_cons_zero, lxTpl, lxBlk, lxBlk0, eP, eR, eM, s1, s2, s3, s4, s5, s7]

/-- **Cells of a leanSPHINCS claim's shape are a claim's.** -/
theorem sp_of_shape {h0 h1 h2 h3 h4 h5 h6 h7 : E} (hs : SpShape h0 h1 h2 h3 h4 h7)
    (ht : ∀ c ∈ [h0, h1, h2, h3, h4, h5, h6, h7], c.limb 2 = 0) :
    (Node.LeanSphincsClaim.ofCells [h0, h1, h2, h3, h4, h5, h6, h7]).cells = [h0, h1, h2, h3, h4, h5, h6, h7] := by
  obtain ⟨⟨s1, s2, s3⟩, s4, s7⟩ := hs
  obtain ⟨dP, dR, dM⟩ := sp_ofCells_data (H := [h0, h1, h2, h3, h4, h5, h6, h7]) rfl
  apply List.ext_getElem (by simp [Node.LeanSphincsClaim.cells, Node.packedClaimCells])
  intro a h1' h2'
  rw [getElem_eq_getD _ h1', getElem_eq_getD _ h2']
  refine eq_of_cellByte (limb2_getD (packedClaimCells_limb2 _ _ _) a) (limb2_getD ht a) fun r hr => ?_
  have ha : a < 8 := by simpa using h2'
  rw [sp_cellByte _ ha hr, dP, dR, dM]
  have eP : ∀ k < 18, (Node.cellsBytesRange [h0, h1, h2, h3, h4, h5, h6, h7] 0 18).getD k 0 =
      cellByte ([h0, h1, h2, h3, h4, h5, h6, h7].getD ((0 + k) / 16) 0) ((0 + k) % 16) := fun k hk ↦ cellsBytesRange_getD _ (by omega)
  have eR : ∀ k < 18, (Node.cellsBytesRange [h0, h1, h2, h3, h4, h5, h6, h7] 52 70).getD k 0 =
      cellByte ([h0, h1, h2, h3, h4, h5, h6, h7].getD ((52 + k) / 16) 0) ((52 + k) % 16) := fun k hk ↦ cellsBytesRange_getD _ (by omega)
  have eM : ∀ k < 36, (Node.cellsBytesRange [h0, h1, h2, h3, h4, h5, h6, h7] 80 116).getD k 0 =
      cellByte ([h0, h1, h2, h3, h4, h5, h6, h7].getD ((80 + k) / 16) 0) ((80 + k) % 16) := fun k hk ↦ cellsBytesRange_getD _ (by omega)
  interval_cases a <;> interval_cases r <;>
    simp [-List.getD_eq_getElem?_getD, List.getD_cons_succ, List.getD_cons_zero, spTpl, spBlk, spBlk0, eP, eR, eM, s1, s2, s3, s4, s7]

/-- **A leanXMSS claim's cells have its shape.** -/
theorem lx_shape_of_cells {cl : Node.LeanXmssClaim} {h0 h1 h2 h3 h4 h5 h6 h7 : E}
    (h : cl.cells = [h0, h1, h2, h3, h4, h5, h6, h7]) : LxShape h0 h1 h2 h3 h4 h5 h7 := by
  obtain ⟨P, R, M, T⟩ : ∃ P R M, ∀ a < 8, ∀ r < 16,
      cellByte ([h0, h1, h2, h3, h4, h5, h6, h7].getD a 0) r = lxTpl P R M (16 * a + r) :=
    ⟨_, _, _, fun a ha r hr ↦ h ▸ lx_cellByte cl ha hr⟩
  have T0 : ∀ r < 16, cellByte h0 r = lxTpl P R M r := fun r hr ↦ by simpa using T 0 (by omega) r hr
  have T1 : ∀ r < 16, cellByte h1 r = lxTpl P R M (16 + r) := fun r hr ↦ by simpa using T 1 (by omega) r hr
  have T2 : ∀ r < 16, cellByte h2 r = lxTpl P R M (32 + r) := fun r hr ↦ by simpa using T 2 (by omega) r hr
  have T3 : ∀ r < 16, cellByte h3 r = lxTpl P R M (48 + r) := fun r hr ↦ by simpa using T 3 (by omega) r hr
  have T4 : ∀ r < 16, cellByte h4 r = lxTpl P R M (64 + r) := fun r hr ↦ by simpa using T 4 (by omega) r hr
  have T5 : ∀ r < 16, cellByte h5 r = lxTpl P R M (80 + r) := fun r hr ↦ by simpa using T 5 (by omega) r hr
  have T7 : ∀ r < 16, cellByte h7 r = lxTpl P R M (112 + r) := fun r hr ↦ by simpa using T 7 (by omega) r hr
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro r h2 hr; interval_cases r <;> simp [T1, lxTpl]
  · intro r hr; interval_cases r <;> simp [T0, T2, lxTpl, lxBlk]
  · intro r hr; interval_cases r <;> simp [T0, T1, T3, lxTpl, lxBlk]
  · intro r h6 hr; interval_cases r <;> simp [T4, lxTpl, lxBlk, lxBlk0]
  · intro r hr; interval_cases r <;> simp [T5, lxTpl, lxBlk, lxBlk0]
  · intro r h6 hr; interval_cases r <;> simp [T7, lxTpl, lxBlk, lxBlk0]

/-- **A leanSPHINCS claim's cells have its shape.** -/
theorem sp_shape_of_cells {cl : Node.LeanSphincsClaim} {h0 h1 h2 h3 h4 h5 h6 h7 : E}
    (h : cl.cells = [h0, h1, h2, h3, h4, h5, h6, h7]) : SpShape h0 h1 h2 h3 h4 h7 := by
  obtain ⟨P, R, M, T⟩ : ∃ P R M, ∀ a < 8, ∀ r < 16,
      cellByte ([h0, h1, h2, h3, h4, h5, h6, h7].getD a 0) r = spTpl P R M (16 * a + r) :=
    ⟨_, _, _, fun a ha r hr ↦ h ▸ sp_cellByte cl ha hr⟩
  have T0 : ∀ r < 16, cellByte h0 r = spTpl P R M r := fun r hr ↦ by simpa using T 0 (by omega) r hr
  have T1 : ∀ r < 16, cellByte h1 r = spTpl P R M (16 + r) := fun r hr ↦ by simpa using T 1 (by omega) r hr
  have T2 : ∀ r < 16, cellByte h2 r = spTpl P R M (32 + r) := fun r hr ↦ by simpa using T 2 (by omega) r hr
  have T3 : ∀ r < 16, cellByte h3 r = spTpl P R M (48 + r) := fun r hr ↦ by simpa using T 3 (by omega) r hr
  have T4 : ∀ r < 16, cellByte h4 r = spTpl P R M (64 + r) := fun r hr ↦ by simpa using T 4 (by omega) r hr
  have T7 : ∀ r < 16, cellByte h7 r = spTpl P R M (112 + r) := fun r hr ↦ by simpa using T 7 (by omega) r hr
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro r h2 hr; interval_cases r <;> simp [T1, spTpl]
  · intro r hr; interval_cases r <;> simp [T0, T2, spTpl, spBlk]
  · intro r hr; interval_cases r <;> simp [T0, T1, T3, spTpl, spBlk]
  · intro r h6 hr; interval_cases r <;> simp [T4, spTpl, spBlk, spBlk0]
  · intro r h4 hr; interval_cases r <;> simp [T7, spTpl, spBlk, spBlk0]

end Claims

/-! ## The rows make the claim cells a claim's -/

section Sound

theorem toNat_lt_of_shr16 {w : UInt64} (h : w >>> 16 = 0) : w.toNat < 2 ^ 16 := by
  have := congrArg UInt64.toNat h
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow] at this
  simp only [UInt64.toNat_zero] at this
  have e : (16 : UInt64).toNat % 64 = 16 := by decide
  rw [e] at this
  exact (Nat.div_eq_zero_iff_lt (by positivity)).mp this

theorem toNat_mod_of_lo32 {w : UInt64} (h : w &&& 0xFFFFFFFF = 0) : w.toNat % 2 ^ 16 = 0 := by
  have := congrArg UInt64.toNat h
  rw [UInt64.toNat_and, show (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    at this
  simp only [UInt64.toNat_zero] at this
  rw [← Nat.mod_mod_of_dvd w.toNat (show 2 ^ 16 ∣ 2 ^ 32 by decide), this, Nat.zero_mod]

/-- A slot's second cell, `(u, 0)` with `u` of 16 bits, times `x^16`. -/
theorem mul_x16W {a : E} (h1 : a.c1 = 0) (h2 : a.c2 = 0) (h0 : a.c0.lane >>> 16 = 0) :
    a * x16W = E.ofLimbs (K.ofLane (a.c0.lane <<< 16)) 0 0 :=
  mul_x_pow (s := 16) (by omega) h1 h2 (lt_of_lt_of_le (toNat_lt_of_shr16 h0) (by decide))

/-- A slot's second cell times `x^32`. -/
theorem mul_x32W {a : E} (h1 : a.c1 = 0) (h2 : a.c2 = 0) (h0 : a.c0.lane >>> 16 = 0) :
    a * x32W = E.ofLimbs (K.ofLane (a.c0.lane <<< 32)) 0 0 :=
  mul_x_pow (s := 32) (by omega) h1 h2 (lt_of_lt_of_le (toNat_lt_of_shr16 h0) (by decide))

private theorem val_of_odd {f : KeccakFlags} (h : f.odd = true) : f.val = false := by
  have := f.valid
  cases hv : f.val <;> simp_all [KeccakFlagBits.valid]

/-- **What rows V1 and Q1 give**: V1's slots' second cells `c[15]` and `c[1]` are 16 bits, its cell 4
`c[8]` is `(0, x^32 u)`, and the equal inputs' lanes 7 to 9 are `c[2]` and `c[3]`'s low limb from
`P` (V1's slot `x1` at byte 58) and `c[15]`, `c[8]`. -/
theorem canon_rows {c : ℕ → E} {fV fQ : KeccakFlags} {s : KeccakState} (hfV : fV.val = true)
    (hfQ : fQ.odd = true) (hV : keccakInput fV (cellsOf (canonV1 c)) = some s)
    (hQ : keccakInput fQ (cellsOf (canonQ1 c)) = some s) :
    (c 15).c0.lane >>> 16 = 0 ∧ (c 15).c1 = 0 ∧ (c 1).c0.lane >>> 16 = 0 ∧ (c 1).c1 = 0 ∧
      (c 8).c1.lane &&& 0xFFFFFFFF = 0 ∧
      (c 2).c0.lane = (c 15).c0.lane ||| (c 0).c0.lane <<< 16 ∧
      (c 2).c1.lane = (c 0).c0.lane >>> 48 ||| (c 0).c1.lane <<< 16 ∧
      (c 3).c0.lane = (c 8).c1.lane ||| (c 0).c1.lane >>> 48 ||| (c 1).c0.lane <<< 16 := by
  obtain ⟨-, ⟨-, -, -, r9, ⟨t1, t1'⟩, ⟨t3, t3'⟩⟩, rfl⟩ := (keccakInput_val hfV _ _).mp hV
  obtain ⟨-, -, hs⟩ := (keccakInput_noVal (val_of_odd hfQ) _ _).mp hQ
  rw [hfQ] at hs
  have hl : ∀ l (hl : l < 25),
      ((valCells (cellsOf (canonV1 c)) ⟨laneCellIdx false l, laneCellIdx_lt false hl⟩).limb (laneLimb false l)).lane =
        ((Value.Keccak.stateCells (cellsOf (canonQ1 c)) ⟨laneCellIdx true l, laneCellIdx_lt true hl⟩).limb
          (laneLimb true l)).lane := fun l hl ↦ by
    have := congrArg (Keccak.lane · l) hs
    simpa only [lane_stateOfCells_nat _ _ l hl] using this
  have e7 : (c 15).c0.lane ||| (c 0).c0.lane <<< 16 = (c 2).c0.lane := hl 7 (by omega)
  have e8 : (c 0).c0.lane >>> 48 ||| (c 0).c1.lane <<< 16 = (c 2).c1.lane := hl 8 (by omega)
  have e9 : (c 8).c1.lane ||| (c 0).c1.lane >>> 48 ||| (c 1).c0.lane <<< 16 = (c 3).c0.lane := hl 9 (by omega)
  exact ⟨t1, t1', t3, t3', r9, e7.symm, e8.symm, e9.symm⟩

/-- **What a check row gives**: its cell 4 is `(0, x^32 u)`, its slots' second cells are 16 bits. -/
theorem check_row {f : KeccakFlags} {s : KeccakState} {c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 : E} (hf : f.val = true)
    (h : keccakInput f (cellsOf [word 0 0, word 0 0, c2, c3, c4, c5, c6, c7, word 0 0, word 0 0, word 0 0,
      word 0 0, word 0 0, x0, x1, x2, x3]) = some s) :
    c2.c1 = 0 ∧ c4.c0 = 0 ∧ c4.c1.lane &&& 0xFFFFFFFF = 0 ∧ x1.c0.lane >>> 16 = 0 ∧ x1.c1 = 0 ∧
      x3.c0.lane >>> 16 = 0 ∧ x3.c1 = 0 ∧ c2.c2 = 0 ∧ c4.c2 = 0 ∧ x1.c2 = 0 ∧ x3.c2 = 0 := by
  obtain ⟨ht, ⟨r2, -, r4, r9, ⟨t1, t1'⟩, ⟨t3, t3'⟩⟩, -⟩ := (keccakInput_val hf _ _).mp h
  exact ⟨r2, r4, r9, t1, t1', t3, t3', ht 2, ht 4, ht 14, ht 16⟩

private theorem byte_tail {w : UInt64} (h : w >>> 16 = 0) : ∀ k, 2 ≤ k → k < 8 → byteOf w k = 0 :=
  fun _ h2 hk ↦ byteOf_tail h h2 hk

private theorem byte_lo32 {w : UInt64} (h : w &&& 0xFFFFFFFF = 0) : ∀ k < 4, byteOf w k = 0 :=
  fun _ hk ↦ byteOf_lo32 h hk

/-- **`P`'s copies**: rows V1 and Q1 give the claim cells' `PShape`. -/
theorem canon_pshape {c : ℕ → E} {fV fQ : KeccakFlags} {s : KeccakState} (hfV : fV.val = true)
    (hfQ : fQ.odd = true) (hV : keccakInput fV (cellsOf (canonV1 c)) = some s)
    (hQ : keccakInput fQ (cellsOf (canonQ1 c)) = some s) : PShape (c 0) (c 1) (c 2 + c 15) (c 3) := by
  obtain ⟨t15, t15', t1, t1', r8, e7, e8, e9⟩ := canon_rows hfV hfQ hV hQ
  have b15 := byte_tail t15
  have b1 := byte_tail t1
  have b8 := byte_lo32 r8
  refine ⟨?_, ?_, ?_⟩
  · intro r h2 hr
    interval_cases r <;> simp [cellByte_lo, cellByte_hi, b1, t1']
  · intro r hr
    interval_cases r <;>
      simp [cellByte_lo, cellByte_hi, e7, e8, t15', b15, byteOf_shl16, byteOf_shr48]
  · intro r hr
    interval_cases r <;> simp [cellByte_lo, cellByte_hi, e9, b8, byteOf_shl16, byteOf_shr48]

/-- **Cell 4's constant bytes**: its rebuild from `c[15]`, `c[12]` (a value read's cell 4) and FRAME. -/
theorem canon_cell4 {c : ℕ → E} {d : E} {B : ℕ → UInt8} (hd : ∀ r < 16, cellByte d r = if r < 6 then 0 else B r)
    (t15 : (c 15).c0.lane >>> 16 = 0) (t15' : (c 15).c1 = 0) (r12 : (c 12).c0 = 0)
    (r12' : (c 12).c1.lane &&& 0xFFFFFFFF = 0) (u12 : (c 12).c2 = 0) (h4 : c 4 = c 15 + c 12 * hi32x16W + d) :
    ∀ r, 6 ≤ r → r < 16 → cellByte (c 4) r = B r := by
  have b15 := byte_tail t15
  intro r h6 hr
  rw [h4, cellByte_add, cellByte_add, mul_hi32x16W r12 u12 (toNat_mod_of_lo32 r12'), hd r hr]
  interval_cases r <;> simp [cellByte_lo, cellByte_hi, t15', b15, byteOf_shr16]

theorem lx_shape_rows {c : ℕ → E} {fV fQ fA fB : KeccakFlags} {s sA sB : KeccakState}
    (hfV : fV.val = true) (hfQ : fQ.odd = true) (hfA : fA.val = true) (hfB : fB.val = true)
    (hV : keccakInput fV (cellsOf (canonV1 c)) = some s) (hQ : keccakInput fQ (cellsOf (canonQ1 c)) = some s)
    (hA : keccakInput fA (cellsOf (lxCanonA c)) = some sA) (hB : keccakInput fB (cellsOf (lxCanonB c)) = some sB)
    (h4 : c 4 = c 15 + c 12 * hi32x16W + lxD3Frame)
    (h5 : c 5 = lxM0Frame + c 16 * x16W + c 13 * yInvW + c 20 * yTowerW)
    (h7 : c 7 = c 17 + c 18 * x16W + c 19 * x32W + lxPad7) :
    LxShape (c 0) (c 1) (c 2 + c 15) (c 3) (c 4) (c 5) (c 7) := by
  obtain ⟨t15, t15', -, -, -, -, -, -⟩ := canon_rows hfV hfQ hV hQ
  obtain ⟨r20, r12, r12', t16, t16', t17, t17', u20, u12, u16, -⟩ := check_row hfA hA
  obtain ⟨-, r13, r13', t18, t18', t19, t19', -, u13, u18, u19⟩ := check_row hfB hB
  have b17 := byte_tail t17
  have b18 := byte_tail t18
  have b19 := byte_tail t19
  have b13 := byte_lo32 r13'
  refine ⟨canon_pshape hfV hfQ hV hQ, canon_cell4 lxD3Frame_byte t15 t15' r12 r12' u12 h4, ?_, ?_⟩
  · intro r hr
    rw [h5, cellByte_add, cellByte_add, cellByte_add, mul_x16W t16' u16 t16, mul_yInvW r13 u13,
      mul_yTowerW r20 u20,
      lxM0Frame_byte r (by omega)]
    interval_cases r <;> simp [cellByte_lo, byteOf_shl16, b13]
  · intro r h6 hr
    rw [h7, cellByte_add, cellByte_add, cellByte_add, mul_x16W t18' u18 t18, mul_x32W t19' u19 t19,
      lxPad7_byte r hr]
    interval_cases r <;> simp [cellByte_lo, cellByte_hi, byteOf_shl16, byteOf_shl32, t17', b17, b18, b19]

theorem sp_shape_rows {c : ℕ → E} {fV fQ fA : KeccakFlags} {s sA : KeccakState}
    (hfV : fV.val = true) (hfQ : fQ.odd = true) (hfA : fA.val = true)
    (hV : keccakInput fV (cellsOf (canonV1 c)) = some s) (hQ : keccakInput fQ (cellsOf (canonQ1 c)) = some s)
    (hA : keccakInput fA (cellsOf (spCanonA c)) = some sA)
    (h4 : c 4 = c 15 + c 12 * hi32x16W + spD3Frame) (h7 : c 7 = c 16 + c 17 * x16W + spPad7) :
    SpShape (c 0) (c 1) (c 2 + c 15) (c 3) (c 4) (c 7) := by
  obtain ⟨t15, t15', -, -, -, -, -, -⟩ := canon_rows hfV hfQ hV hQ
  obtain ⟨-, r12, r12', t16, t16', t17, t17', -, u12, -, u17⟩ := check_row hfA hA
  have b16 := byte_tail t16
  have b17 := byte_tail t17
  refine ⟨canon_pshape hfV hfQ hV hQ, canon_cell4 spD3Frame_byte t15 t15' r12 r12' u12 h4, ?_⟩
  intro r h4' hr
  rw [h7, cellByte_add, cellByte_add, mul_x16W t17' u17 t17, spPad7_byte r hr]
  interval_cases r <;> simp [cellByte_lo, cellByte_hi, byteOf_shl16, t16', b16, b17]

/-- **The claim cells' top limbs are zero**: rows V1 and Q1 read cells `0` to `5` and `c[15]`, given
cells `6` and `7`'s. -/
theorem canon_tops {c : ℕ → E} {fV fQ : KeccakFlags} {s : KeccakState} (hfV : fV.val = true)
    (hfQ : fQ.odd = true) (hV : keccakInput fV (cellsOf (canonV1 c)) = some s)
    (hQ : keccakInput fQ (cellsOf (canonQ1 c)) = some s) (h6 : (c 6).limb 2 = 0) (h7 : (c 7).limb 2 = 0) :
    ∀ x ∈ canonCells c, x.limb 2 = 0 := by
  have tV := ((keccakInput_val hfV _ _).mp hV).1
  have tQ := ((keccakInput_noVal (val_of_odd hfQ) _ _).mp hQ).1
  have t2 : (c 2).limb 2 = 0 := tQ 4
  have t15 : (c 15).limb 2 = 0 := tV 14
  simp only [canonCells, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨tV 15, tV 16, by rw [limb_add, t2, t15, add_zero], tQ 5, tQ 6, tQ 7, h6, h7⟩

/-- **The canonical rows make the claim cells a leanXMSS claim's** (`verify_lean_xmss`): the claim
read from them has them as its cells, given cell `6`'s zero top limb (no row reads it). -/
theorem lx_canon_sound {c : ℕ → E} {outs oA oB : List E}
    (hV : KeccakHolds (.mk {val := true, outAll := true}) (canonV1 c) outs)
    (hQ : KeccakHolds (.mk {odd := true, outAll := true}) (canonQ1 c) outs)
    (hA : KeccakHolds (.mk {val := true}) (lxCanonA c) oA)
    (hB : KeccakHolds (.mk {val := true}) (lxCanonB c) oB)
    (h4 : c 4 = c 15 + c 12 * hi32x16W + lxD3Frame)
    (h5 : c 5 = lxM0Frame + c 16 * x16W + c 13 * yInvW + c 20 * yTowerW)
    (h7 : c 7 = c 17 + c 18 * x16W + c 19 * x32W + lxPad7) (h6 : (c 6).limb 2 = 0) :
    (Node.LeanXmssClaim.ofCells (canonCells c)).cells = canonCells c := by
  obtain ⟨s, hV', hQ'⟩ := keccakHolds_outAll_input_eq (f := .mk {val := true, outAll := true})
    (f' := .mk {odd := true, outAll := true}) rfl rfl rfl rfl rfl hV hQ
  obtain ⟨sA, hA', -⟩ := hA
  obtain ⟨sB, hB', -⟩ := hB
  obtain ⟨-, -, -, -, -, -, -, -, -, -, u17⟩ := check_row (f := .mk {val := true}) rfl hA'
  obtain ⟨-, -, -, t18, t18', t19, t19', -, -, u18, u19⟩ := check_row (f := .mk {val := true}) rfl hB'
  have h7t : (c 7).limb 2 = 0 := by
    rw [h7, limb_add, limb_add, limb_add, mul_x16W t18' u18 t18, mul_x32W t19' u19 t19,
      show (c 17).limb 2 = 0 from u17, Value.ofLimbs_limb2, Value.ofLimbs_limb2, show lxPad7.limb 2 = 0 from rfl]
    simp only [add_zero]
  exact lx_of_shape (h6 := c 6) (lx_shape_rows (fV := .mk {val := true, outAll := true})
    (fQ := .mk {odd := true, outAll := true}) (fA := .mk {val := true}) (fB := .mk {val := true})
    rfl rfl rfl rfl hV' hQ' hA' hB' h4 h5 h7) (canon_tops (fV := .mk {val := true, outAll := true})
    (fQ := .mk {odd := true, outAll := true}) rfl rfl hV' hQ' h6 h7t)

theorem lx_canon_claim {c : ℕ → E} {outs oA oB : List E}
    (hV : KeccakHolds (.mk {val := true, outAll := true}) (canonV1 c) outs)
    (hQ : KeccakHolds (.mk {odd := true, outAll := true}) (canonQ1 c) outs)
    (hA : KeccakHolds (.mk {val := true}) (lxCanonA c) oA)
    (hB : KeccakHolds (.mk {val := true}) (lxCanonB c) oB)
    (h4 : c 4 = c 15 + c 12 * hi32x16W + lxD3Frame)
    (h5 : c 5 = lxM0Frame + c 16 * x16W + c 13 * yInvW + c 20 * yTowerW)
    (h7 : c 7 = c 17 + c 18 * x16W + c 19 * x32W + lxPad7) (h6 : (c 6).limb 2 = 0) :
    ∃ cl : Node.LeanXmssClaim, cl.cells = canonCells c :=
  ⟨_, lx_canon_sound hV hQ hA hB h4 h5 h7 h6⟩

/-- **The canonical rows make the claim cells a leanSPHINCS claim's** (`verify_lean_sphincs`). -/
theorem sp_canon_sound {c : ℕ → E} {outs oA : List E}
    (hV : KeccakHolds (.mk {val := true, outAll := true}) (canonV1 c) outs)
    (hQ : KeccakHolds (.mk {odd := true, outAll := true}) (canonQ1 c) outs)
    (hA : KeccakHolds (.mk {val := true}) (spCanonA c) oA)
    (h4 : c 4 = c 15 + c 12 * hi32x16W + spD3Frame)
    (h7 : c 7 = c 16 + c 17 * x16W + spPad7) (h6 : (c 6).limb 2 = 0) :
    (Node.LeanSphincsClaim.ofCells (canonCells c)).cells = canonCells c := by
  obtain ⟨s, hV', hQ'⟩ := keccakHolds_outAll_input_eq (f := .mk {val := true, outAll := true})
    (f' := .mk {odd := true, outAll := true}) rfl rfl rfl rfl rfl hV hQ
  obtain ⟨sA, hA', -⟩ := hA
  obtain ⟨-, -, -, -, -, t17, t17', -, -, u16, u17⟩ := check_row (f := .mk {val := true}) rfl hA'
  have h7t : (c 7).limb 2 = 0 := by
    rw [h7, limb_add, limb_add, mul_x16W t17' u17 t17, show (c 16).limb 2 = 0 from u16, Value.ofLimbs_limb2,
      show spPad7.limb 2 = 0 from rfl]
    simp only [add_zero]
  exact sp_of_shape (h5 := c 5) (h6 := c 6) (sp_shape_rows (fV := .mk {val := true, outAll := true})
    (fQ := .mk {odd := true, outAll := true}) (fA := .mk {val := true}) rfl rfl rfl hV' hQ' hA' h4 h7)
    (canon_tops (fV := .mk {val := true, outAll := true}) (fQ := .mk {odd := true, outAll := true}) rfl rfl
      hV' hQ' h6 h7t)

theorem sp_canon_claim {c : ℕ → E} {outs oA : List E}
    (hV : KeccakHolds (.mk {val := true, outAll := true}) (canonV1 c) outs)
    (hQ : KeccakHolds (.mk {odd := true, outAll := true}) (canonQ1 c) outs)
    (hA : KeccakHolds (.mk {val := true}) (spCanonA c) oA)
    (h4 : c 4 = c 15 + c 12 * hi32x16W + spD3Frame)
    (h7 : c 7 = c 16 + c 17 * x16W + spPad7) (h6 : (c 6).limb 2 = 0) :
    ∃ cl : Node.LeanSphincsClaim, cl.cells = canonCells c :=
  ⟨_, sp_canon_sound hV hQ hA h4 h7 h6⟩

end Sound

end

end LeanVM.Guest.B1.Sig

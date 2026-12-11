/-
  LeanVM.Guest.B1.Sig.ClaimCanon

  A raw signature's canonical claim rows (`canonical_claim`, `verify_lean_xmss`,
  `verify_lean_sphincs`): the cells they leave hashed are a claim's, and an honest claim's hint
  passes them.
-/

module

public import LeanVM.Guest.B1.Sig.ClaimCanonDefs
public import LeanVM.Guest.Core
public import Statement.LeanVmGuestProver
public import LeanVM.Guest.B1.Main.ClaimParse
import LeanVM.Guest.Value.KeccakLayout
import LeanVM.Guest.Value.KeccakSponge
import LeanVM.Guest.Value.KeccakInj
import LeanVM.Guest.Value.FieldBits
import LeanVM.Semantics.KeccakBytes
import LeanVM.Parameters.Field
import Common.Codec
import Common.Lanes
import Mathlib.Tactic.IntervalCases

/-!
# Canonical claim cells

For a raw signature the guest hints its claim's cells `c[0..8]` and the pieces `c[8..]` the rows
of `canonical_claim` and its callers read, and hashes `c[0], c[1], c[2] + c[15], c[3], …, c[7]`
(`canonCells`). Two `out_all` rows writing the same cells read the same input (V1 even with `val`,
Q1 odd), so `c[2]` and `c[3]`'s low bytes copy `P`; value reads range check the pieces; `c[4]`,
`c[5]` (leanXMSS) and `c[7]` are rebuilt from them and the claim's constant bytes.

* `lx_canon_claim`, `sp_canon_claim`: the rows and the rebuilds make the hashed cells a claim's.
* `lx_canon_complete`, `sp_canon_complete`: an honest claim's hint (`lxClaimHint`, `spClaimHint`)
  passes the rows' reads, satisfies the rebuilds, and hashes the claim's cells.

Everything is byte by byte (`cellByte`): a claim's cells are the bytes of its key and message and
constant bytes (`lx_cellByte`, `sp_cellByte`), so cells are a claim's exactly when their bytes have
that shape (`LxShape`, `SpShape`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak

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
  · rw [show (⟨r / 8 % 2, by omega⟩ : Fin 2) = 0 from Fin.ext (by simp; omega), Nat.mod_eq_of_lt h]
    exact LeanVM.RpmVcv.wordBytes_getD _ _ h
  · rw [show (⟨r / 8 % 2, by omega⟩ : Fin 2) = 1 from Fin.ext (by simp; omega),
      show r % 8 = r - 8 by omega]
    exact LeanVM.RpmVcv.wordBytes_getD _ _ (by omega)

theorem cellByte_lo (x : E) {r : ℕ} (hr : r < 8) : cellByte x r = byteOf x.c0.lane r := by
  rw [cellByte_eq x (by omega)]; simp [hr]

theorem cellByte_hi (x : E) {r : ℕ} (h8 : 8 ≤ r) (hr : r < 16) :
    cellByte x r = byteOf x.c1.lane (r - 8) := by
  rw [cellByte_eq x hr]; simp [show ¬r < 8 by omega]

theorem eq_of_cellByte {x y : E} (h : ∀ r < 16, cellByte x r = cellByte y r) : x = y := by
  have h0 : x.c0.lane = y.c0.lane := eq_of_bytes fun k hk ↦ by
    rw [← cellByte_lo x hk, ← cellByte_lo y hk]; exact h k (by omega)
  have h1 : x.c1.lane = y.c1.lane := eq_of_bytes fun k hk ↦ by
    have := h (k + 8) (by omega)
    rwa [cellByte_hi x (by omega) (by omega), cellByte_hi y (by omega) (by omega), Nat.add_sub_cancel]
      at this
  obtain ⟨⟨a⟩, ⟨b⟩⟩ := x
  obtain ⟨⟨a'⟩, ⟨b'⟩⟩ := y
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

/-- `x^s` times a word below `2^(64 - s)`. -/
theorem mul_x_pow {a : E} {s : ℕ} (hs : s < 64) (h1 : a.c1 = 0) (h0 : a.c0.lane.toNat < 2 ^ (64 - s)) :
    a * word (2 ^ s) 0 = E.ofLimbs (K.ofLane (a.c0.lane <<< s.toUInt64)) 0 := by
  obtain ⟨⟨w⟩, a1⟩ := a
  simp only at h0 h1 ⊢
  subst h1
  have hm : 2 ^ s * w.toNat < 2 ^ 64 := by
    calc 2 ^ s * w.toNat < 2 ^ s * 2 ^ (64 - s) := Nat.mul_lt_mul_of_pos_left h0 (by positivity)
      _ = 2 ^ 64 := by rw [← pow_add]; congr 1; omega
  have hk : K.ofLane w * K.ofBits (2 ^ s) = K.ofLane (w <<< s.toUInt64) := by
    rw [mul_comm, ← ofBits_toNat w, ofBits_two_pow_mul hm, ← ofBits_toNat (w <<< _)]
    congr 1
    rw [UInt64.toNat_shiftLeft, Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega),
      Nat.mod_eq_of_lt hs, Nat.shiftLeft_eq, mul_comm, Nat.mod_eq_of_lt (by rwa [mul_comm])]
  change E.mul _ _ = _
  simp only [E.mul, word, K.ofBits_zero, mul_zero, zero_mul, add_zero, hk]

/-- `y⁻¹ = x + y`. -/
theorem yInvW_eq : yInvW = E.ofLimbs g 1 := by decide

/-- `y`. -/
theorem yTowerW_eq : yTowerW = E.ofLimbs 0 1 := by decide

/-- `(0, a) · y⁻¹ = a`. -/
theorem mul_yInvW {a : E} (h0 : a.c0 = 0) : a * yInvW = E.ofLimbs a.c1 0 := by
  obtain ⟨a0, a1⟩ := a
  simp only at h0
  subst h0
  rw [yInvW_eq]
  change E.mul _ _ = _
  simp only [E.mul, mul_one, zero_mul, zero_add, kAddSelf]

/-- `a · y = (0, a)` for `a` in `K`. -/
theorem mul_yTowerW {a : E} (h1 : a.c1 = 0) : a * yTowerW = E.ofLimbs 0 a.c0 := by
  obtain ⟨a0, a1⟩ := a
  simp only at h1
  subst h1
  rw [yTowerW_eq]
  change E.mul _ _ = _
  simp only [E.mul, mul_one, mul_zero, zero_mul, add_zero]

/-- `HI32_X16`'s limbs: `x^-15`, `x^-16`. -/
private theorem hi32x16W_eq : hi32x16W = E.ofLimbs (g * (hi32x16W.c1)) hi32x16W.c1 := by decide
private theorem hi32x16W_inv : K.ofBits (2 ^ 16) * hi32x16W.c1 = 1 := by decide

/-- `(0, x^16 t) · HI32_X16 = t`: a value read's cell 4 brought down to bit 16. -/
theorem mul_hi32x16W {a : E} (h0 : a.c0 = 0) (h16 : a.c1.lane.toNat % 2 ^ 16 = 0) :
    a * hi32x16W = E.ofLimbs (K.ofLane (a.c1.lane >>> 16)) 0 := by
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
  have hp : a.c1 * hi32x16W.c1 = K.ofLane (a.c1.lane >>> 16) := by
    calc a.c1 * hi32x16W.c1 = K.ofBits t * (K.ofBits (2 ^ 16) * hi32x16W.c1) := by rw [ha]; ring
      _ = _ := by rw [hi32x16W_inv, mul_one, hs]
  obtain ⟨a0, a1⟩ := a
  simp only at h0 hp
  subst h0
  rw [hi32x16W_eq]
  change E.mul _ _ = _
  simp only [E.mul, zero_mul, zero_add, hp]
  congr 1
  rw [← hp, show a1 * (g * hi32x16W.c1) = a1 * hi32x16W.c1 * g by ring, kAddSelf]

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
    cellByte (E.ofLimbs (K.ofLane (littleEndianLane B l)) (K.ofLane (littleEndianLane B l'))) r =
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
    | (rw [h3, cellByte_lanes _ _ _ hr]; split_ifs <;> first | omega | rfl | (congr 1; omega))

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
private theorem be4_zero : HashSig.bigEndianBytes 4 (BitVec.ofNat 32 0) = List.replicate 4 0 := by decide
private theorem length_lxFrame : lxFrame.length = 28 := by decide
private theorem length_spFrame : spFrame.length = 42 := by decide

set_option linter.unusedSimpArgs false in
theorem lx_block (f : LeanXmss.PublicKeyFields) (M : HashSig.Message) (j : ℕ) :
    (padBlock (LeanXmss.claimDigestInput f M)).getD j 0 =
      lxBlk (fun k ↦ (HashSig.littleEndianBytes 18 f.parameter).getD k 0)
        (fun k ↦ (HashSig.littleEndianBytes 18 f.root).getD k 0) (fun k ↦ M.bytes.toList.getD k 0) j := by
  have hx : LeanXmss.claimDigestInput f M = List.replicate 18 0 ++ (HashSig.littleEndianBytes 18 f.parameter ++
      (HashSig.littleEndianBytes 18 f.root ++ (lxFrame ++ (M.bytes.toList ++ List.replicate 4 0)))) := by
    simp only [LeanXmss.claimDigestInput, LeanXmss.digestInput, LeanXmss.framedMessage, lxFrame,
      List.append_assoc]
    rfl
  have l1 : (HashSig.littleEndianBytes 18 f.parameter).length = 18 := HashSig.length_littleEndianBytes _ _
  have l2 : (HashSig.littleEndianBytes 18 f.root).length = 18 := HashSig.length_littleEndianBytes _ _
  have l3 : M.bytes.toList.length = 36 := by simp
  have hl : (LeanXmss.claimDigestInput f M).length = 122 := by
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
    (LeanXmss.claimDigestInput f M).length = 122 := by
  have l18 : ∀ v : BitVec (8 * 18), (HashSig.littleEndianBytes 18 v).length = 18 :=
    fun v ↦ HashSig.length_littleEndianBytes 18 v
  simp [LeanXmss.claimDigestInput, LeanXmss.digestInput, LeanXmss.framedMessage, LeanXmss.context, l18,
    HashSig.length_littleEndianBytes_digest, HashSig.bigEndianBytes]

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
  have : (H.flatMap E.toBytes).length = 128 := by
    rw [show H.flatMap E.toBytes = cellsBytes H from rfl, length_cellsBytes, hl]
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

/-- **Cells of a leanXMSS claim's shape are a claim's**: the claim read from them has them as its
cells. -/
theorem lx_of_shape {h0 h1 h2 h3 h4 h5 h6 h7 : E} (hs : LxShape h0 h1 h2 h3 h4 h5 h7) :
    (Node.LeanXmssClaim.ofCells [h0, h1, h2, h3, h4, h5, h6, h7]).cells = [h0, h1, h2, h3, h4, h5, h6, h7] := by
  obtain ⟨⟨s1, s2, s3⟩, s4, s5, s7⟩ := hs
  obtain ⟨dP, dR, dM⟩ := lx_ofCells_data (H := [h0, h1, h2, h3, h4, h5, h6, h7]) rfl
  apply List.ext_getElem (by simp [Node.LeanXmssClaim.cells, Node.packedClaimCells])
  intro a h1' h2'
  rw [getElem_eq_getD _ h1', getElem_eq_getD _ h2']
  apply eq_of_cellByte
  intro r hr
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
theorem sp_of_shape {h0 h1 h2 h3 h4 h5 h6 h7 : E} (hs : SpShape h0 h1 h2 h3 h4 h7) :
    (Node.LeanSphincsClaim.ofCells [h0, h1, h2, h3, h4, h5, h6, h7]).cells = [h0, h1, h2, h3, h4, h5, h6, h7] := by
  obtain ⟨⟨s1, s2, s3⟩, s4, s7⟩ := hs
  obtain ⟨dP, dR, dM⟩ := sp_ofCells_data (H := [h0, h1, h2, h3, h4, h5, h6, h7]) rfl
  apply List.ext_getElem (by simp [Node.LeanSphincsClaim.cells, Node.packedClaimCells])
  intro a h1' h2'
  rw [getElem_eq_getD _ h1', getElem_eq_getD _ h2']
  apply eq_of_cellByte
  intro r hr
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

end LeanVM.Guest.B1.Sig

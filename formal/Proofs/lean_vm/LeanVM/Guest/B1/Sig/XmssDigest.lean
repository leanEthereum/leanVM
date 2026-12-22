/-
  LeanVM.Guest.B1.Sig.XmssDigest

  leanXMSS's message digest as one fresh `KECCAK` row of `verify_lean_xmss`: the row holds exactly
  when its output cells hold, at byte `0`, the 20 bytes of the scheme's `messageDigest`.
-/

module

public import LeanVM.Guest.B1.Sig.ClaimHint
import LeanVM.Guest.Value.Tower
import LeanVM.Guest.Value.FieldBits
import LeanVM.Semantics.KeccakBytes
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# leanXMSS's digest row

`keccak_row([rnd[0], dg[1], dg[2], dg[3], dg[4], dg[5], dg[6], dg[7], dg[8]], digest, place=0)`:
one `KECCAK` without `val`, in the even layout, its capacity and slots zero (`digestWords`), writing
the first 20 bytes of its output at byte `0` of its two output cells (`digestFlags`). Its nine
cells are the digest input `R ‖ P ‖ root ‖ FRAME ‖ M ‖ BE_32(e)`, `124` bytes, then `0x01`, zeros
and `0x80` (the padding): `R`'s first sixteen bytes `rnd[0]`, `R`'s last four, `P`, the root and
`FRAME`'s first four bytes in the cells `claim_cells` builds (`Hint.Words.gdg_eq`), `FRAME`'s other
sixteen `dg[4]`, the message, `BE_32(e)` and the padding's `0x01` in the tail, and `CLOSE` last.

`digestRow_iff` is the row's meaning on any nine cells, `xmssDigest_iff` its meaning for the
guest's cells: the row holds exactly when the output holds `messageDigest`'s 20 bytes.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Guest.Core

@[expose] public section

/-! ## A fresh even row -/

/-- **The digest row's flags**: a placed write at byte `0`, no `val`, the even layout. -/
def digestFlags : KeccakFlags := .mk { place := some 0 } rfl

theorem digestFlags_val : digestFlags.val = false := rfl

theorem digestFlags_odd : digestFlags.odd = false := rfl

theorem digestFlags_place : digestFlags.place = some 0 := rfl

/-- **The row's words**: the nine message cells (`dg[4]` is `d4`, `dg[8]` is `CLOSE`), then the
zero capacity and the zero slots. -/
def digestWords (d0 g1 g2 g3 d4 g5 g6 g7 : E) : List E :=
  [d0, g1, g2, g3, d4, g5, g6, g7, word (2 ^ 63) 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- **A fresh row's meaning**: it holds exactly when its cells' top limbs are zero and its output
cells hold, at byte `0`, the value one permutation of the cells' bytes gives. -/
theorem digestRow_iff {d0 g1 g2 g3 d4 g5 g6 g7 : E} {outs : List E} :
    KeccakHolds digestFlags (digestWords d0 g1 g2 g3 d4 g5 g6 g7) outs ↔
      TopsZero (cellsOf (digestWords d0 g1 g2 g3 d4 g5 g6 g7)) ∧ (∀ x ∈ outs, x.limb 2 = 0) ∧
        placedBytes 0 outs = outputValue (keccakF1600 (xorRate zeroState
          (cellsBytes [d0, g1, g2, g3, d4, g5, g6, g7, word (2 ^ 63) 0]))) := by
  rw [keccakHolds_noVal digestFlags_val, digestFlags_odd,
    stateOfCells_xor (S := zeroState) (blk := [d0, g1, g2, g3, d4, g5, g6, g7, word (2 ^ 63) 0])
      (fun c ↦ by
        rw [cellsOfState_zero, zero_add]
        fin_cases c <;> rfl),
    keccakWrites_placed digestFlags_place]
  have hz : ∀ k : Fin 4, (digestWords d0 g1 g2 g3 d4 g5 g6 g7).getD (13 + k) 0 = 0 := fun k ↦ by
    fin_cases k <;> rfl
  simp only [hz, implies_true, true_and]
  rfl

/-! ## The padding of the 124-byte input -/

/-- The bytes after the digest input in the row's cells: `0x01`, zeros to byte `135`'s `0x80`,
then the last lane pair's zero lane. -/
def digestPad : List UInt8 := 1 :: List.replicate 10 0 ++ [0x80] ++ List.replicate 8 0

/-- `CLOSE`'s sixteen bytes. -/
theorem cellBytes_close_digest :
    cellBytes (word (2 ^ 63) 0) = List.replicate 7 0 ++ [0x80] ++ List.replicate 8 0 := by
  show K.toBytes (K.ofBits (2 ^ 63)) ++ K.toBytes (K.ofBits 0) = _
  rw [toBytes_ofBits (by norm_num), show (0 : ℕ) = 0 by rfl, toBytes_ofBits (by norm_num)]
  native_decide

/-- The tail word's number: `BE_32(e)`'s bytes `b3 b2 b1 b0` and the padding's `0x01`. -/
def tailNum (b0 b1 b2 b3 : ℕ) : ℕ := b3 + 2 ^ 8 * b2 + 2 ^ 16 * b1 + 2 ^ 24 * b0 + 2 ^ 32

theorem tailNum_lt {b0 b1 b2 b3 : ℕ} (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256)
    (h3 : b3 < 256) : tailNum b0 b1 b2 b3 < 2 ^ 64 := by
  unfold tailNum; omega

/-- **The tail's bytes**: `BE_32(e)`, then `0x01` and three zeros. -/
theorem leBytes_tailNum {b0 b1 b2 b3 : ℕ} (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256)
    (h3 : b3 < 256) :
    leBytes (tailNum b0 b1 b2 b3) 8 =
      [UInt8.ofNat b3, UInt8.ofNat b2, UInt8.ofNat b1, UInt8.ofNat b0, 1, 0, 0, 0] := by
  simp only [leBytes, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, tailNum,
    List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;>
    simp only [toNat_uint8_ofNat] <;> norm_num <;> omega

/-- **The index's big-endian bytes**. -/
theorem bigEndian_idxOf {b0 b1 b2 b3 : ℕ} (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) :
    HashSig.bigEndian 4 (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3) =
      [UInt8.ofNat b3, UInt8.ofNat b2, UInt8.ofNat b1, UInt8.ofNat b0] := by
  show [(_ / 256 ^ 3).toUInt8, (_ / 256 ^ 2).toUInt8, (_ / 256 ^ 1).toUInt8,
    (_ / 256 ^ 0).toUInt8] = _
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;>
    simp only [Nat.toUInt8, toNat_uint8_ofNat] <;> norm_num <;> omega

/-! ## The guest's constants -/

/-- **`FRAME`'s numbers**: `LX_FRAME0` is the word of `2^32 * 1701581312`, `LX_FRAME` the cell of
the numbers `3547239273752718945` and `212436070454`; their bytes are `FRAME`, `[0, 18]`
then the context. -/
theorem frame_numbers :
    leBytes 1701581312 4 ++ leBytes 3547239273752718945 8 ++ leBytes 212436070454 8 =
      [0, UInt8.ofNat LeanXmss.context.length] ++ LeanXmss.context := by
  native_decide

/-- **The tail word**: the guest's `b3 + GEN ** 8 * b2 + GEN ** 16 * b1 + GEN ** 24 * b0 + X32`
over index bytes `b0` to `b3` is the word of `tailNum`. -/
theorem tail_word {b0 b1 b2 b3 : ℕ} (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256)
    (h3 : b3 < 256) :
    word b3 0 + word (2 ^ 8) 0 * word b2 0 + word (2 ^ 16) 0 * word b1 0 +
        word (2 ^ 24) 0 * word b0 0 + word (2 ^ 32) 0 = word (tailNum b0 b1 b2 b3) 0 := by
  rw [word_two_pow_mul (by omega), word_two_pow_mul (by omega), word_two_pow_mul (by omega)]
  simp only [word_add_word, tailNum]
  congr 1
  have e1 : b3 ^^^ 2 ^ 8 * b2 = 2 ^ 8 * b2 + b3 := by rw [Nat.xor_comm]; exact two_pow_mul_xor h3
  have e2 : 2 ^ 8 * b2 + b3 ^^^ 2 ^ 16 * b1 = 2 ^ 16 * b1 + (2 ^ 8 * b2 + b3) := by
    rw [Nat.xor_comm]; exact two_pow_mul_xor (by omega)
  have e3 : 2 ^ 16 * b1 + (2 ^ 8 * b2 + b3) ^^^ 2 ^ 24 * b0 =
      2 ^ 24 * b0 + (2 ^ 16 * b1 + (2 ^ 8 * b2 + b3)) := by
    rw [Nat.xor_comm]; exact two_pow_mul_xor (by omega)
  have e4 : 2 ^ 24 * b0 + (2 ^ 16 * b1 + (2 ^ 8 * b2 + b3)) ^^^ 2 ^ 32 =
      2 ^ 32 + (2 ^ 24 * b0 + (2 ^ 16 * b1 + (2 ^ 8 * b2 + b3))) := by
    have := two_pow_mul_xor (s := 32) (q := 1) (r := 2 ^ 24 * b0 + (2 ^ 16 * b1 + (2 ^ 8 * b2 + b3)))
      (by omega)
    rw [Nat.mul_one] at this
    rw [Nat.xor_comm]; exact this
  rw [e1, e2, e3, e4]; omega

/-! ## The digest -/

/-- **The row's cells' bytes are the padded digest input**: with `R`'s first sixteen bytes `r0`,
`FRAME`'s `f`, `a`, `b`, and `BE_32(e)` from the index bytes. -/
theorem digestCells_xorRate {h : Hint} (ho : h.Ok) {d0 : E} {rn f a b b0 b1 b2 b3 : ℕ}
    (hrn : rn < 2 ^ 32) (hf : f < 2 ^ 32) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h0 : b0 < 256)
    (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256) {R P root : List UInt8} {M : List UInt8}
    (hframe : leBytes f 4 ++ leBytes a 8 ++ leBytes b 8 =
      [0, UInt8.ofNat LeanXmss.context.length] ++ LeanXmss.context)
    (hR : R = cellBytes d0 ++ leBytes rn 4) (hP : P = h.pBytes) (hroot : root = h.rootBytes)
    (hM : M = h.msgBytes) :
    xorRate zeroState (cellsBytes [d0, cellOf (rn + 2 ^ 32 * h.p 0) (h.p 1 + 2 ^ 32 * h.p 2),
      cellOf (h.p 3 + 2 ^ 32 * h.p 4) h.l0, cellOf h.l1 (h.rt + 2 ^ 32 * f), cellOf a b,
      cellOf (h.m 0) (h.m 1), cellOf (h.m 2) (h.m 3), cellOf (h.m 4) (tailNum b0 b1 b2 b3),
      word (2 ^ 63) 0]) =
      xorRate zeroState (padBlock (R ++ P ++ root ++ ([0, UInt8.ofNat LeanXmss.context.length] ++
        LeanXmss.context) ++ M ++ HashSig.bigEndian 4 (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3))) := by
  subst hR hP hroot hM
  have e8 := digestCells_bytes ho d0 (cellOf a b) hrn hf (tailNum_lt h0 h1 h2 h3)
  rw [show cellsBytes [d0, cellOf (rn + 2 ^ 32 * h.p 0) (h.p 1 + 2 ^ 32 * h.p 2),
      cellOf (h.p 3 + 2 ^ 32 * h.p 4) h.l0, cellOf h.l1 (h.rt + 2 ^ 32 * f), cellOf a b,
      cellOf (h.m 0) (h.m 1), cellOf (h.m 2) (h.m 3), cellOf (h.m 4) (tailNum b0 b1 b2 b3),
      word (2 ^ 63) 0] = cellsBytes [d0, cellOf (rn + 2 ^ 32 * h.p 0) (h.p 1 + 2 ^ 32 * h.p 2),
      cellOf (h.p 3 + 2 ^ 32 * h.p 4) h.l0, cellOf h.l1 (h.rt + 2 ^ 32 * f), cellOf a b,
      cellOf (h.m 0) (h.m 1), cellOf (h.m 2) (h.m 3), cellOf (h.m 4) (tailNum b0 b1 b2 b3)] ++
      cellBytes (word (2 ^ 63) 0) by simp [cellsBytes_cons, List.append_assoc], e8,
    cellBytes_cellOf ha hb, cellBytes_close_digest, leBytes_tailNum h0 h1 h2 h3,
    bigEndian_idxOf h0 h1 h2, ← hframe]
  have hlen : (cellBytes d0 ++ leBytes rn 4 ++ h.pBytes ++ h.rootBytes ++
      (leBytes f 4 ++ leBytes a 8 ++ leBytes b 8) ++ h.msgBytes ++
      [UInt8.ofNat b3, UInt8.ofNat b2, UInt8.ofNat b1, UInt8.ofNat b0]).length = 124 := by
    simp [Hint.pBytes, Hint.rootBytes, Hint.msgBytes]
  rw [← xorRate_pad (L := cellBytes d0 ++ leBytes rn 4 ++ h.pBytes ++ h.rootBytes ++
      (leBytes f 4 ++ leBytes a 8 ++ leBytes b 8) ++ h.msgBytes ++
      [UInt8.ofNat b3, UInt8.ofNat b2, UInt8.ofNat b1, UInt8.ofNat b0]) (R := digestPad)
    (by rw [hlen]; omega) (by rw [hlen]; native_decide)]
  congr 1

theorem cellOf_limb2 (a b : ℕ) : (cellOf a b).limb 2 = 0 := rfl

/-- The cells of numbers have zero top limbs: so has the row, when its first cell does. -/
theorem digestWords_tops {d0 : E} (h0 : d0.limb 2 = 0) (a b : ℕ) {g1 g2 g3 g5 g6 g7 : ℕ × ℕ} :
    TopsZero (cellsOf (digestWords d0 (cellOf g1.1 g1.2) (cellOf g2.1 g2.2) (cellOf g3.1 g3.2)
      (cellOf a b) (cellOf g5.1 g5.2) (cellOf g6.1 g6.2) (cellOf g7.1 g7.2))) := fun k ↦ by
  fin_cases k
  · exact h0
  all_goals exact cellOf_limb2 _ _

/-- **leanXMSS's digest row** (`verify_lean_xmss`), from the claim's hint: with `R`'s last four
bytes `rn`, `FRAME` as the numbers `f` (`LX_FRAME0` is `word (2 ^ 32 * f) 0`), `a`, `b` (`LX_FRAME`
is `cellOf a b`), the index's bytes `b0` (least significant) to `b3` (the tail is
`word (tailNum b0 b1 b2 b3) 0`, `tail_word`), and the claim's `P`, root and message the hint's
bytes, the row holds exactly when its output cells hold, at byte `0`, the 20 bytes of the message
digest of the randomizer `cellBytes d0 ++ leBytes rn 4` at the index `e`. -/
theorem xmssDigest_iff {h : Hint} {hv : ℕ → E} {r : E} {rn : ℕ} {d0 : E} {a b f b0 b1 b2 b3 : ℕ}
    (ho : h.Ok) (hw : h.Words hv r rn) (hrn : rn < 2 ^ 32) (hf : f < 2 ^ 32) (ha : a < 2 ^ 64)
    (hb : b < 2 ^ 64) (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (hframe : leBytes f 4 ++ leBytes a 8 ++ leBytes b 8 =
      [0, UInt8.ofNat LeanXmss.context.length] ++ LeanXmss.context)
    {P : HashSig.PublicParameter} {root : HashSig.Digest} {M : HashSig.Message}
    {R : HashSig.Randomizer} {k : LeanXmss.LeafIndex}
    (hR : HashSig.littleEndianBytes 20 R = cellBytes d0 ++ leBytes rn 4)
    (hP : HashSig.littleEndianBytes 20 P = h.pBytes)
    (hroot : HashSig.littleEndianBytes 20 root = h.rootBytes) (hM : M.bytes.toList = h.msgBytes)
    (hk : k.val = b0 + 256 * b1 + 65536 * b2 + 16777216 * b3) {outs : List E} :
    KeccakHolds digestFlags (digestWords d0 (gdg1 hv r) (gdg2 hv) (gdg3 hv (word (2 ^ 32 * f) 0))
        (cellOf a b) (gdg5 hv) (gdg6 hv) (gdg7 hv (word (tailNum b0 b1 b2 b3) 0))) outs ↔
      d0.limb 2 = 0 ∧ (∀ x ∈ outs, x.limb 2 = 0) ∧
        placedBytes 0 outs = HashSig.littleEndianBytes 20 (Id.run
          (LeanXmss.Fields.messageDigest (m := Id) keccakF1600 P root k M R)) := by
  obtain ⟨e1, e2, e3, e5, e6, e7⟩ := hw.gdg_eq ho hrn (f := f) (T := tailNum b0 b1 b2 b3)
  rw [e1, e2, e3, e5, e6, e7, digestRow_iff, le20_messageDigest,
    digestCells_xorRate ho hrn hf ha hb h0 h1 h2 h3 hframe hR hP hroot hM]
  have hin : LeanXmss.digestInputFields R P root M k = HashSig.littleEndianBytes 20 R ++
      HashSig.littleEndianBytes 20 P ++ HashSig.littleEndianBytes 20 root ++
      ([0, UInt8.ofNat LeanXmss.context.length] ++ LeanXmss.context) ++ M.bytes.toList ++
      HashSig.bigEndian 4 (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3) := by
    simp only [LeanXmss.digestInputFields, LeanXmss.framedMessage, hk, List.append_assoc]
  rw [hin]
  exact and_congr ⟨fun t ↦ t 0, fun h0 ↦ digestWords_tops h0 a b (g1 := (_, _)) (g2 := (_, _))
    (g3 := (_, _)) (g5 := (_, _)) (g6 := (_, _)) (g7 := (_, _))⟩ Iff.rfl

end
end LeanVM.Guest.B1.Sig

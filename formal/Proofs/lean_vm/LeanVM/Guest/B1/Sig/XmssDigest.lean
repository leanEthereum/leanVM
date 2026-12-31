/-
  LeanVM.Guest.B1.Sig.XmssDigest

  leanXMSS's message digest as one fresh `KECCAK` of `verify_lean_xmss`: its row holds exactly when
  its output word is the hash of the digest's input.
-/

module

public import LeanVM.Guest.B1.Sig.XmssRows
public import LeanVM.Guest.B1.Sig.DigestRow
import LeanVM.Guest.GuestConst
import LeanVM.Guest.Data.Consts
import LeanVM.Core.Value.Tower
import LeanVM.Core.Value.FieldBits
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# leanXMSS's digest row

`xDigCmd` is one `KECCAK` in the even layout over a zero capacity, writing its value. Its nine cells
are the digest input `R ‖ P ‖ root ‖ FRAME ‖ M ‖ BE_32(e)`, `124` bytes, then `0x01`, zeros and
`0x80` (the padding): `R`'s first sixteen bytes `rnd[0]`, `R`'s last four, `P`, the root and
`FRAME`'s first four bytes in the cells `claim_cells` builds (`Hint.Words.gdg_eq`), `FRAME`'s other
sixteen `dg[4]`, the message, `BE_32(e)` and the padding's `0x01` in the tail (`tail_eval`), and
`CLOSE` last.

`digest_row` is the row's meaning, read in either direction.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Core.Value LeanVM.Core.Value.Keccak LeanVM.Guest.Ref

@[expose] public section

/-! ## The padding of the 124-byte input -/

/-- The bytes after the digest input in the row's cells: `0x01`, zeros to byte `135`'s `0x80`,
then the last lane pair's zero lane. -/
def digestPad : List UInt8 := 1 :: List.replicate 10 0 ++ [0x80] ++ List.replicate 8 0

/-- `CLOSE`'s sixteen bytes. -/
theorem cellBytes_close_digest :
    cellBytes (word (2 ^ 63) 0) = List.replicate 7 0 ++ [0x80] ++ List.replicate 8 0 := by
  decide +kernel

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
  decide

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

namespace XmssWords

variable {rd : Reader} {ρ : XName → E} {h : Hint} {rn e : ℕ}

/-- **The digest input's tail**: the index's big-endian bytes and the padding's `0x01`. -/
theorem tail_eval (c : XmssWords ρ h rn e) : xTail.eval ρ =
    word (tailNum (e % 256) (e / 2 ^ 8 % 256) (e / 2 ^ 16 % 256) (e / 2 ^ 24 % 256)) 0 := by
  have b := fun k (hk : k < 4) ↦ c.byte_eval hk
  have h24 : word (2 ^ 24) 0 = word (2 ^ 8) 0 * word (2 ^ 16) 0 := by
    rw [word_two_pow_mul (by norm_num)]; norm_num
  rw [← tail_word (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
    (Nat.mod_lt _ (by norm_num)), h24]
  simp only [xTail, xPow, kn, Tm.eval, b 0 (by norm_num), b 1 (by norm_num), b 2 (by norm_num),
    b 3 (by norm_num), Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.reduceMul]
  ring

/-- **The digest's cells hold its padded input.** -/
theorem digest_cells (c : XmssWords ρ h rn e) {msg : HashSig.Message} (hm : msg.bytes.toList = h.msgBytes) :
    xorRate zeroState (cellsBytes (([xRnd 0, xDg1, xDg2, xDg3, cn (guest_const% LX_FRAME), xDg5, xDg6, xDg7,
        kClose] : List (Tm XName)).map (Tm.eval ρ))) =
      xorRate zeroState (padBlock
        (xDigestInput (cellBytes (ρ (.rnd 0)) ++ leBytes rn 4) h.pBytes h.rootBytes msg e)) := by
  obtain ⟨e1, e2, e3, e5, e6, e7⟩ := c.words.gdg_eq c.ok c.rn_lt (f := 1701581312)
    (T := tailNum (e % 256) (e / 2 ^ 8 % 256) (e / 2 ^ 16 % 256) (e / 2 ^ 24 % 256))
  have hf0 : wordN (guest_const% LX_FRAME0) = word (2 ^ 32 * 1701581312) 0 := by norm_num [wordN]
  have hf : wordN (guest_const% LX_FRAME) = cellOf 3547239273752718945 212436070454 := by
    norm_num [wordN, cellOf, word, K.ofBits_zero]
  have hcells : ([xRnd 0, xDg1, xDg2, xDg3, cn (guest_const% LX_FRAME), xDg5, xDg6, xDg7, kClose] :
      List (Tm XName)).map (Tm.eval ρ) =
      [ρ (.rnd 0), gdg1 (fun i ↦ ρ (.h i)) (ρ (.rnd 1)), gdg2 fun i ↦ ρ (.h i),
        gdg3 (fun i ↦ ρ (.h i)) (wordN (guest_const% LX_FRAME0)), wordN (guest_const% LX_FRAME),
        gdg5 fun i ↦ ρ (.h i), gdg6 fun i ↦ ρ (.h i), gdg7 (fun i ↦ ρ (.h i)) (xTail.eval ρ)] ++
        [word (2 ^ 63) 0] := rfl
  have h0 : e % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have h1 : e / 2 ^ 8 % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have h2 : e / 2 ^ 16 % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have h3 : e / 2 ^ 24 % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have he := c.index_lt
  have hbe : HashSig.bigEndian 4 e = [UInt8.ofNat (e / 2 ^ 24 % 256), UInt8.ofNat (e / 2 ^ 16 % 256),
      UInt8.ofNat (e / 2 ^ 8 % 256), UInt8.ofNat (e % 256)] := by
    rw [← bigEndian_idxOf h0 h1 h2]
    congr 1
    omega
  have hin : xDigestInput (cellBytes (ρ (.rnd 0)) ++ leBytes rn 4) h.pBytes h.rootBytes msg e =
      cellBytes (ρ (.rnd 0)) ++ (leBytes rn 4 ++ h.pBytes ++ h.rootBytes ++ leBytes 1701581312 4 ++
        (leBytes 3547239273752718945 8 ++ leBytes 212436070454 8) ++ h.msgBytes) ++
        HashSig.bigEndian 4 e := by
    simp only [xDigestInput, LeanXmss.framedMessage, hm, ← frame_numbers, List.append_assoc]
  have hlen : (xDigestInput (cellBytes (ρ (.rnd 0)) ++ leBytes rn 4) h.pBytes h.rootBytes msg e).length = 124 := by
    rw [hin, hbe]
    simp [length_pBytes, length_rootBytes, length_msgBytes]
  rw [hcells, hf0, hf, c.tail_eval, e1, e2, e3, e5, e6, e7, cellsBytes_append,
    digestCells_bytes c.ok _ _ c.rn_lt (by norm_num) (tailNum_lt h0 h1 h2 h3),
    cellBytes_cellOf (by norm_num) (by norm_num), leBytes_tailNum h0 h1 h2 h3,
    ← xorRate_pad (R := digestPad) (by rw [hlen]; norm_num) (by rw [hlen]; decide), hin, hbe]
  congr 1
  simp only [cellsBytes_cons, cellsBytes_nil, List.append_nil, cellBytes_close_digest, digestPad, List.append_assoc]

/-- **The digest's row**: it holds exactly when `rnd[0]` is a cell and `digest[0]` is the hash of
`R ‖ P ‖ root ‖ FRAME ‖ M ‖ BE_32(e)`, `R` being `rnd`'s bytes. -/
theorem digest_row (c : XmssWords ρ h rn e) {msg : HashSig.Message} (hm : msg.bytes.toList = h.msgBytes) :
    xDigCmd.Sat rd ρ ↔ (ρ (.rnd 0)).limb 2 = 0 ∧ ρ .dig = valueWord
      (kHash (xDigestInput (cellBytes (ρ (.rnd 0)) ++ leBytes rn 4) h.pBytes h.rootBytes msg e)) := by
  set D := xDigestInput (cellBytes (ρ (.rnd 0)) ++ leBytes rn 4) h.pBytes h.rootBytes msg e with hD
  have hlen : D.length < 136 := by
    simp [hD, xDigestInput, LeanXmss.framedMessage, LeanXmss.context, HashSig.bigEndian, length_pBytes, length_rootBytes]
  have hh : kHash D = outputValue (keccakF1600 (xorRate zeroState (padBlock D))) := by
    rw [← List.nil_append D, ← kstep_eq_kHash (pre := []) (by simpa using hlen)]
    rfl
  -- the cells but `rnd[0]` are sums of words with zero top limbs
  have ht : (∀ x ∈ ([xRnd 0, xDg1, xDg2, xDg3, cn (guest_const% LX_FRAME), xDg5, xDg6, xDg7, kClose] :
      List (Tm XName)).map (Tm.eval ρ), x.limb 2 = 0) ∧ (word (2 ^ 63) 0).limb 1 = 0 ↔ (ρ (.rnd 0)).limb 2 = 0 := by
    obtain ⟨e1, e2, e3, e5, e6, e7⟩ := c.words.gdg_eq c.ok c.rn_lt (f := 1701581312)
      (T := tailNum (e % 256) (e / 2 ^ 8 % 256) (e / 2 ^ 16 % 256) (e / 2 ^ 24 % 256))
    have hf0 : wordN (guest_const% LX_FRAME0) = word (2 ^ 32 * 1701581312) 0 := by norm_num [wordN]
    simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    refine ⟨fun h ↦ h.1.1, fun h0 ↦ ⟨⟨h0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by decide +kernel⟩⟩
    · exact (congrArg (E.limb · 2) e1).trans rfl
    · exact (congrArg (E.limb · 2) e2).trans rfl
    · exact (congrArg (E.limb · 2) ((congrArg (gdg3 _) hf0).trans e3)).trans rfl
    · exact (by decide +kernel : (wordN (guest_const% LX_FRAME)).limb 2 = 0)
    · exact (congrArg (E.limb · 2) e5).trans rfl
    · exact (congrArg (E.limb · 2) e6).trans rfl
    · exact (congrArg (E.limb · 2) ((congrArg (gdg7 _) c.tail_eval).trans e7)).trans rfl
    · exact (by decide +kernel : (word (2 ^ 63) 0).limb 2 = 0)
  have hrow := evenRow_iff (w := .value) (outs := [ρ .dig])
    (cells := ([xRnd 0, xDg1, xDg2, xDg3, cn (guest_const% LX_FRAME), xDg5, xDg6, xDg7, kClose] :
      List (Tm XName)).map (Tm.eval ρ)) rfl
  rw [show (_ : List E).getD 8 0 = word (2 ^ 63) 0 from rfl, ht, c.digest_cells hm, keccakWrites_value rfl, ← hh] at hrow
  exact ⟨fun h ↦ hrow.mp h.2.2, fun h ↦ ⟨rfl, rfl, hrow.mpr h⟩⟩

end XmssWords

end
end LeanVM.Guest.B1.Sig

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

`xDigCmd` reads `digestWords`, with the frame's constants and a tail that holds `BE_32(e)` and the padding's `0x01`
(`tail_eval`), and writes its value: `digestRow_iff` gives the row's meaning, `digest_row`, read in either direction.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Core.Value LeanVM.Core.Value.Keccak LeanVM.Guest.Ref

@[expose] public section

/-! ## The guest's constants -/

/-- The frame's first four bytes, as the number whose `x^32` multiple the guest's constant is. -/
abbrev xFrameF : ℕ := (guest_const% LX_FRAME0) / 2 ^ 32

theorem xFrame0_word : wordN (guest_const% LX_FRAME0) = word (2 ^ 32 * xFrameF) 0 := by decide +kernel

/-- **The frame's bytes**: the first four, then the frame cell's sixteen. -/
theorem xFrame_bytes : leBytes xFrameF 4 ++ cellBytes (wordN (guest_const% LX_FRAME)) =
    [0, UInt8.ofNat LeanXmss.context.length] ++ LeanXmss.context := by
  decide +kernel

/-! ## The digest -/

namespace XmssWords

variable {rd : Reader} {ρ : XName → E} {h : Hint} {rn e : ℕ}

/-- **The digest input's tail**: the index's big-endian bytes and the padding's `0x01`. -/
theorem tail_eval (c : XmssWords ρ h rn e) : xTail.eval ρ = word (be4 e + 2 ^ 32) 0 := by
  have b := fun k (hk : k < 4) ↦ c.byte_eval hk
  have h0 : e / 2 ^ (8 * 0) % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have h1 : e / 2 ^ (8 * 1) % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have h2 : e / 2 ^ (8 * 2) % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have h3 : e / 2 ^ (8 * 3) % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have hn : be4 e + 2 ^ 32 = e / 2 ^ (8 * 3) % 256 + 2 ^ 8 * (e / 2 ^ (8 * 2) % 256) +
      2 ^ 16 * (e / 2 ^ (8 * 1) % 256) + 2 ^ 24 * (e / 2 ^ (8 * 0) % 256) + 2 ^ 32 := by
    simp only [be4, Nat.reduceMul, pow_zero, Nat.div_one]
    omega
  have h24 : word (2 ^ 24) 0 = word (2 ^ 8) 0 * word (2 ^ 16) 0 := by
    rw [word_two_pow_mul (by norm_num)]; norm_num
  have e' : xTail.eval ρ = word (e / 2 ^ (8 * 3) % 256) 0 + word (2 ^ 8) 0 * word (e / 2 ^ (8 * 2) % 256) 0 +
      word (2 ^ 16) 0 * word (e / 2 ^ (8 * 1) % 256) 0 + word (2 ^ 24) 0 * word (e / 2 ^ (8 * 0) % 256) 0 +
      word (2 ^ 32) 0 := by
    rw [h24]
    simp only [xTail, xPow, kn, Tm.eval, b 0 (by norm_num), b 1 (by norm_num), b 2 (by norm_num), b 3 (by norm_num)]
    ring
  rw [e', hn]
  generalize e / 2 ^ (8 * 0) % 256 = b0 at *
  generalize e / 2 ^ (8 * 1) % 256 = b1 at *
  generalize e / 2 ^ (8 * 2) % 256 = b2 at *
  generalize e / 2 ^ (8 * 3) % 256 = b3 at *
  rw [word_two_pow_mul (by omega), word_two_pow_mul (by omega), word_two_pow_mul (by omega)]
  simp only [word_add_word, Nat.xor_zero]
  rw [xor_lt_mul (s := 8) (r := b3) (by omega), xor_lt_mul (s := 16) (r := b3 + 2 ^ 8 * b2) (by omega),
    xor_lt_mul (s := 24) (r := b3 + 2 ^ 8 * b2 + 2 ^ 16 * b1) (by omega), xor_pow (by omega)]

/-- **The digest's row**: it holds exactly when `rnd[0]` is a cell and `digest[0]` is the hash of
`R ‖ P ‖ root ‖ FRAME ‖ M ‖ BE_32(e)`, `R` being `rnd`'s bytes. -/
theorem digest_row (c : XmssWords ρ h rn e) {msg : HashSig.Message} (hm : msg.bytes.toList = h.msgBytes) :
    xDigCmd.Sat rd ρ ↔ (ρ (.rnd 0)).limb 2 = 0 ∧ ρ .dig = valueWord
      (kHash (xDigestInput (cellBytes (ρ (.rnd 0)) ++ leBytes rn 4) h.pBytes h.rootBytes msg e)) := by
  set D := xDigestInput (cellBytes (ρ (.rnd 0)) ++ leBytes rn 4) h.pBytes h.rootBytes msg e with hD
  have hlen : D.length < 136 := by
    simp [hD, xDigestInput, LeanXmss.framedMessage, LeanXmss.context, length_pBytes, length_rootBytes]
  have hb : leBytes (be4 e) 4 = HashSig.bigEndian 4 e := by
    have := leBytes_leNat (HashSig.bigEndian 4 e)
    rwa [leNat_bigEndian_four, length_bigEndian] at this
  have he := be4_lt e
  have htl : leBytes (be4 e + 2 ^ 32) 8 = HashSig.bigEndian 4 e ++
      1 :: List.replicate (7 - (HashSig.bigEndian 4 e).length) 0 := by
    have := leBytes_add_mul (be4 e) 1 4 4 (by norm_num; omega)
    rw [hb] at this
    rw [length_bigEndian]
    exact this.trans (congrArg _ (by decide))
  have hrow := digestRow_iff c.words c.ok c.rn_lt (w := 9) (outs := [ρ .dig]) (r0 := ρ (.rnd 0))
    (frame := wordN (guest_const% LX_FRAME)) (f := xFrameF) (D := D) (by decide +kernel) (by omega) (by decide +kernel)
    htl (by rw [xFrame_bytes, hD, xDigestInput, LeanXmss.framedMessage, hm]; simp only [List.append_assoc])
  have hins : ([xRnd 0, xDg1, xDg2, xDg3, cn (guest_const% LX_FRAME), xDg5, xDg6, xDg7, kClose] ++ zeroRun).map
      (Tm.eval ρ) = digestWords (fun i ↦ ρ (.h i)) (ρ (.rnd 0)) (ρ (.rnd 1)) (word (2 ^ 32 * xFrameF) 0)
        (wordN (guest_const% LX_FRAME)) (word (be4 e + 2 ^ 32) 0) ++ [0, 0, 0, 0] := by
    rw [← xFrame0_word, ← c.tail_eval]
    rfl
  refine (and_iff_right rfl).trans ((and_iff_right rfl).trans ?_)
  rw [hins]
  refine hrow.trans (and_congr_right fun _ ↦ ?_)
  rw [keccakWrites_9 rfl, outputValue_eq_take, ← keccak256_one _ hlen]
  rfl

end XmssWords

end
end LeanVM.Guest.B1.Sig

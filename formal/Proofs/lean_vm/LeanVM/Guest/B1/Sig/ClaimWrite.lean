/-
  LeanVM.Guest.B1.Sig.ClaimWrite

  The claim a raw signature's check writes from its pinned hint (`lxWrite`, `spWrite`) is the one
  its claim cells' honest hint gives (`lxRaw`, `spRaw`).
-/

module

public import LeanVM.Guest.B1.Sig.ClaimCanon
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.KeccakInj
import LeanVM.Parameters.Field
import Mathlib.Tactic.IntervalCases

/-!
# A raw signature's written claim

`verify_lean_xmss` and `verify_lean_sphincs` write their claim from the hint `c` (`lxWrite`,
`spWrite`): beside cells of `canonCells c`, the pieces `c[12]` (`z`'s bytes `2` to `6`, `z` the low
limb of `c[4]`) and, for leanXMSS, `c[17]`, `c[18]`, `c[19]` (the low limb of `c[7]`, two bytes at a
time), and `c[2]`, the claim's cell less `c[15]` (`z`'s low two bytes). The rows that pin the claim
cells (`canonical_claim`, the value reads) pin these to the pieces the honest hint of
`canonCells c` holds (`Prover.claimHint`), byte by byte (`cellByte`): `lx_write_sound`,
`sp_write_sound`.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash
open LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak

@[expose] public section

/-- A 16-bit piece's bytes: the word's first two. -/
theorem cellByte_piece16 (w : UInt64) {r : ℕ} (hr : r < 16) :
    cellByte (Prover.piece16 w) r = if r < 2 then byteOf w r else 0 := by
  rw [cellByte_eq _ hr]
  interval_cases r <;> simp [Prover.piece16, ofK]

/-- A `piece32`'s bytes: the word's first four at bytes `12` to `16`. -/
theorem cellByte_piece32 (w : UInt64) {r : ℕ} (hr : r < 16) :
    cellByte (Prover.piece32 w) r = if 12 ≤ r then byteOf w (r - 12) else 0 := by
  rw [cellByte_eq _ hr]
  interval_cases r <;> simp [Prover.piece32, byteOf_shl32]

/-- A word of two bytes, `a`, is the 16-bit piece of a word with the same first two bytes. -/
theorem eq_piece16 {a : E} {w : UInt64} (ta : a.c0.lane >>> 16 = 0) (ta' : a.c1 = 0) (ta'' : a.c2 = 0)
    (h : ∀ r < 2, byteOf a.c0.lane r = byteOf w r) : a = Prover.piece16 w := by
  refine eq_of_cellByte ta'' rfl fun r hr => ?_
  rw [cellByte_piece16 w hr]
  interval_cases r <;>
    simp [cellByte_lo, cellByte_hi, ta', h, byteOf_tail ta]

/-- **`c[15]` and `c[12]` are the pieces of `c[4]`'s low limb**: `c[4] = c[15] + c[12] HI32_X16 + d`, `d`'s
first six bytes zero, `c[15]` of two bytes and `c[12]` a value read's cell `4`. -/
theorem canon_pieces {c4 c12 c15 d : E} (t15 : c15.c0.lane >>> 16 = 0) (t15' : c15.c1 = 0) (u15 : c15.c2 = 0)
    (r12 : c12.c0 = 0) (r12' : c12.c1.lane &&& 0xFFFFFFFF = 0) (u12 : c12.c2 = 0) (hd : ∀ r < 6, cellByte d r = 0)
    (h4 : c4 = c15 + c12 * hi32x16W + d) :
    c15 = Prover.piece16 c4.c0.lane ∧ c12 = Prover.piece32 (c4.c0.lane >>> 16) := by
  have l32 : ∀ k < 4, byteOf c12.c1.lane k = 0 := fun _ hk => byteOf_lo32 r12' hk
  have key : ∀ r < 6, byteOf c4.c0.lane r = cellByte c15 r ^^^ byteOf c12.c1.lane (r + 2) := by
    intro r hr
    rw [← cellByte_lo c4 (by omega), h4, cellByte_add, cellByte_add,
      mul_hi32x16W r12 u12 (toNat_mod_of_lo32 r12'), hd r hr]
    interval_cases r <;> simp [cellByte_lo, byteOf_shr16]
  refine ⟨eq_piece16 t15 t15' u15 fun r hr => ?_, eq_of_cellByte u12 rfl fun r hr => ?_⟩
  · rw [key r (by omega), l32 (r + 2) (by omega), cellByte_lo _ (by omega)]
    simp
  · rw [cellByte_piece32 _ hr]
    interval_cases r <;>
      simp [cellByte_lo, cellByte_hi, r12, l32, byteOf_shr16, key, byteOf_tail t15]

/-- **`c[17]`, `c[18]`, `c[19]` are the pieces of `c[7]`'s low limb** (leanXMSS):
`c[7] = c[17] + c[18] x^16 + c[19] x^32 + LX_PAD7`, the pieces of two bytes. -/
theorem lx_pieces7 {c7 c17 c18 c19 : E} (t17 : c17.c0.lane >>> 16 = 0) (t17' : c17.c1 = 0) (u17 : c17.c2 = 0)
    (t18 : c18.c0.lane >>> 16 = 0) (t18' : c18.c1 = 0) (u18 : c18.c2 = 0) (t19 : c19.c0.lane >>> 16 = 0)
    (t19' : c19.c1 = 0) (u19 : c19.c2 = 0)
    (h7 : c7 = c17 + c18 * x16W + c19 * x32W + lxPad7) :
    c17 = Prover.piece16 c7.c0.lane ∧ c18 = Prover.piece16 (c7.c0.lane >>> 16) ∧
      c19 = Prover.piece16 (c7.c0.lane >>> 32) := by
  have key : ∀ r < 6, byteOf c7.c0.lane r =
      cellByte c17 r ^^^ byteOf (c18.c0.lane <<< 16) r ^^^ byteOf (c19.c0.lane <<< 32) r := by
    intro r hr
    rw [← cellByte_lo c7 (by omega), h7, cellByte_add, cellByte_add, cellByte_add, mul_x16W t18' u18 t18,
      mul_x32W t19' u19 t19, lxPad7_byte r (by omega)]
    interval_cases r <;> simp [cellByte_lo]
  refine ⟨eq_piece16 t17 t17' u17 fun r hr => ?_, eq_piece16 t18 t18' u18 fun r hr => ?_,
    eq_piece16 t19 t19' u19 fun r hr => ?_⟩ <;>
    interval_cases r <;>
    simp [key, cellByte_lo, byteOf_shl16, byteOf_shl32, byteOf_shr16, byteOf_shr32, byteOf_tail t17,
      byteOf_tail t18]

theorem e_add_add_self (a b : E) : a + b + b = a := by
  rw [add_assoc, e_add_self, add_zero]

/-- **A leanXMSS check's written claim is its claim cells' `lxRaw`**: the rows and rebuilds that make
`canonCells c` a claim's (`lx_canon_sound`) pin the pieces the check writes. -/
theorem lx_write_sound {c : ℕ → E} {outs oA oB : List E}
    (hV : KeccakHolds (.mk {val := true, outAll := true}) (canonV1 c) outs)
    (hQ : KeccakHolds (.mk {odd := true, outAll := true}) (canonQ1 c) outs)
    (hA : KeccakHolds (.mk {val := true}) (lxCanonA c) oA)
    (hB : KeccakHolds (.mk {val := true}) (lxCanonB c) oB)
    (h4 : c 4 = c 15 + c 12 * hi32x16W + lxD3Frame)
    (h7 : c 7 = c 17 + c 18 * x16W + c 19 * x32W + lxPad7) :
    lxRaw (canonCells c) =
      #v[c 2, c 3, c 5 + lxM0Frame + c 17, c 6, c 18 + c 19 * x16W + c 12 * yInvW] := by
  obtain ⟨s, hV', hQ'⟩ := keccakHolds_outAll_input_eq (f := .mk {val := true, outAll := true})
    (f' := .mk {odd := true, outAll := true}) rfl rfl rfl rfl rfl hV hQ
  obtain ⟨sA, hA', -⟩ := hA
  obtain ⟨sB, hB', -⟩ := hB
  obtain ⟨t15, t15', -, -, -, -, -, -⟩ := canon_rows (fV := .mk {val := true, outAll := true})
    (fQ := .mk {odd := true, outAll := true}) rfl rfl hV' hQ'
  obtain ⟨-, r12, r12', -, -, t17, t17', -, u12, -, u17⟩ := check_row (f := .mk {val := true}) rfl hA'
  obtain ⟨-, -, -, t18, t18', t19, t19', -, -, u18, u19⟩ := check_row (f := .mk {val := true}) rfl hB'
  have u15 : (c 15).c2 = 0 := ((keccakInput_val (f := .mk {val := true}) rfl _ _).mp hA').1 7
  obtain ⟨p15, p12⟩ := canon_pieces t15 t15' u15 r12 r12' u12
    (fun r hr => by rw [lxD3Frame_byte r (by omega)]; simp [hr]) h4
  obtain ⟨p17, p18, p19⟩ := lx_pieces7 t17 t17' u17 t18 t18' u18 t19 t19' u19 h7
  rw [show lxRaw (canonCells c) = #v[c 2 + c 15 + Prover.piece16 (c 4).c0.lane, c 3,
      c 5 + lxM0Frame + Prover.piece16 (c 7).c0.lane, c 6, Prover.piece16 ((c 7).c0.lane >>> 16) +
      Prover.piece16 ((c 7).c0.lane >>> 32) * x16W + Prover.piece32 ((c 4).c0.lane >>> 16) * yInvW] from rfl,
    ← p15, ← p12, ← p17, ← p18, ← p19, e_add_add_self]

/-- **A leanSPHINCS check's written claim is its claim cells' `spRaw`** (`sp_canon_sound`'s rows). -/
theorem sp_write_sound {c : ℕ → E} {outs oA : List E}
    (hV : KeccakHolds (.mk {val := true, outAll := true}) (canonV1 c) outs)
    (hQ : KeccakHolds (.mk {odd := true, outAll := true}) (canonQ1 c) outs)
    (hA : KeccakHolds (.mk {val := true}) (spCanonA c) oA)
    (h4 : c 4 = c 15 + c 12 * hi32x16W + spD3Frame) :
    spRaw (canonCells c) = #v[c 2, c 3, c 5, c 6, c 7 + spPad7 + c 12 * yInvW] := by
  obtain ⟨s, hV', hQ'⟩ := keccakHolds_outAll_input_eq (f := .mk {val := true, outAll := true})
    (f' := .mk {odd := true, outAll := true}) rfl rfl rfl rfl rfl hV hQ
  obtain ⟨sA, hA', -⟩ := hA
  obtain ⟨t15, t15', -, -, -, -, -, -⟩ := canon_rows (fV := .mk {val := true, outAll := true})
    (fQ := .mk {odd := true, outAll := true}) rfl rfl hV' hQ'
  obtain ⟨-, r12, r12', -, -, -, -, -, u12, -, -⟩ := check_row (f := .mk {val := true}) rfl hA'
  have u15 : (c 15).c2 = 0 := ((keccakInput_val (f := .mk {val := true}) rfl _ _).mp hA').1 7
  obtain ⟨p15, p12⟩ := canon_pieces t15 t15' u15 r12 r12' u12
    (fun r hr => by rw [spD3Frame_byte r (by omega)]; simp [hr]) h4
  rw [show spRaw (canonCells c) = #v[c 2 + c 15 + Prover.piece16 (c 4).c0.lane, c 3, c 5, c 6,
      c 7 + spPad7 + Prover.piece32 ((c 4).c0.lane >>> 16) * yInvW] from rfl, ← p15, ← p12, e_add_add_self]

end

end LeanVM.Guest.B1.Sig

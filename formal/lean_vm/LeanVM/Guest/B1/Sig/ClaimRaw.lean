/-
  LeanVM.Guest.B1.Sig.ClaimRaw

  The claim a raw signature's check writes for an honest hint (`lxRaw`, `spRaw`) is the claim's five
  cells (`Node.LeanXmssClaim.toClaim`, `Node.LeanSphincsClaim.toClaim`).
-/

module

public import LeanVM.Guest.B1.Sig.ClaimCanon
import LeanVM.Guest.B1.Sig.ClaimCanonHonest
import LeanVM.Parameters.Field
import Common.Codec
import Mathlib.Tactic.IntervalCases

/-!
# A raw signature's claim

* `lxRaw_cells`, `spRaw_cells`: the cells a check writes from a claim's cells' honest hint are the
  claim's `toClaim`.

Byte by byte (`cellByte`): a claim's cells' bytes are `claimByte` of its key's and message's
(`Node.getD_claimBytes`), the hint's cells' `lxTpl` or `spTpl` of them (`lx_cellByte`,
`sp_cellByte`), and its pieces' bytes are those cells' bytes moved.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak

@[expose] public section

/-! ## Bytes -/

private theorem claimOfBytes_byte (bytes : List UInt8) {i r : ℕ} (hi : i < 5) (hr : r < 16) :
    cellByte (Node.claimOfBytes bytes)[i] r = bytes.getD (16 * i + r) 0 := by
  rw [Node.claimOfBytes, Vector.getElem_ofFn, cellByte_lanes _ _ _ hr]
  dsimp only
  split_ifs <;> exact congrArg (bytes.getD · 0) (by omega)

/-- A 16-bit piece's bytes: the word's first two. -/
private theorem cellByte_piece16 (w : UInt64) {r : ℕ} (hr : r < 16) :
    cellByte (Prover.piece16 w) r = if r < 2 then byteOf w r else 0 := by
  rw [cellByte_eq _ hr]
  interval_cases r <;> simp [Prover.piece16, ofK]

/-- A 16-bit piece times `x^16`: the word's first two bytes at bytes `2` and `3`. -/
private theorem cellByte_piece16_x16 (w : UInt64) {r : ℕ} (hr : r < 16) :
    cellByte (Prover.piece16 w * x16W) r = if 2 ≤ r ∧ r < 4 then byteOf w (r - 2) else 0 := by
  have h := slotTail_piece16 w
  rw [mul_x16W h.2 rfl h.1, cellByte_eq _ hr]
  interval_cases r <;> simp [Prover.piece16, ofK, byteOf_shl16]

/-- A `piece32` times `y⁻¹`: the word's first four bytes at bytes `4` to `8`. -/
private theorem cellByte_piece32_yInv (w : UInt64) {r : ℕ} (hr : r < 16) :
    cellByte (Prover.piece32 w * yInvW) r = if 4 ≤ r ∧ r < 8 then byteOf w (r - 4) else 0 := by
  rw [mul_yInvW rfl rfl, cellByte_eq _ hr]
  interval_cases r <;> simp [Prover.piece32, byteOf_shl32]

private theorem claimOfBytes_limb2 (bytes : List UInt8) {i : ℕ} (hi : i < 5) :
    (Node.claimOfBytes bytes)[i].limb 2 = 0 := by
  rw [Node.claimOfBytes, Vector.getElem_ofFn]
  rfl

private theorem lxM0Frame_limb2 : lxM0Frame.limb 2 = 0 := rfl
private theorem spPad7_limb2 : spPad7.limb 2 = 0 := rfl

/-! ## leanXMSS -/

private theorem lx_param (cl : Node.LeanXmssClaim) :
    HashSig.littleEndianBytes 18 cl.1.fields.parameter = cl.1.bytes.toList.drop 18 :=
  HashSig.littleEndianBytes_ofLittleEndianBytes (by simp)

private theorem lx_root (cl : Node.LeanXmssClaim) :
    HashSig.littleEndianBytes 18 cl.1.fields.root = cl.1.bytes.toList.take 18 :=
  HashSig.littleEndianBytes_ofLittleEndianBytes (by simp)

private theorem lx_toClaim_byte (cl : Node.LeanXmssClaim) {i b : ℕ} (hi : i < 5) (hb : b < 16) :
    cellByte cl.toClaim[i] b =
      Node.claimByte (fun k ↦ (HashSig.littleEndianBytes 18 cl.1.fields.parameter).getD k 0)
        (fun k ↦ (HashSig.littleEndianBytes 18 cl.1.fields.root).getD k 0)
        (fun k ↦ cl.2.bytes.toList.getD k 0) 30 (16 * i + b) := by
  rw [Node.LeanXmssClaim.toClaim, claimOfBytes_byte _ hi hb, Node.LeanXmssClaim.bytes,
    Node.getD_claimBytes (by simp) (by simp) (by omega), lx_param, lx_root]

private theorem lxRaw_limb2 (cl : Node.LeanXmssClaim) {i : ℕ} (hi : i < 5) : (lxRaw cl.cells)[i].limb 2 = 0 := by
  have hz : ∀ a, (cl.cells.getD a 0).limb 2 = 0 := limb2_getD (packedClaimCells_limb2 _ _ _)
  interval_cases i
  · show (cl.cells.getD 2 0 + Prover.piece16 (cl.cells.getD 4 0).c0.lane).limb 2 = 0
    simp [-List.getD_eq_getElem?_getD, limb_add, hz, Prover.piece16]
  · exact hz 3
  · show (cl.cells.getD 5 0 + lxM0Frame + Prover.piece16 (cl.cells.getD 7 0).c0.lane).limb 2 = 0
    simp [-List.getD_eq_getElem?_getD, limb_add, hz, Prover.piece16, lxM0Frame_limb2]
  · exact hz 6
  · show (Prover.piece16 ((cl.cells.getD 7 0).c0.lane >>> 16) +
        Prover.piece16 ((cl.cells.getD 7 0).c0.lane >>> 32) * x16W +
        Prover.piece32 ((cl.cells.getD 4 0).c0.lane >>> 16) * yInvW).limb 2 = 0
    rw [mul_x16W (slotTail_piece16 _).2 rfl (slotTail_piece16 _).1, mul_yInvW rfl rfl]
    simp [limb_add, Prover.piece16]

theorem lxRaw_cells (cl : Node.LeanXmssClaim) : lxRaw cl.cells = cl.toClaim := by
  have hb : ∀ a k : ℕ, a < 8 → k < 8 → byteOf (cl.cells[a]?.getD 0).c0.lane k =
      lxTpl (fun k ↦ (HashSig.littleEndianBytes 18 cl.1.fields.parameter).getD k 0)
        (fun k ↦ (HashSig.littleEndianBytes 18 cl.1.fields.root).getD k 0)
        (fun k ↦ cl.2.bytes.toList.getD k 0) (16 * a + k) := fun a k ha hk ↦ by
    rw [← List.getD_eq_getElem?_getD, ← cellByte_lo _ hk, lx_cellByte cl ha (by omega)]
  refine Vector.ext fun i hi ↦ eq_of_cellByte (lxRaw_limb2 cl hi) (claimOfBytes_limb2 _ hi) fun r hr ↦ ?_
  rw [lx_toClaim_byte cl hi hr]
  interval_cases i
  · show cellByte (cl.cells.getD 2 0 + Prover.piece16 (cl.cells.getD 4 0).c0.lane) r = _
    rw [cellByte_add, lx_cellByte cl (a := 2) (by omega) hr, cellByte_piece16 _ hr]
    interval_cases r <;> simp [lxTpl, lxBlk, Node.claimByte, hb]
  · show cellByte (cl.cells.getD 3 0) r = _
    rw [lx_cellByte cl (a := 3) (by omega) hr]
    interval_cases r <;> simp [lxTpl, lxBlk, Node.claimByte]
  · show cellByte (cl.cells.getD 5 0 + lxM0Frame + Prover.piece16 (cl.cells.getD 7 0).c0.lane) r = _
    rw [cellByte_add, cellByte_add, lx_cellByte cl (a := 5) (by omega) hr, lxM0Frame_byte r hr,
      cellByte_piece16 _ hr]
    interval_cases r <;> simp [lxTpl, lxBlk, lxBlk0, Node.claimByte, hb]
  · show cellByte (cl.cells.getD 6 0) r = _
    rw [lx_cellByte cl (a := 6) (by omega) hr]
    interval_cases r <;> simp [lxTpl, lxBlk, Node.claimByte]
  · show cellByte (Prover.piece16 ((cl.cells.getD 7 0).c0.lane >>> 16) +
        Prover.piece16 ((cl.cells.getD 7 0).c0.lane >>> 32) * x16W +
        Prover.piece32 ((cl.cells.getD 4 0).c0.lane >>> 16) * yInvW) r = _
    rw [cellByte_add, cellByte_add, cellByte_piece16 _ hr, cellByte_piece16_x16 _ hr, cellByte_piece32_yInv _ hr]
    interval_cases r <;> simp [lxTpl, lxBlk, Node.claimByte, hb, byteOf_shr16, byteOf_shr32]

/-! ## leanSPHINCS -/

private theorem sp_toClaim_byte (cl : Node.LeanSphincsClaim) {i b : ℕ} (hi : i < 5) (hb : b < 16) :
    cellByte cl.toClaim[i] b =
      Node.claimByte (fun k ↦ (cl.1.bytes.toList.take 18).getD k 0) (fun k ↦ (cl.1.bytes.toList.drop 18).getD k 0)
        (fun k ↦ cl.2.bytes.toList.getD k 0) 32 (16 * i + b) := by
  rw [Node.LeanSphincsClaim.toClaim, claimOfBytes_byte _ hi hb, Node.LeanSphincsClaim.bytes,
    Node.getD_claimBytes (by simp) (by simp) (by omega)]

private theorem spRaw_limb2 (cl : Node.LeanSphincsClaim) {i : ℕ} (hi : i < 5) : (spRaw cl.cells)[i].limb 2 = 0 := by
  have hz : ∀ a, (cl.cells.getD a 0).limb 2 = 0 := limb2_getD (packedClaimCells_limb2 _ _ _)
  interval_cases i
  · show (cl.cells.getD 2 0 + Prover.piece16 (cl.cells.getD 4 0).c0.lane).limb 2 = 0
    simp [-List.getD_eq_getElem?_getD, limb_add, hz, Prover.piece16]
  · exact hz 3
  · exact hz 5
  · exact hz 6
  · show (cl.cells.getD 7 0 + spPad7 + Prover.piece32 ((cl.cells.getD 4 0).c0.lane >>> 16) * yInvW).limb 2 = 0
    rw [mul_yInvW rfl rfl]
    simp [-List.getD_eq_getElem?_getD, limb_add, hz, spPad7_limb2]

theorem spRaw_cells (cl : Node.LeanSphincsClaim) : spRaw cl.cells = cl.toClaim := by
  have hb : ∀ a k : ℕ, a < 8 → k < 8 → byteOf (cl.cells[a]?.getD 0).c0.lane k =
      spTpl (fun k ↦ (cl.1.bytes.toList.take 18).getD k 0) (fun k ↦ (cl.1.bytes.toList.drop 18).getD k 0)
        (fun k ↦ cl.2.bytes.toList.getD k 0) (16 * a + k) := fun a k ha hk ↦ by
    rw [← List.getD_eq_getElem?_getD, ← cellByte_lo _ hk, sp_cellByte cl ha (by omega)]
  refine Vector.ext fun i hi ↦ eq_of_cellByte (spRaw_limb2 cl hi) (claimOfBytes_limb2 _ hi) fun r hr ↦ ?_
  rw [sp_toClaim_byte cl hi hr]
  interval_cases i
  · show cellByte (cl.cells.getD 2 0 + Prover.piece16 (cl.cells.getD 4 0).c0.lane) r = _
    rw [cellByte_add, sp_cellByte cl (a := 2) (by omega) hr, cellByte_piece16 _ hr]
    interval_cases r <;> simp [spTpl, spBlk, Node.claimByte, hb]
  · show cellByte (cl.cells.getD 3 0) r = _
    rw [sp_cellByte cl (a := 3) (by omega) hr]
    interval_cases r <;> simp [spTpl, spBlk, Node.claimByte]
  · show cellByte (cl.cells.getD 5 0) r = _
    rw [sp_cellByte cl (a := 5) (by omega) hr]
    interval_cases r <;> simp [spTpl, spBlk, Node.claimByte]
  · show cellByte (cl.cells.getD 6 0) r = _
    rw [sp_cellByte cl (a := 6) (by omega) hr]
    interval_cases r <;> simp [spTpl, spBlk, Node.claimByte]
  · show cellByte (cl.cells.getD 7 0 + spPad7 + Prover.piece32 ((cl.cells.getD 4 0).c0.lane >>> 16) * yInvW) r = _
    rw [cellByte_add, cellByte_add, sp_cellByte cl (a := 7) (by omega) hr, spPad7_byte r hr,
      cellByte_piece32_yInv _ hr]
    interval_cases r <;> simp [spTpl, spBlk, spBlk0, Node.claimByte, hb, byteOf_shr16]

end

end LeanVM.Guest.B1.Sig

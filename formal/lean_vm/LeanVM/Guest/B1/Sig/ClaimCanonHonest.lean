/-
  LeanVM.Guest.B1.Sig.ClaimCanonHonest

  An honest claim's hint passes the canonical claim rows (`canonical_claim`, `verify_lean_xmss`,
  `verify_lean_sphincs`), its claim cells (`canonCells`) the claim's.
-/

module

public import LeanVM.Guest.B1.Sig.ClaimCanonDefs
public import LeanVM.Guest.Core
public import Statement.LeanVmGuestProver
import LeanVM.Guest.B1.Sig.ClaimCanon
public import LeanVM.Guest.Value.KeccakLayout
import LeanVM.Semantics.KeccakBytes
import LeanVM.Parameters.Field
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

/-!
# The canonical claim rows, honestly

The hint `lxClaimHint` (`spClaimHint`) of a claim's cells passes the rows' reads and rebuilds:

* V1 and Q1 read the same state: V1's value slots put `P` at lanes `7` to `9`, where Q1 reads the
  claim's cells `2` and `3`, and both read the limbs of cells `3` to `5` at lanes `10` to `14`;
* the check rows' reads are range checks the honest pieces pass (`piece16`, `piece32`);
* the rebuilt cells are the claim's: the pieces put back at their bytes, plus the claim's constant
  bytes;
* `canonCells` of the hint is the claim's cells, `c[2] + c[15]` cancelling `piece16`.

`lx_canon_complete`, `sp_canon_complete`.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value.Keccak
open LeanVM.Guest.Prover

@[expose] public section

/-- Words equal byte by byte. -/
local macro "bytes" : tactic =>
  `(tactic| (apply eq_of_bytes; intro k hk; interval_cases k <;>
    simp [byteOf_shl16, byteOf_shl32, byteOf_shr16, byteOf_shr32, byteOf_shr48]))

/-! ## Words -/

section Words

private theorem limb0 (x : E) : x.limb 0 = x.c0 := rfl
private theorem limb1 (x : E) : x.limb 1 = x.c1 := rfl

private theorem add_c0 (a b : E) : (a + b).c0 = a.c0 + b.c0 := rfl
private theorem add_c1 (a b : E) : (a + b).c1 = a.c1 + b.c1 := rfl
private theorem ofK_c0 (a : K) : (ofK a).c0 = a := rfl
private theorem ofK_c1 (a : K) : (ofK a).c1 = 0 := rfl
private theorem x16W_eq : x16W = word (2 ^ 16) 0 := rfl
private theorem x32W_eq : x32W = word (2 ^ 32) 0 := rfl
private theorem toUInt64_16 : (16 : ℕ).toUInt64 = 16 := rfl
private theorem toUInt64_32 : (32 : ℕ).toUInt64 = 32 := rfl

private theorem ext_lanes {a b : E} (h0 : a.c0.lane = b.c0.lane) (h1 : a.c1.lane = b.c1.lane) : a = b := by
  obtain ⟨⟨a0⟩, ⟨a1⟩⟩ := a
  obtain ⟨⟨b0⟩, ⟨b1⟩⟩ := b
  simp_all

private theorem add_add_self (a b : E) : a + b + b = a :=
  ext_lanes (by simp [UInt64.xor_assoc]) (by simp [UInt64.xor_assoc])

/-- A piece below `2^b`, for a product by `x^(64 - b)`. -/
private theorem piece16_lt (w : UInt64) {b : ℕ} (hb : 16 ≤ b) : (piece16 w).c0.lane.toNat < 2 ^ b :=
  lt_of_lt_of_le (lt_of_le_of_lt (by simp only [piece16, ofK_c0]; rw [UInt64.toNat_and]; exact Nat.and_le_right)
    (by decide : (0xffff : UInt64).toNat < 2 ^ 16)) (Nat.pow_le_pow_right (by decide) hb)

/-- A 16-bit piece is a canonical slot tail. -/
theorem slotTail_piece16 (w : UInt64) : SlotTail (piece16 w) :=
  ⟨eq_of_bytes fun k hk ↦ by interval_cases k <;> simp [piece16, ofK, limb0, byteOf_shr16], rfl⟩

/-- A word whose limb `0` is zero and limb `1` has zero low half: what a value read's cell `4` must
be. -/
def HiHalf (x : E) : Prop := x.c0 = 0 ∧ x.c1.lane &&& 0xFFFFFFFF = 0

theorem hiHalf_shl32 (w : UInt64) : HiHalf (E.ofLimbs 0 (K.ofLane (w <<< 32))) :=
  ⟨rfl, eq_of_bytes fun k hk ↦ by interval_cases k <;> simp [byteOf_shl32]⟩

theorem hiHalf_piece32 (w : UInt64) : HiHalf (piece32 w) := hiHalf_shl32 _

end Words

/-! ## The rows' reads -/

section Rows

private theorem getElem_stateOfCells (cs : Fin 13 → E) (odd : Bool) (l : ℕ) (hl : l < 25) :
    (stateOfCells cs odd)[l] =
      ((cs ⟨laneCellIdx odd l, laneCellIdx_lt odd hl⟩).limb (laneLimb odd l)).lane := by
  rw [← lane_stateOfCells_nat cs odd l hl]
  simp [Keccak.lane, Array.getD_eq_getD_getElem?, hl]

/-- **V1 and Q1 read the same state** when V1's slot `x1` (`c[0]`, `c[1]`) and cell `4` (`c[8]`) put
at lanes `7` to `9` what Q1 reads there (`c[2]`, `c[3]`'s low limb), and cells `5` to `7` (`c[9..12]`)
hold the limbs of `c[3..6]` from `c[3]`'s high limb. -/
theorem canon_v1_q1 {c : ℕ → E} (h8 : HiHalf (c 8)) (h15 : SlotTail (c 15)) (h1 : SlotTail (c 1))
    (h14 : c 14 = 0)
    (l7 : (c 15).c0.lane ||| (c 0).c0.lane <<< 16 = (c 2).c0.lane)
    (l8 : (c 0).c0.lane >>> 48 ||| (c 0).c1.lane <<< 16 = (c 2).c1.lane)
    (l9 : (c 8).c1.lane ||| (c 0).c1.lane >>> 48 ||| (c 1).c0.lane <<< 16 = (c 3).c0.lane)
    (h9 : c 9 = E.ofLimbs (c 3).c1 (c 4).c0) (h10 : c 10 = E.ofLimbs (c 4).c1 (c 5).c0)
    (h11 : c 11 = E.ofLimbs (c 5).c1 0) :
    ∃ s, keccakInput (.ofBits {val := true, outAll := true}) (cellsOf (canonV1 c)) = some s ∧
      keccakInput (.ofBits {odd := true, outAll := true}) (cellsOf (canonQ1 c)) = some s := by
  refine ⟨_, (keccakInput_val rfl _ _).2 ⟨⟨rfl, rfl, h8.1, h8.2, h15, h1⟩, rfl⟩,
    (keccakInput_noVal rfl _ _).2 ⟨fun k ↦ by fin_cases k <;> rfl, ?_⟩⟩
  apply Vector.ext
  intro i hi
  rw [getElem_stateOfCells _ _ _ hi, getElem_stateOfCells _ _ _ hi]
  interval_cases i <;>
    simp [KeccakFlags.ofBits, valCells, Value.Keccak.stateCells, cellsOf, canonV1, canonQ1, laneCellIdx, laneLimb, laneLimbIdx, limb0,
      limb1, word00, h14, h9, h10, h11, l7, l8, l9]

/-- A check row's reads pass when they are range checks its cells pass (`ValReads`). -/
theorem canon_check {f : KeccakFlags} (hv : f.val = true) {cells : List E}
    (h : ValReads (cellsOf cells)) : ∃ s, keccakInput f (cellsOf cells) = some s :=
  ⟨_, (keccakInput_val hv _ _).2 ⟨h, rfl⟩⟩

theorem lxCanonA_reads {c : ℕ → E} (h20 : (c 20).c1 = 0) (h12 : HiHalf (c 12)) (h16 : SlotTail (c 16))
    (h17 : SlotTail (c 17)) : ValReads (cellsOf (lxCanonA c)) :=
  ⟨h20, rfl, h12.1, h12.2, h16, h17⟩

theorem lxCanonB_reads {c : ℕ → E} (h13 : HiHalf (c 13)) (h18 : SlotTail (c 18))
    (h19 : SlotTail (c 19)) : ValReads (cellsOf (lxCanonB c)) :=
  ⟨rfl, rfl, h13.1, h13.2, h18, h19⟩

theorem spCanonA_reads {c : ℕ → E} (h12 : HiHalf (c 12)) (h16 : SlotTail (c 16))
    (h17 : SlotTail (c 17)) : ValReads (cellsOf (spCanonA c)) :=
  ⟨rfl, rfl, h12.1, h12.2, h16, h17⟩

end Rows

/-! ## The honest hints -/

section Hint

/-- A leanXMSS claim hint's cells (`lxClaimHint`). -/
theorem lxClaimHint_cells {x0 x1 x2 x3 x4 x5 x6 x7 : E} {c : ℕ → E}
    (hc : ∀ i, c i = (lxClaimHint [x0, x1, x2, x3, x4, x5, x6, x7]).getD i 0) :
    c 0 = x0 ∧ c 1 = x1 ∧ c 2 = x2 + piece16 x4.c0.lane ∧ c 3 = x3 ∧ c 4 = x4 ∧ c 5 = x5 ∧ c 6 = x6 ∧
      c 7 = x7 ∧ c 8 = E.ofLimbs 0 (K.ofLane (x3.c0.lane >>> 32 <<< 32)) ∧ c 9 = E.ofLimbs x3.c1 x4.c0 ∧
      c 10 = E.ofLimbs x4.c1 x5.c0 ∧ c 11 = E.ofLimbs x5.c1 0 ∧ c 12 = piece32 (x4.c0.lane >>> 16) ∧
      c 13 = piece32 (x5.c0.lane >>> 16 >>> 16) ∧ c 14 = 0 ∧ c 15 = piece16 x4.c0.lane ∧
      c 16 = piece16 (x5.c0.lane >>> 16) ∧ c 17 = piece16 x7.c0.lane ∧ c 18 = piece16 (x7.c0.lane >>> 16) ∧
      c 19 = piece16 (x7.c0.lane >>> 32) ∧ c 20 = ofK x5.c1 := by
  simp only [hc]
  and_intros <;> rfl

/-- A leanSPHINCS claim hint's cells (`spClaimHint`). -/
theorem spClaimHint_cells {x0 x1 x2 x3 x4 x5 x6 x7 : E} {c : ℕ → E}
    (hc : ∀ i, c i = (spClaimHint [x0, x1, x2, x3, x4, x5, x6, x7]).getD i 0) :
    c 0 = x0 ∧ c 1 = x1 ∧ c 2 = x2 + piece16 x4.c0.lane ∧ c 3 = x3 ∧ c 4 = x4 ∧ c 5 = x5 ∧ c 6 = x6 ∧
      c 7 = x7 ∧ c 8 = E.ofLimbs 0 (K.ofLane (x3.c0.lane >>> 32 <<< 32)) ∧ c 9 = E.ofLimbs x3.c1 x4.c0 ∧
      c 10 = E.ofLimbs x4.c1 x5.c0 ∧ c 11 = E.ofLimbs x5.c1 0 ∧ c 12 = piece32 (x4.c0.lane >>> 16) ∧
      c 14 = 0 ∧ c 15 = piece16 x4.c0.lane ∧ c 16 = piece16 x7.c0.lane ∧
      c 17 = piece16 (x7.c0.lane >>> 16) := by
  simp only [hc]
  and_intros <;> rfl

end Hint

/-! ## A claim's cells -/

section Claim

/-- The facts of a claim's cells both schemes' rows use: `P` in cells `0` and `1`, again from cell
`2`'s byte `2`, and FRAME's bytes in cell `4` from byte `6`. -/
def CanonCommon (D3 : E) (x0 x1 x2 x3 x4 : E) : Prop :=
  SlotTail x1 ∧ x2.c0.lane = x0.c0.lane <<< 16 ∧
    x2.c1.lane = x0.c0.lane >>> 48 ||| x0.c1.lane <<< 16 ∧
    x3.c0.lane = x3.c0.lane >>> 32 <<< 32 ||| x0.c1.lane >>> 48 ||| x1.c0.lane <<< 16 ∧
    x4 = ofK (K.ofLane (x4.c0.lane &&& 0xffffffffffff)) + D3

private theorem byteOf_c0 (x : E) {k : ℕ} (hk : k < 8) : byteOf x.c0.lane k = cellByte x k :=
  (cellByte_lo x hk).symm

private theorem byteOf_c1 (x : E) {k : ℕ} (hk : k < 8) : byteOf x.c1.lane k = cellByte x (k + 8) := by
  rw [cellByte_hi x (by omega) (by omega), Nat.add_sub_cancel]

/-- Lanes equal byte by byte, each byte a cell's. -/
local macro "cell_bytes" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (apply eq_of_bytes; intro k hk; interval_cases k <;>
    simp [byteOf_shl16, byteOf_shl32, byteOf_shr16, byteOf_shr32, byteOf_shr48, byteOf_c0, byteOf_c1, limb0, limb1, $ts,*]))

private theorem canonCommon_of_shape {D3 x0 x1 x2 x3 x4 : E} {B : ℕ → UInt8} (hp : PShape x0 x1 x2 x3)
    (h4 : ∀ r, 6 ≤ r → r < 16 → cellByte x4 r = B r) (hd : ∀ r < 16, cellByte D3 r = if r < 6 then 0 else B r) :
    CanonCommon D3 x0 x1 x2 x3 x4 := by
  obtain ⟨s1, s2, s3⟩ := hp
  refine ⟨⟨by cell_bytes [s1], (lane_eq_zero_iff _).1 (by cell_bytes [s1])⟩, by cell_bytes [s2], by cell_bytes [s2],
    by cell_bytes [s1, s3], ext_lanes (by cell_bytes [h4, hd]) (by cell_bytes [h4, hd])⟩

theorem lx_claim_facts (cl : Node.LeanXmssClaim) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7 : E, cl.cells = [x0, x1, x2, x3, x4, x5, x6, x7] ∧
      CanonCommon lxD3Frame x0 x1 x2 x3 x4 ∧
      x5 = lxM0Frame + E.ofLimbs (K.ofLane (x5.c0.lane &&& 0xffffffffffff0000)) x5.c1 ∧
      x7 = ofK (K.ofLane (x7.c0.lane &&& 0xffffffffffff)) + lxPad7 := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, h⟩ :
      ∃ x0 x1 x2 x3 x4 x5 x6 x7 : E, cl.cells = [x0, x1, x2, x3, x4, x5, x6, x7] := ⟨_, _, _, _, _, _, _, _, rfl⟩
  obtain ⟨hp, s4, s5, s7⟩ := lx_shape_of_cells h
  have d5 := lxM0Frame_byte
  have d7 := lxPad7_byte
  exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, h, canonCommon_of_shape hp s4 lxD3Frame_byte,
    ext_lanes (by cell_bytes [s5, d5]) (by cell_bytes [d5]), ext_lanes (by cell_bytes [s7, d7]) (by cell_bytes [s7, d7])⟩

theorem sp_claim_facts (cl : Node.LeanSphincsClaim) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7 : E, cl.cells = [x0, x1, x2, x3, x4, x5, x6, x7] ∧
      CanonCommon spD3Frame x0 x1 x2 x3 x4 ∧
      x7 = ofK (K.ofLane (x7.c0.lane &&& 0xffffffff)) + spPad7 := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, h⟩ :
      ∃ x0 x1 x2 x3 x4 x5 x6 x7 : E, cl.cells = [x0, x1, x2, x3, x4, x5, x6, x7] := ⟨_, _, _, _, _, _, _, _, rfl⟩
  obtain ⟨hp, s4, s7⟩ := sp_shape_of_cells h
  have d7 := spPad7_byte
  exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, h, canonCommon_of_shape hp s4 spD3Frame_byte,
    ext_lanes (by cell_bytes [s7, d7]) (by cell_bytes [s7, d7])⟩

end Claim

/-! ## Completeness -/

section Complete

/-- V1 and Q1 on a claim hint's cells (`claimHint`). -/
private theorem hint_v1_q1 {D3 x0 x1 x2 x3 x4 x5 : E} (h : CanonCommon D3 x0 x1 x2 x3 x4) {c : ℕ → E}
    (e0 : c 0 = x0) (e1 : c 1 = x1) (e2 : c 2 = x2 + piece16 x4.c0.lane) (e3 : c 3 = x3) (e4 : c 4 = x4)
    (e5 : c 5 = x5) (e8 : c 8 = E.ofLimbs 0 (K.ofLane (x3.c0.lane >>> 32 <<< 32)))
    (e9 : c 9 = E.ofLimbs x3.c1 x4.c0) (e10 : c 10 = E.ofLimbs x4.c1 x5.c0) (e11 : c 11 = E.ofLimbs x5.c1 0)
    (e14 : c 14 = 0) (e15 : c 15 = piece16 x4.c0.lane) :
    ∃ s, keccakInput (.ofBits {val := true, outAll := true}) (cellsOf (canonV1 c)) = some s ∧
      keccakInput (.ofBits {odd := true, outAll := true}) (cellsOf (canonQ1 c)) = some s := by
  obtain ⟨h1, h2, h2', h3, -⟩ := h
  refine canon_v1_q1 (e8 ▸ hiHalf_shl32 _) (e15 ▸ slotTail_piece16 _) (e1 ▸ h1) e14 ?_ ?_ ?_
    (by rw [e9, e3, e4]) (by rw [e10, e4, e5]) (by rw [e11, e5])
  · rw [e15, e0, e2]
    simp only [add_c0, lane_add, h2, piece16, ofK_c0, lane_ofLane]
    bytes
  · rw [e0, e2]
    simp [h2', piece16]
  · rw [e8, e0, e1, e3, lane_ofLane]
    exact h3.symm

/-- Cell `4` rebuilt: the root's last bytes from `c[15]` and `c[12]`, then FRAME's. -/
private theorem hint_d3 {D3 x0 x1 x2 x3 x4 : E} (h : CanonCommon D3 x0 x1 x2 x3 x4) {c : ℕ → E}
    (e4 : c 4 = x4) (e12 : c 12 = piece32 (x4.c0.lane >>> 16)) (e15 : c 15 = piece16 x4.c0.lane) :
    c 4 = c 15 + c 12 * hi32x16W + D3 := by
  have h16 : (piece32 (x4.c0.lane >>> 16)).c1.lane.toNat % 2 ^ 16 = 0 := by
    simp only [piece32, lane_ofLane, UInt64.toNat_shiftLeft, show (32 : UInt64).toNat % 64 = 32 from rfl,
      Nat.shiftLeft_eq, Nat.reducePow]
    omega
  rw [e4, e12, e15, mul_hi32x16W rfl h16]
  conv_lhs => rw [h.2.2.2.2]
  refine congrArg (· + D3) ?_
  apply ext_lanes
  · simp only [add_c0, ofK_c0, lane_add, lane_ofLane, piece16, piece32]
    bytes
  · simp [piece16]

private theorem canonCells_hint {x0 x1 x2 x3 x4 x5 x6 x7 : E} {c : ℕ → E} (e0 : c 0 = x0) (e1 : c 1 = x1)
    (e2 : c 2 = x2 + piece16 x4.c0.lane) (e3 : c 3 = x3) (e4 : c 4 = x4) (e5 : c 5 = x5) (e6 : c 6 = x6)
    (e7 : c 7 = x7) (e15 : c 15 = piece16 x4.c0.lane) :
    canonCells c = [x0, x1, x2, x3, x4, x5, x6, x7] := by
  simp only [canonCells, e0, e1, e2, e3, e4, e5, e6, e7, e15, add_add_self]

theorem lx_canon_complete (cl : Node.LeanXmssClaim) {c : ℕ → E} (hc : ∀ i, c i = (lxClaimHint cl.cells).getD i 0) :
    (∃ s, keccakInput (.ofBits {val := true, outAll := true}) (cellsOf (canonV1 c)) = some s ∧
      keccakInput (.ofBits {odd := true, outAll := true}) (cellsOf (canonQ1 c)) = some s) ∧
    (∃ s, keccakInput (.ofBits {val := true}) (cellsOf (lxCanonA c)) = some s) ∧
    (∃ s, keccakInput (.ofBits {val := true}) (cellsOf (lxCanonB c)) = some s) ∧
    c 4 = c 15 + c 12 * hi32x16W + lxD3Frame ∧
    c 5 = lxM0Frame + c 16 * x16W + c 13 * yInvW + c 20 * yTowerW ∧
    c 7 = c 17 + c 18 * x16W + c 19 * x32W + lxPad7 ∧
    canonCells c = cl.cells := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, hl, hcom, h5, h7⟩ := lx_claim_facts cl
  rw [hl] at hc ⊢
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20⟩ :=
    lxClaimHint_cells hc
  refine ⟨hint_v1_q1 hcom e0 e1 e2 e3 e4 e5 e8 e9 e10 e11 e14 e15,
    canon_check rfl (lxCanonA_reads (by rw [e20]; rfl) (e12 ▸ hiHalf_piece32 _) (e16 ▸ slotTail_piece16 _)
      (e17 ▸ slotTail_piece16 _)),
    canon_check rfl (lxCanonB_reads (e13 ▸ hiHalf_piece32 _) (e18 ▸ slotTail_piece16 _)
      (e19 ▸ slotTail_piece16 _)),
    hint_d3 hcom e4 e12 e15, ?_, ?_, canonCells_hint e0 e1 e2 e3 e4 e5 e6 e7 e15⟩
  · rw [e5, e16, e13, e20, x16W_eq, mul_x_pow (by decide) rfl (piece16_lt _ (by decide)), mul_yInvW rfl,
      mul_yTowerW rfl]
    conv_lhs => rw [h5]
    simp only [add_assoc]
    refine congrArg (lxM0Frame + ·) ?_
    apply ext_lanes
    · simp only [add_c0, ofK_c0, lane_add, lane_ofLane, piece16, piece32, toUInt64_16]
      bytes
    · simp
  · rw [e7, e17, e18, e19, x16W_eq, x32W_eq, mul_x_pow (by decide) rfl (piece16_lt _ (by decide)),
      mul_x_pow (by decide) rfl (piece16_lt _ (by decide))]
    conv_lhs => rw [h7]
    refine congrArg (· + lxPad7) ?_
    apply ext_lanes
    · simp only [add_c0, ofK_c0, lane_add, lane_ofLane, piece16, toUInt64_16, toUInt64_32]
      bytes
    · simp [piece16]

theorem sp_canon_complete (cl : Node.LeanSphincsClaim) {c : ℕ → E} (hc : ∀ i, c i = (spClaimHint cl.cells).getD i 0) :
    (∃ s, keccakInput (.ofBits {val := true, outAll := true}) (cellsOf (canonV1 c)) = some s ∧
      keccakInput (.ofBits {odd := true, outAll := true}) (cellsOf (canonQ1 c)) = some s) ∧
    (∃ s, keccakInput (.ofBits {val := true}) (cellsOf (spCanonA c)) = some s) ∧
    c 4 = c 15 + c 12 * hi32x16W + spD3Frame ∧
    c 7 = c 16 + c 17 * x16W + spPad7 ∧
    canonCells c = cl.cells := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, hl, hcom, h7⟩ := sp_claim_facts cl
  rw [hl] at hc ⊢
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e14, e15, e16, e17⟩ := spClaimHint_cells hc
  refine ⟨hint_v1_q1 hcom e0 e1 e2 e3 e4 e5 e8 e9 e10 e11 e14 e15,
    canon_check rfl (spCanonA_reads (e12 ▸ hiHalf_piece32 _) (e16 ▸ slotTail_piece16 _)
      (e17 ▸ slotTail_piece16 _)),
    hint_d3 hcom e4 e12 e15, ?_, canonCells_hint e0 e1 e2 e3 e4 e5 e6 e7 e15⟩
  rw [e7, e16, e17, x16W_eq, mul_x_pow (by decide) rfl (piece16_lt _ (by decide))]
  conv_lhs => rw [h7]
  refine congrArg (· + spPad7) ?_
  apply ext_lanes
  · simp only [add_c0, ofK_c0, lane_add, lane_ofLane, piece16, toUInt64_16]
    bytes
  · simp [piece16]

end Complete


end

end LeanVM.Guest.B1.Sig

/-
  LeanVM.Arithmetization.Completeness.KeccakStream

  A stream write's two cells are the limbs the `KECCAK` table writes: the value's windows and the
  fill limbs the honest prover reads off the cells.
-/

module

public import LeanVM.Semantics.KeccakCells
public import Statement.Prover.Witness
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Basic

@[expose] public section

/-!
# A stream write's cells

A stream write at byte `2c` writes the `18`-byte value into bytes `2c` to `2c + 17` of the two
cells at `[o_out]` and `[g · o_out]` (`streamWindow`); the other `14` bytes are the cells' own. The
`KECCAK` table writes the cells as `streamLimbs` (`writeCell`): the output words that are the
value's windows, and the fill limbs `fill0` (the cell's limb the window leaves whole) and `fill1`
(the bytes the window shares a limb with), which the honest prover reads off the cells
(`keccakFills`).
`streamCells_eq` says the two agree, byte by byte.
-/

namespace LeanVM.Arithmetization

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash

/-- The output words a stream write reads: lanes `0` and `1`, the piece and the windows. -/
def streamWords : List ℕ := [0, 1, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]

/-- The value offset of a stream word: `0`, `8`, `16` for lanes `0`, `1` and the piece, a window's
offset past them. -/
def streamOffset (w : ℕ) : ℤ :=
  if w = 0 then 0 else if w = 1 then 8 else if w = 25 then 16 else windowOffsets.getD (w - 26) 0

theorem byteOf_lowBytes {o k : ℕ} (ho : o ≤ 8) (hk : k < 8) :
    byteOf (LeanVM.Prover.lowBytes o) k = if k < o then 255 else 0 := by
  interval_cases o <;> interval_cases k <;> decide

theorem byteOf_not_lowBytes {o k : ℕ} (ho : o ≤ 8) (hk : k < 8) :
    byteOf (~~~LeanVM.Prover.lowBytes o) k = if k < o then 0 else 255 := by
  interval_cases o <;> interval_cases k <;> decide

@[simp] theorem UInt8.and_zero' (x : UInt8) : x &&& 0 = 0 := by revert x; decide
@[simp] theorem UInt8.or_zero' (x : UInt8) : x ||| 0 = x := by revert x; decide
@[simp] theorem UInt8.zero_or' (x : UInt8) : 0 ||| x = x := by revert x; decide
@[simp] theorem UInt8.xor_self' (x : UInt8) : x ^^^ x = 0 := by revert x; decide
@[simp] theorem UInt8.xor_zero' (x : UInt8) : x ^^^ 0 = x := by revert x; decide
@[simp] theorem UInt8.zero_xor' (x : UInt8) : 0 ^^^ x = x := by revert x; decide

/-- The bytes of the two cells `(a0, a1)`, `(b0, b1)` from byte `2c`, as `streamWindow` reads
them. -/
theorem streamWindow_lanes (c : Fin 8) (a0 a1 b0 b1 : UInt64) :
    streamWindow c (E.ofLimbs (K.ofLane a0) (K.ofLane a1)) (E.ofLimbs (K.ofLane b0) (K.ofLane b1)) =
      ((((List.range 8).map (byteOf a0) ++ (List.range 8).map (byteOf a1)) ++
        ((List.range 8).map (byteOf b0) ++ (List.range 8).map (byteOf b1))).drop (2 * c.val)).take
          18 := by
  simp only [streamWindow, E.toBytes, K.toBytes, wordBytes_eq_map, E.limb]
  rfl

set_option hygiene false in
/-- One stream write's cells, byte by byte. -/
local macro "stream_cells" : tactic => `(tactic| (
  obtain ⟨⟨a0⟩, ⟨a1⟩⟩ := a
  obtain ⟨⟨b0⟩, ⟨b1⟩⟩ := b
  simp only [LeanVM.Prover.keccakFills, hs, Prod.mk.injEq] at hf
  obtain ⟨rfl, rfl⟩ := hf
  have o0 := hO 0 (by decide)
  have o1 := hO 1 (by decide)
  have o25 := hO 25 (by decide)
  have o26 := hO 26 (by decide)
  have o27 := hO 27 (by decide)
  have o28 := hO 28 (by decide)
  have o29 := hO 29 (by decide)
  have o30 := hO 30 (by decide)
  have o31 := hO 31 (by decide)
  have o32 := hO 32 (by decide)
  have o33 := hO 33 (by decide)
  have o34 := hO 34 (by decide)
  have w0 := hW 0 (by decide)
  have w1 := hW 1 (by decide)
  have w2 := hW 2 (by decide)
  simp only [streamOffset, windowOffsets] at o0 o1 o25 o26 o27 o28 o29 o30 o31 o32 o33 o34
  simp only [Nat.add_zero] at w0
  rw [streamWindow_lanes] at o0 o1 o25 o26 o27 o28 o29 o30 o31 o32 o33 o34
  simp only [streamLimbs]
  refine ⟨congrArg₂ E.ofLimbs (K.ext_lane (eq_of_bytes fun k hk ↦ ?_))
    (K.ext_lane (eq_of_bytes fun k hk ↦ ?_)),
    congrArg₂ E.ofLimbs (K.ext_lane (eq_of_bytes fun k hk ↦ ?_))
    (K.ext_lane (eq_of_bytes fun k hk ↦ ?_))⟩ <;>
  interval_cases k <;>
  simp [o0, o1, o25, o26, o27, o28, o29, o30, o31, o32, o33, o34, w0, w1,
    w2, E.limb, byteOf_valueWindow, byteOf_lowBytes, byteOf_not_lowBytes, List.range_succ,
    UInt8.xor_assoc]))

theorem streamCells_eq_0 (f : KeccakFlags) (cells : Fin 13 → E) (hs : f.sw = some 0)
    (a b : E) (Ow Wf : ℕ → K) (fill0 fill1 : K)
    (hf : LeanVM.Prover.keccakFills f cells a b = (fill0, fill1))
    (hO : ∀ w ∈ streamWords, Ow w =
      K.ofLane (valueWindow (streamWindow 0 a b) (streamOffset w)))
    (hW : ∀ i < 3, Wf (iwFillLo + i) = K.ofLane (fill1.lane &&& LeanVM.Prover.lowBytes (2 * (i + 1)))) :
    a = E.ofLimbs (streamLimbs Ow Wf fill0 fill1 0)[0]
        (streamLimbs Ow Wf fill0 fill1 0)[1] ∧
      b = E.ofLimbs (streamLimbs Ow Wf fill0 fill1 0)[2]
        (streamLimbs Ow Wf fill0 fill1 0)[3] := by
  stream_cells

theorem streamCells_eq_1 (f : KeccakFlags) (cells : Fin 13 → E) (hs : f.sw = some 1)
    (a b : E) (Ow Wf : ℕ → K) (fill0 fill1 : K)
    (hf : LeanVM.Prover.keccakFills f cells a b = (fill0, fill1))
    (hO : ∀ w ∈ streamWords, Ow w =
      K.ofLane (valueWindow (streamWindow 1 a b) (streamOffset w)))
    (hW : ∀ i < 3, Wf (iwFillLo + i) = K.ofLane (fill1.lane &&& LeanVM.Prover.lowBytes (2 * (i + 1)))) :
    a = E.ofLimbs (streamLimbs Ow Wf fill0 fill1 1)[0]
        (streamLimbs Ow Wf fill0 fill1 1)[1] ∧
      b = E.ofLimbs (streamLimbs Ow Wf fill0 fill1 1)[2]
        (streamLimbs Ow Wf fill0 fill1 1)[3] := by
  stream_cells

theorem streamCells_eq_2 (f : KeccakFlags) (cells : Fin 13 → E) (hs : f.sw = some 2)
    (a b : E) (Ow Wf : ℕ → K) (fill0 fill1 : K)
    (hf : LeanVM.Prover.keccakFills f cells a b = (fill0, fill1))
    (hO : ∀ w ∈ streamWords, Ow w =
      K.ofLane (valueWindow (streamWindow 2 a b) (streamOffset w)))
    (hW : ∀ i < 3, Wf (iwFillLo + i) = K.ofLane (fill1.lane &&& LeanVM.Prover.lowBytes (2 * (i + 1)))) :
    a = E.ofLimbs (streamLimbs Ow Wf fill0 fill1 2)[0]
        (streamLimbs Ow Wf fill0 fill1 2)[1] ∧
      b = E.ofLimbs (streamLimbs Ow Wf fill0 fill1 2)[2]
        (streamLimbs Ow Wf fill0 fill1 2)[3] := by
  stream_cells

theorem streamCells_eq_3 (f : KeccakFlags) (cells : Fin 13 → E) (hs : f.sw = some 3)
    (a b : E) (Ow Wf : ℕ → K) (fill0 fill1 : K)
    (hf : LeanVM.Prover.keccakFills f cells a b = (fill0, fill1))
    (hO : ∀ w ∈ streamWords, Ow w =
      K.ofLane (valueWindow (streamWindow 3 a b) (streamOffset w)))
    (hW : ∀ i < 3, Wf (iwFillLo + i) = K.ofLane (fill1.lane &&& LeanVM.Prover.lowBytes (2 * (i + 1)))) :
    a = E.ofLimbs (streamLimbs Ow Wf fill0 fill1 3)[0]
        (streamLimbs Ow Wf fill0 fill1 3)[1] ∧
      b = E.ofLimbs (streamLimbs Ow Wf fill0 fill1 3)[2]
        (streamLimbs Ow Wf fill0 fill1 3)[3] := by
  stream_cells

theorem streamCells_eq_4 (f : KeccakFlags) (cells : Fin 13 → E) (hs : f.sw = some 4)
    (a b : E) (Ow Wf : ℕ → K) (fill0 fill1 : K)
    (hf : LeanVM.Prover.keccakFills f cells a b = (fill0, fill1))
    (hO : ∀ w ∈ streamWords, Ow w =
      K.ofLane (valueWindow (streamWindow 4 a b) (streamOffset w)))
    (hW : ∀ i < 3, Wf (iwFillLo + i) = K.ofLane (fill1.lane &&& LeanVM.Prover.lowBytes (2 * (i + 1)))) :
    a = E.ofLimbs (streamLimbs Ow Wf fill0 fill1 4)[0]
        (streamLimbs Ow Wf fill0 fill1 4)[1] ∧
      b = E.ofLimbs (streamLimbs Ow Wf fill0 fill1 4)[2]
        (streamLimbs Ow Wf fill0 fill1 4)[3] := by
  stream_cells

theorem streamCells_eq_5 (f : KeccakFlags) (cells : Fin 13 → E) (hs : f.sw = some 5)
    (a b : E) (Ow Wf : ℕ → K) (fill0 fill1 : K)
    (hf : LeanVM.Prover.keccakFills f cells a b = (fill0, fill1))
    (hO : ∀ w ∈ streamWords, Ow w =
      K.ofLane (valueWindow (streamWindow 5 a b) (streamOffset w)))
    (hW : ∀ i < 3, Wf (iwFillLo + i) = K.ofLane (fill1.lane &&& LeanVM.Prover.lowBytes (2 * (i + 1)))) :
    a = E.ofLimbs (streamLimbs Ow Wf fill0 fill1 5)[0]
        (streamLimbs Ow Wf fill0 fill1 5)[1] ∧
      b = E.ofLimbs (streamLimbs Ow Wf fill0 fill1 5)[2]
        (streamLimbs Ow Wf fill0 fill1 5)[3] := by
  stream_cells

theorem streamCells_eq_6 (f : KeccakFlags) (cells : Fin 13 → E) (hs : f.sw = some 6)
    (a b : E) (Ow Wf : ℕ → K) (fill0 fill1 : K)
    (hf : LeanVM.Prover.keccakFills f cells a b = (fill0, fill1))
    (hO : ∀ w ∈ streamWords, Ow w =
      K.ofLane (valueWindow (streamWindow 6 a b) (streamOffset w)))
    (hW : ∀ i < 3, Wf (iwFillLo + i) = K.ofLane (fill1.lane &&& LeanVM.Prover.lowBytes (2 * (i + 1)))) :
    a = E.ofLimbs (streamLimbs Ow Wf fill0 fill1 6)[0]
        (streamLimbs Ow Wf fill0 fill1 6)[1] ∧
      b = E.ofLimbs (streamLimbs Ow Wf fill0 fill1 6)[2]
        (streamLimbs Ow Wf fill0 fill1 6)[3] := by
  stream_cells

theorem streamCells_eq_7 (f : KeccakFlags) (cells : Fin 13 → E) (hs : f.sw = some 7)
    (a b : E) (Ow Wf : ℕ → K) (fill0 fill1 : K)
    (hf : LeanVM.Prover.keccakFills f cells a b = (fill0, fill1))
    (hO : ∀ w ∈ streamWords, Ow w =
      K.ofLane (valueWindow (streamWindow 7 a b) (streamOffset w)))
    (hW : ∀ i < 3, Wf (iwFillLo + i) = K.ofLane (fill1.lane &&& LeanVM.Prover.lowBytes (2 * (i + 1)))) :
    a = E.ofLimbs (streamLimbs Ow Wf fill0 fill1 7)[0]
        (streamLimbs Ow Wf fill0 fill1 7)[1] ∧
      b = E.ofLimbs (streamLimbs Ow Wf fill0 fill1 7)[2]
        (streamLimbs Ow Wf fill0 fill1 7)[3] := by
  stream_cells

/-- **A stream write's cells are the cells a row writes**: when the window of the cells `a`, `b` at
byte `2c` is the value whose windows the output words `Ow` are, and `Wf` holds `fill1`'s low `2`,
`4` and `6` bytes, the cells are `writeCell`'s first two with the fill limbs `keccakFills` reads off
them. -/
theorem streamCells_eq (f : KeccakFlags) (cells : Fin 13 → E) (c : Fin 8) (hs : f.sw = some c)
    (a b : E) (Ow Wf : ℕ → K) (fill0 fill1 : K)
    (hf : LeanVM.Prover.keccakFills f cells a b = (fill0, fill1))
    (hO : ∀ w ∈ streamWords, Ow w =
      K.ofLane (valueWindow (streamWindow c a b) (streamOffset w)))
    (hW : ∀ i < 3, Wf (iwFillLo + i) = K.ofLane (fill1.lane &&& LeanVM.Prover.lowBytes (2 * (i + 1)))) :
    a = writeCell f.toKeccakFlagBits Ow Wf fill0 fill1 0 ∧
      b = writeCell f.toKeccakFlagBits Ow Wf fill0 fill1 1 := by
  unfold writeCell
  rw [hs]
  fin_cases c
  exacts [streamCells_eq_0 f cells hs a b Ow Wf fill0 fill1 hf hO hW,
    streamCells_eq_1 f cells hs a b Ow Wf fill0 fill1 hf hO hW,
    streamCells_eq_2 f cells hs a b Ow Wf fill0 fill1 hf hO hW,
    streamCells_eq_3 f cells hs a b Ow Wf fill0 fill1 hf hO hW,
    streamCells_eq_4 f cells hs a b Ow Wf fill0 fill1 hf hO hW,
    streamCells_eq_5 f cells hs a b Ow Wf fill0 fill1 hf hO hW,
    streamCells_eq_6 f cells hs a b Ow Wf fill0 fill1 hf hO hW,
    streamCells_eq_7 f cells hs a b Ow Wf fill0 fill1 hf hO hW]

end LeanVM.Arithmetization

end

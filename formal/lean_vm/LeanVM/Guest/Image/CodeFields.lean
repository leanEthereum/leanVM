/-
  LeanVM.Guest.Image.CodeFields

  The bytecode's image as literal columns, read field by field: lane `j` of chunk `b` is a field of
  the record at pc `codeAt[b] + j`.
-/

module

public import LeanVM.Guest.Image.Gen.CodeCols
public import LeanVM.Guest.Image.Fields

/-!
# The bytecode's columns, by field

The bytecode's packed columns (`LeanVM.Guest.Image.CodeCols`, literals `Gen/CodeCol*` by
`scripts/image/gen.py`), tied once: chunk `b < Gen.codeN.length` of `codeLanes = 2^17` lanes holds
the records at pcs `Gen.codeAt[b]` to `Gen.codeAt[b] + Gen.codeN[b]`, then zeros.

Each field's column is a whole-column slice of a packed column (`codeCol`), and its theorem reads
lane `codeLanes·b + j`, `j < Gen.codeN[b]`, as that field of `code (Gen.codeAt[b] + j)`:
`lane_codeKind`, `lane_codeOff0` to `lane_codeOff7`, `lane_codeImm0`, `lane_codeImm1` (a `set`'s
limbs), `lane_codeMode` (a `deref`'s), `lane_codeInOdd`, `lane_codeOutOdd`, `lane_codeCells` (a
`KECCAK`'s). What a record says of its instruction is `code_at`'s.
-/

namespace LeanVM.Guest.Image

open LeanVM.Guest.Packed

@[expose] public section

/-- Lanes per chunk of the bytecode's columns. -/
abbrev codeLanes : ℕ := 2 ^ 17

/-- Bits `[o, o + m)` of packed column `i`, a lane per pc. -/
noncomputable def codeCol (i o m : ℕ) : List ℕ := Gen.codeChunks.map fun ch ↦ fldCol 131072 (ch.getD i 0) o m

/-- **A field's column**: bits `[O + o, O + o + m)` of the record, packed column `i` holding bits from `O`. -/
theorem lane_codeCol {i o m b j : ℕ} (hi : i < 6) (h : o + m ≤ (codeSlices.getD i (0, 0)).2) (hm : o + m ≤ 64)
    (hb : b < Gen.codeN.length) (hj : j < Gen.codeN.getD b 0) :
    Chunks.lane (codeCol i o m) 64 codeLanes (codeLanes * b + j) =
      bits (code (Gen.codeAt.getD b 0 + j)) ((codeSlices.getD i (0, 0)).1 + o) m := by
  obtain ⟨S, hS, hl, hat⟩ := Gen.codeChunks_ok b hb
  have hj' : j < 2 ^ 17 := by
    have : Gen.codeN.getD b 0 ≤ 2 ^ 17 := by
      have hN : ∀ c < Gen.codeN.length, Gen.codeN.getD c 0 ≤ 2 ^ 17 := by decide
      exact hN b hb
    omega
  unfold Chunks.lane
  rw [Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hj', Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hj',
    codeCol, getD_map_zero (d := []) (fldCol_zero _ _ _), hS, lane_fldCol hm (by norm_num at hj' ⊢; omega),
    lane_codeChunk S hi hj', ← bits_eq, bits_bits h, hat j (by omega)]

variable {b j : ℕ}

/-- The kind column. -/
noncomputable def codeKind : List ℕ := codeCol 0 0 3

theorem lane_codeKind (hb : b < Gen.codeN.length) (hj : j < Gen.codeN.getD b 0) :
    Chunks.lane codeKind 64 codeLanes (codeLanes * b + j) = Code.kind (code (Gen.codeAt.getD b 0 + j)) :=
  lane_codeCol (i := 0) (by norm_num) (by decide) (by norm_num) hb hj

/-- Offset `0`'s column. -/
noncomputable def codeOff0 : List ℕ := codeCol 0 3 24

theorem lane_codeOff0 (hb : b < Gen.codeN.length) (hj : j < Gen.codeN.getD b 0) :
    Chunks.lane codeOff0 64 codeLanes (codeLanes * b + j) = Code.off (code (Gen.codeAt.getD b 0 + j)) 0 :=
  lane_codeCol (i := 0) (by norm_num) (by decide) (by norm_num) hb hj

/-- Offset `1`'s column. -/
noncomputable def codeOff1 : List ℕ := codeCol 0 27 24

theorem lane_codeOff1 (hb : b < Gen.codeN.length) (hj : j < Gen.codeN.getD b 0) :
    Chunks.lane codeOff1 64 codeLanes (codeLanes * b + j) = Code.off (code (Gen.codeAt.getD b 0 + j)) 1 :=
  lane_codeCol (i := 0) (by norm_num) (by decide) (by norm_num) hb hj

/-- Offset `2`'s column. -/
noncomputable def codeOff2 : List ℕ := codeCol 1 0 24

theorem lane_codeOff2 (hb : b < Gen.codeN.length) (hj : j < Gen.codeN.getD b 0) :
    Chunks.lane codeOff2 64 codeLanes (codeLanes * b + j) = Code.off (code (Gen.codeAt.getD b 0 + j)) 2 :=
  lane_codeCol (i := 1) (by norm_num) (by decide) (by norm_num) hb hj

/-- Offset `3`'s column. -/
noncomputable def codeOff3 : List ℕ := codeCol 1 24 24

theorem lane_codeOff3 (hb : b < Gen.codeN.length) (hj : j < Gen.codeN.getD b 0) :
    Chunks.lane codeOff3 64 codeLanes (codeLanes * b + j) = Code.off (code (Gen.codeAt.getD b 0 + j)) 3 :=
  lane_codeCol (i := 1) (by norm_num) (by decide) (by norm_num) hb hj

/-- A `deref`'s mode column. -/
noncomputable def codeMode : List ℕ := codeCol 1 24 2

theorem lane_codeMode (hb : b < Gen.codeN.length) (hj : j < Gen.codeN.getD b 0) :
    Chunks.lane codeMode 64 codeLanes (codeLanes * b + j) = Code.mode (code (Gen.codeAt.getD b 0 + j)) :=
  lane_codeCol (i := 1) (by norm_num) (by decide) (by norm_num) hb hj

/-- Offset `4`'s column. -/
noncomputable def codeOff4 : List ℕ := codeCol 2 0 24

theorem lane_codeOff4 (hb : b < Gen.codeN.length) (hj : j < Gen.codeN.getD b 0) :
    Chunks.lane codeOff4 64 codeLanes (codeLanes * b + j) = Code.off (code (Gen.codeAt.getD b 0 + j)) 4 :=
  lane_codeCol (i := 2) (by norm_num) (by decide) (by norm_num) hb hj

/-- Offset `5`'s column. -/
noncomputable def codeOff5 : List ℕ := codeCol 2 24 24

theorem lane_codeOff5 (hb : b < Gen.codeN.length) (hj : j < Gen.codeN.getD b 0) :
    Chunks.lane codeOff5 64 codeLanes (codeLanes * b + j) = Code.off (code (Gen.codeAt.getD b 0 + j)) 5 :=
  lane_codeCol (i := 2) (by norm_num) (by decide) (by norm_num) hb hj

/-- Offset `6`'s column. -/
noncomputable def codeOff6 : List ℕ := codeCol 3 0 24

theorem lane_codeOff6 (hb : b < Gen.codeN.length) (hj : j < Gen.codeN.getD b 0) :
    Chunks.lane codeOff6 64 codeLanes (codeLanes * b + j) = Code.off (code (Gen.codeAt.getD b 0 + j)) 6 :=
  lane_codeCol (i := 3) (by norm_num) (by decide) (by norm_num) hb hj

/-- Offset `7`'s column. -/
noncomputable def codeOff7 : List ℕ := codeCol 3 24 24

theorem lane_codeOff7 (hb : b < Gen.codeN.length) (hj : j < Gen.codeN.getD b 0) :
    Chunks.lane codeOff7 64 codeLanes (codeLanes * b + j) = Code.off (code (Gen.codeAt.getD b 0 + j)) 7 :=
  lane_codeCol (i := 3) (by norm_num) (by decide) (by norm_num) hb hj

/-- A `KECCAK`'s input parity column. -/
noncomputable def codeInOdd : List ℕ := codeCol 3 48 1

theorem lane_codeInOdd (hb : b < Gen.codeN.length) (hj : j < Gen.codeN.getD b 0) :
    Chunks.lane codeInOdd 64 codeLanes (codeLanes * b + j) = Code.inOdd (code (Gen.codeAt.getD b 0 + j)) :=
  lane_codeCol (i := 3) (by norm_num) (by decide) (by norm_num) hb hj

/-- A `KECCAK`'s output parity column. -/
noncomputable def codeOutOdd : List ℕ := codeCol 3 49 1

theorem lane_codeOutOdd (hb : b < Gen.codeN.length) (hj : j < Gen.codeN.getD b 0) :
    Chunks.lane codeOutOdd 64 codeLanes (codeLanes * b + j) = Code.outOdd (code (Gen.codeAt.getD b 0 + j)) :=
  lane_codeCol (i := 3) (by norm_num) (by decide) (by norm_num) hb hj

/-- A `KECCAK`'s output cells' column. -/
noncomputable def codeCells : List ℕ := codeCol 3 50 2

theorem lane_codeCells (hb : b < Gen.codeN.length) (hj : j < Gen.codeN.getD b 0) :
    Chunks.lane codeCells 64 codeLanes (codeLanes * b + j) = Code.cells (code (Gen.codeAt.getD b 0 + j)) :=
  lane_codeCol (i := 3) (by norm_num) (by decide) (by norm_num) hb hj

/-- A `set`'s low limbs' column. -/
noncomputable def codeImm0 : List ℕ := codeCol 4 0 64

theorem lane_codeImm0 (hb : b < Gen.codeN.length) (hj : j < Gen.codeN.getD b 0) :
    Chunks.lane codeImm0 64 codeLanes (codeLanes * b + j) = Code.imm0 (code (Gen.codeAt.getD b 0 + j)) :=
  lane_codeCol (i := 4) (by norm_num) (by decide) (by norm_num) hb hj

/-- A `set`'s high limbs' column. -/
noncomputable def codeImm1 : List ℕ := codeCol 5 0 64

theorem lane_codeImm1 (hb : b < Gen.codeN.length) (hj : j < Gen.codeN.getD b 0) :
    Chunks.lane codeImm1 64 codeLanes (codeLanes * b + j) = Code.imm1 (code (Gen.codeAt.getD b 0 + j)) :=
  lane_codeCol (i := 5) (by norm_num) (by decide) (by norm_num) hb hj

end
end LeanVM.Guest.Image

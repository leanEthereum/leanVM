/-
  Aggregation.Guest.Local.Cols

  The columns the guest's families share: what each holds at an item of a compiled function, the
  rows the families' readers join with.
-/

module

public import Aggregation.Guest.Local.RecAt

/-!
# Shared columns

A family's columnar check (`Packed.Col`, `Packed.Join`) reads a few tables every family shares. A
table is a column of **keys** and a column of **data**: one row per item of a compiled function (a
block, an offset, a position, a value, a node), at the same lane of both. A reader carries the key
it reads and the data it claims; a sort join of the readers with the table (`Packed.join_spec`)
makes the claims the table's. Here each table is its rows: the key of item `i` of function `j`
(`key`), and its data, a function of the function's certificates (encoder direction, so that the
tie of a column to them is a lane equation, `Holds`), with its fields' readers and what they read
(`*_data` lemmas, by `fld`).

**Keys** (`key j i`, 32 bits): the item's index in the low 20 bits, since the kernel hashes a number
by its low 64 bits and a key's low bits should vary, then the function's index `j` (12 bits). A
data word never holds its own key: the join compares keys and data apart.

**Tables**, and the source of each, in function `j`'s certificates:

* **VCELL** (`vcellData`), by value `v`: its frame cell, `C.locs[v]` (`Check.Cert.locs`, what the
  local check's `cellAt` reads, `LocalPass.cells`).
* **BLK** (`blkData`), by block `b`: its record (`Layout.blk`: parent, subtree end, code range
  `[cs, ce)`, positions `[sa, se)`, branch, kind, arm; the layout's slot, 148 bits) and then its
  extension in the local certificate (`LCert.ext`: deadline, exit, join, may return; 61 bits).
* **ALIGN** (`alignData`), by offset `o`: the block of the run holding `o` and that block's code
  range, `[cs, ce)` (`LCert.LanesSpec`, `alignData_spec`), 56 bits; and **ALIGN-P**
  (`posData`), by position `q`: the position's block, the offset its run enters it at (`rFr`), the
  arm whose return it follows (`rArm`) and whether it is a control statement (`rCtl`), 53 bits.
* **CTL** (`ctlData`), by position `q` of a control statement: its record in the local
  certificate (`LCert.recAt`'s low 228 bits: kind, block, anchor, first arm, nodes, and `sA` to
  `sD`), read by `sKind`, `sBlk`, … unchanged.
* **CELLIS** (`nodeData`), by node `k`: the justification node's record (`NodeRec`, `nodeW` bits:
  a known cell's word `CellIs o v`, or an atom, its witnesses, children and point).
* **CODE** (`codeData`), by offset `o`: the code lane (`LCert.lane`, `codeW` bits: a salt of
  `codeP` bits, the instruction, `insOf`, then ALIGN's fields and the spine's, `laneAct`, `laneZn`,
  `laneNA`).

The layouts are an interface: a field never moves, and a new field goes after the last. A family
that needs a field of an item adds it to its table, after the last.

What a table's fields mean beyond their source is what the source's checks proved: ALIGN's from
`LCert.LanesSpec` (`ColsSpec.lean`'s `alignData_spec`); BLK's, ALIGN-P's, CTL's and CELLIS's from the local
soundness proof (`Local.LocalPass`), which reads them where its walk does.
-/

namespace LeanVM.Guest.Local.Cols

open LeanVM.Guest.Packed (fld fld_lt)
open LeanVM.Guest.Core

@[expose] public section

/-! ## Fields -/

/-- `b`'s bits after `o`, over `a`'s below `o`. -/
def put (a o b : ℕ) : ℕ := a ||| b <<< o

theorem fld_eq (x o k : ℕ) : fld x o k = x >>> o % 2 ^ k := rfl

theorem fld_zero {x k : ℕ} (h : x < 2 ^ k) : fld x 0 k = x := by
  rw [fld_eq, Nat.shiftRight_zero, Nat.mod_eq_of_lt h]

theorem testBit_fld (x o k i : ℕ) : (fld x o k).testBit i = (decide (i < k) && x.testBit (o + i)) := by
  rw [fld_eq, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

/-- A field below `o` of `put a o b` is `a`'s. -/
theorem fld_put_lo {a b o o' k : ℕ} (h : o' + k ≤ o) : fld (put a o b) o' k = fld a o' k := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_fld, put, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : i < k
  · simp [hi, show ¬ o ≤ o' + i by omega]
  · simp [hi]

/-- A field at `o + o'` of `put a o b` is `b`'s at `o'`, `a` below `2^o`. -/
theorem fld_put_hi {a b o o' k : ℕ} (ha : a < 2 ^ o) : fld (put a o b) (o + o') k = fld b o' k := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_fld, put, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : i < k
  · have h0 : a.testBit (o + (o' + i)) = false :=
      Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hi, h0, Nat.add_assoc]
  · simp [hi]

/-- The field at `o` of `put a o b` is `b`'s low bits, `a` below `2^o`. -/
theorem fld_put_hi0 {a b o k : ℕ} (ha : a < 2 ^ o) : fld (put a o b) o k = fld b 0 k := by
  have h := fld_put_hi (b := b) (o' := 0) (k := k) ha
  rwa [Nat.add_zero] at h

/-- A field of a field. -/
theorem fld_fld {x o o' k k' : ℕ} (h : o' + k' ≤ k) : fld (fld x o k) o' k' = fld x (o + o') k' := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_fld]
  by_cases hi : i < k'
  · simp [hi, show o' + i < k by omega, Nat.add_assoc]
  · simp [hi]

theorem put_lt {a b o k : ℕ} (ha : a < 2 ^ o) (hb : b < 2 ^ k) : put a o b < 2 ^ (o + k) := by
  unfold put
  apply Nat.or_lt_two_pow
  · exact Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [Nat.shiftLeft_eq, Nat.pow_add, Nat.mul_comm (2 ^ o)]
    exact Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos o)

/-- A field below `m` of `m` low bits of `x`, with `e` above them, is `x`'s. -/
theorem fld_low {x e o k m : ℕ} (h : o + k ≤ m) : fld (put (fld x 0 m) m e) o k = fld x o k := by
  rw [fld_put_lo h, fld_fld h, Nat.zero_add]

/-! ## Keys -/

/-- The width of an item's index in a key. -/
def idxW : ℕ := 20

/-- The width of a key: the index, then the function's index (12 bits). -/
def keyW : ℕ := 32

/-- **The key of item `i` of function `j`**: `i` in the low `idxW` bits, `j` above. -/
def key (j i : ℕ) : ℕ := put i idxW j

theorem key_idx {j i : ℕ} (hi : i < 2 ^ idxW) : fld (key j i) 0 idxW = i := by
  rw [key, fld_put_lo (by omega), fld_zero hi]

theorem key_fn {j i : ℕ} (hi : i < 2 ^ idxW) (hj : j < 2 ^ 12) : fld (key j i) idxW 12 = j := by
  rw [key, fld_put_hi0 hi, fld_zero hj]

theorem key_lt {j i : ℕ} (hi : i < 2 ^ idxW) (hj : j < 2 ^ 12) : key j i < 2 ^ keyW := put_lt hi hj

/-- **Keys name their items**: items of indices below `2^idxW` and functions below `2^12`. -/
theorem key_inj {j i j' i' : ℕ} (hi : i < 2 ^ idxW) (hi' : i' < 2 ^ idxW) (hj : j < 2 ^ 12) (hj' : j' < 2 ^ 12)
    (h : key j i = key j' i') : j = j' ∧ i = i' :=
  ⟨by rw [← key_fn hi hj, ← key_fn hi' hj', h], by rw [← key_idx hi, ← key_idx hi', h]⟩

/-- **A column holds a table's rows**: lane `i < n` of `X`, of `w` bits, is `row i`. -/
def Holds (w n X : ℕ) (row : ℕ → ℕ) : Prop := ∀ i < n, Packed.lane X w i = row i

/-! ## The tables -/

/-- **VCELL** data of value `v`: its frame cell (16 bits). -/
def vcellData (C : Check.Cert) (v : ℕ) : ℕ := C.locs.getD v 0

/-- A VCELL datum's cell. -/
def vcCell (d : ℕ) : ℕ := fld d 0 16

/-- **BLK** data of block `b`: its layout slot's 148 bits, then its extension's 61. -/
noncomputable def blkData (D : LCert) (b : ℕ) : ℕ :=
  put (fld ((Packed.PTree.get blockW D.lay.blocks b).getD 0) 0 148) 148 (D.ext b)

/-- A BLK datum's block record. -/
def bBlock (d : ℕ) : Block := Block.ofNat d

/-- A BLK datum's extension (`xDl`, `xXt`, `xJn`, `xMr` read it). -/
def bExt (d : ℕ) : ℕ := fld d 148 extW

/-- A BLK datum is its block's record. -/
theorem blkData_block (D : LCert) (b : ℕ) : bBlock (blkData D b) = D.lay.blk b := by
  simp (disch := decide) only [bBlock, blkData, Layout.blk, Block.ofNat, fld_low]

/-- A BLK datum's extension is its block's. -/
theorem blkData_ext (D : LCert) (b : ℕ) : bExt (blkData D b) = D.ext b := by
  have h : D.ext b < 2 ^ extW := Packed.lane_lt _ _ _
  rw [bExt, blkData, fld_put_hi0 (fld_lt _ _ _), fld_zero h]

/-- **ALIGN** data of offset `o`: its run's block (16 bits) and that block's code range (20 and 20
bits), the code lane's fields after the instruction. -/
noncomputable def alignData (D : LCert) (o : ℕ) : ℕ := fld (D.lane o) 188 56

/-- An ALIGN datum's block. -/
def aBid (d : ℕ) : ℕ := fld d 0 16

/-- An ALIGN datum's code range's start. -/
def aCs (d : ℕ) : ℕ := fld d 16 20

/-- An ALIGN datum's code range's end. -/
def aCe (d : ℕ) : ℕ := fld d 36 20

theorem alignData_bid (D : LCert) (o : ℕ) : aBid (alignData D o) = laneBid (D.lane o) := by
  rw [aBid, alignData, fld_fld (by decide)]; rfl

theorem alignData_cs (D : LCert) (o : ℕ) : aCs (alignData D o) = laneCs (D.lane o) := by
  rw [aCs, alignData, fld_fld (by decide)]; rfl

theorem alignData_ce (D : LCert) (o : ℕ) : aCe (alignData D o) = laneCe (D.lane o) := by
  rw [aCe, alignData, fld_fld (by decide)]; rfl

/-- **ALIGN-P** data of position `q`: its record's block (an atom's `AtomRec.blk`, a control
statement's `sBlk`), 16 bits, then its run offset `rFr` (20), its arm `rArm` (16) and `rCtl` (1). -/
noncomputable def posData (D : LCert) (q : ℕ) : ℕ :=
  let y := D.recAt q
  put (bif Nat.beq (rCtl y) 1 then sBlk y else (AtomRec.ofNat y).blk) 16 (fld y 228 37)

/-- An ALIGN-P datum's block. -/
def pBlk (d : ℕ) : ℕ := fld d 0 16

/-- An ALIGN-P datum's run offset. -/
def pFr (d : ℕ) : ℕ := fld d 17 20

/-- An ALIGN-P datum's arm. -/
def pArm (d : ℕ) : ℕ := fld d 37 16

/-- An ALIGN-P datum's control flag. -/
def pCtl (d : ℕ) : ℕ := fld d 16 1

theorem posData_blk (D : LCert) (q : ℕ) : pBlk (posData D q) =
    bif Nat.beq (rCtl (D.recAt q)) 1 then sBlk (D.recAt q) else (AtomRec.ofNat (D.recAt q)).blk := by
  have h : (bif Nat.beq (rCtl (D.recAt q)) 1 then sBlk (D.recAt q) else (AtomRec.ofNat (D.recAt q)).blk) < 2 ^ 16 := by
    cases Nat.beq (rCtl (D.recAt q)) 1 <;> exact fld_lt _ _ _
  rw [pBlk, posData, fld_put_lo (by decide), fld_zero h]

theorem posData_ctl (D : LCert) (q : ℕ) : pCtl (posData D q) = rCtl (D.recAt q) := by
  have h : (bif Nat.beq (rCtl (D.recAt q)) 1 then sBlk (D.recAt q) else (AtomRec.ofNat (D.recAt q)).blk) < 2 ^ 16 := by
    cases Nat.beq (rCtl (D.recAt q)) 1 <;> exact fld_lt _ _ _
  rw [pCtl, posData, fld_put_hi0 h, fld_fld (by decide)]; rfl

theorem posData_fr (D : LCert) (q : ℕ) : pFr (posData D q) = rFr (D.recAt q) := by
  have h : (bif Nat.beq (rCtl (D.recAt q)) 1 then sBlk (D.recAt q) else (AtomRec.ofNat (D.recAt q)).blk) < 2 ^ 16 := by
    cases Nat.beq (rCtl (D.recAt q)) 1 <;> exact fld_lt _ _ _
  rw [pFr, posData, show (17 : ℕ) = 16 + 1 by rfl, fld_put_hi h, fld_fld (by decide)]; rfl

theorem posData_arm (D : LCert) (q : ℕ) : pArm (posData D q) = rArm (D.recAt q) := by
  have h : (bif Nat.beq (rCtl (D.recAt q)) 1 then sBlk (D.recAt q) else (AtomRec.ofNat (D.recAt q)).blk) < 2 ^ 16 := by
    cases Nat.beq (rCtl (D.recAt q)) 1 <;> exact fld_lt _ _ _
  rw [pArm, posData, show (37 : ℕ) = 16 + 21 by rfl, fld_put_hi h, fld_fld (by decide)]; rfl

/-- **CTL** data of the control statement at position `q`: its record's low 228 bits. -/
noncomputable def ctlData (D : LCert) (q : ℕ) : ℕ := fld (D.recAt q) 0 228

/-- A field of a CTL datum below bit 228 is its record's. -/
theorem ctlData_fld (D : LCert) (q : ℕ) {o k : ℕ} (h : o + k ≤ 228) : fld (ctlData D q) o k = fld (D.recAt q) o k := by
  rw [ctlData, fld_fld h, Nat.zero_add]

/-- **CELLIS** data of node `k`: its record (`NodeRec.ofNat` reads it). -/
noncomputable def nodeData (D : LCert) (k : ℕ) : ℕ := Packed.RTree.get nodeW nodeC D.hn D.nodes k

theorem nodeData_node (D : LCert) (k : ℕ) : NodeRec.ofNat (nodeData D k) = D.node k := rfl

/-- **CODE** data of offset `o`: its code lane. -/
noncomputable def codeData (D : LCert) (o : ℕ) : ℕ := D.lane o

end

end LeanVM.Guest.Local.Cols

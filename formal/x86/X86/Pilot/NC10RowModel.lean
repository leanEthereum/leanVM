module

public import X86.Pilot.NC10StageModel
public import X86.Pilot.F64Inv

/-!
# `New_call_10`'s row: the Rust model

`FillCtx::row` (`crates/stable_prover/lean_vm_core/src/tables.rs`) as the binary lays it out, from the machine at the
task's entry. The closure's words (`NC10Model.cw`): 8 `&n_rows`, 16 `&self` (the `FillCtx`), 24 `&table`, 32 and 40
`outputs`' pointer and length, 48 `&skip.start`, 56 `&skip.end`, 64 `&padding`. `FillCtx` is `trace` (its `rows`,
one `Vec<u32>` per table, from offset 0), `mem`, `gpow` (pointer and length) and `program`; `Program` holds `prog`
(40-byte `Op`s) at 8 and the stacked bytecode at 112; `Memory`'s pages (`Vec<Vec<Cell>>`, 24-byte cells, the word's
limbs first) at 8. A slot's kind (`slotOf`) follows the row's writes in order, a later write winning; the tables are
the binary's switch tables, in the order `[XOR, MUL, SET, DEREF, JUMP, KECCAK]`.
-/

namespace X86.Pilot.NC10RowModel

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NC10Model X86.Pilot.NC10StageModel

@[expose] public section

/-! ## The tables -/

/-- Entry `tab` of a table. -/
def tget (l : List Nat) (tab : Nat) : Nat := l.getD tab 0

/-- `row_len`. -/
def rowLenT : List Nat := [6, 6, 4, 6, 6, 29]
/-- `operands().end`. -/
def opEndT : List Nat := [5, 5, 5, 7, 5, 14]
/-- `count_columns()`, its end and start, before the skipped lanes. -/
def cntEndT : List Nat := [13, 13, 7, 14, 12, 92]
def cntStartT : List Nat := [9, 9, 5, 10, 8, 65]
/-- The width, `TABLE_WIDTHS` without the skipped lanes. -/
def widthT : List Nat := [13, 13, 7, 14, 14, 67]

/-- The skipped lanes' count: `KECCAK`'s inputs. -/
def skipOf (tab : Nat) : Nat := if tab = 5 then 25 else 0
/-- The counts' first slot and their number (`zip` with `r[2..]`). -/
def csOf (tab : Nat) : Nat := tget cntStartT tab - skipOf tab
def cntN (tab : Nat) : Nat := min (tget rowLenT tab - 2) (tget cntEndT tab - tget cntStartT tab)

/-- The words read, `(operand, column, both limbs)`. -/
def readsT (tab : Nat) : List (Nat × Nat × Bool) :=
  if tab = 3 then [(0, 7, false), (2, 8, true)]
  else if tab = 4 then [(0, 5, false), (1, 6, false), (2, 7, false)]
  else [(0, 5, true), (1, 7, true)]

/-- The read writing slot `k` last: its operand and limb. -/
def readAt : List (Nat × Nat × Bool) → Nat → Option (Nat × Bool)
  | [], _ => none
  | (o, col, both) :: es, k => match readAt es k with
    | some r => some r
    | none => if both = true ∧ k = col + 1 then some (o, true) else if k = col then some (o, false) else none

/-- `KECCAK_CELLS`: cell `c`'s operand and step. -/
def keccakCells (c : Nat) : Nat × Nat :=
  if c < 4 then (c, 0) else if c < 8 then (4, c - 4) else if c = 8 then (5, 0) else if c < 13 then (6, c - 9)
  else (7, c - 13)

/-- `FREE_LIMB`, at `in_odd`. -/
def freeLimb (odd : Nat) : Nat × Bool := if odd = 0 then (8, true) else (0, false)

/-- What a row's slot holds. -/
inductive Slot where
  | pc | fp | opnd (j : Nat) | cnt (j : Nat) | free | out (j : Nat) | rd (o : Nat) (hi : Bool) | w | b | unset
  deriving DecidableEq

/-- Slot `k`'s kind in table `tab`, the row's last write to it. -/
def slotOf (tab k : Nat) : Slot :=
  if tab = 4 ∧ k = 13 then .b else if tab = 4 ∧ k = 12 then .w else
  match (if tab = 2 ∨ tab = 5 then none else readAt (readsT tab) k) with
  | some (o, hi) => .rd o hi
  | none =>
    if tab = 5 ∧ 15 ≤ k ∧ k < 40 then .out (k - 15) else if tab = 5 ∧ k = 14 then .free
    else if csOf tab ≤ k ∧ k < csOf tab + cntN tab then .cnt (k - csOf tab)
    else if 2 ≤ k ∧ k < tget opEndT tab then .opnd (k - 2) else if k = 1 then .fp else if k = 0 then .pc
    else .unset

/-! ## The data, from the machine at the entry -/

/-- `self`'s words: `trace`, `mem`, `gpow`'s pointer and length, `program`. -/
def fw (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (cw m 16 + BitVec.ofNat 64 o)
def gpowP (m : MachineData) : BitVec 64 := fw m 16
def gpowN (m : MachineData) : Nat := (fw m 24).toNat
/-- The table and `n_rows`. -/
def tabOf (m : MachineData) : Nat := (wordN m.dmem (cw m 24) 1).toNat
def nRows (m : MachineData) : Nat := (word m.dmem (cw m 8)).toNat
/-- The table's trace rows: `trace.rows[table]` (a `Vec<u32>`), its pointer and length. -/
def rowsE (m : MachineData) : BitVec 64 := fw m 0 + BitVec.ofNat 64 (24 * tabOf m)
def rowsP (m : MachineData) : BitVec 64 := word m.dmem (rowsE m + BitVec.ofNat 64 8)
def rowsN (m : MachineData) : Nat := (word m.dmem (rowsE m + BitVec.ofNat 64 16)).toNat
def rl (m : MachineData) : Nat := tget rowLenT (tabOf m)
/-- `r[q]` of row `R`. -/
def rw (m : MachineData) (R q : Nat) : Nat := (wordN m.dmem (rowsP m + BitVec.ofNat 64 (4 * (rl m * R + q))) 4).toNat
def pcOf (m : MachineData) (R : Nat) : Nat := rw m R 0
def fpOf (m : MachineData) (R : Nat) : Nat := rw m R 1
/-- `g(x)`. -/
def g (m : MachineData) (x : Nat) : BitVec 64 := word m.dmem (gpowP m + BitVec.ofNat 64 (8 * x))
/-- `program`'s words: `prog`'s pointer (8) and length (16), the stacked bytecode's (112, 120). -/
def pw (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (fw m 32 + BitVec.ofNat 64 o)
def plen (m : MachineData) : Nat := (pw m 16).toNat
/-- Operand `q` of row `R`: `stacked_bytecode[(4 + q) prog.len + pc]`. -/
def opnd (m : MachineData) (R q : Nat) : BitVec 64 :=
  word m.dmem (pw m 112 + BitVec.ofNat 64 (8 * ((4 + q) * plen m + pcOf m R)))
/-- `prog[pc]`, and its offset operand `q` (`u32`, from byte 4). -/
def opA (m : MachineData) (R : Nat) : BitVec 64 := pw m 8 + BitVec.ofNat 64 (40 * pcOf m R)
def offs (m : MachineData) (R q : Nat) : Nat := (wordN m.dmem (opA m R + BitVec.ofNat 64 (4 + 4 * q)) 4).toNat
/-- `KECCAK`'s `in_odd` (byte 2). -/
def inOdd (m : MachineData) (R : Nat) : Nat := (wordN m.dmem (opA m R + BitVec.ofNat 64 2) 1).toNat
/-- `mem`'s pages: pointer and count; page `q`'s cells. -/
def pagesP (m : MachineData) : BitVec 64 := word m.dmem (fw m 8 + BitVec.ofNat 64 8)
def pagesN (m : MachineData) : Nat := (word m.dmem (fw m 8 + BitVec.ofNat 64 16)).toNat
def pageE (m : MachineData) (q : Nat) : BitVec 64 := pagesP m + BitVec.ofNat 64 (24 * q)
def cellsN (m : MachineData) (q : Nat) : Nat := (word m.dmem (pageE m q + BitVec.ofNat 64 16)).toNat
/-- Cell `x` in its page. -/
def cellA (m : MachineData) (x : Nat) : BitVec 64 :=
  word m.dmem (pageE m (x / 65536) + BitVec.ofNat 64 8) + BitVec.ofNat 64 (24 * (x % 65536))
/-- `mem.word(x)`'s limb: zero past the pages. -/
def memW (m : MachineData) (x : Nat) (hi : Bool) : BitVec 64 :=
  if x / 65536 < pagesN m then word m.dmem (cellA m x + BitVec.ofNat 64 (if hi then 8 else 0)) else 0
/-- The cell `fp + offsets[o]` (a `u32` sum). -/
def cellOf (m : MachineData) (R o : Nat) : Nat := (fpOf m R + offs m R o) % 2 ^ 32
/-- `KECCAK`'s free limb: `word(k.cell(fp, cell))`'s high or low limb. -/
def freeV (m : MachineData) (R : Nat) : BitVec 64 :=
  memW m ((fpOf m R + offs m R (keccakCells (freeLimb (inOdd m R)).1).1 +
    (keccakCells (freeLimb (inOdd m R)).1).2) % 2 ^ 32) (freeLimb (inOdd m R)).2
/-- `outputs[R][q]`. -/
def outW (m : MachineData) (R q : Nat) : BitVec 64 := word m.dmem (cw m 32 + BitVec.ofNat 64 (200 * R + 8 * q))
/-- `JUMP`'s condition, `v[V_COND]`. -/
def condV (m : MachineData) (R : Nat) : BitVec 64 := memW m (cellOf m R 0) false

/-- A slot's value in row `R`. -/
def slotVal (m : MachineData) (R : Nat) : Slot → BitVec 64
  | .pc => g m (pcOf m R)
  | .fp => g m (fpOf m R)
  | .opnd q => opnd m R q
  | .cnt q => g m (rw m R (2 + q))
  | .free => freeV m R
  | .out q => outW m R q
  | .rd o hi => memW m (cellOf m R o) hi
  | .w => F64Inv.invM (condV m R)
  | .b => if condV m R = 0 then 0 else 1
  | .unset => 0

/-- `padding`'s pointer, `skip`'s start and end. -/
def padP (m : MachineData) : BitVec 64 := word m.dmem (cw m 64 + BitVec.ofNat 64 8)
def padN (m : MachineData) : Nat := (word m.dmem (cw m 64 + BitVec.ofNat 64 16)).toNat
def skS (m : MachineData) : Nat := (word m.dmem (cw m 48)).toNat
def skE (m : MachineData) : Nat := (word m.dmem (cw m 56)).toNat
/-- A padding row's slot `k`: `padding` without the skipped lanes. -/
def padV (m : MachineData) (k : Nat) : BitVec 64 :=
  word m.dmem (padP m + BitVec.ofNat 64 (8 * (if k < skS m then k else k - skS m + skE m)))

/-- **The row model**: row `R`'s column `k`, the trace's row past `n_rows` the padding. -/
def rcv : Cv := fun m R k => if R < nRows m then slotVal m R (slotOf (tabOf m) k) else padV m k

theorem rcv_row {m : MachineData} {R : Nat} (h : R < nRows m) (k : Nat) :
    rcv m R k = slotVal m R (slotOf (tabOf m) k) := by
  unfold rcv
  simp only [h, ↓reduceIte]

theorem rcv_pad {m : MachineData} {R : Nat} (h : nRows m ≤ R) (k : Nat) : rcv m R k = padV m k := by
  unfold rcv
  simp only [show ¬R < nRows m by omega, ↓reduceIte]

/-! ## Decided facts of the tables -/

/-- Every slot of a table's width is written. -/
theorem slot_set : ∀ tab < 6, ∀ k < tget widthT tab, slotOf tab k ≠ .unset := by decide +kernel

/-- The operands, then the counts, within the width. -/
theorem op_cs : ∀ tab < 6, 2 < tget opEndT tab ∧ tget opEndT tab ≤ csOf tab ∧ 0 < cntN tab ∧
    csOf tab + cntN tab ≤ tget widthT tab ∧ cntN tab + 2 ≤ tget rowLenT tab ∧ tget widthT tab < 128 ∧
    tget rowLenT tab < 64 := by decide +kernel

/-- The counts' slots. -/
theorem slot_cnt : ∀ tab < 6, ∀ q < cntN tab, slotOf tab (csOf tab + q) = .cnt q := by decide +kernel

/-- The operands' slots. -/
theorem slot_op : ∀ tab < 6, ∀ k < tget opEndT tab, slotOf tab k = (if k = 0 then .pc else if k = 1 then .fp
    else .opnd (k - 2)) := by decide +kernel

end

end X86.Pilot.NC10RowModel

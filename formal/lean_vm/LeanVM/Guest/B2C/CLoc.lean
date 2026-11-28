/-
  LeanVM.Guest.B2C.CLoc

  A soundness window's value cells as the certificates read them, and the atoms on those cells.
-/

module

public import LeanVM.Guest.Check

/-!
# A window's cells

A window's cells packed in one number, base `2^16`: those of the values
`lo, …, lo + len - 1`, and those of the other values its statements name (`CLoc`, `clocW`). An
atom on them is a `Check.LAtom` (`locC`), filed under the cells a check looks it up by (`keysC`).
This module imports none of the guest's data (`ViewFirewall.lean`).
-/

namespace LeanVM.Guest.B2C

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Exec LeanVM.Guest.Check

@[expose] public section

/-- The cells of a list packed, cell `m` in the `m`-th base-`2^16` digit. -/
def packC : List ℕ → ℕ
  | [] => 0
  | c :: cs => Nat.add c (Nat.mul (packC cs) 65536)

/-- The cell `(value, cell, window)` entries give value `v`. -/
def insC (v : ℕ) : List (ℕ × ℕ × ℕ) → Option ℕ
  | [] => none
  | p :: ps => bif Nat.beq p.1 v then some p.2.1 else insC v ps

/-- A window's cells. -/
structure CLoc where
  lo : ℕ
  len : ℕ
  pk : ℕ
  ins : List (ℕ × ℕ × ℕ)

/-- The cell of value number `v`, if the window has it. -/
def CLoc.get? (L : CLoc) (v : ℕ) : Option ℕ :=
  bif Nat.ble L.lo v && Nat.blt v (Nat.add L.lo L.len) then
    some (Nat.mod (Nat.div L.pk (Nat.pow 65536 (Nat.sub v L.lo))) 65536)
  else insC v L.ins

/-- The cell of a value (`0` if the window has none). -/
def CLoc.cell (L : CLoc) (v : V) : ℕ := (L.get? v.idx).getD 0

/-- `k L`, its packed cells evaluated first. -/
def CLoc.seq {β : Type} (L : CLoc) (k : CLoc → β) : β :=
  match L with
  | ⟨lo, len, pk, ins⟩ => natSeq lo fun lo ↦ natSeq len fun len ↦ natSeq pk fun pk ↦ k ⟨lo, len, pk, ins⟩

theorem CLoc.seq_eq {β : Type} (L : CLoc) (k : CLoc → β) : L.seq k = k L := by
  cases L
  simp only [CLoc.seq, natSeq_eq]

/-- Window `i`'s cells in certificate `C`. -/
def clocW (C : Cert) (i : ℕ) : CLoc :=
  ⟨listElementOrDefault C.los i 0, (listElementOrDefault C.cells i []).length, packC
      (listElementOrDefault C.cells i []), listElementOrDefault C.ins i []⟩

/-! ## Atoms on cells -/

/-- The cells a fact is filed under. -/
def keysC : LAtom → List ℕ
  | .const d _ => [d]
  | .add d _ _ => [d]
  | .mul d _ _ => [d]
  | .same a b => [a, b]
  | .load d _ _ => [d]
  | .ne _ _ p => [p]
  | .range x y _ _ _ => [x, y]
  | .inK a b => [a, b]
  | .keccak _ outs _ _ => outs.take 1
  | .addr p _ => [p]
  | .none => []

/-- The cells of a fact, which must lie in the frame past the header. -/
def cellsC : LAtom → List ℕ
  | .const d _ => [d]
  | .add d a b => [d, a, b]
  | .mul d a b => [d, a, b]
  | .same a b => [a, b]
  | .load d p _ => [d, p]
  | .ne x i p => [x, i, p]
  | .range x y t1 t2 k => [x, y, t1, t2, k]
  | .inK a b => [a, b]
  | .keccak ins outs _ _ => ins ++ outs
  | .addr p run => p :: run.take 1
  | .none => []

/-- Every cell in `[2, n)`. -/
def inFrame (n : ℕ) : List ℕ → Bool
  | [] => true
  | c :: cs => Nat.ble 2 c && Nat.blt c n && inFrame n cs

/-- A value's cell in the frame past the header, or one of the next frame's cells `nx` (`nextCells`). -/
def cellOkC (L : CLoc) (n : ℕ) (nx : List ℕ) (v : V) : Bool := inFrame n [L.cell v] || nx.any (Nat.beq (L.cell v))

/-- An atom on values alone whose cells are `cellOkC`. -/
def nxtAtom (L : CLoc) (n : ℕ) (nx : List ℕ) : Core.Atom → Bool
  | .const d _ => cellOkC L n nx d
  | .add d a b => cellOkC L n nx d && cellOkC L n nx a && cellOkC L n nx b
  | .mul d a b => cellOkC L n nx d && cellOkC L n nx a && cellOkC L n nx b
  | .copy d s => cellOkC L n nx d && cellOkC L n nx s
  | .assertEq a b => cellOkC L n nx a && cellOkC L n nx b
  | _ => false

/-- The cells of a core atom in a window. -/
def locC (L : CLoc) : Core.Atom → LAtom
  | .const d x => .const (L.cell d) x
  | .add d a b => .add (L.cell d) (L.cell a) (L.cell b)
  | .mul d a b => .mul (L.cell d) (L.cell a) (L.cell b)
  | .copy d s => .same (L.cell d) (L.cell s)
  | .load d p off => .load (L.cell d) (L.cell p) off
  | .assertEq a b => .same (L.cell a) (L.cell b)
  | .assertNe x i p => .ne (L.cell x) (L.cell i) (L.cell p)
  | .rangeCheck x y t1 t2 k => .range (L.cell x) (L.cell y) (L.cell t1) (L.cell t2) (L.cell k)
  | .assertInK a b => .inK (L.cell a) (L.cell b)
  | .keccak ins outs inOdd outOdd => .keccak (ins.map L.cell) (outs.map L.cell) inOdd outOdd
  | .frameAddr p (r :: rs) => .addr (L.cell p) ((r :: rs).map L.cell)
  | .frameAddr _ [] => .none
  | .hint _ => .none
  | .touch t p => .load (L.cell t) (L.cell p) 0

end
end LeanVM.Guest.B2C

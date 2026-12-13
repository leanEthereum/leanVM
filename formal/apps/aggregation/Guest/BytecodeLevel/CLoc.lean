/-
  Guest.BytecodeLevel.CLoc

  A soundness window's value cells as the certificates read them, and the atoms on those cells.
-/

module

public import Guest.Check

/-!
# A window's cells

A window's cells packed in one number, base `2^16`: those of the values
`lo, …, lo + len - 1`, and those of the other values its statements name (`CLoc`, `clocW`).
This module imports none of the guest's data (`ViewFirewall.lean`).
-/

namespace LeanVM.Guest.BytecodeLevel

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Exec LeanVM.Guest.Check

@[expose] public section

/-- The cells of a list packed, cell `m` in the `m`-th base-`2^16` digit, by the recursor. -/
noncomputable def packC (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ ↦ ℕ) 0 (fun c _ r ↦ Nat.add c (Nat.mul r 65536)) l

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
    some (Nat.land (Nat.shiftRight L.pk (Nat.mul 16 (Nat.sub v L.lo))) 65535)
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
noncomputable def clocW (C : Cert) (i : ℕ) : CLoc :=
  ⟨listElementOrDefault C.los i 0, (listElementOrDefault C.cells i []).length, packC
      (listElementOrDefault C.cells i []), listElementOrDefault C.ins i []⟩

end
end LeanVM.Guest.BytecodeLevel

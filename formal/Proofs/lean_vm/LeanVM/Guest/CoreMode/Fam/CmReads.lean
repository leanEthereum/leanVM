/-
  LeanVM.Guest.CoreMode.Fam.CmReads

  The reads of a claim table a callee makes through its caller's frame, as the registry lists them.
-/

module

public import LeanVM.Guest.GuestConst
public import Mathlib.Data.Nat.Notation
import LeanVM.Guest.Data.Consts

/-!
# The reads of a caller's claim table

A claim table is a run of slots of `slotStride` cells, a claim's cells at the head of each. `CmReads` says how a
function names the slots it reads (`CoreMode.cmSub`): past the slots before them, by gaps (`walk`), or at offsets from
the table (`idx`).
-/

namespace LeanVM.Guest.CoreMode

@[expose] public section

/-- `SLOT_CELLS`: a slot's cells in a claim table, the stride of its reads. -/
abbrev slotStride : ℕ := guest_const% SLOT_CELLS

/-- **How a function names the slots it reads in its caller's table**:
* `walk m slot gap stride`: `m` claims, claim `jj`'s slot `[slot]·Π_{i ≤ jj}[gap + stride·i]·g^(slotStride·jj)`;
* `idx ent offs`: a slot `[ent]·[off]`, `off` one of the values `offs`, `ent` the table. -/
inductive CmReads where
  | walk (m slot gap stride : ℕ)
  | idx (ent : ℕ) (offs : List ℕ)

end

end LeanVM.Guest.CoreMode

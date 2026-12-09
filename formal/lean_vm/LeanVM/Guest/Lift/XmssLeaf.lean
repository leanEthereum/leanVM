/-
  LeanVM.Guest.Lift.XmssLeaf

  The leanXMSS check inline in `main_loop2` (its statements from `p_lo`'s load up to `s5#0`) is a
  leaf block whose only loads are the claim's six words at the pointer `s3#3`, by the kernel over the
  core data.
-/

module

public import LeanVM.Guest.Data.Names
public import LeanVM.Guest.Memory.LiftPure
import LeanVM.Guest.Lift.LeafOkR
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«main_loop2»

/-!
# The check's loads, on the data

`segLoad`: a load from the claim's pointer `s3#3` at an offset below `6`, and no other load. `loop2Seg_leafOk`: the
statements of `main_loop2`'s body (`fn% «main_loop2»`) from `p_lo`'s load up to `s5#0` are atoms, branches and
arms, placing nothing, their loads `segLoad`'s. A module of its own: it imports only the data and the check
(`Sig.xSeg`, `B1/Sig/XmssLinks.lean`, names these statements).
-/

namespace LeanVM.Guest.Lift

open LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

/-- A load of the claim's pointer (`s3#3`) at an offset below 6; no other load. -/
def segLoad : Atom → Bool
  | .load _ p off => decide (p = .n (val% «main_loop2» "s3#3")) && decide (off < 6)
  | _ => true

/-- `atomUnplaced a && segLoad a` in one dispatch, the pointer's fields compared by `Nat.beq`. -/
private noncomputable def segAtomK : Atom → Bool
  | .load _ ⟨path, tag, idx⟩ off =>
    path.isEmpty && Nat.beq tag 0 && Nat.beq idx (val% «main_loop2» "s3#3") && Nat.blt off 6
  | .frameAddr .. => false
  | .hint (.alloc ..) => false
  | .hint (.allocDyn ..) => false
  | _ => true

private theorem segAtomK_eq (a : Atom) : segAtomK a = (atomUnplaced a && segLoad a) := by
  cases a
  case load d p off =>
    obtain ⟨path, tag, idx⟩ := p
    have hb (a b : ℕ) : Nat.beq a b = decide (a = b) := Bool.eq_iff_iff.mpr (by simp)
    have hl (a b : ℕ) : Nat.blt a b = decide (a < b) := Bool.eq_iff_iff.mpr (by simp)
    simp only [segAtomK, atomUnplaced, segLoad, V.n, Bool.true_and, V.mk.injEq, hb, hl]
    cases path <;> simp [Bool.and_assoc]
  case hint h => cases h <;> rfl
  all_goals rfl

set_option maxRecDepth 100000 in
/-- **The check's statements of `main_loop2` load only the claim**, by the kernel. -/
theorem loop2Seg_leafOk : Stmt.leafOkList segLoad (((fn% «main_loop2»).body.drop (pos% «main_loop2» "p_lo")).take (span% «main_loop2» "p_lo" "s5#0")) =
    true := by
  rw [← leafOkListT_eq segAtomK_eq]
  decide +kernel

/-- `main_loop2`'s body has `208` statements. -/
theorem main_loop2_length : (fn% «main_loop2»).body.length = 208 := by
  decide +kernel

end
end LeanVM.Guest.Lift

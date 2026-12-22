/-
  LeanVM.Guest.Lift.XmssLeaf

  The leanXMSS check inline in `main_loop3` is a leaf block whose only loads are the claim's
  `CLAIM_CELLS` words at the pointer `s3#3`, by the kernel over the core data.
-/

module

public import LeanVM.Guest.Data.Names
public import LeanVM.Guest.Memory.LiftPure
import LeanVM.Guest.Lift.LeafOkR
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«main_loop3»
import LeanVM.Guest.GuestConst
import LeanVM.Guest.Data.Consts

/-!
# The check's loads, on the data

`segLoad`: a load from the claim's pointer `s3#3` at an offset below `CLAIM_CELLS`, and no other
load: the check reads no table (its bytes' values are pinned by the arms, `lx_levels`, and the
claim's cells are the `signer` words `claim_cells` stores, read back by the load of each).
`loop2Seg_leafOk`: the check's statements of `main_loop3`'s body (`fn% «main_loop3»`, from the
claim's first cell read, `verify_lean_xmss`'s first statement, to the counter's step) are atoms,
branches and arms, placing nothing, their loads `segLoad`'s; `loads_seg`, what such a walk loads. A
module of its own: it imports only the data and the check (`Sig.xSeg` names these statements).
-/

namespace LeanVM.Guest.Lift

open LeanVM.Parameters LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

/-- A load of the claim's pointer (`s3#3`) at an offset below `CLAIM_CELLS`; no other load. -/
def segLoad : Atom → Bool
  | .load _ p off => decide (p = .n (val% «main_loop3» "s3#3")) && decide (off < guest_const% CLAIM_CELLS)
  | _ => true

/-- `atomUnplaced a && segLoad a` in one dispatch, the pointer's fields compared by `Nat.beq`. -/
private noncomputable def segAtomK : Atom → Bool
  | .load _ ⟨path, tag, idx⟩ off =>
    path.isEmpty && Nat.beq tag 0 && Nat.beq idx (val% «main_loop3» "s3#3") && Nat.blt off (guest_const% CLAIM_CELLS)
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
    cases path
    · rw [Bool.eq_iff_iff]
      simp
    · simp
  case hint h => cases h <;> rfl
  all_goals rfl

set_option maxRecDepth 100000 in
/-- **The check's statements of `main_loop3` load only the claim**, by the kernel. -/
theorem loop2Seg_leafOk : Stmt.leafOkList segLoad (((fn% «main_loop3»).body.drop
    (pos% «main_loop3» "s3.i4:verify_lean_xmss.s0#0")).take
      (span% «main_loop3» "s3.i4:verify_lean_xmss.s0#0" "s5#0")) = true := by
  rw [← leafOkListT_eq segAtomK_eq]
  decide +kernel

/-- What a walk of such statements loads: the claim's words at its pointer. -/
theorem loads_seg {σ : Val} {es : List Ev} (h : ∀ e ∈ es, EvLeafOk segLoad e) :
    ∀ A ∈ loadAddrs σ es, ∃ off < guest_const% CLAIM_CELLS,
      A = (σ (.n (val% «main_loop3» "s3#3"))).limb 0 * addressOfIndex off := by
  intro A hA
  obtain ⟨e, he, hea⟩ := List.mem_filterMap.mp hA
  have hok := h e he
  cases e with
  | atom a =>
    cases a with
    | load d p off =>
      simp only [Ev.loadAddr?, Option.some.injEq] at hea
      simp only [EvLeafOk, segLoad, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨rfl, ho⟩ := hok
      exact ⟨off, ho, hea.symm⟩
    | _ => simp [Ev.loadAddr?] at hea
  | _ => simp [Ev.loadAddr?] at hea

end
end LeanVM.Guest.Lift

/-
  LeanVM.Guest.Lift.XmssLeaf

  The leanXMSS check inline in `main_loop2` is a leaf block whose only loads are the claim's
  `CLAIM_CELLS` words at the pointer `s3#1` and the window table's words at the two `byte_value`
  pointers, by the kernel over the core data.
-/

module

public import LeanVM.Guest.Data.Names
public import LeanVM.Guest.Memory.LiftPure
import LeanVM.Guest.Lift.LeafOkR
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«main_loop2»
import LeanVM.Guest.GuestConst
import LeanVM.Guest.Data.Consts

/-!
# The check's loads, on the data

`segLoad`: a load from the claim's pointer `s3#1` at an offset below `CLAIM_CELLS`, or from one of
the window table's pointers `l2TabPtrs` at offset `0`, and no other load. `loop2Seg_leafOk`: the
check's statements of `main_loop2`'s body (`fn% «main_loop2»`, from the claim's first cell read to
the counter's step) are atoms, branches and arms, placing nothing, their
loads `segLoad`'s; `loads_seg`, what such a walk loads. A module of its own: it imports only the
data and the check (`Sig.xSeg` names these statements).
-/

namespace LeanVM.Guest.Lift

open LeanVM.Parameters LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

/-- The window table's two pointers in the check, `tabs · e` of its two `byte_value`s. -/
def l2TabPtrs : List ℕ :=
  [val% «main_loop2» "s3.i4:verify_lean_xmss.s40.i0:byte_value.s1#0",
    val% «main_loop2» "s3.i4:verify_lean_xmss.s40.i2:byte_value.s1#0"]

/-- A load of the claim's pointer (`s3#1`) at an offset below `CLAIM_CELLS`, or of a window table
pointer at offset `0`; no other load. -/
def segLoad : Atom → Bool
  | .load _ p off => decide (p = .n (val% «main_loop2» "s3#1")) && decide (off < guest_const% CLAIM_CELLS) ||
      decide (∃ k ∈ l2TabPtrs, p = .n k) && decide (off = 0)
  | _ => true

/-- `atomUnplaced a && segLoad a` in one dispatch, the pointer's fields compared by `Nat.beq`. -/
private noncomputable def segAtomK : Atom → Bool
  | .load _ ⟨path, tag, idx⟩ off =>
    path.isEmpty && Nat.beq tag 0 && (Nat.beq idx (val% «main_loop2» "s3#1") &&
      Nat.blt off (guest_const% CLAIM_CELLS) || l2TabPtrs.any (Nat.beq idx) && Nat.beq off 0)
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
      simp [l2TabPtrs, hb]
      tauto
    · simp [l2TabPtrs, hb]
  case hint h => cases h <;> rfl
  all_goals rfl

set_option maxRecDepth 100000 in
/-- **The check's statements of `main_loop2` load only the claim and the window table**, by the
kernel. -/
theorem loop2Seg_leafOk : Stmt.leafOkList segLoad (((fn% «main_loop2»).body.drop
    (pos% «main_loop2» "s3.i4:verify_lean_xmss.s0#0")).take
      (span% «main_loop2» "s3.i4:verify_lean_xmss.s0#0" "s5#0")) = true := by
  rw [← leafOkListT_eq segAtomK_eq]
  decide +kernel

/-- What a walk of such statements loads: the claim's words at its pointer, the window table's at its
pointers. -/
theorem loads_seg {σ : Val} {es : List Ev} (h : ∀ e ∈ es, EvLeafOk segLoad e) :
    ∀ A ∈ loadAddrs σ es, (∃ off < guest_const% CLAIM_CELLS,
      A = (σ (.n (val% «main_loop2» "s3#1"))).limb 0 * addressOfIndex off) ∨
      ∃ k ∈ l2TabPtrs, A = (σ (.n k)).limb 0 * addressOfIndex 0 := by
  intro A hA
  obtain ⟨e, he, hea⟩ := List.mem_filterMap.mp hA
  have hok := h e he
  cases e with
  | atom a =>
    cases a with
    | load d p off =>
      simp only [Ev.loadAddr?, Option.some.injEq] at hea
      simp only [EvLeafOk, segLoad, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
      rcases hok with ⟨rfl, ho⟩ | ⟨⟨k, hk, rfl⟩, rfl⟩
      · exact Or.inl ⟨off, ho, hea.symm⟩
      · exact Or.inr ⟨k, hk, hea.symm⟩
    | _ => simp [Ev.loadAddr?] at hea
  | _ => simp [Ev.loadAddr?] at hea

end
end LeanVM.Guest.Lift

/-
  LeanVM.Guest.CoreMode.Fn.child_claim_list_mono.Fam

  `child_claim_list_mono`'s own residual family (`CoreMode/FnReg.lean`): its first frame's table reads in range.
-/

module

public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.GuestConst
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.child_claim_list_mono
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.HeapCSig

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-- **Offset `jj` of a walk** over the gaps `gap + stride·i`, `i ≤ jj`: `Π gapᵢ·g^jj` as an index. -/
def mgIdx (gap stride jj : ℕ) : CIdx :=
  bif Nat.beq jj 0 then .val gap else .mono ⟨(List.range (jj + 1)).map fun i ↦ (gap + stride * i, 1), jj⟩

/-- **Its first frame's walks**, one a branch: the branch's conditions, its claims, its first gap, the gaps' stride
(each claim's gap seven values on). -/
def mgWalks : List (List CCond × ℕ × ℕ × ℕ) :=
  [([.nonzero (val% «child_claim_list_mono» "s4#1")], guest_const% CLAIM_BIG,
      val% «child_claim_list_mono» "s4.t.s1.i0:mono_frame.s1.i0:child_claims_mono.s0.u0.s0#0", 7),
    ([.zero (val% «child_claim_list_mono» "s4#1"), .nonzero (val% «child_claim_list_mono» "s4.e.s0#1")],
      guest_const% CLAIM_GROUP,
      val% «child_claim_list_mono» "s4.e.s0.t.s1.i0:mono_frame.s1.i0:child_claims_mono.s0.u0.s0#0", 7)]

/-- Its table's bound, the parameter `limit_g`. -/
def mgLimit : ℕ := val% «child_claim_list_mono» "limit_g"

/-- The offset an index names: `jj` of `.mono ⟨_, jj⟩`, else `0`. -/
def mgOff : CIdx → ℕ
  | .mono c => c.off
  | _ => 0

/-- **Its first frame's table reads in range**: where a walk's conditions hold, its offset `jj` below its claims
(`mgIdx`) is below `e(limit_g)`. -/
def mgFam (fn : Fn) : CRes → Bool
  | .under cs (.lt a (.val L)) => fn.id == fn_idx% «child_claim_list_mono» && Nat.beq L mgLimit &&
      mgWalks.any fun w ↦ w.1.all (cs.contains ·) && Nat.blt (mgOff a) w.2.1 &&
        decide (a = mgIdx w.2.2.1 w.2.2.2 (mgOff a))
  | _ => false

end

end LeanVM.Guest.CoreMode

namespace LeanVM.Guest.CoreMode.Own.child_claim_list_mono

open LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-- **Its family** (`mgFam`). -/
noncomputable def fams : List (FnId × (Fn → CRes → Bool)) := [(fn_idx% «child_claim_list_mono», mgFam)]

end

end LeanVM.Guest.CoreMode.Own.child_claim_list_mono

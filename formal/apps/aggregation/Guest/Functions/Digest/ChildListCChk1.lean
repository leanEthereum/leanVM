/-
  Guest.Functions.Digest.ChildListCChk1

  `child_claim_list_any`'s big frame loop `child_claim_list_any_loop0` (136 records), evaluated:
  `anycOk`'s head, atoms around the records, each a kernel check of its own (the records by
  windows in `ChildListCW{q}`).
-/

module

public import Guest.Functions.Digest.ChildListCChk
public import Guest.Data.NameStrings

namespace LeanVM.Guest.Functions.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Functions.ForwardEval

@[expose] public section

/-- `child_claim_list_any_loop0`'s head and edge, in one evaluation: both read its stores. -/
private theorem any136c_parts : (anycHead (coreProgram.getD idx% «child_claim_list_any_loop0» default)
    fn_idx% «child_claim_list_any_loop0» && anycEdge (coreProgram.getD idx% «child_claim_list_any_loop0» default)
    136 22 15 21 1924) = true := by
  have hs : (splitLoop (coreProgram.getD idx% «child_claim_list_any_loop0» default).body).isSome = true := by
    decide +kernel
  rw [anycHead, loopHeadF_eq _ _ hs]
  simp only [anycEdge, ← loopShapeK_eq, ← stLoadsOkK_eq, any136Atoms_eq, any136Idx_eq]
  decide +kernel

theorem any136c_head : anycHead (coreProgram.getD idx% «child_claim_list_any_loop0» default)
    fn_idx% «child_claim_list_any_loop0» = true :=
  (Bool.and_eq_true _ _).mp any136c_parts |>.1

theorem any136c_edge : anycEdge (coreProgram.getD idx% «child_claim_list_any_loop0» default) 136 22
    15 21 1924 = true :=
  (Bool.and_eq_true _ _).mp any136c_parts |>.2

end
end LeanVM.Guest.Functions.Digest
